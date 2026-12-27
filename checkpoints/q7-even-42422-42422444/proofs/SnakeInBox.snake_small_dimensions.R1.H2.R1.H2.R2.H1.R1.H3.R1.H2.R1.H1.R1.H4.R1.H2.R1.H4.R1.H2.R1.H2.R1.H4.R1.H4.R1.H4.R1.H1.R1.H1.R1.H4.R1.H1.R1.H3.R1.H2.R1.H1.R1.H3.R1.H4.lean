import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561118584916) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 139650057355370) (lf 11476983971) (lf 11476983971)) (node (lf 909391) (lf 1130488178931875862) (lf 909391) (lf 909391)) (lf 2007251)) (node (node (lf 1663115) (lf 1008911879848591384) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 1035944475413495892) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287234073) (lf 1103509463195516966) (lf 53332287234073) (lf 53332287234073)) (lf 3285391)) (node (node (lf 117108525703317) (lf 139648446742600) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292311) (lf 1144039658134208584) (lf 12819292311) (lf 12819292311)) (node (lf 123710025179297) (lf 6125012661583527231496) (lf 123710025179297) (lf 123710025179297)) (lf 3277119)) (node (node (lf 86322065875085) (lf 1144046258291196016) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1144046255204073578) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 8560145015501272629268) (lf 136905372803301) (lf 136905372803301)) (lf 3473785))) (node (node (node (lf 1204363) (lf 981896878281670732) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 981884780365283382) (lf 11611185285) (lf 11611185285)) (node (lf 1513262256589733960) (lf 1130534358420930582) (lf 1513262256589733960) (lf 1513262256589733960)) (lf 2007221)) (node (node (lf 647179) (lf 9150539907251877609496) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 125357211336804) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244301)) (node (node (lf 10256524826167014998022) (lf 123157383315552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711688345) (lf 8265123241897275113548) (lf 16711688345) (lf 16711688345)) (node (lf 1035953273856082082) (lf 7969903241739952013320) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424597)) (node (node (lf 4228112411) (lf 12886376554) (lf 4228112411) (lf 4228112411)) (node (lf 1892559) (lf 1130496974085505032) (lf 1892559) (lf 1892559)) (node (lf 15906676909) (lf 7969759134248457289750) (lf 15906676909) (lf 15906676909)) (lf 10470121544))) (node (node (node (lf 4630683653) (lf 126450951569419) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 8412724203990356328502) (lf 15503515811) (lf 15503515811)) (node (lf 48933972369429) (lf 1130500274231050272) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 9731940489) (lf 12080873544) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1008918473160097864) (lf 11879686289) (lf 11879686289)) (node (lf 14832804045) (lf 1103509465208782916) (lf 14832804045) (lf 14832804045)) (lf 3326231)) (node (node (lf 48929945346057) (lf 125357211877476) (lf 48929945346057) (lf 48929945346057)) (node (lf 140200686117023) (lf 9371954912317672259668) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 1318945) (lf 1026932877306921036) (lf 1318945) (lf 1318945)) (node (lf 58829979607107) (lf 1130484879725854732) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 8781559990880253329434) (lf 132507192058031) (lf 132507192058031)) (lf 136350985707640))) (node (node (node (lf 1122313) (lf 1008900884732313624) (lf 1122313) (lf 1122313)) (node (lf 1908913) (lf 123158187999304) (lf 1908913) (lf 1908913)) (node (lf 1777875) (lf 1130514568150859812) (lf 1777875) (lf 1777875)) (lf 2089087)) (node (node (lf 14161191059) (lf 116561118724180) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1026940568519524424) (lf 12282388627) (lf 12282388627)) (node (lf 15101321375) (lf 5460866824533992112136) (lf 15101321375) (lf 15101321375)) (lf 3162411)) (node (node (lf 14563942553) (lf 1008922876307046484) (lf 14563942553) (lf 14563942553)) (node (lf 5570601027) (lf 1080987063388291168) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 123708011454617) (lf 1035951071677956192) (lf 123708011454617) (lf 123708011454617)) (node (lf 5167947789) (lf 1103512759985618956) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792662138928) (lf 7969876242132420296752) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12080463883)))) (node (node (node (node (lf 286727) (lf 12885770251) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 918839889314283574) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 1130494776001740822) (lf 1695947) (lf 1695947)) (lf 2023635)) (node (node (lf 1207006482449645572) (lf 1144019868669952024) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1062946280693907620) (lf 1144030866470584404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885013) (lf 1130500274902138922) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 117110136348821) (lf 1117015863360159840) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1144040757645852744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 7969687068957837836296) (lf 123709958095008) (lf 123709958095008)) (lf 3178821)) (node (node (lf 121506572181645) (lf 954863188640956470) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664621465828) (lf 6272586621870053474326) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3219847))) (node (node (node (lf 1597587) (lf 1035940071326973963) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 100062672257078) (lf 15369281669) (lf 15369281669)) (node (lf 1728595) (lf 1130496975293464602) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 1216014782356865030) (lf 8855464059666025971736) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 2490417) (lf 126456722964582) (lf 2490417) (lf 2490417)) (node (lf 9224371956933029675210) (lf 1103509463866605616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211535)) (node (node (lf 10268893331) (lf 131953476337776) (lf 10268893331) (lf 10268893331)) (node (lf 516123) (lf 8486511192379956658252) (lf 516123) (lf 516123)) (node (lf 1603338648727339076) (lf 5534689831825006821388) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391835)) (node (node (lf 6375858207) (lf 112162266251336) (lf 6375858207) (lf 6375858207)) (node (lf 4899512329) (lf 1103489669972656136) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929895) (lf 7969903249436533407766) (lf 62129856929895) (lf 62129856929895)) (lf 136349911965816))) (node (node (node (lf 11074084997) (lf 131948912394247) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652258) (lf 1026920777712959542) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1531272257522515988) (lf 1103503965234642976) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 206716307046488)) (node (node (lf 11879456905) (lf 123157383184480) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 1080976068271767624) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701915) (lf 1130525565817438282) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 88520954929301) (lf 136352328155256) (lf 88520954929301) (lf 88520954929301)) (node (lf 1144019871287656622) (lf 8855473099850629562452) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400242012188368994) (lf 6493929530858903093260) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424615)) (node (node (lf 88521357631641) (lf 1144026467618766924) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385788735498) (lf 1130491476795719692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 7969876233336327274528) (lf 140203773452463) (lf 140203773452463)) (lf 12080185355))) (node (node (node (lf 1188989884648439812) (lf 98966247637016) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 131954281152584) (lf 1400875) (lf 1400875)) (node (lf 1777815) (lf 1103509463061299236) (lf 1777815) (lf 1777815)) (lf 1720444884563509310)) (node (node (lf 12013756563) (lf 131954281513072) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1117012562409111624) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587355) (lf 5534689829625983565832) (lf 17114587355) (lf 17114587355)) (lf 3178801)) (node (node (lf 6107160603) (lf 1035953270164340836) (lf 6107160603) (lf 6107160603)) (node (lf 13624713411) (lf 9150621013826612281444) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 6272568606372032331796) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 8265006124671624773784) (lf 1144037462735044704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 130305886871693) (lf 1103472078591655956) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990128) (lf 8560172060188781084734) (lf 132507124990128) (lf 132507124990128)) (lf 136351522422795)))) (node (node (node (node (lf 286739) (lf 139650862661643) (lf 286739) (lf 286739)) (node (lf 1315106069256880132) (lf 1026926280371372086) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1958095) (lf 1130507970141470742) (lf 1958095) (lf 1958095)) (lf 2056371)) (node (node (lf 95118293049477) (lf 1026904284635660312) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 119859653197914) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493337) (lf 1130522265135022122) (lf 123709622493337) (lf 123709622493337)) (lf 3178761)) (node (node (lf 7822230220957885309074) (lf 136349911810154) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953510041) (lf 1117024657037197384) (lf 12953510041) (lf 12953510041)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 1144014372990861366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276964839618) (lf 1130485978969063432) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545429098538) (lf 6125057705276382412822) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1035947767908483083) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 8855355989767643299894) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 1130522264061280282) (lf 14295916739) (lf 14295916739)) (lf 17114800375)) (node (node (lf 1695889) (lf 9150666008041444212760) (lf 1695889) (lf 1695889)) (node (lf 20402012209) (lf 131954281152618) (lf 20402012209) (lf 20402012209)) (node (lf 9224371956382669815962) (lf 1103500668712976446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326223)) (node (node (lf 12282224791) (lf 100067101442102) (lf 12282224791) (lf 12282224791)) (node (lf 3422904347) (lf 9150611993433217990732) (lf 3422904347) (lf 3422904347)) (node (lf 128108474425541) (lf 6124985642184786214924) (lf 128108474425541) (lf 128108474425541)) (lf 3539291)) (node (node (lf 14966595743) (lf 125356405981256) (lf 14966595743) (lf 14966595743)) (node (lf 7047159881) (lf 1130522262853320712) (lf 7047159881) (lf 7047159881)) (node (lf 69826572574799) (lf 7969741122048971030554) (lf 69826572574799) (lf 69826572574799)) (lf 11543863368))) (node (node (node (lf 13221601413) (lf 105563586494488) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 9371981917422762115126) (lf 1368201) (lf 1368201)) (node (lf 121510599237781) (lf 1130534359092019232) (lf 121510599237781) (lf 121510599237781)) (lf 2089211)) (node (node (lf 1543675923) (lf 131953476206704) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 1008922871206674504) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913288357932668928030) (lf 1103503968992739416) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3195173)) (node (node (lf 10805780631) (lf 119858310889544) (lf 10805780631) (lf 10805780631)) (node (lf 1144019320927797406) (lf 1035947768177016922) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577798375) (lf 8781343810401557757964) (lf 16577798375) (lf 16577798375)) (lf 3391851)) (node (node (lf 123708011454623) (lf 1080980470881976404) (lf 123708011454623) (lf 123708011454623)) (node (lf 8043708269824413548682) (lf 1130496974353940492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144046262788145326) (lf 7969849213937586257956) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 119858847760395))) (node (node (node (lf 1138699) (lf 1026919681288339480) (lf 1138699) (lf 1138699)) (node (lf 95669055742090) (lf 981896881838440524) (lf 95669055742090) (lf 95669055742090)) (node (lf 1777753) (lf 1103478676869480486) (lf 1777753) (lf 1777753)) (lf 1148555360443547838)) (node (node (lf 1243006692703223812) (lf 116558702215240) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 123152416637000) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587295) (lf 8781316786604770230280) (lf 17114587295) (lf 17114587295)) (lf 3309873)) (node (node (lf 120407060603027) (lf 1144039661221429348) (lf 120407060603027) (lf 120407060603027)) (node (lf 1728707) (lf 9150666049822886068324) (lf 1728707) (lf 1728707)) (node (lf 62129454227529) (lf 6125012668180596998164) (lf 62129454227529) (lf 62129454227529)) (lf 3473779)) (node (node (lf 1335331) (lf 1117018063994028132) (lf 1335331) (lf 1335331)) (node (lf 990904631520952460) (lf 1130500273425743892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 8781623061066245931070) (lf 974931) (lf 974931)) (lf 105565330522123)))) (node (node (node (node (lf 1138821) (lf 125353654517832) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 1116998272918945846) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510190665) (lf 1130522263792844822) (lf 6510190665) (lf 6510190665)) (lf 9224480056518695862450)) (node (node (lf 6346382602072256233604) (lf 1143997876692123672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1026943873228505184) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1130534359763107882) (lf 50033349713947) (lf 50033349713947)) (lf 3293449)) (node (node (lf 1237015) (lf 12886376620) (lf 1237015) (lf 1237015)) (node (lf 1482905) (lf 8486457149184428113996) (lf 1482905) (lf 1482905)) (node (lf 15369789635) (lf 8781505937789120135176) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 2214846487) (lf 119859653804122) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1103472077786349576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 7969741119849947774998) (lf 16175177957) (lf 16175177957)) (lf 11544002699))) (node (node (node (lf 1409392645) (lf 1035953265466703883) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 8265123229802647207990) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1728659) (lf 1130534358689366042) (lf 1728659) (lf 1728659)) (lf 17114783927)) (node (node (lf 1433759) (lf 11544002632) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1144046259633373296) (lf 12953460911) (lf 12953460911)) (node (lf 14832853149) (lf 1130531062570352702) (lf 14832853149) (lf 14832853149)) (lf 3211543)) (node (node (lf 13745439023113) (lf 112163072344140) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 9372026965513663807564) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 7231790286609372577804) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440993)) (node (node (lf 12819095703) (lf 136351522422856) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1130531058946473992) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995278) (lf 7969876230037792391194) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 126455381057638))) (node (node (node (lf 7231862348606289805445) (lf 98967590469656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351817) (lf 9372026953419035902006) (lf 1351817) (lf 1351817)) (node (lf 9003002018649834406036) (lf 1103478676735262756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007277)) (node (node (lf 5570256915) (lf 100066027700278) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 1080980466318344264) (lf 12282405043) (lf 12282405043)) (node (lf 140202833862875) (lf 1130531064717836382) (lf 140202833862875) (lf 140202833862875)) (lf 3227943)) (node (node (lf 10268876937) (lf 131952938975304) (lf 10268876937) (lf 10268876937)) (node (lf 12953460897) (lf 9372026973210245202010) (lf 12953460897) (lf 12953460897)) (node (lf 16577847527) (lf 8560145011103226118156) (lf 16577847527) (lf 16577847527)) (lf 3539307)) (node (node (lf 106113677893777) (lf 119858847891546) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 7969849215037097885734) (lf 7584211049) (lf 7584211049)) (lf 125356405981195))) (node (node (node (lf 614411) (lf 1144013271600185368) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1117004870659801164) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 1130514568285077542) (lf 66526426865737) (lf 66526426865737)) (lf 3195139)) (node (node (lf 99516339626131) (lf 126454307012680) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292339) (lf 1035953265466703944) (lf 12819292339) (lf 12819292339)) (node (lf 6510338081) (lf 6493929528659879837704) (lf 6510338081) (lf 6510338081)) (lf 3522871)) (node (node (lf 981871590588432522) (lf 131952938975338) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 1117019159479009382) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404901) (lf 7969687075554907602964) (lf 132506789404901) (lf 132506789404901)) (lf 3375481)) (node (node (lf 11208532131) (lf 1117019163505655910) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472097415308) (lf 1103500665894404116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1666396739890462770) (lf 8781695121958818873412) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 155653) (lf 125357211607140) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1117024661063794800) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1130491477466808342) (lf 6375989323) (lf 6375989323)) (lf 2007219)) (node (node (lf 1155085) (lf 1026926278358106136) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 116561118314580) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769369) (lf 1130531060959739942) (lf 66526963769369) (lf 66526963769369)) (lf 3293443)) (node (node (lf 117108257235077) (lf 1144030864054665300) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282290327) (lf 126450951569480) (lf 12282290327) (lf 12282290327)) (node (lf 123709890961569) (lf 6272586614173472079880) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 121506572230797) (lf 105565331554358) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1144050653250650218) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145189) (lf 7453367392674450538516) (lf 16175145189) (lf 16175145189)) (lf 3506553))) (node (node (node (lf 1335435) (lf 1008918476045942860) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 1008906378532159542) (lf 15369347237) (lf 15369347237)) (node (lf 1513271052682756168) (lf 1130491477735243802) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 2023543)) (node (node (lf 253959) (lf 9371900836136794882072) (lf 253959) (lf 253959)) (node (lf 16040583343) (lf 1080989267780304996) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287405265141786) (lf 1103500667773452336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260685)) (node (node (lf 10256632912558071889926) (lf 125356406571108) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2039961) (lf 981896876067078220) (lf 2039961) (lf 2039961)) (node (lf 1876069) (lf 8560199052099731406856) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 6375596059) (lf 131954281709680) (lf 6375596059) (lf 6375596059)) (node (lf 15436726466) (lf 1103478674856214536) (lf 15436726466) (lf 15436726466)) (node (lf 15906480301) (lf 7231979443291280621590) (lf 15906480301) (lf 15906480301)) (lf 125354795688036))) (node (node (node (lf 4630814725) (lf 1080990361923141643) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 1008906379203444790) (lf 12282355879) (lf 12282355879)) (node (lf 46734814781461) (lf 1130507970812559392) (lf 46734814781461) (lf 46734814781461)) (lf 1693419988264484952)) (node (node (lf 10805715085) (lf 112162266906700) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 1026932871938015304) (lf 16174686381) (lf 16174686381)) (node (lf 14832803997) (lf 1103512763743715396) (lf 14832803997) (lf 14832803997)) (lf 3162395)) (node (node (lf 18143619751945) (lf 126456723505254) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551833775) (lf 8855464092651374805076) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029942616103) (lf 8781316788803793485836) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 158331889238040) (lf 1035940076561678412) (lf 158331889238040) (lf 158331889238040)) (node (lf 99739700883462732043010058) (lf 1103464381473275916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 8781695098869074690074) (lf 140203907735759) (lf 140203907735759)) (lf 100067638165515))) (node (node (node (lf 40133852209157) (lf 1116987275789402136) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815433) (lf 125357211287624) (lf 15637815433) (lf 15637815433)) (node (lf 1827033) (lf 1103500666968145956) (lf 1827033) (lf 1827033)) (lf 69826438225983)) (node (node (lf 10403111059) (lf 123158188490848) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 1035947767908483144) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 140202833862863) (lf 5534653800828964536328) (lf 140202833862863) (lf 140202833862863)) (lf 3195179)) (node (node (lf 14563877001) (lf 1117009267364134996) (lf 14563877001) (lf 14563877001)) (node (lf 5570650179) (lf 9150666047623862812768) (lf 5570650179) (lf 5570650179)) (node (lf 62129454243941) (lf 5682272796012252938260) (lf 62129454243941) (lf 62129454243941)) (lf 3309935)) (node (node (lf 123708011454609) (lf 123157382774880) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495237412451287052) (lf 1130534357749841932) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192074417) (lf 8560262124484747264048) (lf 132507192074417) (lf 132507192074417)) (lf 12080734314)))) (node (node (node (node (lf 548871) (lf 12886040682) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 954868686333313078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (lf 2023603)) (node (node (lf 95118293082253) (lf 918817891968155672) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 1008926176184107098) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368537) (lf 1130507971483648042) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 117110136283269) (lf 1080989265364385892) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953510069) (lf 131948912394312) (lf 12953510069) (lf 12953510069)) (node (lf 123709958062240) (lf 8781343808202534502408) (lf 123709958062240) (lf 123709958062240)) (lf 3227973)) (node (node (lf 720662262378037388) (lf 1008906384169500726) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289221) (lf 1103463281693196296) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 6493947550754970746902) (lf 61030076801067) (lf 61030076801067)) (lf 3416479))) (node (node (node (lf 1597603) (lf 1144026464867303500) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 1080963973643829302) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (lf 8523800679)) (node (node (lf 1187979) (lf 9150611964845915668504) (lf 1187979) (lf 1187979)) (node (lf 20402012209) (lf 1080990367291932774) (lf 20402012209) (lf 20402012209)) (node (lf 9224371956933029675162) (lf 1130531061630828592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244303)) (node (node (lf 10671562903) (lf 136351522848888) (lf 10671562903) (lf 10671562903)) (node (lf 417819) (lf 9150593979034708475980) (lf 417819) (lf 417819)) (node (lf 1603338648727339044) (lf 5682263784414951669772) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440987)) (node (node (lf 10805829787) (lf 116560312827976) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745221) (lf 1130511267736879112) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 8781695096670051434518) (lf 69826572574827) (lf 69826572574827)) (lf 12081004555))) (node (node (node (lf 13221568645) (lf 136348770959466) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 8855464076158700388406) (lf 1368229) (lf 1368229)) (node (lf 1531270608053633044) (lf 1130525562998865952) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130793)) (node (node (lf 11879587985) (lf 125356406440036) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 1117004865827602504) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701855) (lf 1103509465611436106) (lf 69825498701855) (lf 69825498701855)) (lf 3244321)) (node (node (lf 84122774184073) (lf 139650863038590) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287656606) (lf 9372062998708729348180) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638257891) (lf 6125012663782550487052) (lf 15638257891) (lf 15638257891)) (lf 3457383)) (node (node (lf 106113677910173) (lf 1008922876843917396) (lf 106113677910173) (lf 106113677910173)) (node (lf 113813212455107) (lf 1103472078054785036) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144046262788341966) (lf 8560172043696106668064) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 12080734280))) (node (node (node (lf 1188989885655097350) (lf 918833290231250968) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1342130965958639626) (lf 136352327729224) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1827027) (lf 1103512761596231716) (lf 1827027) (lf 1827027)) (lf 140203773386943)) (node (node (lf 14161240211) (lf 136352328024184) (lf 14161240211) (lf 14161240211)) (node (lf 12148056213) (lf 1144034160575987784) (lf 12148056213) (lf 12148056213)) (node (lf 14967070879) (lf 5682263782215928414216) (lf 14967070879) (lf 14967070879)) (lf 3211569)) (node (node (lf 10404368998033136959498) (lf 125355869159524) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 9371981942711529554020) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 6493929535256949604372) (lf 62129454243913) (lf 62129454243913)) (lf 3359091)) (node (node (lf 8265006124671624773776) (lf 1035953270701211748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121509793800333) (lf 1130494775867523092) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124957360) (lf 8781532989073698357310) (lf 132507124957360) (lf 132507124957360)) (lf 136351522578552)))) (node (node (node (node (lf 548883) (lf 112159514787912) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 1035933479626129462) (lf 11611185315) (lf 11611185315)) (node (lf 16040845519) (lf 1103489670912180246) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 112710479093893) (lf 1035911484024619032) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1080983770222166106) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554264) (lf 1130525563669954602) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211529)) (node (node (lf 7822230218758660702340) (lf 1117024659453182064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499289) (lf 1144046255204073544) (lf 1499289) (lf 1499289)) (node (lf 7181475939) (lf 7231979435594699227144) (lf 7181475939) (lf 7181475939)) (lf 3375437)) (node (node (lf 990879889489035404) (lf 12886376520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954875284410613892) (lf 1130488177992351752) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 6494001593950499291158) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 1144034161448697946) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8265096208204882935862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (lf 2040055)) (node (node (lf 1302667) (lf 9372062965723380514840) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 136352327729258) (lf 11879702701) (lf 11879702701)) (node (lf 15101305051) (lf 1130522266477199422) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 819742003801809042) (lf 100067101720630) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1414164371210584090) (lf 9371972922318135263308) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 128108474425509) (lf 6272559594774731063308) (lf 128108474425509) (lf 128108474425509)) (lf 3277151)) (node (node (lf 10671579287) (lf 126455917625416) (lf 10671579287) (lf 10671579287)) (node (lf 5973286921) (lf 1103503963624030216) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 7231889373497756303386) (lf 69826438324327) (lf 69826438324327)) (lf 119858310889479))) (node (node (node (lf 11074183301) (lf 85772108103704) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 1080963973644107830) (lf 1908903) (lf 1908903)) (node (lf 119311307415701) (lf 1103473179177041956) (lf 119311307415701) (lf 119311307415701)) (lf 2056411)) (node (node (lf 1812111379) (lf 136351522717816) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 1026937269984591944) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12913288357382577569822) (lf 1103509466550960216) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227941)) (node (node (lf 10268893321) (lf 125355869110344) (lf 10268893321) (lf 10268893321)) (node (lf 12953575601) (lf 9371981937213971415130) (lf 12953575601) (lf 12953575601)) (node (lf 15638257831) (lf 7969741114352389636108) (lf 15638257831) (lf 15638257831)) (lf 3441003)) (node (node (lf 88521223381137) (lf 1117009267901005908) (lf 88521223381137) (lf 88521223381137)) (node (lf 927853687049044106) (lf 1103478675124649996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9372026984762097385646) (lf 8560145024297365651492) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 123157382692871))) (node (node (node (lf 106507) (lf 98966247915544) (lf 106507) (lf 106507)) (node (lf 94569476931722) (lf 1026932878112227404) (lf 94569476931722) (lf 94569476931722)) (node (lf 53332287332425) (lf 1130500274633703462) (lf 53332287332425) (lf 53332287332425)) (lf 1148555359906676926)) (node (node (lf 10182981044251920580612) (lf 119857237147720) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633159703) (lf 1080987063388209224) (lf 65424633159703) (lf 65424633159703)) (node (lf 9371954918371161129118) (lf 5682272789415183171592) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326257)) (node (node (lf 711654513434574986) (lf 126455380787302) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1859779) (lf 9372026978707803340900) (lf 1859779) (lf 1859779)) (node (lf 66527500738633) (lf 6272586620770541846548) (lf 66527500738633) (lf 66527500738633)) (lf 3506547)) (node (node (lf 2617548835) (lf 1144039661758300260) (lf 2617548835) (lf 2617548835)) (node (lf 1062962225558880396) (lf 1130507970007253012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 8781695118660283990078) (lf 811091) (lf 811091)) (lf 105565331218486)))) (node (node (node (node (lf 1204357) (lf 126450682888203) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1144019870683217974) (lf 125905692565667) (lf 125905692565667)) (node (lf 7583932489) (lf 1130525562327777302) (lf 7583932489) (lf 7583932489)) (lf 2040053)) (node (node (lf 7526974222789667537028) (lf 8855355973274968883224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1035951072483262560) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275530) (lf 1130507971886301232) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217)) (node (node (lf 30238650343447) (lf 12081004616) (lf 30238650343447) (lf 30238650343447)) (node (lf 2039989) (lf 954875278302806092) (lf 2039989) (lf 2039989)) (node (lf 15369789603) (lf 7453367386077380771848) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 4228128799) (lf 123158188687456) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 1130493675550572552) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177933) (lf 8781397859094644441110) (lf 16175177933) (lf 16175177933)) (lf 12080873483))) (node (node (node (lf 2483134469) (lf 125351439925259) (lf 2483134469) (lf 2483134469)) (node (lf 1324114369164140550) (lf 981884781439172662) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14698569923) (lf 1130493677161185312) (lf 14698569923) (lf 14698569923)) (lf 2023655)) (node (node (lf 1695903) (lf 119858311430234) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 1144050657679884408) (lf 16174686383) (lf 16174686383)) (node (lf 15101305045) (lf 1130534361105285182) (lf 15101305045) (lf 15101305045)) (lf 3227927)) (node (node (lf 48929945346069) (lf 116561118855252) (lf 48929945346069) (lf 48929945346069)) (node (lf 1432213954964668446) (lf 8412724220483030745172) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 9003056068993060733092) (lf 7453151215494289850380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490145)) (node (node (lf 14966579351) (lf 139650057355336) (lf 14966579351) (lf 14966579351)) (node (lf 58829979623499) (lf 1103512759717183496) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584177088541573198) (lf 8560172040397571784730) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 11543592971))) (node (node (node (lf 73735) (lf 105564660236312) (lf 73735) (lf 73735)) (node (lf 1908901) (lf 112163071557704) (lf 1908901) (lf 1908901)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007261)) (node (node (lf 10134659219) (lf 1080963976596946998) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1117009263874179144) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195679) (lf 1130534363252768862) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 14563877013) (lf 136350985551944) (lf 14563877013) (lf 14563877013)) (node (lf 106115624206496) (lf 8486529217773582450784) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911015) (lf 7969876222341210996748) (lf 16040911015) (lf 16040911015)) (lf 3211631)) (node (node (lf 123705863938193) (lf 1080983769416859738) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167996997) (lf 1103500665357533196) (lf 5167996997) (lf 5167996997)) (node (lf 62129856913457) (lf 8560145025396877279270) (lf 62129856913457) (lf 62129856913457)) (lf 125356406300772))) (node (node (node (lf 1155211) (lf 864791194214252568) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1144026468424073292) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972287513) (lf 1103500667102363686) (lf 48933972287513) (lf 48933972287513)) (lf 3219847)) (node (node (lf 117108525670547) (lf 10469851208) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388647) (lf 125351439925320) (lf 12282388647) (lf 12282388647)) (node (lf 6510288929) (lf 7453160220494521352200) (lf 6510288929) (lf 6510288929)) (lf 3391803)) (node (node (lf 88521223397525) (lf 136350985551978) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 9150666050922397696102) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257893) (lf 8781343814799604269076) (lf 15638257893) (lf 15638257893)) (lf 3408249)) (node (node (lf 11476967587) (lf 1144040761269928038) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 8781695125257353756746) (lf 2023669) (lf 2023669)) (lf 100062672109579))))) (node (node (node (node (node (lf 286725) (lf 126456722931723) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1144046258828066928) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (lf 2056439)) (node (node (lf 147335430619140) (lf 105563317682200) (lf 147335430619140) (lf 147335430619140)) (node (lf 130303739076749) (lf 1080980471687282772) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426767385) (lf 1103512761730449446) (lf 66526426767385) (lf 66526426767385)) (lf 3318163)) (node (node (lf 99516339626117) (lf 1144034162589548634) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577388695) (lf 1080990361923141704) (lf 16577388695) (lf 16577388695)) (node (lf 123709958095064) (lf 7231817306008113594376) (lf 123709958095064) (lf 123709958095064)) (lf 3547567)) (node (node (lf 88521223348365) (lf 100067638313014) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 9372063014101892137072) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016101) (lf 7969876226739257507860) (lf 16712016101) (lf 16712016101)) (lf 3539321))) (node (node (node (lf 1597579) (lf 1026932874555457612) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1026920777310076982) (lf 12148056197) (lf 12148056197)) (node (lf 1513271053890732108) (lf 1130493676758532122) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 8523817079)) (node (node (lf 647175) (lf 8412724187497681911832) (lf 647175) (lf 647175)) (node (lf 8781505959783715651750) (lf 1117018064799334500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066907) (lf 1130522265537675312) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 10256632915856673923078) (lf 126455918198886) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1116998272919437464) (lf 9371927886321861476428) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 55531981545509) (lf 8560262102494514708488) (lf 55531981545509) (lf 55531981545509)) (lf 3490133)) (node (node (lf 4228112407) (lf 136352328220792) (lf 4228112407) (lf 4228112407)) (node (lf 5973286981) (lf 1130500272620437512) (lf 5973286981) (lf 5973286981)) (node (lf 1080994217999302828) (lf 8560145016600784257046) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126454307012619))) (node (node (node (lf 9463472261) (lf 1117019159478976523) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9150593966940080570422) (lf 15503581351) (lf 15503581351)) (node (lf 48933972254741) (lf 1130514567882424352) (lf 48933972254741) (lf 48933972254741)) (lf 206716307161192)) (node (node (lf 11879456909) (lf 116560313417812) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1035940071326974024) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738461) (lf 1130522267282505802) (lf 14832738461) (lf 14832738461)) (lf 3195163)) (node (node (lf 48929945329673) (lf 12886311018) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833759) (lf 9150611997831264501844) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808365607) (lf 6124994649384040972300) (lf 61029808365607) (lf 61029808365607)) (lf 3457381)) (node (node (lf 1297089471455674392) (lf 112162266497100) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291179273090748661770) (lf 1130485979237498892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 7969849211738563002400) (lf 140203907735727) (lf 140203907735727)) (lf 100067638861878))) (node (node (node (lf 1188963496369373188) (lf 1144008873553674264) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1908873) (lf 126456722931784) (lf 1908873) (lf 1908873)) (node (lf 14967054487) (lf 1103503965503078436) (lf 14967054487) (lf 14967054487)) (lf 1720444884563640414)) (node (node (lf 12013723795) (lf 125357211746404) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 119853881704520) (lf 12148170917) (lf 12148170917)) (node (lf 140202833862815) (lf 5682227753418909384712) (lf 140202833862815) (lf 140202833862815)) (lf 3244331)) (node (node (lf 7969714099905612644488) (lf 1144030865128407124) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11880144581317376901187) (lf 9372063005305799114848) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 66527500755045) (lf 6051207677487115059220) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 7084274890716363292816) (lf 1080987067951743072) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 130305886871749) (lf 1130485979774369812) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990184) (lf 8781623053369664536624) (lf 132507124990184) (lf 132507124990184)) (lf 131953475846155)))) (node (node (node (node (lf 155659) (lf 131954281373808) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 981890284097585206) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 1103478675795738646) (lf 16040714443) (lf 16040714443)) (lf 2056419)) (node (node (lf 112710479126669) (lf 954846689523990552) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1026940574693621850) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950553) (lf 1130511270018580522) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 1117018062383415396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499317) (lf 136347495776328) (lf 1499317) (lf 1499317)) (node (lf 123709823844512) (lf 8560036922513145774088) (lf 123709823844512) (lf 123709823844512)) (lf 3162443)) (node (node (lf 990879889489084564) (lf 1026920782679015478) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7453178242589612261398) (lf 61030076604459) (lf 61030076604459)) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 1035944469373550603) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229502117) (lf 1116992771199664182) (lf 125906229502117) (lf 125906229502117)) (node (lf 1745107) (lf 1130507970409906202) (lf 1745107) (lf 1745107)) (lf 8523800631)) (node (node (lf 1302673) (lf 8855473066865280729112) (lf 1302673) (lf 1302673)) (node (lf 20402012209) (lf 1117019164310962278) (lf 20402012209) (lf 20402012209)) (node (lf 9224371956933029609626) (lf 1130534360165761072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260687)) (node (node (lf 12282175639) (lf 139650057732222) (lf 12282175639) (lf 12282175639)) (node (lf 352283) (lf 8486529206778466173004) (lf 352283) (lf 352283)) (node (lf 1603336999258325028) (lf 5903624713299868942348) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473755)) (node (node (lf 10805829783) (lf 119858847760456) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 1130514566271811592) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 7231871359099246788634) (lf 62129856929871) (lf 62129856929871)) (lf 12081004683))) (node (node (node (lf 10000375941) (lf 1144046255204073483) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 1035927976967716918) (lf 15637733541) (lf 15637733541)) (node (lf 1531272257522401300) (lf 1103509462792863776) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16712016089)) (node (node (lf 792721505079361672) (lf 126455918067814) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16174817457) (lf 1144026463994478664) (lf 16174817457) (lf 16174817457)) (node (lf 12913153249393756454942) (lf 1130531063375659082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277089)) (node (node (lf 10268893333) (lf 112161729380424) (lf 10268893333) (lf 10268893333)) (node (lf 1144019871287591070) (lf 8486511200076538052698) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16040927463) (lf 6272586616372495335436) (lf 16040927463) (lf 16040927463)) (lf 3342697)) (node (node (lf 123705863954589) (lf 1026937275353432148) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416455883) (lf 1103473177566429196) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788341934) (lf 8781695102167609573408) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 112162266251275))) (node (node (node (lf 10268778629) (lf 954862087250280472) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 139650862661704) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1826967) (lf 1130534359360454692) (lf 1826967) (lf 1826967)) (lf 1148555360443678942)) (node (node (lf 7748434236364146507923) (lf 139650862907518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1026943867054456904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202699612367) (lf 7010429355525432049672) (lf 140202699612367) (lf 140202699612367)) (lf 3244337)) (node (node (lf 87421711769747) (lf 1080989266438127716) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 7231799298206673846292) (lf 66527500755017) (lf 66527500755017)) (lf 3391859)) (node (node (lf 8265006124671624741008) (lf 125356406030436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 130305886822541) (lf 1130496974890811412) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 8560199081786545356862) (lf 132506990739632) (lf 132506990739632)) (lf 139650057355275)))) (node (node (node (node (lf 548899) (lf 116557561364552) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 105565330948150) (lf 12148056227) (lf 12148056227)) (node (lf 6510207049) (lf 1130514567211335702) (lf 6510207049) (lf 6510207049)) (lf 1859763)) (node (node (lf 112711552835717) (lf 1080947480969412632) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1117012567241195610) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1103509463463952426) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 7822230220957683957892) (lf 1144050655263965304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2039991) (lf 1144050653250650184) (lf 2039991) (lf 2039991)) (node (lf 7181492323) (lf 7969849198544423469064) (lf 7181492323) (lf 7181492323)) (lf 3391821)) (node (node (lf 1302559) (lf 112163072409676) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 1103469878763061256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630361895557480490) (lf 7231871356900223533078) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 1026943869671735392) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8855392018564662329398) (lf 1368103) (lf 1368103)) (node (lf 1794259) (lf 1103509462390210586) (lf 1794259) (lf 1794259)) (lf 17114783975)) (node (node (lf 1433739) (lf 12081004700) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 139650862661738) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853205) (lf 1130525565012131902) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 1253401) (lf 1116992774689718326) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9371981929517390020684) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749)) (lf 3318163)) (node (node (lf 12819095707) (lf 12080463944) (lf 12819095707) (lf 12819095707)) (node (lf 7047028745) (lf 1130525561388253192) (lf 7047028745) (lf 7047028745)) (node (lf 61030076833871) (lf 7969759136447480545306) (lf 61030076833871) (lf 61030076833871)) (lf 125355869429860))) (node (node (node (lf 13221666949) (lf 954848893110747160) (lf 13221666949) (lf 13221666949)) (node (lf 1450149) (lf 1116992771199942710) (lf 1450149) (lf 1450149)) (node (lf 121510330671253) (lf 1130494776941264932) (lf 121510330671253) (lf 121510330671253)) (lf 2056429)) (node (node (lf 1812127763) (lf 139650057601150) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1035944469373550664) (lf 1466419) (lf 1466419)) (node (lf 15101321435) (lf 1130531064315183192) (lf 15101321435) (lf 15101321435)) (lf 3162407)) (node (node (lf 88520954912905) (lf 126455380754504) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575585) (lf 1080983764853407834) (lf 12953575585) (lf 12953575585)) (node (lf 16040911075) (lf 7231979437793722482700) (lf 16040911075) (lf 16040911075)) (lf 3457387)) (node (node (lf 106113677893785) (lf 1144030865665278036) (lf 106113677893785) (lf 106113677893785)) (node (lf 981897982156300426) (lf 1130500272888872972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 8560262117887677497380) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 123157382692875))) (node (node (node (lf 221195) (lf 1080962876816883736) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 112163071803468) (lf 95668988559498) (lf 95668988559498)) (node (lf 66526963769429) (lf 1130507971215212582) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 86321931657363) (lf 123155772080200) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578662) (lf 1117015860944044104) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338137) (lf 6124994647185017716744) (lf 6510338137) (lf 6510338137)) (lf 3359031)) (node (node (lf 981871590655615114) (lf 1080990365949755494) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235375299) (lf 9372063007504822370404) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 7231817312605183361044) (lf 66528037642313) (lf 66528037642313)) (lf 3539315)) (node (node (lf 2885984291) (lf 126455917658214) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464460) (lf 1103489670777962516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 8560262135479863541828) (lf 811059) (lf 811059)) (lf 918834388870463542)))) (node (node (node (node (lf 1335429) (lf 9329000520) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 918834384642572342) (lf 125906229436579) (lf 125906229436579)) (node (lf 7584096333) (lf 1103509462121775126) (lf 7584096333) (lf 7584096333)) (lf 2007269)) (node (node (lf 7527046280383705464964) (lf 8265096191712208519192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 1117015865776078944) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275482) (lf 1103489672657010736) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178765)) (node (node (lf 30238650327059) (lf 112162267037772) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581209) (lf 8855392030659290234956) (lf 1581209) (lf 1581209)) (node (lf 15504007363) (lf 7969876220142187741192) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 6375612447) (lf 125357211943012) (lf 6375612447) (lf 6375612447)) (node (lf 1695939) (lf 1103473177297993736) (lf 1695939) (lf 1695939)) (node (lf 16175177901) (lf 6494019608349008805910) (lf 16175177901) (lf 16175177901)) (lf 12080873611))) (node (node (node (lf 4630618117) (lf 1080989264223535204) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8855419040162426601526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698569875) (lf 1130494776672829472) (lf 14698569875) (lf 14698569875)) (lf 16577781943)) (node (node (lf 1695919) (lf 100067639001142) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 954875276826345544) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305037) (lf 1103500669115629636) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 18143619768329) (lf 119859653738586) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117047) (lf 1008922871877861460) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074083391570215076) (lf 7969660049559096819724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 14966841503) (lf 954875283268862028) (lf 14966841503) (lf 14966841503)) (node (lf 58829174300739) (lf 1130534357481406472) (lf 58829174300739) (lf 58829174300739)) (node (lf 13503584177088541540430) (lf 8781532969282489057306) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 11543863402))) (node (node (node (lf 188423) (lf 94568201125912) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 116561118134344) (lf 15637717129) (lf 15637717129)) (node (lf 9003002017000365523092) (lf 1130507971080994852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1941725)) (node (node (lf 10403094675) (lf 12886179912) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1144030862041055304) (lf 12148170899) (lf 12148170899)) (node (lf 15101321423) (lf 1103512766159634536) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 10805780617) (lf 139649520484424) (lf 10805780617) (lf 10805780617)) (node (lf 1597507) (lf 8855464099248444571744) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927)) (lf 3244399)) (node (node (lf 123708011454621) (lf 1117012566435889242) (lf 123708011454621) (lf 123708011454621)) (node (lf 5167996941) (lf 1130525561656688652) (lf 5167996941) (lf 5167996941)) (node (lf 7584210993) (lf 8560145027595900534826) (lf 7584210993) (lf 7584210993)) (lf 126455917625351))) (node (node (node (lf 1269899) (lf 105563317403672) (lf 1269899) (lf 1269899)) (node (lf 130303739125925) (lf 1008922877649223764) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426865689) (lf 1130522264866586662) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 117110136283283) (lf 131951865233480) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388631) (lf 1080989262411497544) (lf 12282388631) (lf 12282388631)) (node (lf 1585320401457315872) (lf 8559964864919107715080) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522875)) (node (node (lf 88521223397517) (lf 139649520484458) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 9372063008604333998182) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145191) (lf 7231979442191768993812) (lf 16175145191) (lf 16175145191)) (lf 3424633)) (node (node (lf 12013838499) (lf 131953475846250) (lf 12013838499) (lf 12013838499)) (node (lf 647243) (lf 1130531059751780372) (lf 647243) (lf 647243)) (node (lf 2056437) (lf 8781695132953935151192) (lf 2056437) (lf 2056437)) (lf 100064887128118))))) (node (node (node (node (node (lf 548869) (lf 126456723234918) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 105565330669622) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 1130493676490096662) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 1207006482449645572) (lf 1116998270905679896) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 792728653582860428) (lf 1117009268706312276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272277) (lf 1130534359494672422) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 117108525670533) (lf 1026943870812586080) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1117019159478976584) (lf 105015642742935) (lf 105015642742935)) (node (lf 1013431976714764448) (lf 7453178234893030866952) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457347)) (node (node (lf 121506840682637) (lf 918834391621926966) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081641) (lf 6125012669280108625942) (lf 16712081641) (lf 16712081641)) (lf 3187075))) (node (node (node (lf 1335443) (lf 1035940071326973959) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1035927976699035702) (lf 15369412773) (lf 15369412773)) (node (lf 1513271053890732104) (lf 1130494776270176282) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 8121147495)) (node (node (lf 647199) (lf 9150593950447406153752) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1144039662563606628) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 1130525564072607792) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 10256632915856606773254) (lf 12081004650) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516139) (lf 8412724216084984234060) (lf 516139) (lf 516139)) (node (lf 57731139018789) (lf 8781695088973470040072) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 6375596055) (lf 139650863104126) (lf 6375596055) (lf 6375596055)) (node (lf 7047028805) (lf 1130507969201946632) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 8560172038198548529174) (lf 1957999) (lf 1957999)) (lf 131951865454704))) (node (node (node (lf 10000343173) (lf 1144040757645852683) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 9371954895824997842998) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522516036) (lf 1103500666699710496) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 206716307161176)) (node (node (lf 10805715081) (lf 119858848301146) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 112157300195400) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 1103503968053215306) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 48930482233353) (lf 131954281644144) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 1035944469642133588) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 6272568601973985820684) (lf 65428391780391) (lf 65428391780391)) (lf 3506533)) (node (node (lf 1297089471455674392) (lf 1080976072835465292) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 99740291233317385855918090) (lf 1130488178260787212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452495) (lf 8560145022098342395936) (lf 140203773452495) (lf 140203773452495)) (lf 12886376459))) (node (node (node (lf 9740205143286557491204) (lf 105565197107224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 12885770312) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 2023641) (lf 1130525563267301412) (lf 2023641) (lf 2023641)) (lf 1720444884563640382)) (node (node (lf 14161207443) (lf 12886179946) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 1080983764853276744) (lf 12148170901) (lf 12148170901)) (node (lf 14967070927) (lf 8781280757807751200776) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 1269787) (lf 1117015864433901664) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8855473108646722584676) (lf 1614019) (lf 1614019)) (node (lf 57731273498697) (lf 6124994653782087483412) (lf 57731273498697) (lf 57731273498697)) (lf 3457393)) (node (node (lf 8264866511433774596240) (lf 1117015864970772576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713566560397) (lf 1130491477332590612) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919587504) (lf 7969876249829001691198) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 131953476067440)))) (node (node (node (node (lf 286731) (lf 136352327884920) (lf 286731) (lf 286731)) (node (lf 160531180961796) (lf 1008911881861857334) (lf 160531180961796) (lf 160531180961796)) (node (lf 1827023) (lf 1130500273559961622) (lf 1827023) (lf 1827023)) (lf 2056403)) (node (node (lf 112711552868493) (lf 1008889885857742872) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 1035947773948379226) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272217) (lf 1130514568553513002) (lf 15101272217) (lf 15101272217)) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 1144039660147687524) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581239) (lf 139646433312840) (lf 1581239) (lf 1581239)) (node (lf 1859683) (lf 8560054936911655288840) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 990879889489084556) (lf 1080963978207559734) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 1103464381204840456) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 8781343815899115896854) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 1144014369366540342) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (lf 7986798647)) (node (node (lf 1433745) (lf 1116976278525526040) (lf 1433745) (lf 1433745)) (node (lf 20402012209) (lf 1144040762075234406) (lf 20402012209) (lf 20402012209)) (node (lf 9224362949183415074970) (lf 1130514569895690302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293455)) (node (node (lf 12282159251) (lf 105565331488822) (lf 12282159251) (lf 12282159251)) (node (lf 4228210715) (lf 8855464088253328293964) (lf 4228210715) (lf 4228210715)) (node (lf 1603338648727093284) (lf 6051198665889813790732) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490139)) (node (node (lf 12819112095) (lf 123157382692936) (lf 12819112095) (lf 12819112095)) (node (lf 57729259970569) (lf 1103500665089097736) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574823) (lf 7453232287984164061210) (lf 69826572574823) (lf 69826572574823)) (lf 12886311051))) (node (node (node (lf 11074117765) (lf 98966516727832) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 8855473083357955145782) (lf 1450151) (lf 1450151)) (node (lf 121510599237829) (lf 1130531060557086752) (lf 121510599237829) (lf 121510599237829)) (lf 1121531563521933528)) (node (node (lf 1204243) (lf 12080873578) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 981901273039798344) (lf 16174686353) (lf 16174686353)) (node (lf 105785658228184424664121374) (lf 1130534361910591562) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178789)) (node (node (lf 88520954929289) (lf 116559775957064) (lf 88520954929289) (lf 88520954929289)) (node (lf 9371810785588483047582) (lf 9371954915616207143002) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407277777063) (lf 7453178237092054122508) (lf 131407277777063) (lf 131407277777063)) (lf 3359083)) (node (node (lf 123705863954585) (lf 116560313008212) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410416439491) (lf 1130494775330652172) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 7231979450987862016036) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 116560312827915))) (node (node (node (lf 83572548509828) (lf 1008905282778824728) (lf 83572548509828) (lf 83572548509828)) (node (lf 783720904639398026) (lf 954875284074168396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1108007568621060246) (lf 1130496976098770982) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1148555360443678910)) (node (node (lf 1220629) (lf 112160655638600) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1035951066443415624) (lf 1499191) (lf 1499191)) (node (lf 17114587343) (lf 7453151213295266594824) (lf 17114587343) (lf 17114587343)) (lf 3260721)) (node (node (lf 120407194837147) (lf 1117018063457157220) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663171) (lf 1144039658134257764) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 8781325800401094754324) (lf 66528037642341) (lf 66528037642341)) (lf 3424627)) (node (node (lf 8265006124671490523280) (lf 1080989266974998628) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1062970472097464516) (lf 1103478675661520916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 8560262132181328658494) (lf 974947) (lf 974947)) (lf 105565330522119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1080969475899916342) (lf 15369281699) (lf 15369281699)) (node (lf 7583948873) (lf 1103500666028621846) (lf 7583948873) (lf 7583948873)) (lf 1728691)) (node (node (lf 112711552966797) (lf 1116976278525247512) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 1144034165005467738) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 1130531061228175402) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 7822230220957885309060) (lf 100067639132214) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581237) (lf 8265096220299510841420) (lf 1581237) (lf 1581237)) (node (lf 15504023779) (lf 8560145008904202862600) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 2214846491) (lf 116561118920788) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1130491476527284232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 7453232285785140805654) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1035911484024225803))) (node (node (node (lf 4630585349) (lf 1035951066443415563) (lf 4630585349) (lf 4630585349)) (node (lf 1324087979878400006) (lf 9150539923744552026166) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1728707) (lf 1130531060154433562) (lf 1728707) (lf 1728707)) (lf 2089207)) (node (node (lf 1695883) (lf 12886311068) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1117024661869101168) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853197) (lf 1103509464806129726) (lf 14832853197) (lf 14832853197)) (lf 3162391)) (node (node (lf 18143619768341) (lf 12886310984) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341879) (lf 9150666036628746534988) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342687)) (node (node (lf 14966579355) (lf 131953475846216) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 1103509461182251016) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 7453277323980437848090) (lf 69826438324303) (lf 69826438324303)) (lf 126455380754443))) (node (node (node (lf 13221798021) (lf 1116978479696379928) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 1144014369366818870) (lf 11879620745) (lf 11879620745)) (node (lf 9003002018649834406084) (lf 1130496975964553252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056413)) (node (node (lf 5570224147) (lf 105565331357750) (lf 5570224147) (lf 5570224147)) (node (lf 450611) (lf 116555346772040) (lf 450611) (lf 450611)) (node (lf 123710025195727) (lf 1130534362850115672) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 10805780629) (lf 11543593032) (lf 10805780629) (lf 10805780629)) (node (lf 106115691323553) (lf 1144034160576118874) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007335) (lf 7969849200743446724620) (lf 15504007335) (lf 15504007335)) (lf 3506539)) (node (node (lf 123705863938201) (lf 1026940573888315482) (lf 123705863938201) (lf 123705863938201)) (node (lf 981897982089117834) (lf 1130507969470382092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 7231979452087373643814) (lf 1974385) (lf 1974385)) (lf 125356405981191))) (node (node (node (lf 352267) (lf 1116991673835913240) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080976073640771660) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 1103489671985922086) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 117108257235091) (lf 125354795368520) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 1144037459110920264) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 6272568599774962565128) (lf 53332690018337) (lf 53332690018337)) (lf 3408183)) (node (node (lf 981870491076804746) (lf 1117019162968784998) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1613893) (lf 1080990361923174502) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 7453178241490100633620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619)) (node (node (lf 2886000675) (lf 1080990366486626406) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 1130514567077117972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 8781623064364780814404) (lf 679987) (lf 679987)) (lf 981884783653765174)))) (node (node (node (node (lf 1597573) (lf 131950724382792) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 954863182198407222) (lf 12148121765) (lf 12148121765)) (node (lf 7584096329) (lf 1130531059885998102) (lf 7584096329) (lf 7584096329)) (lf 2007253)) (node (node (lf 253963) (lf 8412670144302153367576) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1035953271506518116) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224209946) (lf 1103492971191943216) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195149)) (node (node (lf 84022336846697872777953286) (lf 119858848432218) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2040001) (lf 9150539935839179931724) (lf 2040001) (lf 2040001)) (node (lf 15504007331) (lf 8560172030501967134728) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 2080595991) (lf 126456723570790) (lf 2080595991) (lf 2080595991)) (node (lf 1892547) (lf 1130494775062216712) (lf 1892547) (lf 1892547)) (node (lf 15906676941) (lf 7231889371298733047830) (lf 15906676941) (lf 15906676941)) (lf 12886179979))) (node (node (node (lf 2483200005) (lf 126450951569415) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 9371927874227233570870) (lf 12282290339) (lf 12282290339)) (node (lf 48933972369477) (lf 1130496975696117792) (lf 48933972369477) (lf 48933972369477)) (lf 2023607)) (node (node (lf 927837191354318986) (lf 12886376604) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460909) (lf 981896874993221704) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 1103503967650562116) (lf 15101304989) (lf 15101304989)) (lf 3293463)) (node (node (lf 48930482233367) (lf 123158188621920) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117039) (lf 9150593983432754987092) (lf 140200686117039) (lf 140200686117039)) (node (lf 9003074085041038983332) (lf 8191020978444014092300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375461)) (node (node (lf 8191210140627843104918) (lf 1008918478797406284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979639883) (lf 1103463281961631756) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735783) (lf 7969903251635556663322) (lf 140203907735783) (lf 140203907735783)) (lf 131952939196528))) (node (node (node (lf 319495) (lf 954857689203769368) (lf 319495) (lf 319495)) (node (lf 1450121) (lf 119859653066824) (lf 1450121) (lf 1450121)) (node (lf 9003002018649834291348) (lf 1103489671851704356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 137455329968348)) (node (node (lf 12013707411) (lf 112163072213068) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1008926169741606984) (lf 12282388643) (lf 12282388643)) (node (lf 17114603743) (lf 1130534363923857512) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 119307817394313) (lf 1008918478260535372) (lf 119307817394313) (lf 119307817394313)) (node (lf 5033730115) (lf 9371972933313251541088) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 8560262104693537964044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260783)) (node (node (lf 123705863905425) (lf 1026943872423198816) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336231399437) (lf 1103509461450686476) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161841) (lf 7969849220534656024624) (lf 7584161841) (lf 7584161841)) (lf 126455917625355))) (node (node (node (lf 1400971) (lf 954868684320047128) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1026937276158738516) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 1130525563401519142) (lf 66526963769417) (lf 66526963769417)) (lf 3260675)) (node (node (lf 99516339658901) (lf 136349911810120) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292327) (lf 1117018059967332424) (lf 12819292327) (lf 12819292327)) (node (lf 123710025212065) (lf 8781325793804024987656) (lf 123710025212065) (lf 123710025212065)) (lf 3244351)) (node (node (lf 121506840682651) (lf 1117024660526923888) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 1117024657037197418) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016103) (lf 7969849205141493235732) (lf 16712016103) (lf 16712016103)) (lf 3449251)) (node (node (lf 15235063971) (lf 136351522422890) (lf 15235063971) (lf 15235063971)) (node (lf 778319) (lf 1130534358286712852) (lf 778319) (lf 778319)) (node (lf 2007267) (lf 8781695136252470034526) (lf 2007267) (lf 2007267)) (lf 12886040648))))))
set_option maxRecDepth 524288 in
private def p30860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2275ec417190e2f8c03d80a30caa0a9c144829b04ea009c7608c3900ea3ad414d8be300f63b4c1fd8e89017e06f466d4eb580be3a5a20bc417032a2f8c051827b193201dc13f8cad037a336c74481b91842017474b4e9d8cee1ba41544e9185fe0d22740ce910da9105e74e813517c6105c6288ebf18723af41778259177a016c051827b19323ad433b86b70daa22ec643830718423a040cf811e9d6b3a7409a8259177a016c20b8c510d220194019815717fd3a7675e82ef17c6028c12c8bbd00b6105c628827b19323b4c3288eb5069a079414f8185190e2ffc45d80330daa19dc348806502723a7275ac4171d693afe0be8ecc9d7b105c62886511d41105e75f8be3014609ec64c8ee1053e321c13f8cad00ee105c5f180a304f632640fb82ef1d7a3a72773c2a91c9a08da772c7870da93b863288edb86a20c3c1a64be397c602cc7724be397c6028c76c8ed118a201cc32a8edb051a3b940de81b9036a336c6108c391dce04f47704ee780ba3a2474f8ec49dcb028c76c8ee3852a194476f4ee184ae2ef276fc35306993b763c486c49db72f8c0518ed91da2314474f829500e6194c328827704ea31b4013802b00763b0461c80850d3a19dc3618edb069a02ec0de81b907ae336c6108ccf01aa125c0b54edb81460d4c76cc65505160a3c03f829b1da93b4e05186550ca202ac05680af069a0b14769828b1daf0a3c76ac1fb04e93b4e05180ad0ca202bc1a682c5195a02c40558653011e030c06083d518a22ef46678e9f00b601e47494ed1835e194414a835706993b3e33b86c903893b363298ecb80fa05d2764c6770d220192763c651035e0d541a64ec581aa3b0e05486ab0cfa1aec0904ec1836a39fa75fc2591779105e20b8135028604f45ff8c210ddf036c09944179d3e017c0e186c90d961b3433b867d0d021a9c34a86ef015201ac20b82b09d7b017c11b86d50cee1a4474f8ebd027a000c0324ebd80be04f408f8ebb846e3ac635e87610db53ab608f80651d4f1adc748c7870d211ece3c486b28147194475387b31d620d241808ea70f663ac40518ea31d5a32623d9c6530f66028c0de81b9036a336c6108c3901aa3a447434eb19d4632643298ea70f66028c03b8eb1052a3a4c6564eb586aa3142756cead18413ace3c7876a9d4f3a8c7538c989d4701fc7514ea79d663a9c05180771d6a194475cc30106a13ade0a7806e9d6b0a7c14a8c87195a017c7494eb39d4e028c3288c211d660d3414d8c991d5b3ab4740c0cf01aa3a02759cc2100ba028c7598295053632b464c80771d253ace7538eb18ca23aba71cc0811c713abe18783509d5b01743288349069a0bbc14f8127190e3aae35f81f7046e3aa634286dc9d4f194c0de81b519b630e424b8e868ea31e2c3a84ea58dba02a434286ae9d33194c74c4ea3853609c2051ce9f18a2028c61c819f184219441808ea186aa0d22051ce9f18a2065404f865300fa05d40bd817d17fe2f8c01c80850d3e19ec3758e9f18a2065432880a3069a0d5c1548cac9d3f06543298197033230e46108e9b80fa3a6245dc1f7046d028e0ca80a30ca6194405a80bd053e0a6c74d8c871932336c0fb84f311760d2417782370db61a0435e8e9f187205e406780e301ba30845ff81990246314409d850119ad3a7e0cf8e9d8602308245dc1950ca63a7461c819718a207740b488ba9d3b194c0ba817903ba038c628819918413a6e32981a70346308461c8e9981c605e274bc2a901521ba474ac7870d4d3a4e32982a90dd219dc35380a907fa3a1a748cc391d1201d4747c49702d61b1433d8e8d8d5202a2745c04d01313a2632984031d0f39446674e858ca21d9e05680af06a11a2634487669d0718943338e099c12190a740cc391cff194c73ec07d02f139ee237840f1c3138363128e0c9cf3183c302834b8746103c2374349869602e41a44e778ca20a8c2ea80bb06991be616685ec8d1b16fc33742058d1a1be2101c203040a186272cc4c51cb139d6224868b8e4a191c34587829ce73994347c68f0f1939c604683f89cdf189c2b686429cdb1894334468f8d1e1de43234e6b8c4a191a734c1ff0059399e39084489ccb18b433446f58f1e1bd2731c61f085a122c261810108b11dbe3b785f88e431dfc3904e6181d603a430c47278f1e1c9a72fc1dd0a19397672d861885a30d6c15ec2d1057a02fa72dc0270052148272cc1d9011a063a136c29b04d91ce63be877f0e71395e00d802907253956236846b01d90ba617480df0219394e1b783d09ca30204204836f07ad393e1568e4d8daa1e1c3744e4b8ca2197a724c63b07450556063815500dd391e3b086bc9c8b1024721c3a31c83152c2a886189c7f02dc01641ff83fa07fc30c4e3d8c7610241d14e3b81022ed471cc40b07ad38de319864e9c6b19340b084929c6717942f682971c63104c05f4e2f897a0fd2716c6070c2611ba715c3fd084938a6063815f00dd07be25e83f883d307bc05681e89c4f168c32f4e25817207aa711c0cb05a538863c3871687a3020420483d09c3f2eb424b8bb49c3b1884113853e9c3713fc32f4e1986ce0e8a70bc5a30c1e180470ac4c50cbd384e3bd87418f161d02708c60f0c02168c707c4bd0cbd38363228e0b8cce38263bc8e078f1e1e32702c6290c8d380e218843300593806100829904912cae20d841f1655) (ReplayFast.packedGroup 6 0x6540cc8ef11d7e30fa78bced900f62ddc24c80a3080a01e4340829b04ea3b1c0138ec11d6a3c260cc819f18452dde24c80a3080a01e4198868100122ddc605807f053609d4763802718063b0460081971d692dde03c86550ca209a42c681f716ee096c1448eff04d625f42d78cab8dc6307e78482ac96ef195430686050bce157c60f85db0a862dda5c0c65114ae294c2d78a4c96c300cc0324499814600243408331093231bc2c6865516c230f41aa8b8104b6315614489449703195430686050bce157c64185db1e052d8605180090d020cc4604805d080a01e40cc8b611906176c1574b618332099412d8b9f1dde315224ccc0900ba101403c807f053609c413a802704263b0462a8c27033e3b1c61e8eef173e0abc13285db19050cc665580090ca60cc424c875d9ca231e22a3c7890d3d12660dc8c070eba0cc424c8f171df2028c0fb86810a8e09ac37086770dd20aae2ee82aa8a8f028c2da85a90b661a0432a86530ca217a45ac81691d6912663298f1286633c5c0dc8c070d02028c32b86550ca619442c6833108da30cc2ee85e916aa2e042648b6108d21412198c0a31e2e1d7400483310b1a12642368c7e893319543298651092e2d5c2d785e916a90cc60518f170372301c77c875d0d02150c2a2854703ee163432a86530ca209ac37086770dd20aac2d7897d16ae0a241118499066208345b7852b1d6717e4759873e9e2f06e46038ef90eba028c34080090ca619446378c2900be39442368c8f192610140d1849701521a9c33b86e9056216bc2d48b569e2b013c04c475d8372301c05186810012194c728846d0eba32ac6378c931852323c203807900be11b464981a31d2d3bfe03b805f03ee260476dc26b1d731b5c750c7890dc51d7605180090d0206e43ae4b51808a01ba3aec5dd0eb920fe77f86d88ebb11b46038ea1080a16342dc875d0cfa1b6441f8c7f1093017c4c0483f8caa194c42485e70afa20fc75c8b509093194c4248b551d73260424b8c269d4301dc23686531ca2301c6178c791992017c4c0840703463a9274ccc791c9e2602358c6a70f0e1a720a5c6570d6201bc0a7814b03191ac632b8045008e0642343c0a90d0e1ac2748c6ab015132ae0dc865105363ae25f1c1f104e926060fb82388d031a0403d80a313020024639805f1d2202e40ca81b9036a06bc615807501521aac33e86d917c632ac2a1823903e207dc13a8c889d231a0403d800918e6028c78b8edb19123b8405e8e911d323a82748c1f71302017c3298c0718563a4411c85411ca23c5465080a90b1a1aa433d870f08da329c24b83c91e330d741d14e91980e30ac4c0805f0db219f43558e9101513b6e328829b1db53c5e03a80771856322473f829b1de7009c13a4ea19302017c32880a90d5619f436c8ef305de3a841a8829b191207dc11c854319562f8e12d826517c53bce02f8237117607c4644829b04e93a8632882ef1d413a6603d8e991de63afc6204681814626040048c7300be194c3288ed917aa3a8c0398c890d020d2478c8f1701520d4405a80bd1d32310478a8c0f1de6069c7668ca703ba13ca74cc197033230ac74c8c0e9e3307dc03986530d5219ec3718e5119421634135468180121a040514f1780e6065405449818ca610147288ca082ab011c0aa468198e63b647518c8903ee017c17782370db61a0435e86d90cfa1aac5ea8073080202a40ca89811e2b301c6158e91834611b46534c0780fa3a624c0c19505de31cc02f8651181e3bcc189830f0332069c73f834d1882329c06780dd015e2fc40f681230a0204ec65240098ca20a7c00481951db502963288975014a25e2004c0a31d22301c14f8ec7001102962d98980801301dc76c8ea3053e194412582ff04a20d440de81b9014a00245f1cc4118b62e947778c0e801301dc00440a58ca602942028e5117c53a466038ed91d460a7c051865105fe3a441a84f139ca230ba788c0650006047a787c4010de10abe15780a89e1b02141548f0b8d3e3c263c486ea980f092c6034f079e0202a277ecefd01513c163bb86ba9e07194455c8ab10b662aaa780c6bb1dff1ddc3554efd8d5a391c08f46f181521774157c6af055e1a1634286f09df7067c0d18c1a8013194c1548e970dd2002402e867718161b84728826b0b1a305277cc07500ee30a2603c29f0ca2301c77bc2ff06a13bd62d989249de730ac0cf8c0e9de330a40cf8c0a9d1701ec0c28e8a9d3f1e1c35b4c07853e01ec75e80a3032a06f40dc81b5035e3a4403b8e9f180e309461d8c67080e3b1409e825117353a7e051829f00f63af47488077035e06e40de81951d3e31046078ca7080e3bbc1288ba49d8b01747624eef80ba00d409e8eed80ca3a560548e950d213a7e051829f00f63af474881f500ee06e40de81950ca60aa43748e510cee1b84135858d182a01745f14e91836a06e40de8195191230a46058c9300ea017420380a90d4e19dc37482530562176c64b4be380ee32846648417880e3a5a051c65501462f8c03d84171d3e0a7c74882891d7b080413a4e919d3e19441a98e909d3f105c6368c8703e6017c05186550ca23af40ca8e9f18a23b44656828905360d44775c2ef1dcd3ba672682a89d7b321c3288ebd195a0a5476f80a317c609e464c807700be19440de8cdb1d1202a4355867d0db222ec1778ed386a6)) (q (ReplayFast.packedGroup 6 0x326a5c0c07f0ff509de03f827704e525ae09c896a96df2d440e14a5780b6021403386a1909a1a8252ac0d5023d293632881b5052a0d32524c14502822f92521c6af14770ffc05446fb8f161bea4bec05b0332070c08f897b9e0a1b2a0bac07d0ca605d432b8e7f01ba064c0418c071e622f944b5c14318051b9e37386a58e6a1a9213fc07b018a09fc78a46878d0e1c6a3fdc201053209d2341c7350d051ef6215847d1ce91df639c84fc8e531944769471f8c4a1912371c78b0e511b863bf877c8bfb1abc05442a5985a301c608427b8f161c7a121c6530ca217f44bd87bd0ff6301c1218c9b182201743708c43033209ec05c80bb036e32d41528c8b04ea00ac0fd83d718ba32bc03c8403055e3bbc2eb8ba70ba2099465d85db19710a9632882a5197617542a08eff0ab631d2152c4070dc509ee603824318221b84621819900ba326c3de86570ca605e40ba8027005203740c9827b19160a944b58cbb0dc60fec20283d7195d1b8e03b80a9055e1aa42ed878919721b8c129826b03ee31d24b5c4111267194432a8f28854b326c64580770f7a194c32880bd07ae32bc15282a118ea3bfc0fb854104d6172c37185d7183d0a9664d8c8b00ee32ec1528405055e176c1298cb884f7301c608819900ba194c79c827504f6025c05e829d18ba0f5465d8caf00f210141578eef0bb62e9c405c26519711b863de82431936194c0d581791d7e009c06e8bd717e601cc01c80850d3e1a743c487870dd61b844058275053a0ab42ee8cba90172f5c0398c8b04d607dc0fa8c7504963172404c2751915090e60387bd0ca6183430286510caa090c499897906b60c7c18b81ab02f205d475f802703ba0a2c14782750496096c11180bd053a157c27985e71402194c19b8a3b14aa290c5248a4d170213242b28dfe84871ef430886050caa0c241218ebd04960c3c62a47fb92f620242fe8c2b0ff630a477c8b6f1d3a309a3fdc5fd12f630b44048979062e202c615865105320a746138c3900be280419b83390ff63c3a404c80b0bfa25ec61682ef0486309c02f830f12d60a7461c8c2b0ca22ad419c88091e1d25ae02f8c291df23b6a405c97b185a17f44b58c27101625f41ad830f14ad25ae3de8ebd16de25ac187894492d719544b54b6f985a19544b589338ca224ca4bec5fd0f7a08d4405830f063e0c744be47bd8caa01fc03d828b0f79295e3298651035a06c40e88c0118660bc452b8a3b0992290a4bec5fd185625f47748ee092fb17f44bd8c2d0ca2195419b82f112fa2e0c6008133004e09d461482891dfe096c1118c370aca2dba405c97b184e17f46158c2d12f20bbc4054ee180be3b82405c05f10160aa437687770db23b8645d823717c630a24bdc5fd1e7e3cac615496b84960a222fec96b1e663b842fe496b92d617f613085fd186d25ae30886050ca2301c127830912d625e415f893392fa0cdc49949798ca2285419b8ab492d7098465c85fd8c1a17f412a865504c214e44b5824f0c0a19444a28aa105860acc55885631e8a2aa24b5c2bf063e0b344bc896b0ade25ea7a2c55f1e8710442e84f4183ba0d6a79fcf331dc306d47704f3d995e101465d4f3980fa3ce279dc1b506a13ce61398271004e02e473f4c078366301a79ac07d0ca63cd279bc07d0ca600c40198bd717e63cd606e818102ed3cce151829501493a2e0618e8a9e6304f409c8be71d7e2f023c6c78f0f1a39b2359c6b30f121a4a797cc290b1a30ba70fce1f17253cb6024806e9e570a9c3288655014a0a8c77080bb1e5317542e88f278afa17b23aec4030eb93c9606e8ec09e4306e47904f23854e0292790c30102653c267848c01032e300a78fc7870dc13bc63298e999ca2323a5e8c7770db12dde6058bed17422d8609c811e96a31b2c426c7770d291a063298e51175919de02f8b60893304f40e1433180ba2f42052c0090ca612643ae805f09320cc4051868100121954306860516ee029412d82590bce157c78b8c15175a33342ed8543115a04f46228ec705363a6464740a589321a0400480a30caa183430286770bce157c1338b770ca6394466685db014a3b6433ec0c116a119de77884990662028c340865304ca394460a8c61175a07cc01a805f0caa19442f484010bba0ab437486ed0cee19f435386d50d2a08e411b80650b66046c42680a89de3126419886531de23c767288c149de3002434084991de23c74328834905de194c02e8e5100ee31e476dc1f71db622ea78ec0a30ca23c5c6478c7905360d340ca81bd036a332461784071e0701d475a4ef189320cc432986511de23c0c60a8c0b01023c72781cef109321a0400480a31e2e3c0a78ec29b04ea00ac1eb830f1e3702ec1a84f178ca63942781c651191e31e403f829b04ea3b1c0138c451d820c3c0cc8c2f06a201d40de8eb5080e3322778c4990012194c3ae868100ee3a7233dce5118c11266051867b0b1a126403c8e9d0d013a8e3288aa91e0616bc55a4e9d83ee09ac74e86e096ef194418e8313069119ee0518681066201e4202849916ee3c5c33d4bd181521aac33e86bb024d19ee7518eb503323bc461f8ea3036a39fc06e8bed00be19441aa8ebf06922f441778039010a1a7434f86770cf61b54375823b055a16a42d7897c9e2f2ddc24c805f0146101403c83310d02195476c8f170512096c64b85db055e) (ReplayFast.packedGroup 6 0x2a43298e510675105e33d81bb180201d405c827914862f1219dc3fd182906fe3088605023212643658417066a0c2437f82f10676035419a81190cf6065402d8f11037e1a9462081f31ebd1c0632984051e991a963528ca68dff1264365841705e20cec02d86ff0e023c4474c8cda9e230bc47ab833a9d3301d474c8ee1865e324a74cc195017602e4059865304ea00ac1eb8e97080a3322380c05b05e21bfc19d8075032a3a4c33184070e011bfe05d80b90ca217542e885410bae393c11d433b8cf6065405d80b90166194474c8ee10dba1b5436c87350f0e1ddc35786990dd21bfc19d8663187217442eb8f11056230aa788c0bb0ca202e42e8867b032a016c2f18c3707fe0ed4054800100d1310605c8651065e3d141ac8a0d1436132446b81cd141d105e33d8c41185a126462186cb1012046405c8f631eb2016c7b084171e2232ec7b38eef1e8d3d9e05d8651017217443298e51195e125c161893c9e2319ec6168075101204640ca805b080e3a8c7a38f111ecb3a9411c4f118a86098465c4ea380b602a435386ab0f0e1ddc37486d9056208e42eb85a90a823a8a20bc67b185a01d4404819500b60d647a38eef082e32ea777c0bb017219442ea85d10a82175c7278238988302e424c86cb0cf63b1c6118eef017602e4059805b0ca20d4c6208f6518a217542e885410bae0ac437687770db208e44c08f109ecb169c0524f63836206f4621476d8f161db42fc4f61901203540ca805b1ebf3d6c11b4eef8d96126405c86511d8e0d241778eee9eb71b7439a86bf024d3d6665a8ec718951a9603a80b90166016c1978c9304ea09e40f88bdd046e00c404286a50db93d5e17881b11ddf03540ca805b024e1af43b086db1ea93a6661981b118451b2e24c8c3d036231fc3ae80b902323b1c63a86110c0a0c2433d8c2700ea065405d80b300b6194c32886cb190e17442eb8e9918de09d4138802b07ae31e424b8a0d058e0abc6394a0d8ca619445068337152d3a6624c8c3d01723b1c63a867b065e309a365c499187a02e47638c750cf6309c3658e95865e31ba365c499187a06c463f80b91d8e31d4331875d0cf6309c03a8195017602cc02d86530ca209d401583d718f2125c54b83591ebd126609e805b09321b2c3bb86950d76019409e819500b6000c0904bc980b62f22633c84d0dd9315674a806a901302e405981f103ee20225e7c05b00d52f2601a8064948700c4042496b827a3ab2351cc9904ee31b233dc195017602e40598653036e06ac5218f570cf625ac63f8c3d1eb631bc13a802b07ae31e403c813d1eb2070c4be86cd18aa1d845f586a31e6a02145e7496b9702319c5e483ff12d52f26329807700f23a624b5cf570356301c0ca805b1dde25ac09e8bc9006202a435387870d3a0212777c67b1eae065402d8eef00063bf2777c1951d93016c7764e8d80b63b225e4cbc91e6a2f9a633cb811eae06ac0db819500b6312c649807718ce02a435387870d921262633c1b70ca63a3233dcf57148606ac0db81950ca619ec63f8c4b1702324c03b824b18ce3bbc746ce8d1e9739446644e8d817602e432884051e96336a33dca43032a02ec05c80b300b6194c33d875d1eb23d6c637827500560f5c63c80791d1a1e2434f8085179e09e47afce9718e53d6e5218f590eba3d5c0d58c3d027a065402d80771dd93d660188033179e3cd45f5475d8ca61d7233dc3ff1eb23d6c12586530cf53d6e7ac8b811eb63bc27aece51195d3d6e03b8f591eae06ac0ca86531dde3d327accb811eae059c12181ab032a01e47ac858d187e092c7778c569eb30bbc7ac8f5b0ab6092c6364f5b817602e432882490baa07e46364f5980f23d5c0d58195017602e43288f4b1dde31427abca4302ce090c6038c091702302c78b8c150b1a308405d80b91e9f19447a5c55b0ba93d2627c842697c702ec05c86510a9e1752521c1b7180e065405c805b1e92290c60d8f1d1e9e3d2c05486ab0eee1b6405c80b3117608dc5f18c0a9e9f301c0da8a4303563d243088605046a0c2402d835b181e1fc47a74a439e9206ac0db8c07032a016c756896b027a2f9c6258f35179201cc7aa86dd0e6a290a7aac0b9016622ec11b8f1197c630fa756c05b1e221cd436e8237002200147564f5397c6324a788c05b0d321afc7884f51880e3a2241fc83f0475313e62785e318a13d367288c448e0302a419d86ad0ec21c0224cc19509313d267a481ab036a301c02d865118223d341ad8f471e9e0cdc4084f4f980e06dc60d8f1d032a3a5a7a6cc07036e306c78e8195017602e4059805b0ca63d2c05486a70f0e1a747a68bc50062021c1ec83d507ba3052764cec90d4d3d3660381b718363c740d58c03032a016c05c8f4b01521a9c3c386911e6a2f94019814300c93d2e03b8073181609e45e24f1d8ca6100c78e4f49835606d402d82f11e6e310c09e80650d221e1c35386b7036a06ac621813d032a016c7a48bf301a204827a4c1b5036e32d40ca805b1e6a2f5c0398a3a9e8f326c1788c0e9e8b316c6448ed580fe3b5279fc3010e511196648846519253ce614b85d49e633c5461c427783f609da78ac32f19311c2e3bb870a9db707ec1454ed381b63c8213cc07b04f209c275ec5e30ba13a7635880a89c4302a42138e210d4d39d614b85e498ab034c0688c27180e302260fcc89065e))) (q (q (ReplayFast.packedGroup 6 0x29546224c83837e194463c832f195e0d441778c829c9b016c03f87fb04ea31e401581f117b1204624b86ff1ea2068c03a81bf00b619444088c8f01521aac3bb86d9065e1c041a882ef19060bfc63c4c8380b622ea408c0b70dfe125c7a881a300ea06fc02d86510ff609d463c802703e207ec63080a9006a1a9c35587870eee1a4436c8065046e04d4177813306a224141788cae8dff194c72886ff199201d402d865107fa204405e829705420a8c14e8ca718fe32d464981f70342320a55cc5cb0bae0aba408c6ff037e016c32884110ba2175c55c8c931022068477d8197196a312c1a88ed105de0c1c6538c7f19130ac472688ba902319442ea85410dfe33241fe807500b63d3c4088c7e957319442e885d5037e195403f8271017e0b2479346ff8dfe0a8414b80bd092e068c03a8653157239446444e218e2e108a644c05b0ca2328463c83ff03ee320e0548c6d9eca1a9c2a087870b961ba4628c5d705592ae637f829d092e3bc237fc1bf0cae194c32a86ff1572020420683d507ae02fc1b48c5107f12ae624b81a300ea016c32883ff01521aac3bb86d9082217542a08f4f130231e237fc497034601d437f8ab91de11bfe647807f0ff609d40f886fe98a303144994be38a8210442ea4ab980fe0a7413a802b0ca610341eb46ff80b6194463c841107fe1bfa4bec32f1821241660d849718291d763298e868e03194c65a8e51092e32ba33dcef1092e324a2dbc66309a5093605486a70f0e1a4403441bf849a093c0df45ad84863cbc61c43c98b1a0f2219dc6530ca2198c24b8904865b13e4710424d837e02ec05c824d065a326c7a78008865b06fc5c0824d191219ec1978c2a849b06fc05d80b90ca21954126833b0ba1093612685ad0b6e101419645b78cf606fc5c08ef9032a16c602d8e968b5b19ec0df8b811df2065402d8c510362336c7448e96865b194c380840703623d2a126c24d037e02ec32880b90ba200240e0835b065a2e0433d8ef9032a016c749867b037e2e0477c819500b63a5c32885ad0b622ad2232c13d12f90cb60df8b810176194405c824d0ba200240e0835b0cf6065402d8ef90ca20abc55c8ab10b6e3cc465d424d838206fc5c08655065a1d7400485e706b61194126828894ab04f452a44658bae19ec0df8b811df2065402d8be3027a051c6368c8308ca302a636ccb5037630425f1c5d718da2f8a641c651065e2514157894b0b6e30e2636c05b006a019434ac6950eee1bb41564be3837e2e0433d8be318ba30941978c5697c709340df475d837e195419d46a58d4e02a2196c1bf0caa0cb42038e8906772f8c2f6432d8bae06fc33d8b811df2065402d82ae837f19ec0ca80bb0172016c328833b065a17442eb86a5184e31fc3ae807501521a9c3c386e9037e0ac463941bf837e06b43528c3d0cf6309c03a819500b60cec63f875d01521a9c3c387170176194405c832d0ba2175c2da8c8309f20ed421346a5817602e4328832d0baa150419d867b00b61a94619807518da194c66fce5107fa3322636c19501521aac3bb86d9017202cc7b289811ea51a9605d80b90ca20cb42ea85410cf60654059805b0ca61a944048c4104ea00ac0f883d71eca01e46174c419df230a4408c1f71ec9202632984031e251a9603a80bb0172194419685d50a820654059805b0d4a07c400881f704ea3bc42018e8e8d4b0ffc7b24499858609c2196c1bf035a06e419d867b032a02ec05c80b300b6194c1968c871872314465d8cdb1d1201d405486a70d561e1c3bb86910d9e1b6424c8c9904ea00ac0f881fb07ae31b466780351792125c7b2823700d208440a3854105de148c2b38cd719be19345068589059a0d6a24cc67b065e30e2196c1bf03720cec33d832d18fe32d46198ee10cf630cc03a8195017602e4059805b0ca609d401581f107ae33242028bd8865b06fc0d681b90ca61944352835b065a204424c880918ea31e43318e98901331040dc81ad06b602e405986530ca207c440482750cc6323c74cc497152d3106203819500b601d405486ad0ec21ccc35387870dd206e40d6835b1eca31042038195195e326c24b82ad0b5e134a620c66300ea101c3298651152e3a8c24b8ca0902306fc0dc81ad06b6101c33d8195017202cc3288c27185a30ac614866304ea20440f88ea2865b06fc0dc81ad0d4a0d6c203867b032a01dc1968c27185607dc75146a5880e19ec32986a50486309c6208e511e5d310633d8195017602e4059805b04ea09e401581f1178e01cc5ecc9791ec91a96203819500b601d4054832d09321ab43b087330d4e1e1c34e81bf037202e462086630d4a125c647827914862f62620c0750172322c13c8a4317ad1a960ca84d2893302ec05c80b30ca60ee41eb802b04ea3bc20dfc33b037e19ec0ca80b90166016c6008c09183601d424c8f1d0d4a302c13a802b1eca02ec4bcc54107451bfe2ea86cb8a823d92352c1bf0cf60cb460045b5817602e43288ebc882f0ff4054433b837e06ec60484990cf6300403a81bd182206c430886050612065405d80b900b6194c328833b047215042da85d5181e30847288c15080a02a435387870d3a105c1978c0a8b6b126433d8c0100ea30440ca805b054e0d6c4bc8eef184216d47514499817202cc0f881f704ea302a19dc1bb037e19ec6008075032a016c36e87350d5e) (ReplayFast.packedGroup 6 0x20cc06580a90d4e1e1c38b8b5518f22bac6664b558bc6175c2d3800704860eec7158423076a336427c8c4e964b00cc09c80648ebb001c0df86570ca61d745c08c2900fa3b340bc80dd08223b7c4bec0c50196064a362c007037e194c6168c8b00fa1b123aec297000e06fc32884110baa17442a0854d1dde3bc46148c6f192e01e41fe807d076a3a643578f268e1f001c0df8653185e323c362cef302f11abe0d281a91836301c61944cf80b63222009c3fb19b5002602d8b24800f004c329800707f610041fe88330eba3ca47288caf065e3a3a003c01317b20294009865517b217a4004807500b6001c3628b810d5e068405486ab0eee1aec38784cf1dc20cbc4be470f97b21b145c08009002619542f480071e2a1aba362cc1117b2001c03a805b0d8a1bc405146c580ea016c05486a70f0e1ba400382ab17b201d402d80a90d4e1e1c3488c870d8a01a41d98cd708d21bfc61046c580ea016c05486a90f121b14004800302d51abe32980a3191617747288b54899f194c32885dd0cc62d62003c0130caa2f642f4800900ea016c3298651193632b460f81a11ca201fc3fd8ca1015231cc35587770d76133c653866316ae001a267c46d08c63292003c1a100ea016c05486af0e6a1d8c35687610e661aa43c4870f0d4e1e1c34880090cc6133c2de841f083a001a5abcb570b522d625eccbd9002610447944bd980262f64208854e97b32f64608c1a1033e0f245eec46d18212f665ee8411002601d402d865117b231d466d8c8b03ee2ae63658ab897b30cbc009865518a217b45ee841119b62f642a683a907460d9c6464c51865e19445ee84110b96174414e8bd90a9a0ed464b4bdd8026104466d8c1e97b301d402d80a90d4e1e1c374865118de3c9c2a08c510b952d56657858d16a92c9605e80b704ea07c4773497d80b63242410c3dd104120fe4bd81c6879306840d18cb48027093c0df86511906004a00ac83f0151004e009801507920fec20083fd1e3a1d721e4c01518aa004a00ac013037e005420083fd07921d7200ac1a1002601d40df805b0cae194c328801509e602a435587770d7631f423684630dfe25f42868e4d0196290e03f8291017d1a8e04083d48793194c728832f148500562078012800f001c1e14013801201d402d8653002620cc3518cb518ea068c7288caf164a028c05486a90f121c3c00a83c8964b194414b85d10baa178c2a08cb915d70ed479348338ca60ffc66f46a38342004c0048075037e016c32986511d2a02a435687610e661a8c63f8c870cc620cc267832f09f231bc61e8291019602fa351c6531ca201d40d0805b01522bac5ec832f0d5a1d8439986a90f121c3c0d0800900ea2c943514bd980ea068402d801586ba00545ec4aeb9dc60cbc3298e510d521e24387800900ea19443518aeb17b93a560df8651052e17442ea85e30a823bbc74a81a100ea3c9c1da832f192d3c9e02d80a90d4e1e1c3488069000a3d92777c07f04e20b2616480be8027002403a805b0ca60fec1948cb5034639442088caf014602a435487890d8a1c3c1e4801302d50f261e483c319160f7413c8bd6964b195c32986510caa2f7433184cf08320f0c5928ef104f20fd25eeccc919260f0c13c83dd17b92bae3318aea9dc71a9c3c38691000d333e231850c801306fc6678009014610047938ee3014900260048ccf1dde3c743298f291e4e39441fe8cae9e53194432a82a31e513c9e0048ccf18ab01d402d846d08c63044659819f02820ecc62a4f1d8ca619440df84f30cae195414b8e5108c63a642e8850d00f6178c7688bd707ea32e465783dd076a204a2a7c6510caa153a788c6531df702041eb4eef881e002276fc293017d3a8e32886550802153c3ae4b51852e3a62035c06b16a2071a667c32f199d1b2e02d86ca8dff068403a86fe800f016c00380688a9f0a842e885d50a9e17b2667cf17199e10040d0800900ea016c05486ab0eee1aec7518b81192311b460580d508c604840a08c909d4700247268ea30012068403a805b01521aac3bb86bb1dbe31f602d846d181203542318121028231f276fc05b01521aac3bb86bb0d4e1e1c374833508da118c1548ca580b63d1c6528c0f0282049275ec1f11ec93a8e03f8009037e0a4474cc6570ca6194420784f3017e118c065850c9c9b01d40d08c6f08da3932667c0091d1e333c1fe8c9900fe1fec64381a100ea11b437f8c208d471aac3bb86d90d4e1e1c3488c9900fe1fec64381bf00b61a8c14881f3179209d411b8135004e0bbc178813318413a3e2098e8f1d270a847a74e8f837e104c0d08a4308da118c66d8c6f1922302c744c1411d0f0bc47564e4d8dfe302a66dc6510caa0a747944a438ca6194420984f3034201d432b829708da118c28680cb017e01fc6478c6f18160ff437fc0d505e20cc2004c6531ca2002213cc29104f100260048cc9148632d437f80a5197706fc7714c83852a3b7a521c0091dc2002437f8cdb080a01d40d0805b0152290c3788ca694871a9c3c3869d001201d4148827914862f7252ac2ef06a124161b480c507f100263298e510011028e0518cba902300c40444009892e00244088c8f065e3ccc657481185360ca46574009892e1bfc7a881a300ea06fc02d86511022393464780a90d561ddc35d86d919060cbc657835100120bbc1838ed1120a)) (q (ReplayFast.packedGroup 6 0x20845eb4465852e18443028309000e195c32986551742322c6478c6f181603241788411017e01ec3fe87f7037f0fd41dd87f482eb06fc0ba85ac87af0aec05f417582ea097c1ea41bf82ea001c14b81bf0196104405f801907ae0f545c943d781963ada1eac007065e2e9a0dfc297000e195c32a81bf048630bc5c98c230192104405f846d00f62bac2848c3307ea0eec27c8822837f0a5c0ba8ef90ca210442ea846d0a8206fc63f8cc900be07dc1fe8f64837f11b40df832f0e0106fe32b846d0a120a5c0038653065e2e9c62180c909f220bc05f4175800e097c5d0409f84be2e4a030c0070013097c5d3400780c20f5403081bf0ca619442328081000e05e401483d7017a102c1a88ec705de05d2003c4650102027c0308007037e194c3288c271856133c614829b06a209d4177802b00120f5a267c09f000e30ac613846500c2029403081bf0ca20a8c20683510ba20bbc2eb84ce88cb153c04f806108ca02922d8c7610d69119603081bf013e194415183511d8e0bbc0ba84131e5105d6329807d037e05e40678c0702ea16c423281a7189516c6601819d1835153e04f8061000e06fc02d8651184e30ac2a7807f053609d41a881f11dd5153e0038061037e19445ab8c2905460d4417784cf0bae3d0a0bacf1700c205d41eac1bf0ca20a7c77b41c386a629320bac09f00c202940ba83fb00c2027c794417580c20f54799865300fa06fc0bc80cf004e301c030805b0ca20d44763827505de05d4358807701521a9c35587870eee1b2435d81c3023e300a1eac09f000e30ac6178c2707fa001c61780791d69027e65d80618ca6027c7ae8007013e0a94616865300fa06fc0bc80dd17e604e40308f37048601e41ea8c751702322c2c680a30b623b240d38cb50826153a2d8c3fb1d250f5603c8007013e0a94616865300fa06fc0bc80dd17e604e479b86770d261e2434f83d50332310c75f8bd707ba021a1eac09f000e0a94616865300fa06fc0bc80dd17e604e433b86910f0e1adc067805b0241027e3298e51013d0ce62ee8422813f001c121809f07aa2e045ab8c0716a2027c1ea8b8116ae194c03e81bf02f203740308c0700b60ce460a8bf7191e00cc09c80771d1a02a41fd8ea28673027c1ea8b8116ae194c03e81bf02f20374603805b00f2105c003824317020ce402d86a70f0e1a442d8858d164a2fb22d8c6a70f0e1a4402d8b2517fd0f5604f8061000e06fc32b86530ca21954356807d180e3b340bc80dd07aa06940cd86af181e308460a8c03081e13cc75f846303ae17a41fa8bc5183217741ee8a4911350f56030809f0d5a194c03e81bf02f2037460383d5013e018435683fd00f2194c03e81bf02f203740678c0700b602a435587770d761c3c03c85b08e1f016c6078bf10eba31ca356c007187230ac6178079080a1ab4365c1a50d5e1b162368c008d5b016c378433992fa308204fc0610822153c2088061000e06fc32986c500fa301c0bc80dd0672027c0d2819b0d5e2f94601846300663afc60c8bc514920ecc52b433980c21044362807d180e06fc329817901ba24cc14e80cf00b60ce46378c0917d631e403b813902421af43b086ad082d0ce62088653037e0184362807d02f200a41d184110ca606fc03086c500fa301c0bc80dd12660a74067805b0a820ce44c0807703ee1b7436587350d7e0ff460a82f1024d0ce65f6833918151b160038c2f184e1b142368463180230c40d28e888d8b001c66d8c2903ee01e4615805b0ca21abc619880915710f5663c8c1517ee0ce617881391d59018600382430ca60ce403080a307aa16347ae43d580c21b141488c8a80c30ce40df86570ca61954030870f17020a4c4158b5701020f541eb89051dbd1c3e3298e51067201840038243037e016c3298b6100fa301c0bc882b0052033c06e82910e1e2d542c68c79182a2fdc0fb82f10272048c35e87610db625e411e4b55980e323c60581a516a91c3e02d8c211932321c0d282f11d561c3a5aac65300fa06fc0bc80dd019e301c003824300b601e4202858d18de2fb45aa8c0a96ef1ab40544b61837e2d5c03f829104e22d6616080be9057195c329882a96af001c2d646b19816119461f4061849e001c20786af067202f405b81bf0ca61ac46038179004e033c06e82751ca201825aac2f102723bf2030c3fb000e090c02d806100ee02a435587770d761c3c2c68c79182a1d745fb470f80b630845ff875d190d01861fd80bd016e016c030870f18de302c03c82f101523c045bb46b187f6001c121805b0ca630e47288f2f185e09dc13c8079184a2f1c054803507ba1ac40444b51834a308460a897d8b1a302a3aec2f116c10ce600381bf0cae194c14b875d08220ce414b8007037e2bac4be8b511d3220ca4bec651052e25f42e84b518ca20a5c20885d10baa150419c8007037e016c30886051d323bbc15e86af141a0c246038c41184d2bae32b86530caa01f403d8081178e0fd44108c2e92fb06fc1678ede86730a5c00381bf0cae194c19c875d985a01f4766817901ba10443ae482b80fa3b340bc80dd0ebb25f405f433988223a4c3288297082217542a0875d04d2001c121805b0cae194c32a8e5115d601f403d8c27185e0fd41fe83bb10560ce46204aeb8ca610447288651052e17442f185d50a821d7403b8007037e016c5a880bf0d5e) (ReplayFast.packedGroup 6 0x116630f84588957194c25544ad8ca612b2257c653095d12a632984a8813701ec04d409980f6026229bc61d0a6d14fe30e853e8a77187429d453d8c3a14f222fc61f08bd116e30f845a88af187c22b445d8c3e11720b9c07d02e505de03e81768963194c258403f877200fa340c0070d011abe0a68ed28d5b001c5de46ab800e2ed2354c00717611a9e0038bac8d3f001c5d54683800e2e92232c00717410f560038b9e8783001c5cd43bf800e2e5a1dec00717210a960038b928487001c5d34239800e2ee20e1c59f0cbd05e60d6817883372dbc032417982a204ca0a4c1ad02921bba035c4fb076601aa0bac5411e31053e0d6814f026502a62d18288814713cc21a84ae807f00240e18009007e1ca2030c7030e2100fe12f82ef007e002414a865106a60d340de80070ca6387c548403f807e002414a865106a60d340de8ed11e7e3c2403c806104ee09e412f80071726387c5cd8b8901aa00ec042816b0d3a1e1c361406180120a543288353069a02cc7688f3f1e12097c0038b9f174216340548bbc807f002479f80070d5900260308009007e001c5d6825118f2096463081f3195e301c60a805d05e208dc36a87870dd20aa4650403f80fa194c0ba825104ca096401f81ab018e05740bc801b00dd00fe60385ad00f2059c328819b054a31d46218c9b197231740cc81f3007e39fc05c80bb036e32d41ff8f650a82150c2ea80a2807f07cc03c81670486033c06e8bf3007e0efc7b28239077a1a0a1dfc0790a86028c208846483370d6c60385ad0c221814184807902ce090c50683bf07820eec0cd81a50d3e0f5461e82f11d4a3d521eac1a5180e16b43538f3507a91a9e74b8bd518b600ec044469f980e16b40cd807d0ca605e406780dd0d3e30f461d8be705e207cc01f82370d07005c34186dc8d3f194c03e817901ba069460385ad07ab3a5c2d68c7317e2316c7a381f31d760f520cdcc071806303c0cd8e9682eb01e40b38243180e01f400386110c0a2e9c5d28b9102ea01740d2835b0d4e1fec1848e97077e28320bac07903563b340bd8ebf180e001c5c88b89171a01740d28039010a05d434f46a7800e0c9c5d0441780f2105c27d8ecf0d4d0f560688137023d00261278061180e001c308860506120f5400481ab1d7e059c1218c0706b2097c50680070cae19545cf8bad17220bc41dd83f514110f56003800900c2301c30886050612097c1ea45ad80ba017c60443d582ce090c603807d000e194c3288b9f175a2e5c5c8805f00f2066c17880a9177a10142c68ba104ee09e4148827517362e24013803b011239fc1dd81b7147e198c5da40a980f2017c003829707fa02a435587770db20f5411e81f103ee09d45d043d5852e19445f14061800e01841ea825117250f56030800707aa0cbc2d6467b835a16d618181328b5b01845c0800704a22e8224cc1ad017d0f561288ba680c301841ea8c2f0932309c61583fd00be01e46168e97034a1b1224cc3d5185e01e40308c27185a1abc615805f186628ec35387870dd2001c5c984990561133e02f82ae8933177c1328c3687ab018403a8329195e31d426780a31e7a0f5424c8007174e096462e81f300be3d942a1880a899f31d464d8007174e0f54267825918b9133e209807508ca12660cf8bdc88cb07cc1fe805f0ca231b420b43d598ea01d41e48cb50806017c64d8007174e0abc2ef880a86770a742ea426380be08e20dfc07f0caa3b5c13841758f121aa420b414b882202fa04fc0c700dd018604f819500c230bc613807900be052c2d68c3904ee09e42028c25037e2f1a0a5cc2700be30bc03c8195017602e405986510baa15041fe814b1d7a09d20a5cc2f07fa02e405d86510baa1504613819500be3102030c0610296001c12f8bac8297027c05c80b3029609d4015827904ee18141ea8075032a02ec306846504c6157c1d1414b813e052c1ea817504c60cbc64c8c6f0cf6150c64b414b87aa027c05680b9016606b40dd84990296133c00e82750675133e056812b00dd0cee1978c990676324a24cc0070cae2ef45da832f174209e40c7833a87ab01d404f8195017602e405986510b6a17542e885410bae133c63c8ccd00be1ac460a83d50932323a1eac2f101aa017c0fb83d48d6306540d681bb188a332441980a90d4e1e1c38b8f49076211a466244cf813e02ec32880b90ba202cc24c84cf013e02e405d86510baa1504197867a8d5b097c5c8467b80ea06546378c0b07fa153e02f82f10029133e04f80bb0ca202e42e880b30932027c0dd81ad099e0cbc32b85090ca6194461f867b192613e451c8337169d133e098809e82eb001c1978ba0813f05d4003809e82eb018403a84cf02ea09e413b81a104be001c5d68465800e2ef42028b9f00be1192267c17508220a443288eef0ba111960038b9b171206fe01d83dd01133a74044417582ea30443658c2c82eb001c0df85ad02ea0cbc00443d59eb608f20bac1bf0b5a05d40038ba1191631bc605805f01aa0bc409386bd0ec21b6c12b8c5703e608da0dfc6110c0a05d418480070cae195414b83d5048630b46178b93184e300406482f1082202fc03d81bf15d50f5614b81750cae194432a8465082217542a683d51d3201ec23183f5065e32bc65c8bd719660f741d8881287ab0a5c32b86530caa0f5406480bf00f60fd41978caf0e02)))) (q (q (q (ReplayFast.packedGroup 6 0x189403c8077108216ac2c987530e061b843ca8665098e30e42b78c089873190c61bc4710a0930ce42085938b56164a389c6d90e2530c631f812d091611ba613cc27105a1e9408487de985f146c0164c2d8992127a0e1c07500f210a421781c2985701d403c8be50856399c3954c2781de11d403888470c4a309c03c807704f61d442248c298be616544204c278ef6191a60dc10708b9302e28d85190059300e23a844706ee0fe22fbc42f095101c62fb8c1b00e21cb43818c03180220e22fbc5f7106e12fc3d244a180f201dc2c942c9856e0b220e1c4a1106101c63d281c30bee20dc26f873100e2309433685fb181530962e285c3039a1422610c5c5017d07360ed81cd017d302e0e185f7106e1cc43288c0b0cbd2fde08482ec97e3040422c47598546173a0e1c8430bee20dc39887591062070c6108828838717dc41b84d910862fc40e1866c97e317dc41b84d917e212a41e688430b9e0a8c33881c38bf6188c31881c310892fc62fb883709b21824338866d05462fc41e685ce97e317dc41b84d90c1219b42d3842917e220b403c80771082164c3a985050e4211c4223837717ee0fba5f8c8430c3e2fc43118631108a308441481c38bee20dc26c86511082070c3a986e10cbe167c282883908e215bc32141c38ca22ffc0e188389843106c40d4bf18bee20dc26c842f095219c433682a3081a173a3acc5f7106e1cc403a807917ca127c41684c70eaf121c282473180ea01e425984bb0e1f20c437ecbe5105917de5f88651183218dc03a807900ee1cc43ac87570dfa1c3c6108831093e128426385f70ce2308e19a8332984312dc60acc1510511cc6420863700ea01e403b85930b2a169c2fa866d0cde131c19a8c211062127c39886fd0665308625c87a4983f056c0c64c1b8ca2306632f86210fbd305620c881a98230b1c2f44bf197e2303e4218c0b8b3a1eda604c839180716843db4c0190822ffe03c807717d92fc65f88bf78b461eda5f9c6e10ea52fc620e882897db144c2ca4beb821211625f3c2d7066e0cca5f2c42b09412f8e14d8f3a97bb01e420286a497b301ec06180be97af131472c80bf00f6063a5eac4b7095d2f1e028809a83df1a8c77d836903dd2f1601b83af00d12ef625f81929773011404d44e789ce10d42544bb58366038c0b94bb18b460fda5d6c0e902e52eae0d282f1023d13de0fb84f6974f10d425984d509511dc60fa8770974b00d40344ba18aaa156430c4b9f8a4218625cdc4c10c3e197a182c4c30cbd0bf617e8305172f0dcc1b88618972712f41f74b919d02098a5c6c1870cbd2e2626f850496df10b422b4b618e4a1cac24d4b578b8619b25aac1b9017d2d4631b84df0ce12d3e3508086964b1b3c107496b83ee01dc02f8e9117a225aa575c03100c92ae62cd865e952316741464a57837a295a35bc36b072d174e20985d286cb0d9435b4a57854638c211dceb10475174e33585d2949b130422c4a49872e167c7174a3f806201943488e9f0ff928ee01b806494730d9c1c9497b80560e5227bc6770d223c7c13541c589ee07144bd8120941b150c2ed8e4f04c526063528e208ba70a8c2e9497d804e08ca408c44501e516c64088346802f03cc2d8801692d708dc1778346926700dc1d48068920b0a1432f48bb8982197a44dc1ff046520ce4268068905f104470c478787661e1a078c03301e120ae3488e9f0241208e310861b06492086335834c90270d241a3863710230a8c336480b8c6e19b2404c1b90ddd1ff60cf80d502411fee72381208fef19ac151834e8feb1c9c24d478f87662f3a3c5c5350dcf0d9c1cb436d8dce09aa1b5c36d06d618623c4c04f050a0fb404e47878bba1004211477f835e07b43bbc34706920a8c3bac6370ee7137c3364771995609aa3b7c1130ed7130c0c7476980761d323b2c379088d1d8e01d81f3046e1b5c3b0c54701091d7636d8e47024d1d5631f83088e9f0354093406b80b601aa3a6c0731e19022603980888e97017c7b2401580be00523a4c04700dd1d1671e846e8e870dbc722473d87fe3d222dbc4070b6d1cee0398a568e6f186c71b4735833225aa399c07310211cbe0038e1e8e53194c71d406980b601a2032c05b00c9019e02d8066846f017c11b426b80ee09aa0b5c07502d502160398084878b01e41e2423d80be08f211dc05f0475049e02e812682430174090412380ba048a092c05d0249047e02e811e878701e41e143c780f20f1a043c073010d19ee0a8867a8e4b1dfc3b7471b8efe1d2238ac77f0e851c363c587148da71ddc36946a58f0e1a9233ac7870ce91c163c3870c8dfb1c1437e47118e7a1cea387c73d0e5d1c1e39e872486cb1da41b247038ed21d52380c7690e951b763b487448cff1e3c33f46d98f1e1d3a36ac7030ec91b46381874c8d9b1c0c39b46cb8e061c6a364c7350ec51b163b087328d871d8436646798f1219e235ec7890da117e63ba85f88d771dcc2fc46b78ee217e233fc76b0bf10d963838364802f19fc00b46798cf2005a33ac675002d066e02d819a8d6b016c0cb81430066066a358c05f11751a36328868c84db01fc13642e980a60ba204ec07b013914e630e853885db188417643d381020f4a13ac07f04e909be03f826e84e301fc138427380fe09ca339c6510ce519be328866e8cdb194433646718ca219c2327c61b0c9d) (ReplayFast.packedGroup 6 0x21a005c13502ba05840ab81510c2e182c2378c4505de06bc1aa87f706c6005c04180d31ca203c40058169007233bc0cf80d500e633c42028c3a82d303540cf81210ec21ae2079c1f704d5002e0d7840f02ea33ec6748cff19ee33cc01c84050b1a0f74043869d0e0a0f141e3800b02d22f72078c60b0c2e05840a882ef035e0d542378c4502ae0d8c00b808301a6394409a803101e203cc0188da907661cea08ec6930a8e1cca078c0170062182c30b816102a211bc62282ef02ae04d407880f387ba2d3c03240f1947e00c40d783550fee0d8c04180d31ca237046df83b300ce1a643428347052a0aac6db40858d420212069c1af01e5005e09a80d3002e01d40cf80d501e20ff461d40f185e6182c30b816102a20bbc0d7835508de103c6228175002e034c0cf80d5026a048435c8edd02d61254728815702ba0d8c08e818708b2391c34b87b30c06184432f85f901e228ec6c142f385de06bc1aa861702c2182c0a8846f081e31140ba801701a6067c06a813502421ae476e816b092a39440ab815d06c604740c384590f663c141b28cef1a4206bc0c386030c22197c2fc82f31a350d960cf807500ba0ff474842f3808220420bac07f053602fa08ec13501aa067c03a81af0fee0d1c14f81211c8e1a5c08e8c3f19cd047662080330cee019c1d98d52802f034c1aa861702c2182c0a8846f188a055c0ae801681e713540f584b90321005e17781af06c61fdc09a860b0c060b54308834706921dcc14f829b09d207ac7318545030e197c2fc811d01e601746758d071a0634246808d0501a201e40fb8041088a0d7c00b411d87d2394a079c05d01e635d46bc8d7b1ae635dc6b88037075a0d7c03b81f700ce1a445ee811d0ce903ce068803302ea19dc34987b305e636cc07984451b690bce06881750cee1a44019805d00ee07dc27b82f30cea37041af8dbc82eb00cc6d88dad075a11140ba806685e701dc01980d100ba162c2c68daf1b7e19dc17981f70d221a4c33a87b301e6111422083648a8b35346958ce51aa2352c61e84f686c703a473e84e90691036606880d51a55034e17781af06aa185c0b0860b02a211bc207815701b20d8c0698d49052a0d1a0bac6b301e5034e0a8860b0c2e05840d7846f081e2f6414a829f1b26057467c8355188a00cc14d8d9d026a15140ba81eb01a605f46c545458c1606bc17783550ee5061e27f818703d505d603b81f700be01943488ee50cea05d44244363835e35ac694829517b1036617781af06aa185c0b0860b02a211bc622815702ba04d4628829f05360d8c6b38d291ad233a406c877303d5036617781af06aa1fdc6b7840f0c060b54308833502fa061c6b180d90a8a197a06cc06501b21a4a2a2c035006e35943c48d6c81b301dc0fb805f00ca1a4477288490a8218bc2a282f70dee1db406c8f190cf10d8e17781510c2e0584305846f188a314414d829f035e0d543fb815d026a0cd41a487730cc213a40f58e6306c616ee0748e7c86c70b542dd8ce31a8e0d8c6a245bb8c0618440c3865f0b76368467b8d8900661d6c06986930f6603cc2228d9f0bf30d9c02883ed013a16841cc45bb85aa16ec01983631b0e366c6cc80d30eb61a4c2fc858d1ca2365a3adc033189517e675087b3184e03cc6c884450f1236521b1c03300b619dc0fb86910d263c7c77287b3109218bc17b820504d601dc28a8e510eb616346c785f901a60d8c33a475b9b1a36a42fc80d3088203ca2ddccff19ea07dc2ee84010b7616347288cfa8b7716ec3ad8ea104d531460d78c4f86aa0d1a625c67700ce0ecc6cc4c4586aa06bc1778c43815e0d1a620cd331a8634ac03b819f01aa30fe2008c3a987b16347288d4e987701747614773868e0d2415187729873147431e861898670b142d1808f0515309e0fa826a900b10244024c1583323c1c0924c0f836a0a6c1a34c018506031404e4847866e39ca422c4c5012e064a421c1e10976143241cc5110a5520de25d865e906312ec22b482d886a12aa08bc0dd02e5044608b801b022120a62d58666900b0dbc1d1407180e2211418f88048e2b14a438a87528e2716642f6439b8e260f8a1c8c391003e0e6a3dbc60d0cbd1e5e02883e706d20e4a398c4c909f91bf625a842f08b101c6038877b181d01c603888390ea230020e1c27b0e8214a42f9844680e31e5c607877b0dc6070c41b87310f6e20a437e875100e21c3e30e865e8dfb01d403c86530e1e20c41c486fc903710bc22e47b7981e1dec3a887b700e301c4423807900ee166461988428f6f303c3bd86e3038620dc398870d0c3a1e5c03c807307c60ddc387865e8f4b08b4176470f80ea01e4307865308ba1c3a0e1cc0f0ef61b8c3cb81c3105a30543d2882906f2206a3d2cc1506ee01e4607877b0dc601d43cb81c3105a2f944188c27096e1edc3d28c29812e0fe260ac079181e1dec3718797038620b423a875104f601dc6148446838701c4423807500f2070c6168831096a11741c48c1498570e2422e4c0f903601c44238625181e20dc23f8646984f167c2cc8829083a210a60cc42d08b5303e03888470c4a206c323879708e211e441684bb108310b422c47df871214f23cbc7a50fbe210441880ef021203fc416879708fa30aa420cc191082303a60ccc27106e12cc3298c189813188432f4841984e20dc2598071108e)) (q (ReplayFast.packedGroup 6 0x712662c56519891cce02f873289a30ffc2684dc18076021a524c4bd149132ce30f8cb28def00d437b45458aca1512350c2950d4116de0d485b686bf0ff41af47f7898a30a201cc2a100711ca60de87f6800f001c3944dbf80ea194c03c8f12894b06dc2524dbd8afa0e8a6dbc6a307a610bc1b4845c9b6b104c14e80be9b670cd47a0483b857e0d6a3ddc7bb0b4220ea3f0c1dd194d1f3615f8f4087371eac3e4807900e616842d187d90fc21f341bd839b17fd36c619e8c3e9b5f18dc3374dad81b6006c01483971a420e526d4cbf30c8d3686753806690ab13a4416485390aa214c23c885696d312ec22c456b8ae215ac2ba8b689613367c58485a9161d367e2d785ab1605367644b85691125366e2b185710ade2c1a27bcaff09ee2be2042c0310109129607584a4977303045dc4d99885e12aa6cbc1b7022d365630c836b1b27147c01643c38c4a3824332435f86be0f6c1e14d918a9a338a042c08500c90e0602183a70a4e0e026c7c0e31e41173625f8d648b97172c05e85cc998b189c2888cc50c8935266a486449b1b13140c94d8b898211720bec17d013536262cf861d1b0f12f47254d838856111a6bdc6050cbd1a3e34786649af30bbc6074d7798b60e4a6bac19901a30344090419b8332066a6b9c5371ae3184c22e4d6f9a9a124a39ac2f10e691dfe1aa877e8d0f1e0432444258d0e10926b6c1f3046d000e3528c3b0d22000c0324d6b9d8e00226b4cf230d05359e220871e8dd71af43754d658b3a197a6b1c6310c9d00fe01f86a69aa7167c70a4d5189822dba6a7c27b089935362608d4b885a11726a4c67f0ef1351e28b85389a8b188470a4d218982210268dc0311dd9342e090800d0d4930ae21684c11855342631286649a0f0bc460a4c298b4630a2682c1f30e95340e0ad8453092534063be864899ff067c7624cfb896a197a67cc5110a5133de25b8c0899eb1684725475d8eba08f2679c4510cbd33c618d81129177166c45d4cef8972197a675c0e901be0632674c1f304c5339e2618456906720cc38c4ce59c7e0e8a671c411074530fe31c866e894b129473e474f833e1d3a555c05d034e17f2529c43706ea186251ec0550729049e0d28126946312dc1e684e691b707dc3a5476596a218a43b284bf11b60cf447447659556137c3ba8b510ca2189c31487651462268c4a38a358c42389a518c2a3194a0d0452785c719c51d965a886290eca28c419e8a768ecb18a45a88cd7146a189c2f885ef147a1d4c3908a5308f21d92555c80d18821e9a529ca2b067a29a251aca35067a2a1251ec7750b4e137c51e8aab194a30fc5294ce3897a0d1c05f8cdf83c6142266dc18f177a037473e4cd9881a0dd41e94cd789be1d5a666c1cd194d3326381872c955728f45a887750546169c555880d142e171c1a280bf1562163c1dd83b914ee251c25e808f0b460fd251ec7750b4e2d4451e833d15262e9c6648ab0947b1dd42d38a3d174e294c664c3b90b1d33163bd87410a5132ee2df8cb98c6a19b265ac6270c8532ce2168caf8c7e1862656c37d1957144c2944ca7897e1422652c639067a19c2650c435100a12a264dc37b0ae614a264cc1af02e9325e3128642992711cc2b88c9186fa070a647c18f031a013404e47158a261c542c74c8d85ba03f41764c8b8b5214542c74c898b46025c1454c87854e1782641c07b00fe1684116828c98ff01ec03f82bf18fb087c1434b91972201a2524c08100f6009400c8a4907e11a3631a868c98f3020403e84b9095928ee25e8a3a8d771aec63ac707088d31ce2cc865e98df13141fa4c4b8b4e199a61ec4b318951f1618f8c3d0f8a0c5c3d64a3b8b3631523e2c2bf18c201ec03f828b050e16843e283170fcd1f1610683170f8a31bc3bd87410fc628ec3ed47c58c521f12637c6450ade15d440c4c6d84460a1a630c07b00fe0b1c5f54c5d8cba0a2a620c07b00fa310262dc4bb090e210262bc3371c193156040807b07e93146289852a9897020403e84d90959311605a80b3010219441a88008988312fc0ee818e987f0eec2c74449885611223b7c07b0042006403e876f031530f618b87ea984f19740c74beb8b3a0a2a51fc65d05ef01fc03d8a3e840b0bdc102864497bb020403e8b4f886a13a42584a3f857e0a2a51dc5130ade14aa408c21f05191e1631487848f67081417b478585ee191c102c2050f091e3626f85068f13020403e8773886a12ba3b8c07b00fa12fc0eb818e8413014404e4207840e082430c476180ee17f233ac05f03e619d23adc3d31df612dc416473b80f2100c352473383523a4237bc1f3041d05060a0812489a313d426846b3836a05ca315c62b0ccd1a8606581af017d19de25e83e50cbd17e606581b1017d162e0d7829506ae0d1a2a2c5730ade2c1227bc5690ada159457e44418f1a1de2202c56f0a5e0f767098644878f12fc24383c5885a2faa1d6c6290c850db61ee83db1a710d965f9859086c71784344878085e734f40a08d28830f1044336401788c60dcc33685550745002e1aa82ef0c16002c00b41698bba055e2c6877081e3125c1e140d380a6044a01cc55b0491005e0d783470ee602bc0f6400b8c16185c1aa81af05de05740b0815702a211bc2078c450fee0d8c0ba80170106034c72880f10016341c6758d031a1600e42c683dd18a20a7c68081f706da) (ReplayFast.packedGroup 6 0x22447c88f111a120c568488f88fa11d444746478c4a191a347c6250d1d3df602f8002888f17c42234f7982122d927b0d0031ec12cfe19b8a18914f3df44538fa7167d2d9664682ed05b600b25a0c63f08720b8430c4b158986380c01680fb08b12bde58a8af71681291604b8c6e946f291451b4473969629ac543847315392d2e7bc847908ea298258acb15169611cc5b24af788f211d457b500b83ae142a804c3371415037e06f80e10c31401e05880bb03d90586261845902c2064a802c1af0699400e0d8818c976313145d85001897212a27ffc1ed03153ff64cd8993083226527fdc08b031d3fe60e680bf0116336a7fbc33713053fd64e38419136d3fce111828c8f271e4c6844ff1897e197a1e5c3cb1c5d3fbe1fa83cb83de0f2c71c4fed890a26aa42ecfed08f211f442e4fed929e121442f4fd780423f5a7f5c63b0abd3fa62898c9a94b318943148a589fcf15942b789f69fcb09a41dc85949fc702bc056834e9f973f2c5014fe18a26163a7efc56716f5312e52886428f2318943bd87911896190a7eec62907b93f6e2d58363192d3f461bf8fd09fb3137c65d4fd78032044c7b34fd58b0e193a7e9c1d70efd3f461be8aca9f9f0dfc1be8abe984b12fc612866c9f9b130c22c4cc9890621a224fc58f1992127a7e5c57113713f2631d86191b2714746c94fc7870611727e2c5a70cd9399e3128e668d0f1a1c2954fc3842a08940164b258b360fe2382c5bf0bc91a76382869c8d0f1b7434346758cea07cc5924fc189de19b27dfc22505d93eee7dd86489f7b190c7ddce1318a13ee62d2865e9f6f0dfc1be8ac88feb1fd439f4fb5812636327d9c489108125f6029897c9f630834176452d86ee14b2333c6671f5f144c2c84fad9d2616a44fd4fab9992163a7d4c0ef08993cbe1bf8f2e9c1706340c7804d0225191e70586469f4f120456d4fa58772322a318c5a7098e18c2396c72b0e5a1b8438186450bde16427d1c29d1b5d3e8621b8edc9f3f102c351453b844e14ea7cec3b906ee0fba7cdc10504620bb27ccc41d08322b627c3cf871f2f01440c84f958776322a60fc161183d3e4e20d8af08ccb16ac31686649f23102c1e94f8f8a2e14ea7c6c5991dd93e2e2cc853e9f130de46c14f87831a0644061809c8eab04b43aa4f85803a00ac1c94f838096099a7c0c583045214fa7becf7d114d3dfe23a847908fa223a1b2c3650c8938ee262859f012638ea7bec47708f62bd25a0cb4108fe2b72522ca4508e628b27bdc5ab1c193de67bc8a7c9c1338244dc89e708e6274a704cf7b1c1211fc4d54f7b935e11e44e54f7988fe2972519ca3308f2288a453c8a7112e11cc4504a518c4a18a43138a509eef146c10b853c9eeb11fc4344f73883a107c4d44f718a2a16a42c84f5389863d4a7b7c25506b53db60d7818c936715d44d94f6b93fa15d44da4f69815602cc0f6876e9ecf01f403d81909ecb146c1054f6383da063a7b0c18d0322030c0f64c738c3a31ca7afc36907a53d762d58d089eb7107420c8b0a9e5304047944f598c7a091c28b857b0abd3d5e28d851719c93d561b1871e9ea710b424484569ea30da41e84f4f8c7a3d3628f86189dd71d4c3708eea9e97060422e4d73820235ca5b7c47116dd3d263be86469e8f384c3214f458a36085c29c4f438b32145c2bc85369e7f18ec30c4f3d881a17aa79dc05700a61172777c5991ddd3ce62cd8f0c9e6f15f42f54c118b3a30421eec3dd19553cc62d387749e5f32ac63acc750e8d39c62628e709e5307540c94f1f86fe0df45634f1d86d23a0a78cc37f03853c5e25e8504985f14fc29c838d185d39d673a85ec9e2b160c2f64f139e7217b2786c2cd0bd10f5e16783d6995b15cc6564ef59dea24b2318c6310cd93bae3138eea83c307842834f098b061792625c56118961792369c6d3041d3c1e30484aa9e030e4c29e4ef9809e026a77bc2c31dc13bce2b989929de32ee41474eef86ea0da42c185369ddb145c2bc85389dd715943224ee7858617b2771c36f08120f4a770c22305113b7632886370c31393605780b11c993b5e15f8267063a01ba769c56f0ae626da767c56f0ae623f239cc4fd0e72190a60dc4c10716306a766c027005209d405e8efa9d93077466d4ec7836a0d32356c6ab0d5a198c1214ec58052007c0894ec38856025c601c4751806192275fc61d1c293af60138e7c9d7710dc0164eb785860a3a75ac3751df5300e262877b04f6300a755c3770fed352628a86271a91393613a802b1df536a63138da919151e4e72687929d4f11d423c8af0996b15a465a4af388ea11e45794ea58aea190a751c9e3083e26d2750c77b0c893a763bd86489d332ac42d78aa89d2b16ac2d98b049d2716ac2d989f69d1f10e430c4e8d866a359a744c1c30ef53a0e02b839684bb09742f64e81881a17a2345c68b089939fe162828e9ce702e40f64e678882191a72cc2bf051d367e6cf8b0a9c8b381c7224e538af614e23cac5ab1d05199e38187950ccd393e117853c9c9b1b8438f4e458b5e18aa71ec1ab017d38ee1c683f89c6f160c29c4c1580ba3052718c47308ea2bfa715c77b0c85388605780ad04ea009c0b94e1f85820a3a668c5ab18ad312666884f509f631224c8c6250c522642668cc4709f23342704c47308ea26e266dc4bf19b5005e2338016908f18b442341c5833a))) (q (q (ReplayFast.packedGroup 6 0x14e2844c4c10712115a843c5bf0af23a9e2cc85e48827104c75350858c6e13c4338504f98ce2f2267dc61f0ca633ea684c4c91a113b46261904e808b01147685083a05e0da40044c31885a30c23fac42b0a260dfc29483bb0fe9420665684791e8d41fe62d84bb090e1af602a84568b2316ac2c8420f8dae1af4107507d8b3e14fa83dc4c308b941e632d818ca0ef2abc19b8a12a0eb172c2e784130ce141ce14e8274a0e339fc338506f86f614a2836c03500cd41ae15185d0a0d3187c41b5067804e0432832c025072905ae06a816a98cf319c154506382e6418600d8029072920fe015802905c60daa08fc199107e047a82fc54119d1394e02381128da3031c0f645778a8633a436f86d10aed259e1b48f9092c7145c72949618b3a0a22430c4b309b212aa34ac69500d1108e1fe842290bf2584430847510bd218e4b1896708ee218a4b0c48308fa258282ec5af0ad2315a520c3371481413e70184568dbb06a41ff8e968a57144c36e8703209e14aa81cc5ab20720d6c1538f54a0b70b1c1ad4cf78ca633da82cc0571e01415e274900ea0ab06ac0b9424d80b60932829c5531c3141460d380d09b3312d46cc4bf189862fc23bec47f0efa39ba7a4c4751e91321e3448c8690731d043a88839209f3ebc10682690511411e2ce82c70bcd40f604d828ea07716846b8853ca053081c13a4d75826e35d27c0c6331f0117062be85c09763025c5d84c738ca231ca3efc59f0fbd4066259903c9dfb16848234d0780be341a1f9c05d1df90fc61f9865d07e13ffe36d869700ca00141314cff80ea33fa024c0491cd10ad616282b5017d39962598e649ffb015472b810e9f0312343274f638afe193a78ac6350b9219ba789c48f0f193c2602a83929ddf13942844eed83c639fa71bc5991c6d30862e18c209d7f0f342544ea7852e17e273fc341067e02fa73cc33f0cde0a5c7a04e6589b2142266bc4bb19ad35ce78985e4967b3a9c56b847f167911062208c96995f13247324bd5811639fa1fbc0af016217420e6c0b901761742051c5990b06028c11385390c2a14647cd82ed01f23d5a0b0c07d00f63d8a051c5990b06058426280a3147617b41678e750bca10440e6900d017d028e0b0838d098a16642c18f4501460e2440385370c26117407d802d025301ec04083f681470584262859901463d0c094479780fa02042574129900a0fba051c0a302c21be41c685990b063d141c287970a2e181c309812909260c941a5c12f06951e5e051879702c216642c18f45071a1be41c281290042187465783248f2f16642c18f4502c20e3437c80a3070a04a4249861d0f2e18ec5ea843900423944237902900121864801832498f3092c18447978b32160c7a28161071a1be405183850252124c3cb8bd5825e0c923cbc0210c3a0c948018e79203104a6016904100fa01ec05580b31ffd028e0b084c50b06166405183891ae5028e0b0838d098a16642c18f450f2e14dc309860d0c2a14645ea8129005a38fc03e80810166028c63c4bd58f2e058426285991ca20fba094c0f502e204a23cbc1610f2e18342cc8ebe8f2f05842cc84c518aa1e5a2e0c2bb0b8217aa3cbc161071a16642c18f45070a00b407a84c51dda10f40b88bd50f2e0642776c1610b32160c29c86f90c3a3bb418984c50692002432f4eed8b060954777438d8b320e347c046f98b06166437c41618b32160c77381609da3030404e48078a320e1c29b44e78972139a0b0c5990b0617b42cc816104aa3bb2105ced1001105862cc858302c2095429f416182c240ec784838707460e3c1c382bb059a02dc05d9003069a082c1c3838f016e400c71f863f025e1ffe12783088417146c10b823f0415058612a81608413201c2b687fe82c30b3c1668f090b06166429f85390412184c192810102c13c262cc8f150b323c242c182cd0a6e183430e8ff11ff941360ee8bbca003166478a44e7a00212bc27381b7017d1ede30e87b70a713c26784822914713c262cc85831dda14e428c8ce3146f16647844a33946628da7bcc38f1ef1412e21784331cf941262618f6702023da2823c51b043614e2739c0af1ce541160d58e7ca087064c0c780dd01a5410602a8112a07f119c5cb4db98a3636e2094c12901d9404680885e8856f0a3414782b704e940f626a882c9e573cac341501b88621172747c63b1d1d3af60d7901b03d936e62cc8db884df3af41374f63815602cc7b14f0181023c0279ec0ff03a6064a777ceef1e7a3bea657c653200632ba81dc29104e132be21a8caea0730cd4706427383f609ca81bc1b301c604ca81ac1b51cf93b060c7819300fa3b0406e8f2500aa0024780c369005937261e8851906d214f26dcc01d00563c026c2c2c7051d1ad66e48d1d1b0a1ad46dc5033858e0a241ad9031853609d2760c02b004e194c73e8ec1017640be7888008946728cc23f9022a05b0a8c2ea502b881e0e8a0b6c16d031a06b40765029837a13cc05e834ca04f3e44257502582de12aa740ce810d45408e50f8a2308ea28b23d9c6250f6639aa810c63d2006186280fc36719c940761b39014a03702bc056834ca03318fc74750178a72185428c851b05da03e4016501585b60b740164f79870e3de2801c2df2005404e05d83a2a02302bc05885d4a01f10d4800500d89c21422801c2e100593e9e2f38e779cee) (ReplayFast.packedGroup 6 0x121423f889c903f11f42418b3a9033167416189d28fd70cdc50847e788ce118430c47bf925e0cdc4a547b9967e2aea3dac85f10c51ec609887af8c7e11ba3d1c4b920491e861f083db1a751e6641984228e6f138c5ab442387b6108a327cc7f0519179e02890a8846718cc327420984661e643d087a30ac208242df8ea6846708cc18c87a10f321cdc32080a30bce22d23d3c42d1e7d082610487368f471f143cc8c6106161eb23d0c7370f4215cc3d187b08f3b04243ce47a3a15e1e623d0c7db0f3220443da47998f321e9c7f987370aea1ec23cec4c31ecd1e663cc87370ae615d441e47998e6e207c2b788188bcf0b0c636423384661e742f34233846601ec03e87a103161e8c64187988f431e8c3ce87a10f4f1f9c64187be8f431e8c119873700f6008400c807d0ac215d42b487a1021e044c6138c830f4e351c3dc47a7844e1e8a3d0c7cb02121e82094c59f02511e8e3ce87370f4615bc3d3879d0f5e08cc03d807d0fd51e8e3ce87af046601ec03e87a30fd7309c67887ea8f5f427c3cec7af04661dbc3ce87af90220c5c3d7481180f601fc2ce881099e301ec03f8810901b089c7c6476b80f601f43b5412989820e240944233901a08cc2f34a91897e392a2f3c7370fce15d43e54233901a02cc055823303da31843d64233a14e203411985e718fe1ebc03d807f152131fe00c802319e108ce2f3880d0032008c63f8beb046531fe853807b00fe0a1c3d745e7901a008400c856118fe077408687c51c360b342cc8a3b016e02d401280190bce17546bb8f429c37166430e86511c36329263fc0b3015607942cc84bf0c3a392c2cc861d016602ac0f284bf016e02d4012834d205e197a406cc7f101a42bc3d7480d98fe3eac39b88030ade20327d5cc7f19061eba63fc30b0f891fae39b87bf0ade1ed239bc73718fe1cdc3f54cf1858608ca3cfc3bb1f56126a39bd0b301561e7c00c80b3063e158419181ed00f601f40c580210e6e1224678464f8912193a3cfc31f0f3d42ce2b08f81216542de16185e6a16b168c70a50b3901e31043d450b1816a02cc1a34c7f8f8231fc40750af85862fae03d807f17d53fce2d0807b00fe3fca636c07b00fe31b2856c0b501661f141a345279a5e149c69c50a7861e1f1284fc7db0fce15c43e54fed886a12c2617c59f185d17ce015802905c514b621485f30a5a41ea7f3c59f0a6d3d3612382c30b3a15f413383131e8f19f41474d7189820e246b887de9db3194431a8f4c9d673d1c6554e758ae64202356c0970b460b1c6448e15037e3b6405c80bd053a13cc82382650d5921160ea81011089393e1e684d709511c3e2d0870e9b7b16841c78e4e97c30a34062809a93a7087c144490389d2202a3c3c37f19551d8e1dc8fe08d37031c79640678752019a349cfe713d615a44f7450789de061a222c3550e510ce676f855e8083010419c909f0c4211e423e88688673010430d861f0c4221b47f689d283bf31a45ef8763190103460ee850680db3acc29440679982015c8544041808201b485480411cea019c13283a51981019e0208e7500ce099466040678c3e188419c40419cea187c310890301a20ecc22281351206077c02080d10766019c3488ee50c3a186c30f86210b12094c12d83390a8231dc6748c5e888b330419cc4451355034630f861d07220f6423880410cb6186c32c86212152007400c805100ae0fd440280d10a1a3822068c313026a39d423885fb0c02054423783b300ce1a44349869b1d3e3b942a386cb0f0e301463480d10a9a09840538c6b067231623c3cbe1049e154c01c878719512f862ff85fb17c2099c209855e97c315042a682610f0e33a463847879b821e1c5f0490392062ea422281df1cea2edc13083a50c3a186c5db85890a9a2eec5d1861f0bba2b62481c9031732077c30e861b1cea2edc2c485410c3e0e441ec8253173a07cc13186d70a8e37045c380510dcd240e73a825b176d010630e861f005e00cc02086e717510aee0fd905883bf0c748508e7503be11c432d85fb0c02429c4818dbd039e02fc15d846f02a2141a0e7c65b039e429627085069b7b196c26e8504920701f403f8dbd186a32541978cb68577428426390a716a239d4238861b0c420aec2d390a511a6188448184791325240e30f879312050aee15d86590bd1429e1898471214242b485380b5068d42b632d81cf037a141a853d0a103be0d246108774a14713bc5ab4dbd804a02dc6de41df88e2428432d81de9ceb39d4850c6210c36187c7044e758762428c85084710ac2196c2868e7503ae1e82851d0a7214211c42b0861f2136428c4478e758cb619642828e750a1a17b426e85f8a147187430f84792145429e1d890a6a157012c37350a98c3a187c37350a78c3618844dc50a18c36188485090a71371429632d90a4a14f428430e861b0c4227c430d86210ae2280a850c61d0c3e429c85085730aea2d0a853c61d0c4211e44d886211da542960eb850ca14712142b9889ea143187430f8ad30ade2b6284fc61b0c4221dc23d89b8a13b17ec30081b1035a11ba84dc0ef0cb618847b3879ca133104c2f241df83be143231ec63d0611127e1dd849e86cb14542d4856906c9425e1ed8c8aa12b220418b886ea1270a9c29543058c3e0c12848cd970951423e0e18e2a92f700744bd508d8b420a3a845c2230b42)) (q (ReplayFast.packedGroup 6 0x104469f84b11a76350c0d184970b1a25ac18b89d886e3038c695802704ea0c061978d32847b3bec1e984b7095508ee13a8d32838f039407184071caa34fa0e2c30301ce03940138bc1177e09240ddc5570aba18620cac02704e905e61278d30828f06a40bc83011a6d04ae2a182630dbe1b2c36a823a824b057c69684110332017c08f854107462014231835d06ce34ec69f8d390e760db413287090702350208fc19903e6098c36d8ea90d8a118c69f83ff155613e403c8d3b1ca2125426640d99aee03641b78d3b06ce34e41ae83f10f420ff41d3888b02c60e9c2b0815f1a5a34f427d8ac108421c6438583811a5e095c69a85df1592149c28640d982be34b4815846308da34f469480d91a62156c2a98d431a8210040cc805d09f617641d88d0b084d036608f815f1a5a40ac2a0846d1a52066406c8d3711b633fc69984171a55047e0af8d2d08da34a40cc902b0a82027c2008d4301b234dc33582a314aa049206cc2f10249027e0ca81471a62027c0958ce102be34b40e28d3f037606f40db8d291a6e34ac06c82f100ea071c1f98415023d071e0e28d3f037634a40958ce102be34b409f8ea6838b04ac67081471a62065405d80ad07fe071409a8f2d00de34bc00f83a30a822cfc68241c5825633840af8d2d09f20ffc0a38d3100be06540e28d29036634ac03a8b770d86071a0e2c3ff025633840af8d2d028e34c40e281b51a6e0bc42a78541100a34ec03c8c14838b34ac1ff8cfe8257027c0a38d3101760ecc1d483b51a7a34e46a08e1908c615042a684691a7e350c69487610b7a08f467f8d37036a34aa04fc09f07fe34fc75381471a62027c1ff8d3f037a34dc0dd8d2905e206c469681b701b213ec09f811e813f04ac04f8d2d06e2338437f8d37037206d40de8d2901b234fc6d08d07038a34f2683c37119c2058c1b88ce102562cfc0a38d31032a02b46834da1967e051c6988195015a04d4683cf2d1a0a34ba37fc12b167e027c69681471a62017c0ca8b770d86153c69481bb1a7e13e40e384690dfd153e0a38d31167e06542a74b3f828e34c403a8d2b036606d4694823d1a6d0dc604f8d2d028e34c41b880750002003469581b3036a34a469b813d1b422eaa1b8c12b028e34c40ca8f26813f04ac0a38d31032a027c0d58ce11a5601d4793412b8a822cfc670815f1a5a051c69880bb015a0e8c402801f06ce0dc469d83f100de01e41b68135025634a46838d37036a06f469584b11a7e125c55f4b3f8a82065405d83a3100a0d9c69d8d3900f200dc126489d9a7615044024761880e100c3afcd431a760dbc6c8475d900a34ea0a3c195028e34b40af81ab036233846958d3f00ea094c1258d411a5e00d43ae4147828e176a293c65d0bd9051e293813d0ebe051a293c2510a4d1d761da83ff04991bfe69e814719c206540af8d2d027e34a40d9825104be34ac6988f031a6916f62de81479a7a0bcc0a381ad1a5916f63ae87611a5a06b40d581af1a5234ac69b85bd0dfe34c23b0c13d0ebf11a4694475d880e1b2469f81bb05e51bae0a384691a791b26203869b88c634fa2edc25119c116f61288ce10b7a01d469581ab1a5a04f429345bd99c20654293813d1a5a094c12581b11a8234bc69f8035080e0ed41264577849e34d2293c24f1a6a132e67084998496413c69742998bb60ac211dc3fb081e10242de8d3f1a760ed444e84cb084d0846065849882bf094404fc09f02be34c41328d410412031c20882991a66084405f81af035634dc1978d2a8423057c69882651a820a5c69a85df04b207dc69c8d2f0a4e010c15686eb0421057e0af809f82ba012c04f415f84ca35046988d431a7215dc0af8d3d0756096411d415f9a8615dc69c82651a8234c40af83a70475057e0af869a8aef09946a085db18d908ee69785270aed049611d81248d7f2e5c1d145b9875e10961d183671a710a6620880c700fe326414e8d37017e12640d58d291a560bc43a786bf1d5235b470d42939a8617742008541017a1094694805d034a08f469882991a661d8436485b90b7a16343318d3b1a7e39442318292847b069402e82f1094e3a441988bd1002208f2253c00d001e1d72212c39f0ebd0a4e1cf8b3f1a8611b46948f910a82129c69582931a6a34f403b83d908490a4e14982951a6234dc0fb82f11d6110960cf805d0bba2604212848119fd3ac611e8eb10e9d26062ee8980967f10046a141419a52069c69f819f1a5615040fb8d3d028234dc1518d43167e34ec2c68efe828302bc0d282f1047a1b6c7238125028204d40378ce09f57150469e804b00ae338469782f3076641b43488ee51f5634cc14c8ce91a613eae69785411f56091469843079a520c1c69b4fab83ea098a7bfc3ff111d1ca61a987289c9b04cc694432d87fe0cb220bc40f037a05d420b8d3b094e393220bc4171d4f118c69e441780ba04fc20b4e1b84b234ba685c7190e2e3c146854d7784ca350263fc011046d31b612f8d349887177c21348db80ee236a5abcd33181e34aa59fc4a71ca128362ed84cf001e283259dc88f1a51229e000800f1721227603c83fd1e4d068669482f31d0d05e60ca889d1a5a05e40a880e31a56068469b835518861dfa44ec19d111f11b469f475f88020e8c23684690a8234fc69e8663035216f426886c50ebd218e0458192907b229c419c88f1efe) (q (ReplayFast.packedGroup 6 0x12467083b308da34fc2348d3d0092338469a80371a62001438c83ff09ea1084213821118860db42ee875f1a8100de00a8049007219ec0664015806e005420781211a7d00560248ce101c634c404f81251a6e05d469980150a8221247728691014211a469e823b0f1d02860248ce101c634c404f81251a6e05d469980150a8221247728691126634e401b8d29033e069c6958d3f00fa118c05f8fab028100560928d37006e01246708015014234a40d38d3f08c634f470c81a2814302840718d31002a0124670846908da34f469f83b309ea20140028d3b0e321084108836c824b049401bc0a101c634c40248ce1027e34e401b83a9049a229c03c889c827f0d9c09f8d3300fe005404f8147074605d405f8d37053a0a4a0a3c04919c2016c00a84091a76103c69f873b0dd210441558d42827f028400a80e31a620124670805b00ee236c7488541109a24cc69c836719c61bc46a14125834a06a459d40a187fe34fc0718d31009233847bf80a1034234dc20083fd1a8634ec0408a5682370bbc01c809f026a046c72640e384a600540248ce11a820ed409280e31a5d049601a8c6700d1038e0fc804919c2049405e80b50072038c5e28d3900ae04ae1b3802c824b0054153809f04a6350410480bf0742055a090c147034e34a208fc03707521e6200acd35024205e400a8209013e150c08f8d4281d707cc01a8b90802b04946a182090092338404f813f1a6204ac52180bf1a660a5403b88491a6e1b6c5e88ee50d8a1a440a58bcf01d634a417981a505e21b2400a414b809233841db8d3d08c61b243998d3e827f04fc104809f07423b7a09fc179024a350c04f812b148634cc4248ee50d22012467085b9009233840e280688257012467085d9025607dc699827703e634ba092c209013e047e14b814a81b30d9c1b78d391a760e9c211404998da03641328d410bbe057c69680491a520ac437986cb08d234f41d8873d111d0126100815f1a5a06641328d41009234f40508a0d04b2350c0928d2e81430ffc34d40498092057c696819900be09946a085df07620cb40e38d3e8093057c696819900be09946a080a1009234f41d8813f1a16310a024c0791a7610241b7815f1a5a09946a0820900722f045df88051c9211842a08049023d08060af8d2d09f634f427c869a82af34d42ef84110812350c69d829903f2080469781571a650a662048d3b081e34fc2088d430072092418085db076a0a62180c1a703520c1a14cc05b00f20fec4c0824d06da00bc1b38e3e848b093c2318039013e34d424c81350b6a0bca11dc471007204d479082f2800b00e404f884d17a22f3c002813505e60bbc099421186ce310c2138d410bba36446a141a39a7200dc1d9823b0f321d720d0cd29034a0682091c3671b2104861308d4081d700e404f846d1a7e16dc19784951cfa34aa071c09f0d321a1410480bf1dbe0a8469a82991a85033e7438d308073038c694805d17822efc0d18039019e34c42ad85531a8635040758d2b00ea067c2fe8685049e0a6469a40eb81d203ac0dd40cf824233840d1854102460bbc0718d2900522f045df82f1019e34dc0d38199033e046c69f8d2d1a56103c1aa80e901d6303c69988491dca1a445e78e4308c608446a040cf81c634a409182f11a6e048467081a30a82033c12283551a5a04f43fd8ffe848b068c01c854101c634a409182f11a6e0914177809f068d091614d88db1a65048606c81a30072038c694815f1a5a06642a08bc1177e097c12c82651a6a34bc6a08d05141a01d46a18d2b0ab215547304039824200e206cc2511a6100e601c8ce101b20ffc69f4121807233840af8d2d034615040718d29027e34f412882591a62047e08f8d2e8073048c17780e31a52009c04f812105e604f43648d2d1a8600e469882f11a6e0a8c6274121848a029c0d1854101c634a40678bcf0242391c7ff8d310ab6154c6a18d410d920842122c0cf014e038c4158d28834700a40d183a28477175c2ee85d31a85068e09182ef01c634a4067801b004e02f405883fb081e10241248d3f1a7634c40d3807905e234dc61d813500de1dfc670813d1a59048e0718d29019e048c1fd840f081234fc69d81a700f20cc2091c0e31a52068c69f84631a7a071c0918ce0838f057c06c813f1a59048e0d18d3f08c634f407181231c8e0bcc1d98697179d068e01483a30a8210e40718d29019e2f045df81a707fe0cc403a84a71a5634c407481ba832b414c6a0400580d2001411b412381c634a4067846305e6048a00ac8a70029039e178823681c7038c695819501ce350c151829d060234da073c0e71a62065405e8029048a0e8a073c1a3032a02f40718d2b00ea00a42368d3f080e039c67089791a0a386a073c1a301c634ac03a8195017a039c072802917822efc0e38e431a8211a4108c3b71a79071e793824d0a82071601b84248347038c0d18d2a832b038c69581950347068c4474195804206540e38d2d06e2350c1088d350bba10040e28d3101c634ac03a84ce838f0dc46a181c701c634ac0cb8381038a34c401388db04750e060ca802912f10dc604f83711a6e0e040978350870306541b88d37038a34c402f80e31a5601d407380290cc219ac69f81a3047a34ec201849716ee1b142694195838a34c40ca8d3307f60dc469b80e31a56039c04f840f0812) (ReplayFast.packedGroup 6 0x187c260819d0842233c3568a008643051c4f1847f09020c844ff44218ca2359449344178ac215b438289f486430c84439441593fa3a8c0a3c8cf084212fc0a3842313fd051e20b814708290d8e1b18644828f051c7b58496893312fc72f4497882e131c3f18d67066a268446781dd06b6249c24b84e10569125e26e8416892b00344fa40d1897e0342222c4791f11109e25d8756882f105c4e284bd0a12233c210c1dd1341105e0a389fd083626d21e1c1b51d95051e4d088cf028e1f821b8c4bd0a11051e4da814708e211144ff84790786273a0a3c42106e217942b0844513fe105c3bd87410b0615f44f689b513ea144464d89c50a520ddc1be8b93139e102c0a34371888a27fc26385a7092a0dc423884df084d125625f88ce884f1a3c50043718b4e11144ff8421098e1f8c28683710ac2137c3c98a0087871f8c21084bb0a1a0dc42b0861f088a27fc26f84dd085a280422b871f13fe131c3bc8e071cda0cd4841865e828f12ec22289ff0842131c3f181470bca17b41b885a70a1a11c44da8427140235cc1e1857313da0e247a1414788421f8c25d84d5085a316c2438fef06da14341c18e8b1b22051a222c5871f01109e26c84e5184203147f744258a22159c2a44423891a1432210c59d124d105e64b841589be28021fec5a1057e3b821f9c3f316f616cc5bf43f38b5616bc5bc43b796fa2e142d48b8280e701cc02d8d1a807707cc01d820e870313ac3d140e581ca0b8a1b8d0990bd90db626084568663114c122432f885e121c26a9019174e0da45da8744865b145c79f4307819607b2180c5f3172d0bce2cc853885770a7c12442b19c8a1cfa155c42d1082115c14cc05506ce0e5214ac2d70ed909f6151866b037a3abc13e42939f6e2b641bd8b1c84fb0a8c0de8820833704f40cd42779cfe4214610426d8c6a138c126c5c70cd9038e20580e282ef05cc0bb81b70951091602a8ec5072d08ee00e8027021d08de013802b1f0a30bc1cb422b93520dfc4d54211820a03e46c9420180aa1ada069c2eb01a507e61fc84b71df60fc20fbc5ab1f5d07c62d88670838f053435790850265071619b8a6c81e3100c07841a9831e01340c641a3815602cc0f540e181c23aea0d0c4dd0a1506762ce8cfa832b42443b9417f981608b401c4179845a2d920bac0c30297013404d4003800615ac0a585730ada2d9a0a5c56b02962dc20afc4db0f45055e2fd86051c4d052e291856b1fbd051e26084870a1a14142f481b1059105062ce82211d6d04fe2ce82c70bd9049e80a82ec824b0dfc29441218716362a08dc5a3051d038e1b48efa81b30cf45a840cf8052007c08640a7836e39f2050c42d2111027e245884080d70b7407c87a480931944799834c8073168429e40158bf635ea008c22b02160bb2007c5a3148900362d0822312c5002e1f38f50800b21ec19b8888800713dc2a28d9b16210006002804919c20004005800d07fe10040018d3f1a8634c423181a1088a34da006c049001a033400a400d8016000405380051a5200540248ce1019610046968d4307fe000c09e8d3f1a621ca47438d368017000417780031a620ffc69f80a7000a34a40248ce11d5a118c1794003809233841ff82451a7d00060008d31001a00146948015015e0124670809f000604f469682ff189d000e0008d310016000c69a80490995002e03b8b811a6500060248ce1000234bc0058011209e34d2005c0051a52000469781f300161a447728237001a0124670805b027a046c69686a506aa003a005c0011a5e07cc0248ce1006a00340028d29002a02c45e08bbf00ca01a4179813d1a5a24cc1da8d391a8202841b38e1908c21504721874b0016129a000c04919c200e4000806b0d2224cc69c80cf1d52036403b80791a660aec69d40d9809233840028d2905e62aac34d40cf802a0014694804919c2000409e8d2d00d61a444998d3900ae033c38b80cb1a6a098c11b85410236096c6a08a0d0bbe03646718d42819f012467089331a720054055803903e204aa035c00d009233840028d29000204f4696835500b600e45e08bbf1dca003c352811b033e08dc3588d2b03e234cc359826d02fe09f432f400f80ee01d40078d331a5635e411b4001802234d4633804919c20194067800100d502860028d29034e34fc02480a119c1033e0028d29034e34fc0248ce1179e02861d98ea680d7001469480491efa3382008c00d000a34a400a804919c2032c69681991d5a0bbc1a9800300ee01d45ab4003800a34a400a80cb1a5a06640248ce100b6000a006c0051a5200540248ce11a6e06940068d35019634b409e80cf0aee00360248ce100b600146948d37034a00347488bd11e0a01ac69882f101ce0044093406b800a34a469b81a50092338402d800d0d4a1a440508d3900d600bc01a8d2f03f200540558039025501ae0028d291a6e06940248ce100b600343528691014201ac69c400d9a6e0014694803900ee01e40078d331a76003469781fb20b234e405086911dca039c1258d30801b00340028d291a6e038c69882f11ada1b6c723812681c70124670800104a635042ef83b50d2901ae0248ce1002a02c40358068814301244998ce080d70ed40ca403788c63282002c0150092338400280cb1a5a1bac00a8005019634b40248ce108d211b469e8d3f033a01aa002c4691a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c1dd879f1fc2131c3a98ca5145a0b5c317872489a3144c215837f1956133439f86230c7219fc16b8a2c80db01b42b08565160613442d3904712a913461dd837f1fc21d4c390831d1b0611f4449406d885613441bf8b030a22189c036849705ae2bc406c8a28875b2b845698aff08562bec1dd858f15f216fc65d8db10c62131c512849b0e561b841d68561208e254a2c7c42b15fe1454313858f0b4e36c43188a25052a1dec4a986430ac2411a2c7c3bb0f3e163c2638753194a1c9416b8a248e07297c0688a6314ba1c0c65d84c714ce1fd42b087050b3a24da381c37f14d6299c53287610aca11cc79886cd87761c52318ce310eea2bb2268c6370999127e1dd837f0856127c2b08d6308e2360c391871d0e061c9c7f08631093503464ff80d0893f0dfc1dd87f50c621c52068c0d1157e2b2c5648ac7157a2b0c21585130ade296c4d4830b143a18a414a8ea083530b5c6a440d181a22b3c56b8ad915a62b6c1dd84d115aa297428988f10d9a169c0d4849e8d9b2b643ba86c0893f127c7cc84c70fc22b420d4c81514ba26ac31088f1129e059c0d486c1883a2b42268cad91dd6322a068c0d1089629a2266c3bb06fe1332225c317136d03461c880d10652112c40b8ae90ade297c4d688f306162884314849715be127626f813a88970e4406883290896127418b86c2893b0dfc31a849d077613363fa89770e29127631a881d161a255c0a388fb0c420c2c5148629092e2bc413681a91cf23fe405681b720e1112e1bf8a6714d60eec2b787150fea169c2638cb88653298c18b89b08353194413684bf0cbe077442a81a9184e39fc600835a827718d465c826d0ce20a8c66640d18006162424e837f01a22b9c5858b11160a0eec3b087151e622bca068c37f01a22ba46628ae281a30dfc225842b02762c0c58387f51e5e11d4263847115de034447c413b88560dfc3308863065236ec09d81b31b4d112e5328a5f14ce0eec225449d95c22bec57f8afd15f210ac1dd8da9099a11c4718847d098e2bb4448900b11ed112e2d4871482771d1c383873f0e4e10ac6c1849d0896069c09d86c10d9a1342500cf191d3927fe18f832b8636264a194c51119f21cfc19583290cfe37a4313862f067a28b24fec4c70fc127d656d8fd115fd27b626c850493c7136433649d986fe29724e7c4e908dd2716822819287070e0c1b649b5804e41124c0c22d051d25e626380d092ef131c7e2496b82122fdc30b907a92c304245fb861708b1243648682ec924f12ec725490d8c2e2da2476c10920f5206e25a881a86c715a41b148bb8b420c12453c21f17ed0d8e31385a906c5227604b811a911f1674604487389761412431c5110ac614a242ac1d91ff5213602a8f9690930edc6f9484385361a62418c4c308bd20ae2d483da904337cc6f6858d1bb91fee1a2908484ef09dc73f8dae8fd719642f245d98bb2177c6f247e397020a223d8c07d1c791e9e32d85048f47116432b81ba8f430e5c1c987998b3e351a3c7ce0308b9116e07b845a8f17194c30c843d087600b2364c6130d911bb628681b10a09133628a85a90f3d0d96313836485530bc415484cd0dd91dfe2ec85dd1a2101ce09c80728ee701fc6da43db87b6163a3b0c5650c4e3aca3afccb517e63dc23aed02b1c591d5e4bb897f0ac625ba209c66f082619c20c5c18b032612e481a43f38066050c03243b787e60eda3a5c617086210cc7e18bf68e7b182c30a855e8e77088c01c47338ace14448374729881a0f4a38cc3431e291c5e2bf8232855b370478582ac813f10b404f848b01ee0d9c22b470b835e4212384c01920c91bfe16190008de713843d846f180f60a1a076c12f01d91bae02b878a8dd3084c110802c8dbf23b419b88d68db710b441846d5921a1b2e2b889128d9303b46c946c59bb63bfc6ee46c39da63f2a359cbad1cba05ca356c43509d2215431b8bb508dd039e0f9803b01cd1a9621a84e910aa18dc3388edd036a2eb234dc7eb154d1a6630586030c22185c814468f8ade15d447b46858c2a182c3088617040e2e04839855e8cf7365c82a850a82ef05dc25745fd8c3e22ea2fbc41f08362c8207bc0f7020600b22edc587216d071e06d81c68ba7187c3d345bd8f3a41220abc4bd02ad16e62d18cf68b6f13047e345b58966393a0e7c48f039d16c616389608b5f00c4034413b827641422bbc59d1b0915ae25e8cde8abb12d42fb4175830a05d22acc6372145153e216907e836706cc74d45458ca210443298e5120d600222a1c59d2065139e21a84e6856f167415b44918922210a0edc1db1fa5149e19f8fa289f714647ab44f78b423bda27ac2df1e9d13ae1b3901a89bb030c5e3417d818605f2269c0531cd1133e25e850c899b3c145e88c7f17550f9e028836907ce0e52137c0ad015e40d413780dd10c5132e08380fb1b25129e7d8852e892f0dfc23a908e892b194c67744819d1219220a3c1471341108e24482aa882b16741824147828e1052210c5bf1b61105e0fd9072864319441824147828e278c4da8321139e108420c89c486430c8418f89fe86430c8420b89ed0ae6324474e44178642249c20b877b1cde125220bc641124e167424b89c50902108c20b8a00892f051c20c89e28903249c2ce83210842273c64889ed0c3a108c50086511c2a233a211c6610146233a210c147124e) (ReplayFast.packedGroup 6 0x1f2e2168fc88f630a0c46e479f89d232823b1c2b316b11d8605782a10ea701bc1334673815e3892219c4ef017d0a0e339831f0505104e26186fd08b210cc390435786ae104a206c0cd1cfd0a0e03684c30ce60a0c20681090c3e15ac48d433d867a42b473f472ba06a39f4392c4e50ce11c76620808d0fc2138c27280bf1cfe0ae47a0440d8ca2130c30f865f1ece103483d83ed07ca18dc0c8819320ae07640e590450b76186472d824d017e39fc78a424d8c6e13bc126440d8ca2130c30f865f0e3a182421784330e420fb44188d6f03aa10340c64721938a064238ec4c303ba41340c683ed08ba12943f042838ca201b4261861f0cbe0a0c2d2445f89861bf422c845f086610c41ca872500a22712141c63700da1cac339828309d2415c4818ca50e421ca2141c06d085a0a0a206d035094a19c2141c06d081a1cac33984c305060afc38e82aa8e8f40d48428e7c8e3b01b407d867309861c740c7873fa06a0d6a38ec673061e19cc0ec847100da03ec30f873f09de19cc0e581d900da03ec328861f0f8a0d5405f85271e2a0a1c001820d09a617cc7d0850f0e3a26c239fc6510a0e005c3f3907100460b8a141c06d081a194433984c30c3e197c03d817501160a0c1ad85071cfd103631b806d081a01b42618d4b00da130c39f819103264184822473f8e561944339806d0c3e02441ca830f107d10362619057120610346db472b862e19ca393c33f1ff11ace41f83948ce701b435985bd0ce6264a392c84d072919ce33986b300da130c0848937043e0c641768f61036e13a42dd46738ce6264a391d0130ddd1c8630f8651060119ce03687210212130c30f86510e96117433984eb0246338c5d0855b203a014402b804b109a064c1338411019617243d84721861a01b426181090d82204a38ec68713711c1e33e828304cd1c16059849f8172127a360c1b51ed91ace66b806c8bdf0a8c24f81f0847708ec17644b18b3a1c12195ceab195501b6036832b096212dc2cd86511812230403684b1096e0cac2cd86510c46302448d44b1865601b432886c10bde10d431b84e90ce232ec1a08ca10cb61acc25846d9911e26c2360c5ef11b912c677184b08bdf01b42a4cee320ad112e31c8c248657112c18f832a893f02ec666432b8656112e328844b093e15222b5c5a31c95127e225806d093e25642dc89b689a309a41538c88893f112c194806d0ad6134427484b7093e11c441e86ad0c6e2f745189071011a3cf4704449f994a194424f85ef0c5224c42dc89848bdf15bc321877b0d8223042f7891a8d831d4425b86510c4216e42b289570a260a5421484a90772240c2d38fe08bdf1dec75581c28ad701b422584b709b230f4268856b0e0e136465044d180da112c49b85b91325112e2258ad9157a1b042258adb15b20ca455e86d900da13642f78ca508e2287c314856f0c861dec3a8881511e22b5c09d85131d6620ac56a444b89a2112c38dcacb1622107457a444b89a21b64194806d089603442b78715135223bc1858a1d0c522b1c321877b0ea2240c82b85a70ec5134636c84d1089517be25989ec824b17bc31481251439134603684d90db20ca426887e111fd134625984d109b21c543f088ee8e2b15bc50046d994ba0ca436c8a5b14d611cc15e86e114c11b66534806d065230f426c8a5b057a23741bf8a6719561cfc36c813b14ca3e945d347078c6a09b48384703896612344f646e186fe125c2f785f118ea14a2318c781190e0d6a266c4e9194909de78c8e2a83f711f450040d1863a20f2036c0d1117201b426680d10b3619446a2891a81a301b426680d118c2156413b80af1866023c13a81fb0aed188e32890b50bf60b0c2edc89d191207ec2c7c27520e60a6c33744d188e22e22266c4cd063e133430d806d0ca224dc85a88dc899b01b432884cd093f253c4d5849f11e11336036865109a21524266856f12b21b0c24f8ece89a301b432884d10a93256c4dc849f11fd134603680d109a219442a48951135a127c479454980da1944215858f0f96246c46085a3012e42d42fd8549180626ba2c7c30b0c4210ac32885650c52163c4ab8513052a1dec321831910b9163e31486510b4642d46c388fb11ea144c23a82951c55159649890b511b115260ee8cdb015a02ec272907089a301b432884cd92a626c447b849f8c4242d2068c0d100d9126e2d1809705190eb634490930bc1034649b85a301a10af6534856f14d5034632889931a8a2372036c06d063e296c0688a5c835316742ed40d180da298c52f849f14cd01b6068806d157e2af452d81a90b7e30444a641a9875a10ac5618acb158a14442b28627158e0af42d38db1035228721d6c2d7143a0c2c4d442bd8e4a19fc3a9873f1f5e3144134820d0b622532036c0d10e060eb403685bf1b620af45678ae9144218a424d8561208e254224dc4971fb22b7a15ec5bf0b1e16fc15e8b0d09a2158431142bd885632ec26385bf1b620af42b09047099a0eec289849b0e5624c416b86290e4913368238956857b1a341a085bf1b6218d4266881d145218a424b8af104da0af479b406d875a01b45678ae915c61594313849715be137c3f088f280db0eb40368adb15aa159431385490b1f30444a7454995ae144c1dd85a71fc21d4c38d854880db10ac0368b0d160e13442b0858f0b4e188e823895a8b1f)) (q (ReplayFast.packedGroup 6 0x8a644586c3061a08a444bc8970ad226ca44bc9f70ada26da2a2cee3174d08a630e82090ac2145c1238f59073e15141d08b410626085c44b85d0842f08a410b802c912f0a5c7c786d30ec1224e104856112c63d14114802c912316844c046d98a32146c2dc45378c3a08242b085370caa197436c47858a2e0e3c3c241798b7205e226dc4db0a111bce21684870de5222e36186ff1115223605188b491171b0c32080a3061a22d23c8c791001113ce0de84f2869718fc1a548539df20a2a423c561027d028624580a0906314643ae41eb816202ec0f547259cb6037a1a2c639068a1c92416c8a508ea227a415c20705112076259865e813b006c04e48179b32102c0ca4381886a0e0240ac81b20c636620cac42f096a06523dece030c311ece8078bb51fd91e4601f8f2a8f1f116401647858c3e380c8104731809a0a3a2dcc10b0b71062e00d809103150f162cd83c5018a0f2a35ec54f0e61116635e84588d870c3c18686c28bd70f5c2f547458a9e121c398c3950db51b9632c85ec8db3134c22e46d380ae3e0a361cef313391a3e024902e8b7303f4016456f8c26157a26bc4d70fc115962e485c7017d14b607d802c899303ec3c744b9954220a455344a7913a003c78e87f688bf10dc7e4444981220e52209c1dd2071101e1bf83dc84d703ac13582d594d603ae06882d501d50f162cd85ec85ab0c5c460416786ee049624386da81d72374068c2d501d60494068816708e20f14203810117e2117c30785fc880f130c24184711082042443443c5935e0cce26183c482cf112473587791c0e104c19b84b9099232bc0b389ad033a246a0b3c3371cd61de47038caf05ae1bd431282f5046a211c32384070f0a069c263877b0df6129c0ce8d9912ae059c2d988db0665129e2d387410c4a2b9428985b3052a129c57144c985ae39ac3bc86f50c4a0cdc17a82350c8e169c3bd874115e2144c2d9829515de26bc253c42909860424296845d041a0ddc5fb8eb30ac21cf2209c413033a24c2209ca231cd61de47038a211a12169c608893081a3049416a80d101d60b5409284a708920c7420944b9866e39ac3bc8e0715da32bc570865309721b644a94413866e191c2d382d70f66046442384c71cd61de4703877b0926132420984b90ac9104e24983370c8e169c16b87b30232211c2638e6b0ef2381c3bd84130acb159419b8caf182225422b2c62915e2144c2d9829515de10a431d846e89930cdc5768caf09922b82253c12505aa03ac0368a2f094e0cd4498905b038207548118e6b0f061c443128a23143e3d2439884c71442132625c8413905a10d4209900e894f01b451790231446399c26384c9144212e44168435201e0c74209412585aa049422481dd097e129c238850c894f27f4423444980da0c5c4dd4125824a0b52220c79d0e950b5607582d5126e264c40a8611114d0b5650382d50882264c2398a61108e131c2648a5f097220b421a900f0632104a220c0eb00da0d240e28a0705aa298c25f82d70c52297449b89930b3a223c329800914ce297c1dc851308562d8414a84c7186e1e42209c493206e10163a2839f10090eb6728800885ab01b453642bd812e13140c740eb81d60a0e535826b862e26e2075c0eb118203ac0f0c31711b903ae15e80eb00da09ac4c9891b137626c44db83370d860784238828305aa26bc0808cc883c30cdc0f042d588be025c209426b81d6130c15e862902120b541d6826b08e22584418845f082608341bb8097080a2562135c26b062e29a2135c33705ae1e74084856f192e11043ca877b0ef2131c3a086fb1c0e11242b2842f1b32157483d816706d20ddc199852f094e07d413590150dca00bc3694565862e297a224ccaf078e0c5c53043ad8212130c57e8337108211c432385ab15f50b56036831714d90af65038125862e2612075c0eb137203ac0368993118226ec4d889b7130a1b0c19b812503c31e540a3412588e20a0c70440eb824a23fc092844900da049448088d911ba03ac47888fd057a11c423a847d11ea214c25984d503c10af619b879511f5070e2d583ac824b049418b8a6a824b049418b82bc824b03ac03681c308e2159409282d5066e0a0c18c883c824b11c42398525024915962388a6d09322bda0e1c5b90d1e070c50f8ad9066e1e5456b41c38c4a194c31082770aca070c4ac90b51591070e19b8c970ef6070c32986210f2a3c7c85a89568acb194c2b288168d1f2bf451283370f2a2bea2dcc06d16022c4c56e895d0e2a16e4566452583ae135428544498d1e23f2221c4bd14690b56238849914650a0e4bc8d6681d70c5c46e82bd01d60c64092ca5d10fa11f453540eb926e01b40e2834901d637bc18c8493097e087c6e98a6314ba29ac32484490ef603bc3a081c305da149422182d505ba1db43908097024903ae03681c506920a0c07544498c921dec13d844914bd0a0e2c4831904c2096c249893714c622741418a5d14d619243bd88170c52207407787bd1f9e070a40ec4bf05da3d9c16e872101220e7c0934817943e28ac38a8a1c857b0af453141c5838a281a075c58904a6099412d85411bb234540758dd08507223444a8891112e1c54445406d902e246c40b828300da194420a88c0902f0c5c328806d0506205649b841511b91fd631b84e90ce11ec683a866e85070a0c46083170f61) (ReplayFast.packedGroup 6 0x12741e3885c897312e423e847910f912e643f848514b9127606888b682df03440f0894502de08341138fbb128105be06888b7078e24ec25f863b03c20c3449786290c861dec13d849d128215ec28b87990a760ddc22680ef05da3e1c16e816f0f7d1276186852312ad03ae2bd8f8e81a3190406884b9107a0344186821f001a127454c800d0c8203ac47d841f1545127625c849d061a00340f0864101d63a740f0874119222a0c7f4832b14dd12e624e80d1061a087c00681e10c8216f44538109098625ac4208377105a03ac23886490ef61d0447d84b90db72a642f7c41914e512e60f08cab14ea106c558449d81a2087c46e88e3083e23ec47440d1861a087c006864111f61b6c42884bf093a11c406881e115062a145058b8919a22a22068c47901a1127642886db043e23ec186800d0bde28444018aa30c5238143bc8e07093a12e22f7c1e1061a1fcc006863b12ae17ba3f9c77b0c86325c31487f3093a286a2f7c1e115062a144a888010bdd255e32089588bdf2d443ba84df0bdd214636d88e112ae11f4428495791c20034472830d03c2190432489570ef51b6e186821f001a316c2168cd7191a042c24383490db60e7c1d083952106168c67888ac92b332440684957992203aa4aac79d1ef11e662bd879892a7167c29c495195121f8c505494f8c861dec3a08c911fd229ba47dc57d11f525362d1808f1c3d24c61cf90149203025447ec28f11fa0a3247fc49b113a23f61598274905b185c173882c902f37842ee8df6832b06541e980bb022e205a1ccc055073123ee2ce82c311ef3d1c2b74815817620523dec6350ca21ef23dfcd470b3e19741b38e5703c23c241c980510e4215141a486411066124c3df8dee914711e424288a291e718842168c5b0a9e03f47e440598126016246dd00915111ade31082011f7e1ada3decd930f79147628e8fa08f13194c3c484351f9122b6310901d1f91227e30b882d8b6e0b6c2dc81212029207e23f848521291f8e19b879489731a6c25c44ef9b5e13bc73f4231883a270210ec10912d641ec118821c8277136409d475996a21d643ba47658b562daa2e2c1b90ce1050604881408a6f0b0c2ce88191c02087c29b456f8fc6099a2b6c01d042640f22b4c637017e2d54278846e89b742146108dae8963207c41643519dc612a4304856e85a302bc05680b103b20d4416842f383a2136a11dc2db047508d61bf8a7a83c319041048561046a12c40f0800305e6227c31485690b423bf48458e1d0632185428c83770b8a1e9407785b90eca11f43454569846a078417989550ad22562179c23503c2190400184b1042e08242b085750ada293c17985a11dfa422c70e83190c2a14641bb88ad0f4a121470280ef0b721dec6a78b4885e7078411a85750ada25d20f0c1e111b612c410b86410412158417980d083c312c40f088db846a12c447982090ac2236c47b82f38b32089c80b82f30c2a3e6a47bc573046a15b4258896911e7085c2b088f18b3a206410f82c31c020a3c13383190cf9236e2588897862e22da429c4c3111912c611a84b1112d1386429828889631384258891a913f085c51385691455223663980a28ecb2b542b48ad8896308d42b68924846b08d400687648187030c1454235896208d410b864104d6223444f822711e1223646d888c843b087470148f1841215847bc8f8e91b70c5c44fc4b11235223625888dc8ecb12c444f472b8b462e6a2dfc76514b112c6258800d111a16fc395488d862e15d42df8928896316fc2ba8573154616fc2ba8573096116fe2df84e18b3a1584773442789c2109a3e5c61f0f951e8633e82668b7f16fc7c682270b7e421c320888c8bd70e7c35e45bf91e60c5c3d04235846a00342df85eb126d16fe2f585bf0e5715d44a3416f8e5605bc26c81f0912707341a845eb862e17aa3ccc2270f31211e263900a8bd7246c2df8575125116fe11a800d0b7d05de25981768b7f08d47c68641210e028c11388b489630c5c4f74235846a01b42ba85730b7e12c44f78317154512c62b084b08b7f08d403685750ae625b411a82090ac215642df8cbb09e217aa11ac847046a085c32088f104d60c644494235908e236c2b088f7046a087c4788b010aea2dcc2ce88fa846b085c320826b11e2211c46d863b042e15d447e8a4b043e38143bc86f5042e292c31282090ac20b5c19b864705ea169c11a873d0abe0bb418b821111d123f647b884711b615842ce821f11f70b0c40c828f0cfa23e65c0826691ef0c64423c8db042e1904478884704d615d44f748f586f22cba423c8471339236e46d8317042e190407588f38ae62502478c21711df19042b9826a91b7085c32087a104d5227e10b88958c8203aa449c48508f2227a3d0c57312451b0e6c9855e8c730e1c58a45c59b3a225229bcef104cd13d61c28fe68453037c08742178b8a1b0c11486510c72085c3d0842d0c3a08242b0851709ea2d0429b42178b8a085c3d0c30d112d17261898492842f1b0c11486510c3a08242b08517210e091c7ac800d16820e7c2e48893042e19742cf8f8f0f420c341878f0900a21b4c16980cb032623442ba88c091b30bfc13348b989d212d4650478588720d2a2e2c2290d8608242b087fb0ab20f5c38943438686171461f45378f0a3e3c1cf85368f0b0e1c3c248a587123f9a445c4df0a11))) (q (q (ReplayFast.packedGroup 6 0x381c423866489bb0f4431484dd14e6237c53744dd87a218a40f08427933a0f741bd89d887a30714092837701a2398c0f08fdd11ca16841c3832f07a208b683484270eee00220e2c22d038a238c23f88dc845b07140688e631695071606883191232034418c81c51186237420c88e2838b071431480d103c2398c26e822d01fe0bb430a864300721dec1bb872504f619fc6c18a711516106452f4725845a03fc17686110b421874677467f94fa29bc20c8a5c89bb18a40f086430ef2071406884dd05ae17bc4cc842b0cfe1454006899e8bdf168430e849489bb398c4cb41c582f2078426e86290c861dec3a081c512ae17ba26ec0d11cc618a40f084dc8db3182c83988430cdd1a2e0eb84ce8cd312fc320888c843302ac05a82d2824f086409344dd8c861dec3a088dd12a223921e2c3c51c6507164aa8a7e82f30c640684167885e409c6cc40d182ce2214068848514ce059e0b3887b01a2059c2428a0682cf059c42d80d1090a24dc0b3c0d109721c943f78621038a18a4068847103c21a2c25d81670b4208b436c81791c961ed4130864511221de426e8e070a16001426386691111059e34587250c5207840b3468b8e4a1a2c06847ef90ce1c96068848511ba07160688471038a0ccc25c46dd90da11d443746db9eea21ba0e2c1c510cd059e0b388828d17220423f887c838b034423e899701a2120c24286410c52078430f868b0b42298454888530c8a18a43bc8e0714d207144148a6c8d170344315c4851129059e0b383dc8c4f041c07d8c0a89b71fdc780800e892f145414a40ef939609dc4df40d181de285407788d709b623c424b80d101de07842e68c4b0ef2381c3f787f1142e113450d449781de24bc26d862b01de23c406881e1043e204450b8a130c4e1d7c24b82690935136e077892f0c5603bc47880d103c2190410f887f0586167426d889d14a2312c3bd8a11129e20e224bca0f1416284424b8a088c5703bc47881e1043a1efc1bb86490ef61d046558a10889b3f6c3ca86dd1eb903be077844d11cd14a672d8edc889b03bc4a2844d01de2ac431485290c562044550462b81a22aa40f086430ef61d0443183770f7e2a0c13b87f714e914a60778146889b03bc226894489f72d1c58d873315ad1276392810e889b03bc47380ef089a03444d0444d81de19043158aa10586078431486430ef61d04554851111e2087c44e8a751e3214a43f98a8281df03bc36d88b681df24ec24e85a111e2078431488130c861dec3a886db089a03bc2d080d103c21734474826111da2002226c5a10c861dec13d8641089a03be8458e1d0c2a0ddc3d280ef0d162382226c227100e124c226803904c218543cc88910f4a013406d84fa889b16846788377089a03bc3d28261112224f6028901c927712742d088f119e2089c3da8179071e0e1c5b2845308aa09943548c0890033dc440048138db623c424e80d110fe22da36dc1e10c521b6c321877b093a23c4068821d1022204c4a3894320ba252a409c629128e24ec4a185151b520ee482b893d08560a52408c22710ba0984035821d044e05fe448889d012228e40bf480794fa2a1420f8a5c90032abc83b87948db712742c18599100238143bd827b0db6089c70e8e3706ee18547d482ec900312742cc85830db6089c10e8e371002201a36dc641093a2464315c58304462174192449d893a1b6c4a045cd96a2137c3ac80bb1025076e5a884df03b6329a2b4d0730bd1136e44785590ca2087c2ce82c3051e204431081411fe2022c0c481270926136c21b85e9054615a224ec6db133a23940688a9f03c218a432187791c0e127455385b30d3618aa24ec0d1153e087c3108651093a2a8c16185cd113a17be54c85ef14c512766d48363077229cc82b849c92b739d444a495784ee237e73a8a5a900739d403646db8db618a40f086430ef61d0465688948db71b6c49d86db10062382447c651111d200e47886db03c2087c3148a7f0a26190c3bd87410ea232ac1bb89568db723c436d88b703c218a436d86430ef61d043df83771956250236dc62911be2394401821f17ee0f1c531882d0db5237e0f086430ef61d046558377024a1efc3a888e311ba3fa446f84c10b46107c474881904d22fb41dc83ee92b30294004495782de25565378fe914b925467f488c28bd7121c2f548fb883e2c9a219c4f1086523c6320832491db09a44e9487f8b0623c241cca2700da289441c85b3145d217664185a10a72201e30a880690a33ef42898eb3106308341bb816e900f3e6c80b47f386ee1efe22088ec8a5b168411184c3007240ec7bb8519020e14b210ec22704391346328841486c70d9426883628db31f7c09486d91ae11ed6646817f007218540084179990616844038efd0a7e0e3c0bc44258b52109200bc507002d04ee61e813a85e712cc17947998a2e20c2370c4750dc11a163018684846f008c11b44f589ea30ba10ec9550f3a0872283c6370a0d1d2e32b8ec089eb146427a45b7886216da29dc65511f908de00e823680cf0ed4033417f990605fa24ec3bb151905be24d8fe51761034618c864101a205bc24e8471116e0ccc3da449d861a0344497862901a205bc24e81e1128a14ec49d89372102250411387991f1a251c20f841b12bd14ee18685bd02121d2c497907b0c520ddc7598941044e25520b7c0d102de) (ReplayFast.packedGroup 6 0x2282002c31b000a0c5c40a400586320c6c18b800504ca097c12c825102da07b45fb87bf0f3a012c80e41ed85aa19f40f682ed0e7a09cc02287a084e736340e686d083db124c41e82d5069219f4023806f01621c940f687a1102e37546f187691abd07b62498621216a01141fb85d882db0c5c18d8319000a099412f825902da19f464681ed05da185c16d839f008a1ea4016804b08ba197414788b683db05b464683490cfa011c173806f015602c46c987250ba505b616a8349107a124c36f8def11ca205c365400586360c5c18c86210d3600141a482d5100204243df879d0986110419980450f72090c32f816d20c21694453868503da06440c98c7d200e06ac3b141ed812222b20b6c4c30c420c6c18b82430cbe0c6431d84410f3a1efc0848541183620b444f8a3507ca0fb46ca824b04e636340b681ed07ee210c41086c4902f15d42b98aa290030c5c18d88e3000a0c6c18b8884800b1a6c18d83170632188441e849310021aa41a482d5000a42d4022896f0f7225fc2b88846800b20f424982d5000a0d240f486df075e34546e2810f028635fa34dc54106360c5c18c826104b6094c34d8817107a124c354834905aa236c6a280450f72377c6e887691aae0fb440948db86921b7c6ec8dd11a2a083e0f98035041e098a40bc88512d60ccc44e8816910b13041a488b7146a22141214817909220b234dc2610ac20c5c18d831911c220f4249839104d615343d083378c921dec1a4881311b61a6c78c837d066e205c59c48e184b6323447088e7021225ac3ce84c317ee0ccc80e883101221c82473c31b062e238e16a8045165623a2470c31706360b544a3841f127d212e12b85ec821f043c3bf46ed8dda079428648158b9601141a48814909301143e04337866e2822423c493107a37ba40ac7b9109117467a88967102a36da040c0b7016a01142e88080800b0d2400287b51bdd0a4e149884681030824040807f0692212c3dc882091bf087c47f48dd99da0ea46be48d7852e0b4a3c5c01f005602043c586a2915334641d48dea91272f84144488187d623f2424c589000621221bcc88106f22d12444c7b908f2236a1bcc37906fa2cc2440c37b06fa2c7a38dcb2b0e351ed644087b4875f379c68a83af1bdd221602287b8910739441f8481d8ca62072440c5750ae622a22ecc83d0bb225fa409c8131a2921f6057885a90f702e405682d290db2dd42d58b6c8ecb16a43b243cf87020f3c273485ba0520a1a428c6e70761211e47a8b428d7b121c09283670d79210e4b7857112fd1c9632b86530caa00248418724900f201c23748398ca23d0434186d91e45065e0cb8199054a301c1de483188c63b8c2ae482d9a06124c41682ec90270ea46f348118a961f9a235c46b0a151e3651c83b190220ec43c647ef8fde33f2400c3911001117e747845f005920463c683a50766347a391c6150a321e6439182ec900f02ec37748018f1a1fc23f9cdcb1a3e04f46d34705837a1c123f8c8950e351e363c683a7075234923f7c3a91b4d0f3e1e780be8f6b22c42b888aa8c9f05d4143444b8c9e112a3d0cb2b166e10645b1478d9bea0ed468e477f80aa0e5a3b6c1e318411c961fc86a2821f00a400f810e83cf02bc05c81e68db30a8c44946ad806600c4000464f9612193a345c3a9076a35722c6cd231a1e1634693467f8efe349a01dc1f30076098a332c59f173517662ec8dfd0bba378a327ce951625149620c8b3689bb02f478d4473852e173a225cd9f161d10fe26f844a884f302c8018cb287a31d043a88cab1f3a3f821b4c42f02ce0da425743639872364c81042a18b3a0a82148c89d09360a4481442c980da26ea150c2c3048e15f43d0828e82f30a84337404582f201144c1422d9312262c3708986838b10d431b89ce808b034418c8045028d03fe03f807b0519038e25b86ac808b034418c804481430b6c36c4045923222fc068804501fe038c0f080a1091e3624314822d0c89028602284c501fe0284329870e81430784068804501c603fc050800d059102860508a8506c6003454040ff808a03440f080ff0c5223941ee8377038a0cbe2458d50845b268c33289a681ff034402281e10c5208b407f432b8a260f744188c508593168c4d18363151e3b0c54d422d8c5219143bd875105ae267428983dd10a210fc3b640ff8c8a1dec3a08e63065629fa071c9190dfe038c0f080d1008a03fc31488e5038b231473a88dc81c70784068804501fe166c245842d0982115c1bb82c9038a08b40718f16838b18a40e242c9898210b422b83770c520cbc0e2c8e311ca237423f8eb281ff18a473181c501fe166c322877b05922a645468ec314fd0b263a8864108e621420e2c48f0d1503fe1c0840714620b2444e820d0c5219143bd874118a22672022c0d1038a0f4421388b7091e075c25f80ff177a063402281650366123c292442787a222d406881c507a2109c0eb84bf1e26123c31481e1125a268c3328644884f0f4445a81c507a203440f0864103ae12fc78980a31cc618a42138938880f167403f807b0c9e0a2a1e8c17909ba0f44461840711ca237437f841b1345101e462862903c2101a26ec0d10632071425f83d10c5203440f0864109ba2234322848f097e075c3c6877b04f6151433f866514f62a2454b844514d919fe5428a6914ee111454946658ef2)) (q (ReplayFast.packedGroup 6 0x17041a3415f800a194418b8b5109be335c3bb81af015a057c175818b047640c40a0844302960a3432e850883171c145a8415f800a2d4418b8777037202cc0da8651014218840af8215044a0b94364845e82bf00145a883170eee02cc0d780a10eea169c66b8fd901021944176839f202a25240068443031609ac472816d122615c40af41ed80a223f20afca79152a1b3455940a186360282093c4351db902860af80a102fe13140a0821f11be168c678889d003a00ac0938261202e1dfc614415f810202840bf879d0212110409085b716ca087c0af41db9d8e40140c741c78f4201b20c3c41b11f505de2e8906102ed05b61bc89f4828b10cc0c340a1861a0014050854901420514186800506320c6c18b88b901f205b42e684928143020418d8145043e0c3400280a106320c5c0f6885d03b6203c0f882e7038e0b743df84c30e42024480e41f1862e0c640f6831b01020c3400280a1028a076c10f885d17ee071a09bc13704cd071e552888714322ab453c8a87152a2a741bf85110c5e0b5c21584770d7505e621c852882db02841868536826f092415d817881430c3400280a1028a05b412d8261026e223c2ce8189051d04de18d8589061a02840b6814504c200143288137112105b60a280a104c2096c18680050ca20c64310863702da071c2c1859d0e6212720e3c31b0b1202840a2816d04c2096c186800506320c6c4488ffd009a026c01c80b10e461d64249416d861a001431b82e70ca218842168edd02da223c0e38451172e1d720b6c0fd02161884173830d000a10b476e816d1906302a050c25b061a00140f881451032028417641f992f60dac29041f184b6098418d814505da18542c48c83112224f401c41ed863605fe040831711d505b618d858882bf0c5c4a44141862e05020a2c31706360506040894881c300b407080db08dd04de0c4870e822f0264062c0c52021043e0248008820b123c5c440f989d218dc0e285c503e1037e399889481030c5c186804480d715d444a4005862e0c6c022894900d60014406887e80d7001418b831b008a252440c8b8104d20b0c5f5821f15661ee45528a19157618b433388eb0b4e16cc0a08aad126215f431d82ed01f21b0a002c317000a089c18d80df043a020442e806b04c205fa06fc317063601144754081808a252202cc15f017d001618d8317000a2052023cd17075237a2002c31906360c5c2a0805904ca19f412f825904a20014022804705da0d2416a87b90d0a0a1c4218ddb1ba600ec6ac4047808e01bc05583f704223faa002c31706360c6402c826504b2094402280050f720d2453582ed05ba1cf40e683f703ca04cc42b86d51b02369409b8dc6800b0c5c18d8319000a0164132825f04b2094433e804702aa01bc05780ad01623f8c1fb8081051e1974054cccf0a11020608b8271008a1ee47f590191d6a07b416a81f90da9016600280a9078e016418d8317008a1ee41a48243010218ec35b40818c420014054805901020c5c18d80450f720d241218391097e3d9c16e901d097e01443908677174d020602c80a902120e7c3bf405981520c6c18b86210f7e016410f808105da0d2416a86170c22182c082804505221ee41bc8de9076a344a040c0a906360c5c31082e7008a04141a482d50102037a082c0a9062e0164022821f0f7e150418d826104a622741a482d50f720de46898dcf041e375a02cc059020a02a418b80450f7e0c6418d834905aa1ee41d8816d11ba11a4421822880b302a4002810504b618841768611097e3d9c7dc805912610416054831706360b9c08280450c420d2416a884901bf1ee4121821101bd0416054831706361efc002831904c2158407c810505ce011425f862106920b543dc82430a9a15440a28b9707421e2440881851df60fc408741459c822044235410f8692043c3dc837910260ecc689410f8692043c4448336821f12e440940a9800a02a40a2810f18b6087c25d8319062e042c2298367072a253437641ed904224420a2c005015207b462d831b062e0b9c1a487b91092090c479410f800a0494054c1450722043c05480051492225c10f85a3046e0bb449e88fc828b043c18b834906360c640f68a6b0dbe02a40b6814506360c641d7846902da0c5c46e82290d962a92114c7ef0272345a0b6c7b502da37a20a2c47b150d043e44b8621062e0c6c18c80a903da0bac1738a6b06921b7c087863b048615041d880df08c2155c2aa826711520acc0a29029122624542b885ab0d8907e62ba8573121507b618b804481bf1f9c1d840a98152037c62d800481530c5c18d8319000a096c05480df008a0bb416e82db0a9a11a41d0839f03da0e443738051116e168c47e41ed85aa1b7c1a488a911ba07b445b81f906f2344c09c8da283f3168c52481f9012a00b20a2c86d16e1037e054831705ce18841a486df04862042054c25b04c2001418b831b0632037c48682d506921b7c05483910a9a01141bc8d7d1bce344c6f5814503d902a617680a9116e168c14780951261037e129825b04c2001418c831b062e0b9c06f85eb069201143dc824311e602a603f80a9109107b645788b10b5622ca06fc5410c42043c1a482d50dbe090c2a585510452013402280df06f2373c6eb803b1aa9037e1a486df0486152c2a88229009a037c087867b2032220a0b6c8ab06fa) (q (ReplayFast.packedGroup 6 0xc7400280eb11960014461884f03f623120bbc87913aa07ec4e440df81be075c1a586450ef61d440758005063a05dc0a3821513d627047ca89d6842b075c002814701be08a41a586450ef6335c289821507b90d2e66b8a5083af075c18e8005109e11f446240df800a08a407585bf0c8a1dec06f890a83af001407588cb045203ac0eb80050c921dec06f8cd7000a19243bc8e070f021c043bd87510e82051c5ff8a51112a0d2c21287dd089908563a888c3042a0f1a06fc74113ee037c4e341d7800a03ac46580050c921dec462827b03ae230a18dc2cb05721f1405f422983c20b34114857d043e16742bb831d0cfa15ba114c2cd01d6087c63085b10aee0c74700867d04ce0c6c60882290a8600ac6c8431b863a0b3460885a7063611c4206835b0a1a0cd425d8e0d041d103614e81d108222f6218dcc110b4e2944321831b066a103218dc77b0e82383418d890e881b1674166905b03c615b483943e38b8619ac8568eed0a110f3e01283ce86d312d41b44167896a059a1edc0290f090e0e21883828417194c728820b0012194420784f30cae333a142c2850e0d0f0e14b87608777001444d43798c3e1e8a137c26f07850d363a0834b939227ec39982c8863700144fd800513921ccc4dd42d585aa063a172c6371f810b560c980dd206909c6783866c847f2d6c5b3841d1659065611f89c680b3310426b805882ef12ec217819502ee09c213ccc110b4e14aa13bcfe90f0e26aa100c9cb040221ba11fc9e50dc2274210ac75111a216ac1ed41db86a60a1a0ebc37f088e09da0d0c2e50575043e2f98a5281d7020400683ba81573e3428b861d12c615ec12380eb1eb20c4c32a838f16820d1c05588d70ea502061bc81a10ca20eec45d83790776168408780810c82075c01c86130a3203fc1f185c90695075e1bc83bb0b423e140eb88fc83430de411280810c82028c0d084c30b960c6c2d088bb0bde03fc10a8dc90c1a1844004828d08a60b540528f3303b609e411f431b8c820de408780a30635085626185a1117617bc6e480091e661b041a641a1844a190408783790146020400281e1034220f424986490ef609ec48c85a10bde3da44d18993042a0ddc29e83e30c2614641a543f78c8238220d0c3130101043e04083790342089409286f318b6153c2a283871ea203ec087802319c9043e1c3810f084d0f8e2d083e283430de425f8225000a24640d080390c1a1c3a0d0c5ef097e395c0d090410e42075e0488a388343075c24781a11c310f8e01c851b1816024447e43c7a12e27ea1ddc22505cd052e026814a875f10b4245845a86f3089410843658c26189c83d4347871e0e1c21343378986006c08387208667130c794431989860d640c7819301f639f2172d035013b027476442bb83ba12fc64742498492051a139c355001222ea138c1951035090e1cf802c847f08fc7b24227885a210422c80cf06960432112c30f0101020e73186da8103089c00286410102020c02288530632090c42982248107020400282bb0486089c02286411b720c642d8827301450206113800503c2187432086290632168402282e50102130c4298e4b0c8a1dec386800d07fa3964853826901060a341bb8271028e0d9419989c284e3051c5028e9318ad020617280450632168415d8629000a078400683fd0df23964134808306f2149c322877b0ea209c404080390a1e051c1b285910b2a0cdc1dd8b52810300340f083770ef609ec3868347010109c60f086290c8a1dec006800504e2051a1bcc2751f0a3dda1a3c365066e0f8c1dd841d16990cde03887791c0e209c59a8b29163211d4226433387c60eec20d8ae281032cf4199808116350cce2eb8f5b1f250b9617283198576011400286f906310c6e002831992520c36490841d12390b9e002891885ab36f431c42bb8576089c25f861d05aa168454882e7008a372432f80090db20afc05242e785aa0b962f7822685ab089c02281dd05aa12fc44542dd83ba399216dc00512510b56113804503ba078415d80051252051c81c892c857719a4113428d898600e4313903a84e7149c13a427193a2276c4fb842b092d09264e8903913a9090e4c5898f083a261a11dc0c9051d08de31b817e845307443b64195819e0652113c211043e168472c8bb9057e00341fe8e0104ce160c00288d1000a087c006821107fa09a40a383651199089615f800d0b42187441b881d124e37242e58958843f001445a421d889a051a10ac41b0bee107c6c18b16823b04745754211800a22fa0a5c893029602bc13a420f91462b7423e8898840b11e46c1420188fa09da0f8c36b0315079e7178bd9099d03ce3588eb901e5071e3288ab8831707fc5cf417f8ca2081c2c7415f867e3c520a0c62905ae0812085c34102e503e6206835a8143079c1ad40819b062c8a002c31b061a0c6400280a1062e1884040843517ba042c0a082e70a3a3b642dc80f88283020400283170216050407cc49301f1050618b80050102042c2748bdd014212d437e881b0aba050410f882d074236da085cb51203206d43bb4081800a1944050863b01020c5c310815f031605fc173810b0282003447582010fee071a085c00501420204310842d01fa042c0848ed90f521ef20bfc317014200140af818b0102050410f800d05da0b6c0bf88df038d062e65d868d09e2) (ReplayFast.packedGroup 6 0x35c02c802f085a201407740d7805e070c0bb80d681f33fc407c817904c220e20bccff1047203e6738806e81af020c01780590386035c07c8e6302021dac16885fd00de0d3207cc083036e03e419a892d1c1a051c2d5892881af020c0bc837701ae384c0db41798106070c01780591cc604043b5817905a217f403782cd1e560d6a0bcc02f085a070c02c84c508ae148c73181010106187c3208589032a13743b3817900de08e43f385f3074506560418a5103860164262802f16de03e432141798c0e185430684dd0d7d04060838fb481f3051c49689290b5618c206bccf9195625ca041c0590386020c0ee871d0fc239942728ec88107070c017861f00b21f1426281c70ca21904291808303aa076406b8637085a36bc3388c1b077610cc0af8589078503be1f881851b15035e0e1808303b21f14046c5071cfd020e02c81c3005e187c26281c701060d6c31b8daf210a0a5c83a85c70635020e0e1802f00b20c84291833f0682020c44a80d7049a207c19e8bd70c9202343bd8d8d0ea203ec3a3905712060ee42d38fe1028d035e216832106820cfc45c80ef01ae40d407d8d8c81df141c5eb40d7898a0fb47a54083898a0404199818d07da412c6c5402f83860164077802f098a168c00a82f70bb60d5c06b402f8106070c01781d510be070407780f90c6e19c426381790c52245a0bcc739124103e61aa802e812713b42e38cb8805f024c1a980ef01260d040e18059098a0c74017865901f202341f4833d032a070c291819b1c1633ac0bc419b8a4640d42dd8179849a05e20cac08d215a0cfc27340f9898a0c7485683411b1a063c06e8e53208239f40ca80f8805f020c320883d038601640778093215a131400a80830342194432f802f011a19243bd819b0b4e0f440a3419b89de19b2017c4c50c8236340c780dd1ca6044c017849310662ebc60b819b188d024e077808303860164291835b04c20c7412f81d70126190444a849310a1075e1ad831d098a36340c780dd2082421418d8e7d032b0f341f840ef8386016404180ef0b46025c72c820d036e06543bd41b78e3e19243228629081906563a08c51028d035e04b84c50b46035a0a0d04107f103be0778083038607540a3885f028224b449487e3122d050604181c303aa217c02c859b0106070c0a384c502822944321877b084a3ce2077c0ef028e24a40ca83351ef624b20cac08307ee03bc49481470c9218c42d5892c81df070c02c808301de05062cd84c50c820c742be83f709263354669865e81df01642cd82cd06b613748168f0c8107016404181c30fc2136427184e506363d0419e808d1d91035e18e90431cb1020e0e18523010607744c8814712b60922041c1c300b207741b8859b059a3c3413e8f4080b3016404181c3063a11c424c85230451020e02c86490ef61d040e1808301de0afc0a3851318a232ac0ca89870c520ddc021820d06420e6c261861f0ef21bd43bd82d7052a10a41b0845d036e0d6c19a814105ea035c33a41b782ea08dc143419580b219243bd8741028e19842918fe9059103be48e81d701de24a420e892081df016466b808380b2198429181c303ae19243bd8083045a18a40778195083a26f464982c8810712fc0ee888a80b3020c4e481d700b2020c4f4841d1409020e04181b70a46107c44a41b783ae271c041852303f5020e0db8059043a070c10081350105087602c81d70e3e1de470389e50fa61f5410e41b783ae016418e8625036e09dc24186dc84ef065431281b70e3e1dec291841d04f226f2100c5230c5621ba0dbc201137d016602c81c302ef121c24c40598386016415f8f41063a05da0d0c6af1b1e06320bbc33503861f842638d6702ed01660eb85230b4a070c02c830519f61f847cf8009037a3a140d04059838631043f084c704ee0b2c15c82bb036e129402c809c84ef070c18e8f411d1a05da0dbc1b7093d027615d809d1cf9075e29182770386075c26884c300da0d4423882aa86a3245c31486430ef61d040a38fe9123909de0eb8351063a1904291806d107a08b431486430ef61d040a38277192226f21a8c1c303ae0b347a084bf07c61dd20ebc1d703860b341a8819d0b3a1054740800909ba3ccc05283c70ba90d4649682cd122e315c2d38f3718ae3bd40a3434d8afa08e20ebc1d70b3a0b1c2f6857d1822096c208833b0b610a7e12d813e83af0c74166829f03ae148c44a8641107a1c7c48b877b18ae169c79b8741192224942d984fa853f070c18e82cd097e31047a0842b05a2137415d81b5034202fc151829f069a15f426a8350869b29441a6442b83860b347a0833513fa359a1a6c523069a083c715440d948e11fc51741c3800a22fc0e1834b8ae6148c44a41c3800a0d2c20684c10c3e070c45a85a31c962352212c5a707a110364678523117a231431488030386235213ccc911129070e002840d043e1c7c3c0834b0b46070c46885a3058e09e2206c005119d0d2e2918005069508161be820486970d2c46143c78afa04fa1a5c1e1117a18a4035820d0c8a1dec3a0852f06f622520a5c14b11f901ae002806b117d08a640f806c842b0014465406b800a230c002806b01d60c3c46481fb883222520ebc9e913aa1b844e440df900a2e9a035c30f000a075c11480eb01be01ac4f741d781be03ac47740df83ae037c07585ea83af))))) (q (q (q (ReplayFast.packedGroup 6 0x41844bd8133203d0ce62168e7b1831033e0678111074640ac21688068267006c00f901302650cb647c8286864b16742c38ee685fb051c0f08c508113049417e803d9bf200f41d283e11bfa11a42318dab1bfe01740d383ff01110bf66fc827f07c22b2c56084f9090637fc2318dfc85ef0014192419f8ab21fec1a180be81d303a4171416b833e05aa02cc4b700b10bce0178a0285bb0dbc2048f110e8502ae00a84a6801b003405542c996de20f201cc223007203aa15cc2170e3d06a62c18efd035241cc27b42718b0604fa112c99b12420ae44f382c901ae277c1388223044909c615c899b13ce0b2406b827113bd0b26187899a85730c7c4cd427180722482137cbd5050e19741378c2682e7187467a413b83c200bc0a387d90899042e7d685e081bf10bc25a84af07ca0da2043c0df000a1364043810b011e0112085c703000a234c06fc13b01bd024e10b89a4810f021c73281dd043d021e26c84b3010e024c650408785ba042c25980870ad5042e25984d904e2042c25483d300520bcc0b9410b8c1210f4085867084e313642598861095a09c421d8e110e510ac63ef80ea84ff001404c42798cfa05540c7426d907e28f2051c58504650266434809904fe028c43a409984da21dc13c88710132213a13fc2b104fe21c2158c6ff10b109fe13c826d10ed09e613c80d710cd09e6187886684db0c7c43340a3883621aa04cc01510b1023e65288be809f160c7c08005011e026465388d3009e03ac11180a30c3a16640f082391fe2087a051c5830132013c0478599109614e47c58519009609e41c9409984da137c05186ff043d013e2c1808f009e399425e8eef06e228ec2cc83c4809f09b4051804f1f1a166413f80c500720e3404c427f809e023c1b885991f1a12f41fa840b0b0635ca027c08f06e212f42cc861d103a197c1e5800b04fe013c2f6408f8b0616642f682550b3200142c18a370f6e140c27f808e84db16047c041178c3a0cb2027c59b0a6a15e4592804f022d078e1c1878e82bf078c0e8815f04da02fa094c8a5071204a41b242a38cfa0b220a8c01502a10a5e187810084ef051c0f083dc805f09dc4f7802f061e268a017c02f134509de46889a3045224a20fdc69303f5097600289ca84af13bc40542499bf235841ef8dfa845f02bc14b833883df001408641d3800a04420e4c3d900d5066e5fe8bfb0cbd054611180ea8143227420b8c88807318742d0800b044600e483e8efd1102197a01cc015001600e40a882b90141054600a81510b0a23aa0a8c0390a361614111800d001600542d082b90cca03fc13b80a1008a17241ed40a18a360afc1fe903104ea0c7405040398446002c2d0861d007205440cd411d827204720cdc65f07d60a3a0cbc00b0571054615f80150421002e2d0860f0ca2181430686110ca6003437f82232116172c0a880a50012002c0a0c261051d029613080a481eb065c1df40158b421874262809701ea42d470b819b002a18343a5822302a103d62d081410392074c07a8223098a025c0c88c6f0936227452183cd136a23f207ac1410b421fdc1c284c518aa03d4117889d04c209220d6c22311f905060a0802b0052007c26d4141800a088c0a08027012e187429d8d528283025c2d08c6f035a38ec26281ef079a1fdc1c48e3f028226d40c841ef8b42187424a81ee835b187417b82b1200e025c30e90b51d7a1c920bcc00513f1054630e853d0caa1862078c5050f4e142c32b80f11ac5023e0bc85050cba12fc78b808f00d6054443981ad0722015c29a878c835b3c5c282865d097e023c035815104b60ec20bcc505097e23020a8c25704b903c66c88633005210dc2378151035a0bf4099408f81e2178c7c0808e81e3141432e85ed0b0e023e28284bf11a5021e26c85a3097a18042fd84ab13c619c40da82a302f2023c7108e6501960a2a018c03101e21a7404341fb83f627c219ec01d20cd0cd6320821701ae0c9204ec09d11690cce30e82f78ca2354a17ac4c3084508a615f8223045106fe0df8c8885af145c2bd895301d5068e2de81a285a309b41a28719017d08be117821b00590b2e30386150ffd03960fe80e480cb1ab403242c98326063c06e8e5283db015c0f642b98c3a0ae215dc1e10c89011e02383b5074e344a11bc193046e064215cc59f1c1d0ac615f8223113902066b88080852b01ac46942798976142213bc5a1181614cc48042499dfa00b411784f48187030c270423783560c1a116c6e9050d08a644e80ea81db0b84076421d8986041c426907a84270df44de42018562218a0fdca030ac627e20ebc71b16c6149458841c7840e224a0dbce93028d03b621c80ec80ff01fc03d828a8337184430190b4832b024419b4179897a1e5c2da80be82ef01fc3784145872e1dfc7da410181ae011207cc2130442132437440ef88ea266a06bc005005f0d2c01740838c6e051202cc4ed1d7d00be0e18059005e187c0418845012e168c07780d703ba20dc080874b01f103be04b829f0aed035e0e18059098a00bc30f80830ad606dc3bd80d706ee1d040bb40d7838601643fb80838386035c0ee8083036e1dec3a080ef06ee05de655814681df01640178d4d01ae070c0c28059098a0fe401781c300b2131406b842d08ae06140bd810701f61f1430f865501de3f242f983a108c61d6c1f840ef8386) (ReplayFast.packedGroup 6 0x46013872b001a10b4013812100160c540268010804f009400682ed062a10b401880270b3a00340058315004a25ec01e801103da013201ec63f0c3e07e46594031a0f60a52013c00d18b6002c18a80250c7e10b430f8003002232cc0fc907b00d6075a008c42d0caa195c11c845d009604f2006c0050c3e10b431f80250016003432a8cb3004e0c5400880311c820a12018c59d0345009e5cb820303761482008c42d0c7e009418a800b001a19542d1859d19661af432e861f172e28f422b8469002e20c40088ee305de0c24013851f040e0cf41d18ce30b12000c14380bb04be0c6418380470062112c34583a90fe60212018cdcd01123582013c02701c203ec14a40118022074a013d03103b5003601e8043001a00c409e800700a60094659800b0a420e84216861f01fe00b407d80dd0c7e009c21684c106da0fbc231823c80a700c4012800d1966010c30f851f19e61d72023cd0f1a1a16340794043804a003431f80378c3e2e5a006c031027a001c17783c10d3e0ef4021805d001a00ac1ae88fd1e6a36fc152874f01aa1ae433c81f303ea0f545c08464801b00343298ce31ca2002479182ff007e1a0a006c3bd0ca60bbc2a08e5100120bfc79283d5054a07cc758400781fe002c012842d08a61ebc1b384c7081e40ac1ca800d0ca2194c105902f000e0a2414d84f3037a079a006c42d0c3e32cc1b184cb001900c607f800b004a18fc216861f025e00dc02a804706d60e5401682070936001401840478ca639440234027804e052a026c1750005011e7908008806f00dc216846919cd00de01b803d803a013447e4037825e07ba005c0250b42002c6598519044603fc01b812f084e0d1c29f803d009a0984846403d8016088c2d080ff006e04bc1a38469183100de012800b1966088c28d842d022e0c543cc8487007a30ac0408037206213dc0eb4037804a16840058cb3006e088c023838f027a14c4165856e808f0094216800b022e088c01e80810f4a168407f8315051a234a01ec025001632cc3cc84510e1d00de096848b0f3100c6006810c804f00740e340258c2a011c39d83150626030c0238125004a0b8416f82d900a61dbc26181071da200b4164812b04aa009c05c839f061e00c426880370b3a39f415e8093012900c602980c3020e0b7c17082d9061e011c09284db04762692013c02500a604ac12a8027011609640664027804a014c26180c3020e0b7c16c876f0256011c7688031024a184430f890505be0b8416c876f005a0f3c03782550d32063c14580a71cfa06cc2ce839d073e07ac0e6830f0006264c3f789a310ce009c01e412b8186014c08382df05c20b64012876f005a00c431f842d0c3e05d40d582bf05660b041e7812a835718440d5867d10fa01ba0d5c2fb04cd05d62ce82c3027a15ba095c0530c3e184421684c30186041c16f82e105b200943b7802d006204ac18282fb050904ae31f861105b20b840c787471cfa0e7c05c8003134a216c15389a3134e06dc7aa405381860b6417082df021a0ba402982948187011c16c842d20f6046a018c04705c20b7c16c86110c7e10b430f831304b600c40298d4d05220432018c26104b605dc18782df006216742b48288812b26943248781133a269c4c98225028e106429585b3138500c616c82df0b120e7c80180311062065445f4047808e0b7c170809500f604aa04ac04705c20b7c095817505be0b8404a80c30e1105d616f85a10359030e21684c10b4631540f1409585be0094229844f032611c424482d9012a083411182d911a60b6410b88cb1f76233a04ac8fd0b460a52023c02505be0b64029805500ae01440f680310cba12240c98294804b0b7c012804700a710b42d180950242014c47e404785be0094018804700a2030c418833681870b7c012804700ae00c424482d90529011e012854f05be00c424482d9091610b4023822708b9011e261830f03d100c600f8019085a116432e84c303da0ebc60c82e90295009617086110e5600940188487024a12ec1a382aa80630b7c1708025005a0d74308872b05b20c3c061865d0b3a168404f81e9200e0bd41558e29008e1c2c0d883810356073412186a306ce13ac001858902ea00c44d189a70b563a62018cd271b8635846fd8249006237fa01ec59d0b42162432e803c808f0b7c012830f0186197404f81e90c7e1684308872b1ce60aac71482f505f2167434c900705c200b40e08bd9060e0a1c12d839f0b9e1ec4418803d85b211c4001899305c21c8419882f9008e0d3401e8d60869b0b641db89a70cc60d320f5c2e105be18fc33682430b9d030e18780250c221cac18281e90ce607ac61886990bf2030a0d1c58905090096012830f0345009601286110e56316c09284bb0e1e28f211dc2251ee600ba113c05303a7041c14a413d8cfa08ec037411b861e22fa070c02d1ed20432013c13d0cfd0036189800d08a6074a006c30f001a009c09782e10c7e31e2013c313001a18fc1ed801b215200140888021005210e401380e1081e0b840de868f022e0eec3959060801b0c4c002811108a61154113830f001a41841a8825f0cfa046c45a435185c20014088861f044e04bc31f843900520c3c010801b004e03842078247061206f43478e4104ce1d8c45a434d8c921e0c38884fd13350d2e06b84b08673033c60c81338672)) (q (ReplayFast.packedGroup 6 0x3e731801d000e0bdc216802719ce0d9c0038027214e00342168ce7004a042407d821d0c3e00b400784d3040e0a441fe826c801f0094261800f0e1e055c3a2400f805610b4006821d01f6001c01390a7005a339c00e800f02920042007c02b085a003410e80fb004e429c0168ce7003a003c0e58011857a25ec10d8030801f10b4006821d01f6009c853802d19ce003c0b38a3101be025c15a8010801f10b4006821d01f6009c853802d19ce009401f8405001d00fe216800d043a03ec01390a7005a339c0128e39001f003c45d897a8057009420a4027890e11c42618e63001a10b410e802b004a042407d801d0046001c30f80270692137420a803f0b46168415f90a7008e18ec02187cb120a0b8c10182670ac2075c06b86490ef2381c3eb813b13e5011e23383010745009e22984c31cc60034216821d0056009408480fb003a001c30f8037082a0afc1ad8185214e010c013832d08ce0c042694043800e10b430f863b0f960b8c2f98207045900fe012800d085a087408480fb0086011c15f803e808f429c6c94043a14e009420a84c308a6003442a842d043a042407d801d000e187c0138467060200b426982031dad00fe003842d0c3e18ec2e982e303fa20aa01bce63003a001c17b402b82aa01bc060818e804b003473184c3000e10b40128453004a09e434f82a50ca611a42318e510d020ef4397816b0d8e01841af4025988a194c3028e5100123a14404874908de082c52b8d68803b008c003842d0c3e0c7c00e8611069208cc16e8008803b130c012400d898600340c0817b003a3d4c3a58024804f14b42c4401d9cc6001c17b800d03020afc08480fb00fa0074116828b005619540748367085a187c81f8ce6803b398c00382f7001a0afc0bd802317c60d6a006c027003a00a401b819d058e003201bc42d20f600741c385b7004e130c7d98c5b000e1fc40eb80d7030e2d7420c8b2e803b10b483d84c31f66316c01b801d072a2234111803181d6075a00ec007004e00dc15f842d20f63f3423884c31f66316c011801d01223cec1c7804b032a064c15b828704d6070413a80bd065a3d7c2b084a9098e075c08086490f061c440188d6709fa290201bc027057e10b460d80970b4601f40118007191200445f1802d02e21cac766800880632ccc20c8b5e804f001c2618fb31cc60bda011c651000e008c2448d630e56009426185850912358c31b8005064615fc19c40258e561c3c21140238ca20094395802300d6088c00380250046040410a40238ca2001c01280450e56152401381950045009e0038025008a194445d84d10e5615241908281004e1dac01840278202335c44a8045038207640e58027106a106441240278202335c44a80450c6e095c2b2823f004e41c4263877d030e2d72011c0230ca222ec73184d10c6e001c15f8177006207640e5825700de15942c481368047194445d872b0c6e10b430f802303fe081c4bd907b057e193c018c61f098615ac0b98637000a1944003842d06b60654359907b01f6003442a808c804b009430f84c30ad6335c26881d6804f02f40414025800a234a008cedb051d0036822873e8017035c4654007861e009c006800700160c54012863f085a187c12d803104aa00dc0f8865500221d2c00183e71f4d00de003831500160034002825b006e00fc0084037804e130c31f8025000e0c4c12d8031000a1dbc01b80f880630034003800b062a009431f842d0c3e010c0f88655002209540184043804e130c1898007004a18fc216861f024a41ec2de8e73200e061407c8255008635ac5cb404394a60dd40df878a807f085c0bc89f10ace29aa013c30f0c3e10b431f80250016001c0068315004e32cc1b9818a806317b4001402784b6004410b88ea8023096411c400d800e0884006872b085a009430f800d187218fc003831300160c543a2839500221174164802709a607bc1878160804f002c012800d1966143c003820d062a03f407d830f11a6085c34388e480230c4c261801103de03f408d4011885a009430f800d187218fc25a84c3000e07fc008807b1df200b40568ecb01d90046003865d085a009430f800d1872091c31f81ff04aa01fc62e8027005900363298007073e0e84728902f04b20bfc3c840078022001c006848b1cc6009431f842d0c3e306422b81030cba195c07f8893172e081c07b4011800e0034618840f091604b40058025085a25ec830870906ce027c07b802d205619741bc805100961d5414786a102c9001e006848b025a10b42d1832f149a0e2c0ac8006801b0c3c018801100160c54012800d05da316c216861f007e195432e85a3187211741ca8051048e1b4c11b8294807f10b4006803f062a41ec01282ed1a9a0a5201fc011001a316c18a803f0982130c03582a103ad00fe01888f70016187c021867d07ce197c01f82ff0011010e005861f0cbe194c29d897b1ca20fd2018c011001a002c21680310caa195c22e814105de010c32883e7001201240528f4d0399010e32a82bf05120a3c5c0867d07aa0f043418ee91ad900f6224907a80630044012842d0c3e3902013c63f025e40c41844011804a003400583150c7e10b430f80110b1216741618289051e00c40bf80268063195c22e830f07ce002473b80a4804f18fc216861f1966081c290801f06d616dc83d80c50135) (ReplayFast.packedGroup 6 0x187c3008247062618f435081bd08de14242494019805a17fc2fd8019016a02f4130822e803301ec016865b0c3e1964310857d07420c4c1eb80190042082484d8fd7022a066a03dc02d0cb6187c310807b01960c4c0f28fd7074202fa03dc61b0c3e0c4c021807b042e022c03a808d89260984669408b8cb602a203dc3130cb6186c30f807b0926118c284407b8cb61434021802d0c3a186c30f81d704c2097c1cf88eb028a0ec2016c61d0c3601ec2c4802c810f196c84e90a48103187c42f402d80f6187430d862103f6021c040865b0c36187c32c862106a60d6465b8c4d057e0c3c127825f063a24d46408bb704fe0bc40a18c1d0336036c81b802c810f022c03d8081010e186c2e583b719b9022e03d861d0c36022c3ba800304be01f2045c61b00f6020455b861b010218844f38089883e010a043c07b0107187430d8002810301ec30f803103c2172c66e82a70c4202040a3861f00621874041876516cd020e30f803103c2186c3108101004e1e04344810b05e5020630f80310c4202042d985a914090206310814680f7097c13086590bca0b340408261010601ec41182cf033e19642088d72810b09546344083859a0204411821704c21fac03ecbb700fa010a040c2cd0626186c3108045134901f641783a9198101ee161861b0f8101b632c80ff0431010e036831f008501b60028992808700140368043118101b603d852300da00144dd404380f60a0c08080270ef61d040f0807d195618943a8800512360cac006804280fb00140a3407b800a2304141800512360544194404980920892018c07b00fa05440188101002e013e002899c806300c40a8807c806301f40188017000a0204027407588f201d2027c997134603bc027408180fa00c400b80050c4608944ce8217132e1b844ca404f842e265c4ce871509020ddc3fb8994806300c403d84bf002e190408282f68063013c03d807d000a0204043834500620b442838758810312fc3b88fd680fb005c173404f80f6016403e8343068a18dc39b804f010e00142038ff880fb00143d6843f00f7005c1084059808a005e02c803900b2001400b83331169005e03d8017000a01f405880bb013901f602c807b009e1d6402c851700fa01ec07586370af6087c12587e10cd6157a03ec05900f6013c03e87c501d618dc002866f0102057c7b7408188e63d0445a407d81b201ee02c86f9000a0c34017405980b20d048424059861e035c0408083061e0164002807b03c202140e081d500fa18dc33884c71a020892042c83b00f701ec187858b00b207640ea833f000a022464c8e7f17b231740428fd681130164187808300f600142c581d901ae02dc04582e501420222042c00d00b101f6006834a80f7020c18780d700b2001403d8085016201f404b8089011730846084089844a08c4017407d80b2005c16a82bf0cba0cfc62e8ed5051d01ee03e807b147e063a042c059002e0ad473f808b019a0964137408380b2005c62081dd010602143f084e3056a1c9c1ad408586821f32041c30f01050166002830f0015005e2748085194a035c00b80050fb6022425b856b0c0217ec02c84ab0ce219b473f82c5186602847104089994a035c00280170a92232a042c017194a020e06b8081800a248a00bc0810c3a133448187f50682005c04184b706661e7c28b86a4802f415c5a78bad002e049a041c6370c3a0014328810f0e51020630e8005099a240c0e284e90f6602040758cd901ca049a040c33301c501fe33280ea80f301fc166807880ff1604389407983520b9a03bc41f04b901c60a384131169009e013807119ae085c38f8005000e24b2038c027000e01c4002892080e3085c324847f004e001c002891a804f085c3248027000a0fda013c07109be001410b864908e2009c047407588fe0972038c2170c921c7c189820e803b00742264061803a3c3a02ac01d1a09014e00e8f7c80a30074555404d803a0aba025c01d1d2d01267b98ff4808f2a9c11a8a88808708ac1bd8212807f123426f80f10ee900f600289dc806f00144cc4031815e02c47fc402d9c160442015c0d305d625f2013c4bf1711009611188b4803b00ac00e8027005a035c3fc8629004a0aea015c00500561f9437c802680570074012802b0c8a15d400287c880570074015802700ea01e403b85f10c52189401b8217000a1f443f68db1194a169c2638031028d00de00287c280631cb4251402b803a009c01580d7000a1f641cd861d0072125445a402b800a009400e82b90fda13340134025804e00ac012877b000a1f643a88bff028d0096002877b006218743a8801d0c8201e403b82f3009e00946d884210b4e051c03885150b2d00963bd822507361b8c03a80790fda30b401287d080631bec01f80050f5600143cd85a1000a1b8c19085ef00ea01e4018402b8ef61b8c013801d00ea01e401680d7006e00f43dd8043000a00ac3cd83210bde00c2021c77b0df600fe002807500ee1f0c5f387ec807b1d4403c80770b2616547b884a10bea01c42d3803d000a1fb201ec6fb00ea01dc31a8c230cdd00de00287aa80631f3c5f287d0805b0c3c013402b800a1f6200ec01d004f00143e3401d863e0072012c4950f35007600287e8802300144de400f800a265a006c00d0986003c0c88097085a41ec0c683691ea200dc13984eb0079))) (q (q (ReplayFast.packedGroup 6 0x2c4f7857500323a943bc8e07003a051a00cc48508fe11e404c822509222732005c31701ae248c021831701ae0b344c6800b0032003405589c0803300042ce831d092a026400184851c0a1dec13d800d088a2732001c037063e00dc002800313ae0a5c01e4003807a000c1148005123d000e00288c68003000400f85ff0bf6006c00182510abd000e01480430002006432c85e90cb6187430d861f0006201466e8ca919820fbc2ee82928037099400f4001803e196c32c80430056058c0ac826500022fe40cd83ab00522fd2000c02b003e00cc32c8019005a0c741898251051205640a98163026a006c000861b0c4201046518c1718f60aa46588c0f20f2234a019c259003d00b600f802b02b2058c00d80430002006430e861b04ca00b40208cd30dca210a016c65b17f21434850402b8036000400f865b0c36187c31082a311a5006e000801f0032186c32c862102ba096433e828f1255000600f80190c3e196431080310002057412c801b0cfa0a3c496401b8b4e00ac323801f000209640ae80c700de19f400d826504a200b40a781e117be31a464080e7183900b6177821703bd00ae01584710f4e11c400f800104b2057400c865901024274147828908220a745ec402b8b4e131c01581e10f2500ae00c8659003e000412c80c703621dcc144815d0c3e00ac018886508fa2592015c0190cb2007c0008259018e06c43b9828902ba187c018861d0c4200ac1328971066a334a015c0010a0200d2000c1e10002010401584c70c3e00c42d3801f0f2600b40b1826519a500b600f865b0c3e188415188d48003007c32d8659000205640f0826503350006021801f0032196c30f86590c4219f412c82a3039200ec5f7800117d209940cd8575055900ae019802b0c3e007c32d85fb0c42180401a802d054500ee00f861f0c42056408840338056187c00f861d008601d401a8033215632f201ac01f0c36187c0b184928067187c30e8c4904ba0df4483402d82a611ba015c65b0a1100a600f861d0c3e42aa010c3a50085007e00f80430766007c02180210032196437285e9074a048c5d4401f803e00ac5d7401f803e187430f8029005632f41c885e706ce11b41ec8bdb0efe305c08e8bf88057118c00f40298752010a00fc029003e2e3c0158469175d00a6021801900421b9432c85e9003e00a401583a9024611a465e40298086048c1d48c12803f008400c86e50afa175c402801f005a00a40d38bb3023e331a016c0210bae00645d1811f193d00a6010801f008601742eb83a917660ffc026401f8032008432c85e90dca364400f802902462ea465f83ff034e00b4029825318ed00b630f8621026a04e40898bf4805717ec300847100560464237402b8cb611c4282861b0c3e00ac5c780411716053441e402b8766010a010c0430042006430e861b00562e740168ba90066099c5cc85890a8200ec2f38b868067187430f802b005a2ea41b38e82805b00ac1d38bb704b600ac1d38bb70c3a186c2c4854d177610042a083a5175e00845ce861f173211a402a8b8f034e06645d98b950a0238d2015c02b0042187430f83a9076a00b46408c770722179c375812307b22f346298c850bba0ab2016c02d04b6019a016c3b30752008400c861d0c36187c1338589005a317c63183670bce048c23184690efe2f2c6358c65180a2fa420081a700e500b62a083b3075233a436b8ee51d52151c3488bc9005a32f42a684691986118c609840100a232fa016c61d0c3e0e441ec8dc1026a187c310861d048a179c0008bdb08d204e45e1402b8042006430e861b0c3e2e8c638802b0d223b9402183a9076a327465486eb0b12417c62c402b8032187430f8621126632740168ba50b5e01a45e78c5917a600cc09a8bef00563b140888097073100b600c8933193a187430f83b319460d9c2f3877f17de0194234813918190086129824b003200b4010861d0c36188401a8e0111b20c0c0fd801900b632a465b8c1d034a018403e8cdc806b094c1258019004219641448035195231a464a807d100a33740b48cca806b187430d81e10ead00b6010825301062eda010c057005a00842a9855b19ba00d41258c68806b177430e861f006a0ea466083910bce0f641568bde806b00d42ee8694804300b40104057805a00642a98ca8805b00640168057174500b60168057876a010a016c61d0c3e177c02183a717520e442f386e707b22e1c02b82ad173100861298bb680330064187824f005a0e8400c831b00320c7400c802100da0744043826104be00645db8c81189a11a41a98c1d0e6a32da036c61b0c3e20f4046402184be186c30f8043004220f424983b5175d008600c865b03a2403200cc62100320b0c48c401984c20084016821910f601b416980c91c46006432d86590086208c09a807b189a2edc04283b31792334c348846902b63a7c60e8d75033501ee02186211346187430d85710aea25ba036c5ff0bf602f411740218032186c17b802d00420064858806d037a06e42fd860108de09840da81af039e01ec021865b0c3a186c12f8c1f076a2e545d984f912123b3c483407b826a196c32c8c4d186a30743fe8e4704be056c34b8bb707e6066a036c2b30ec609341a74021805a17fc130824f04aa3fac03683a10ec642140e64019803204c405d80b3005a196c2fd86030c36) (ReplayFast.packedGroup 5 0x11bc6d688090dde043405980b9015a02ec0068b1505a601bc70c902f002e09042bf8266803712241c186331ec640aa00cc4891a42306405186330266001e0028315000e004a004c47b0085000e001800905e5000e0058003003a003a008c325002100562c38010800300046714011800a00260018013001200740114009803e09c42ce831d04fe124c41e80230012006c00a80110722009400c8189030619f435a4025858e378402185771ab6096468e80630e99008e18b800a803f007c09f857d058e16742f4802500460cea012c2c70b3a10442f4401f853e16c2001c0031349004e001892a8023000c0b6400b91a6000e0058011000a000c46540118072002c10f400f81120892005c00f063a0c3c005400f800a000c4ce81511231000e0018013001a070c00180070025000e080800f0006009c3bc8e070ef61d440128011003e18940148a7514ee20a419381f680530dfc0028276803f00440188ab5002200940188217004e1dec3a08523008e32aa008c0110616051a008c00f004e1dec3a08cad0085003e00780250021003e001800513a2003c4cb801d083a0972007c0051189000e0028217004e1dec3a08003041a314418789a080070c3c013877b04f6010c00f8003040a003a00fc013004a007c0354025852e001408080270ef61d0417e820d0ea2051c0098513042e32ac1bb816f117d004e14b82e68013007432a86510ca6195c0018029057e2274144800903aa0c441ad84dd17c613cc351818d02b21cba004c0290caa0afc1478091027a00a432a82bf05122e041478091113a1a0c1ea805f001203d41ad8f230026012a004c65306aa05f400482a50d463e7c1e4802480530c7412c8653075a195c329865506aa0b541a9824b034203d404b86830b5a3c8c13e86ab0052175c740804d08061a9a014c5ad0ca241ac012c3fb0095007e2ce801e80030004180401f8002125200dc001216900660008b8c802b000432f400b803200143208043001615d4179400b801600541118019000a006c06880430c820bcc018841f044a01c4496401b8016006c00a80050049006e00581511cc6006c021800503c20164022801f028e0264242892d003200147ed8795054e36cc024401f80320b6a00dc00b0252096c00ac00b01d6006c00a8019000a010c00f8921083e24a200fc045003b1f8423184988037002c00d82b10c1a01fa00dc00b0032006c0758005008600bc45a819700ed006e00580430032001432082f305ae011407588b5032e0ff4134814708f21d7c20f89e08033002c37c804480170404005401780023cec1dd400b809e035c00b831700861f5c4c689f30c52)) (q (ReplayFast.packedGroup 3 0x98c01780011be1000e00882250006007a008c00f002a008a007c0130022003a006c02d001a003e002802b001d008e0448022801f003c011402f800a16cc0a3401b8036007a001c03f000500b603c80028027004c48c402b9f02000a014c64b0005009e0098348804b004c4cf40238026268a00fc013134d007632680028037004c7fb40198646000a00bc3150005004e18f8002801b1614001400b8afe000e0028002800f00140038013001a002c003c323000e08cc2bf8018800f028c00380170531001e19180050c6612240038f530e2e033a00bc42d0912130422c838306da001c3198323000a3f54051831f0036) (q (ReplayFast.packedGroup 1 0x6400b800d002a026400d8009139a274401082008003000c33080170036003c129801d004e376412d8dd103e6099468a86a9001600a437b86cf1dca) (ReplayFast.packedGroup 0 0xa003c0058025000e00040018661001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30860 : (runProg 6 (evenMask 217) (s30860,get4 s30860 0) p30860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h29 h30 h40 h64 h84 h92 h93 h99 h100 h104 h107 h117 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u26 := (R u62 (R u30 (R u29 Z1507 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have good : Claims4 f s30860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4432 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5414 u26 26) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6172,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4831 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5612 u32 32),Z1115,Z1115⟩,⟨Z2260,Z6442,Z2260,Z2260⟩,Z3324⟩,⟨⟨Z479,(R (R Z5001 u14 14) u100 100),Z479,Z479⟩,⟨(R u92 Z1373 92),(R Z5697 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2487,Z6766,Z2487,Z2487⟩,Z3610⟩,⟨⟨Z683,(R Z5311 u22 22),Z683,Z683⟩,⟨Z1735,(R Z5870 u117 117),Z1735,Z1735⟩,⟨Z2703,Z7143,Z2703,Z2703⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5446 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z6232,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z310 7),Z4866,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R (R Z5639 u32 32) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R Z515 u43 43),(R (R Z5201 u22 22) u26 26),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u92 Z1439 92),Z5725,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2556 u117 117),Z6870,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5348 u26 26) u32 32) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5984,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u126 Z2816 126),Z7234,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4076 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4695 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z5488,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2140,Z6308,Z2140,Z2140⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4940 u14 14) u26 26) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R Z5656 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2391 126),Z6622,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3430⟩,⟨⟨Z555,(R (R Z5241 u22 22) u32 32),Z555,Z555⟩,⟨Z1589,Z5773,Z1589,Z1589⟩,⟨Z2613,Z6899,Z2613,Z2613⟩,Z3776⟩,⟨⟨Z758,(R Z5367 u26 26),Z758,Z758⟩,⟨Z1888,Z6032,Z1888,Z1888⟩,⟨Z2858,Z7387,Z2858,Z2858⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4777 u22 22),Z141,Z141⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5591 u32 32) u100 100),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6380,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3211⟩,⟨⟨(R u65 Z422 65),(R (R Z4981 u14 14) u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5681 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2434 107),Z6713,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3517⟩,⟨⟨(R u92 Z591 92),(R Z5270 u22 22),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u1 Z1668 1),(R Z5847 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,Z3823⟩,⟨⟨Z803,(R Z5398 u26 26),Z803,Z803⟩,⟨(R u40 Z1937 40),Z6098,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7708,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4299 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4455 u32 32) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R Z5432 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6184,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4837 u32 32),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1124 u94 94),(R Z5616 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2271 107),Z6452,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3335⟩,⟨⟨Z485,(R Z5040 u14 14),Z485,Z485⟩,⟨Z1393,(R Z5701 u100 100),Z1393,Z1393⟩,⟨(R (R Z2504 u104 104) u128 128),Z6775,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3632⟩,⟨⟨Z696,(R Z5317 u26 26),Z696,Z696⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R Z2713 u100 100),Z7176,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4535,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z5450 u100 100) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4891,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32),(R (R Z5643 u32 32) u117 117),(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32),(R (R (R (R (R Z1203 u8 8) u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2342,Z6526,Z2342,Z2342⟩,Z3384⟩,⟨⟨(R u107 Z523 107),(R (R Z5205 u22 22) u26 26),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u30 (R u29 Z1450 29) 30),Z5733,(R u30 (R u29 Z1450 29) 30),(R u30 (R u29 Z1450 29) 30)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6884,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R (R Z5352 u26 26) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1831 40),Z5998,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2826,Z7279,Z2826,Z2826⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4709 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u67 67),(R Z5495 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6338,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4945 u14 14) u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R Z5660 u100 100),Z1224,Z1224⟩,⟨Z2404,Z6664,Z2404,Z2404⟩,Z3469⟩,⟨⟨Z573,(R (R Z5245 u22 22) u32 32),Z573,Z573⟩,⟨(R Z1601 u93 93),Z5780,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2634 u35 35),Z6906,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3787⟩,⟨⟨Z785,(R Z5372 u26 26),Z785,Z785⟩,⟨Z1897,Z6044,Z1897,Z1897⟩,⟨Z2869,Z7464,Z2869,Z2869⟩,(R (R Z4267 u26 26) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4787 u26 26) u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1023,(R (R Z5595 u32 32) u100 100),Z1023,Z1023⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6394,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4988 u14 14) u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5685 u100 100),Z1322,Z1322⟩,⟨(R u107 Z2439 107),Z6731,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3545⟩,⟨⟨(R u29 Z615 29),(R Z5298 u22 22),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1692 65),Z5855,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z7041,Z2671,Z2671⟩,Z3830⟩,⟨⟨Z807,(R Z5402 u26 26),Z807,Z807⟩,⟨Z1960,Z6114,Z1960,Z1960⟩,⟨(R (R Z2928 u104 104) u128 128),Z7774,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4307 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4467 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5437 u32 32),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6200,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2960 121)⟩,⟨⟨Z290,(R Z4843 u100 100),Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R Z5628 u32 32) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2281,Z6480,Z2281,Z2281⟩,Z3351⟩,⟨⟨Z489,(R (R Z5052 u14 14) u117 117),Z489,Z489⟩,⟨(R u92 Z1426 92),(R Z5705 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R Z703 u94 94),(R Z5326 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u100 100),Z5964,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7202,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4631,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5461,Z910,Z910⟩,⟨(R u121 Z2117 121),Z6280,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z322 71),Z4901,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R Z5647 u32 32) u117 117),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨Z2347,Z6586,Z2347,Z2347⟩,Z3390⟩,⟨⟨(R u107 Z538 107),(R (R Z5210 u22 22) u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u29 Z1464 29),Z5741,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2589,Z6888,Z2589,Z2589⟩,Z3741⟩,⟨⟨(R u71 Z740 71),(R (R Z5357 u26 26) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u40 Z1835 40),Z6016,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2833,Z7328,Z2833,Z2833⟩,(R (R Z4208 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4738 u14 14) u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5502,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2175,Z6348,Z2175,Z2175⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4949 u14 14) u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R Z5665 u100 100),Z1228,Z1228⟩,⟨(R Z2426 u43 43),Z6690,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3489⟩,⟨⟨(R u92 Z578 92),(R (R Z5250 u22 22) u100 100),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1605 u93 93),(R Z5828 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u99 Z2647 99),Z6931,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3803⟩,⟨⟨Z794,(R Z5379 u26 26),Z794,Z794⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R Z2875 u117 117),Z7535,(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4283 u26 26)⟩⟩,⟨⟨⟨Z194,(R Z4793 u26 26),Z194,Z194⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5600 u32 32),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4992 u14 14) u100 100),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,(R (R Z5689 u100 100) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2446 107),Z6747,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3550⟩,⟨⟨Z632,(R Z5302 u22 22),Z632,Z632⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5860,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2678,Z7055,Z2678,Z2678⟩,Z3839⟩,⟨⟨Z811,(R Z5406 u26 26),Z811,Z811⟩,⟨(R Z1972 u104 104),Z6128,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),Z7793,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4319 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4492 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R Z5441 u32 32),Z895,Z895⟩,⟨(R u40 Z2041 40),Z6220,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z2964 121)⟩,⟨⟨Z294,(R Z4848 u100 100),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5632 u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,Z6492,Z2313,Z2313⟩,Z3357⟩,⟨⟨Z493,(R (R (R Z5195 u22 22) u26 26) u32 32),Z493,Z493⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5712,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2541 121),Z6855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R u7 Z710 7),(R (R Z5344 u26 26) u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨(R u126 Z2809 126),Z7223,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z940 u20 20) u23 23),Z5481,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6292,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z5651 u32 32),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2384 126),Z6596,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3424⟩,⟨⟨Z548,(R (R Z5236 u22 22) u32 32),Z548,Z548⟩,⟨(R u29 Z1569 29),Z5751,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2608,Z6893,Z2608,Z2608⟩,Z3760⟩,⟨⟨(R u71 Z748 71),(R (R Z5361 u26 26) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨(R Z2848 u23 23),Z7373,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4236 u22 22)⟩⟩,⟨⟨⟨Z87,(R (R Z4768 u22 22) u26 26),Z87,Z87⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5507,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z405 1),(R (R Z4954 u14 14) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),(R Z5669 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2430,Z6704,Z2430,Z2430⟩,Z3501⟩,⟨⟨(R u92 Z586 92),(R (R Z5255 u22 22) u100 100),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1649 92),Z5836,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u99 Z2656 99),Z7007,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3809⟩,⟨⟨Z798,(R (R Z5393 u26 26) u117 117),Z798,Z798⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u40 Z2884 40),Z7601,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4798 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5606 u32 32),Z1105,Z1105⟩,⟨Z2256,Z6428,Z2256,Z2256⟩,Z3319⟩,⟨⟨Z472,(R (R Z4997 u14 14) u100 100),Z472,Z472⟩,⟨(R u92 Z1368 92),(R Z5693 u100 100),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u40 Z2463 40),Z6753,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3579⟩,⟨⟨(R Z651 u93 93),(R (R Z5307 u22 22) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,(R Z5864 u117 117),Z1723,Z1723⟩,⟨Z2693,Z7064,Z2693,Z2693⟩,Z3858⟩,⟨⟨(R u65 Z840 65),(R Z5410 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1976 u104 104),Z6154,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4448 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5415 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6176,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z247,(R Z4832 u32 32),Z247,Z247⟩,⟨Z1118,(R (R Z5613 u32 32) u117 117),Z1118,Z1118⟩,⟨Z2261,Z6444,Z2261,Z2261⟩,Z3325⟩,⟨⟨Z481,(R Z5020 u14 14),Z481,Z481⟩,⟨(R u92 Z1375 92),(R (R Z5698 u100 100) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2493,Z6767,Z2493,Z2493⟩,Z3613⟩,⟨⟨Z687,(R (R Z5314 u26 26) u32 32),Z687,Z687⟩,⟨Z1743,(R Z5871 u117 117),Z1743,Z1743⟩,⟨(R u84 Z2705 84),Z7146,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5447 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 (R Z2053 u8 8) 40),Z6236,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,Z3018⟩,⟨⟨(R u7 Z311 7),Z4867,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1175 71),(R Z5640 u32 32),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2321 u61 61),Z6518,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3376⟩,⟨⟨(R Z517 u43 43),(R (R Z5202 u22 22) u26 26),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5728 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2560,Z6872,Z2560,Z2560⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R (R Z5349 u26 26) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5986,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 Z2818 126),Z7257,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4699,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z5490 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2145,Z6316,Z2145,Z2145⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4941 u14 14) u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),(R Z5657 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2393 126),Z6626,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩,⟨⟨Z557,(R (R Z5242 u22 22) u32 32),Z557,Z557⟩,⟨Z1597,Z5776,Z1597,Z1597⟩,⟨Z2620,Z6900,Z2620,Z2620⟩,Z3778⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),(R Z5368 u26 26),(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨Z1893,Z6034,Z1893,Z1893⟩,⟨Z2859,Z7397,Z2859,Z2859⟩,(R Z4255 u26 26)⟩⟩,⟨⟨⟨Z156,(R Z4782 u22 22),Z156,Z156⟩,⟨(R u84 Z1015 84),(R (R Z5592 u32 32) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6386,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3231⟩,⟨⟨(R u65 Z424 65),(R (R Z4984 u14 14) u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R Z5682 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2435,Z6714,Z2435,Z2435⟩,Z3519⟩,⟨⟨(R u92 Z592 92),(R Z5275 u22 22),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u1 Z1677 1),Z5850,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2667,Z7037,Z2667,Z2667⟩,Z3824⟩,⟨⟨Z804,(R (R Z5399 u26 26) u117 117),Z804,Z804⟩,⟨(R (R Z1949 u46 46) u54 54),Z6100,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2911,Z7728,Z2911,Z2911⟩,(R (R Z4300 u26 26) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4456 u32 32) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R Z5433 u32 32),Z859,Z859⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z287,(R Z4838 u100 100),Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5625 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2272 107),Z6460,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3337⟩,⟨⟨Z486,(R Z5044 u14 14),Z486,Z486⟩,⟨(R u92 Z1421 92),(R (R Z5702 u100 100) u117 117),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6778,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3635⟩,⟨⟨(R Z699 u94 94),(R Z5320 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨Z2732,Z7177,Z2732,Z2732⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4552,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R Z5451 u100 100),Z907,Z907⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),Z4892,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32),(R Z5644 u32 32),(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1204 u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2344,Z6528,Z2344,Z2344⟩,Z3385⟩,⟨⟨(R u107 Z526 107),(R (R Z5206 u22 22) u26 26),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u30 (R u29 Z1453 29) 30),Z5736,(R u30 (R u29 Z1453 29) 30),(R u30 (R u29 Z1453 29) 30)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6885,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R (R Z5353 u26 26) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1832,Z6000,Z1832,Z1832⟩,⟨Z2827,Z7292,Z2827,Z2827⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4716 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5496,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6340,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u92 Z3106 92)⟩,⟨⟨(R u71 Z368 71),(R (R Z4946 u14 14) u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z5661 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2411,Z6666,Z2411,Z2411⟩,Z3471⟩,⟨⟨Z574,(R (R Z5246 u22 22) u32 32),Z574,Z574⟩,⟨(R Z1602 u93 93),Z5788,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u99 Z2642 99),Z6919,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3789⟩,⟨⟨Z787,(R Z5375 u26 26),Z787,Z787⟩,⟨Z1898,Z6046,Z1898,Z1898⟩,⟨(R Z2872 u117 117),Z7466,(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R Z4268 u26 26) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4788 u26 26),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1046 u22 22) u23 23),(R (R Z5596 u32 32) u100 100),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6398,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3257⟩,⟨⟨(R u65 Z431 65),(R (R Z4989 u14 14) u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1328 92),(R Z5686 u100 100),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u107 Z2440 107),Z6732,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3546⟩,⟨⟨(R Z621 u14 14),(R (R Z5299 u22 22) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1694 65),Z5856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z7042,Z2672,Z2672⟩,Z3833⟩,⟨⟨Z808,(R Z5403 u26 26),Z808,Z808⟩,⟨Z1968,Z6120,Z1968,Z1968⟩,⟨(R (R Z2929 u104 104) u128 128),Z7775,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4308 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4472 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z5438 u32 32),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2023 71),Z6202,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z291,(R Z4844 u100 100),Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5629 u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2294 u100 100),Z6484,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3352⟩,⟨⟨Z490,(R Z5054 u14 14),Z490,Z490⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5706 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u57 Z2512 57),Z6848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5340 u26 26) u32 32) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u100 100),Z5968,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7216,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4648,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5466,Z915,Z915⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z324 71),Z4903,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),(R (R Z5648 u32 32) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2377 126),Z6588,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩,⟨⟨(R Z540 u67 67),(R (R Z5218 u22 22) u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5742,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2590,Z6889,Z2590,Z2590⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R (R Z5358 u26 26) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z1836 40),Z6018,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2836,Z7335,Z2836,Z2836⟩,(R Z4221 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4739 u14 14) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5503 u117 117),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4950 u14 14) u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,(R Z5666 u100 100),Z1232,Z1232⟩,⟨(R Z2427 u43 43),Z6694,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3491⟩,⟨⟨(R u92 Z580 92),(R (R Z5252 u22 22) u100 100),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1637 92),Z5831,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u99 Z2649 99),Z6967,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3805⟩,⟨⟨Z795,(R Z5380 u26 26),Z795,Z795⟩,⟨(R Z1920 u117 117),Z6058,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2876,Z7537,Z2876,Z2876⟩,(R Z4285 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4795 u26 26) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5602 u32 32),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2253,Z6408,Z2253,Z2253⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z462 u14 14),(R (R Z4994 u14 14) u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1361,(R Z5690 u100 100),Z1361,Z1361⟩,⟨Z2451,Z6748,Z2451,Z2451⟩,Z3551⟩,⟨⟨(R Z646 u93 93),(R (R Z5303 u22 22) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5861,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2680,Z7056,Z2680,Z2680⟩,Z3840⟩,⟨⟨(R u1 Z814 1),(R Z5407 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1973 u104 104),Z6136,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2945 57),Z7796,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4320 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4495 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z5442 u32 32),Z897,Z897⟩,⟨(R u40 Z2042 40),Z6224,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z295,Z4856,Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5633 u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6500,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩,⟨⟨Z499,(R (R (R Z5196 u22 22) u26 26) u100 100),Z499,Z499⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5713 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2542 121),Z6857,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u7 Z713 7),(R (R Z5345 u26 26) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),Z5976,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2812 126),Z7226,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4679 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5484 u117 117),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),Z6296,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4929 u14 14) u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z5652 u32 32),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2386 126),Z6600,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3425⟩,⟨⟨Z550,(R (R Z5237 u22 22) u32 32),Z550,Z550⟩,⟨(R (R Z1578 u23 23) u32 32),Z5768,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2610,Z6895,Z2610,Z2610⟩,Z3762⟩,⟨⟨(R u71 Z749 71),(R (R Z5362 u26 26) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1879,Z6026,Z1879,Z1879⟩,⟨(R Z2849 u23 23),Z7375,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4771 u22 22) u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5587 u32 32) u100 100),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R Z4963 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5670 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2431,Z6708,Z2431,Z2431⟩,Z3503⟩,⟨⟨(R u92 Z588 92),(R (R Z5256 u22 22) u100 100),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5838,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u99 Z2658 99),Z7012,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3820⟩,⟨⟨Z799,(R Z5394 u26 26),Z799,Z799⟩,⟨(R u40 Z1925 40),Z6086,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2885,Z7603,Z2885,Z2885⟩,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4800 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5607 u32 32),Z1108,Z1108⟩,⟨Z2257,Z6434,Z2257,Z2257⟩,Z3320⟩,⟨⟨Z473,(R (R (R Z4998 u14 14) u100 100) u117 117),Z473,Z473⟩,⟨(R u92 Z1369 92),(R (R Z5694 u100 100) u117 117),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u40 Z2472 40),Z6758,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3591⟩,⟨⟨Z679,(R (R Z5308 u22 22) u117 117),Z679,Z679⟩,⟨Z1724,Z5866,Z1724,Z1724⟩,⟨(R u84 Z2696 84),Z7067,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3859⟩,⟨⟨(R u65 Z843 65),(R Z5411 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z7842,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4355 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4451 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5416 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R Z4834 u32 32) u117 117),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1121,(R Z5614 u32 32),Z1121,Z1121⟩,⟨Z2262,Z6446,Z2262,Z2262⟩,Z3326⟩,⟨⟨Z483,(R Z5035 u14 14),Z483,Z483⟩,⟨(R u92 Z1377 92),(R Z5699 u100 100),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6771,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3620⟩,⟨⟨Z689,(R (R Z5315 u26 26) u100 100),Z689,Z689⟩,⟨Z1744,Z5872,Z1744,Z1744⟩,⟨(R u84 Z2707 84),Z7148,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4532,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5448 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6240,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z313 7),Z4883,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1177,(R Z5641 u32 32),Z1177,Z1177⟩,⟨Z2334,Z6520,Z2334,Z2334⟩,Z3378⟩,⟨⟨(R Z518 u43 43),(R (R Z5203 u22 22) u26 26),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u92 Z1443 92),Z5731,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2570,Z6879,Z2570,Z2570⟩,Z3713⟩,⟨⟨(R u7 Z722 7),(R (R Z5350 u26 26) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 Z1829 40),Z5988,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2821 u117 117),Z7263,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z5492,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2151,Z6328,Z2151,Z2151⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4942 u14 14) u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5658 u100 100),Z1222,Z1222⟩,⟨(R u126 Z2394 126),Z6660,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3443⟩,⟨⟨Z561,(R (R (R Z5243 u22 22) u32 32) u117 117),Z561,Z561⟩,⟨Z1598,Z5777,Z1598,Z1598⟩,⟨Z2626,Z6904,Z2626,Z2626⟩,Z3780⟩,⟨⟨(R (R Z780 u8 8) u14 14),(R (R Z5369 u26 26) u117 117),(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨Z1894,Z6036,Z1894,Z1894⟩,⟨Z2860,Z7457,Z2860,Z2860⟩,(R Z4256 u26 26)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4783 u22 22),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5593 u32 32) u100 100),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u107 Z2222 107),Z6390,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4985 u14 14) u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1316 92),(R (R Z5683 u100 100) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2437,Z6715,Z2437,Z2437⟩,Z3521⟩,⟨⟨Z594,(R Z5276 u22 22),Z594,Z594⟩,⟨(R Z1680 u35 35),Z5852,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2668,Z7039,Z2668,Z2668⟩,Z3825⟩,⟨⟨Z805,(R Z5400 u26 26),Z805,Z805⟩,⟨Z1956,Z6104,Z1956,Z1956⟩,⟨(R (R Z2925 u104 104) u128 128),Z7729,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R Z4303 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4460 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5435 u32 32),Z864,Z864⟩,⟨(R u71 Z2019 71),Z6190,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2958 121)⟩,⟨⟨Z288,(R Z4839 u100 100),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5626 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2274 107),Z6464,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3339⟩,⟨⟨Z487,(R Z5045 u14 14),Z487,Z487⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5703 u100 100) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6816,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3661⟩,⟨⟨(R Z701 u94 94),(R Z5321 u26 26),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1757,Z5960,Z1757,Z1757⟩,⟨Z2735,Z7182,Z2735,Z2735⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4571,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z908,(R Z5452 u100 100),Z908,Z908⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6260,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z320 71),Z4895,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),(R Z5645 u32 32),(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1205 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,Z3386⟩,⟨⟨(R u107 Z529 107),(R (R Z5207 u22 22) u26 26),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u30 (R u29 Z1455 29) 30),Z5738,(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6886,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u71 Z736 71),(R (R Z5355 u26 26) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨Z2828,Z7324,Z2828,Z2828⟩,(R (R Z4192 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4727,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R Z5499 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6342,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u92 Z3117 92)⟩,⟨⟨(R Z386 u104 104),(R (R Z4947 u14 14) u26 26),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1226 84),(R Z5662 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2423 u43 43),Z6668,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3472⟩,⟨⟨(R u92 Z575 92),(R (R Z5247 u22 22) u100 100),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1603 u93 93),Z5818,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u99 Z2645 99),Z6920,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3800⟩,⟨⟨Z788,(R Z5376 u26 26),Z788,Z788⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨(R Z2873 u117 117),Z7488,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4789 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),(R (R Z5597 u32 32) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6400,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z436,(R (R Z4990 u14 14) u32 32),Z436,Z436⟩,⟨(R Z1339 u94 94),(R Z5687 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2441,Z6739,Z2441,Z2441⟩,Z3547⟩,⟨⟨Z626,(R Z5300 u22 22),Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z7045,Z2674,Z2674⟩,Z3835⟩,⟨⟨Z809,(R (R Z5404 u26 26) u117 117),Z809,Z809⟩,⟨Z1969,Z6124,Z1969,Z1969⟩,⟨(R (R Z2930 u104 104) u128 128),Z7785,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R Z4311 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4476 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R Z5439 u32 32) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z2035 40),Z6212,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2962 121)⟩,⟨⟨Z292,(R Z4846 u100 100),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5630 u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,Z3353⟩,⟨⟨Z491,(R Z5056 u14 14),Z491,Z491⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5707 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2518 57),Z6852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩,⟨⟨Z705,(R (R Z5341 u26 26) u32 32),Z705,Z705⟩,⟨(R Z1761 u100 100),Z5970,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7219,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5470,Z917,Z917⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6286,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4921 u14 14) u22 22) u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R Z5649 u32 32) u117 117),Z1210,Z1210⟩,⟨(R u126 Z2380 126),Z6592,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3417⟩,⟨⟨Z546,(R Z5220 u22 22),Z546,Z546⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨Z2602,Z6890,Z2602,Z2602⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5359 u26 26) u100 100) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1837 40),Z6020,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2837,Z7339,Z2837,Z2837⟩,(R Z4232 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4741 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5504 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2180,Z6352,Z2180,Z2180⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4951 u14 14) u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5667 u100 100),Z1235,Z1235⟩,⟨(R u107 Z2428 107),Z6696,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3498⟩,⟨⟨Z583,(R (R Z5253 u22 22) u100 100),Z583,Z583⟩,⟨(R u92 Z1638 92),(R Z5832 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u99 Z2651 99),Z7001,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3806⟩,⟨⟨Z796,(R Z5381 u26 26),Z796,Z796⟩,⟨(R Z1921 u117 117),Z6060,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2877 u117 117),Z7562,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4287 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4796 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5604 u32 32) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2254,Z6416,Z2254,Z2254⟩,Z3317⟩,⟨⟨Z467,(R (R Z4995 u14 14) u100 100),Z467,Z467⟩,⟨(R Z1363 u28 28),(R Z5691 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2459 40),Z6751,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3572⟩,⟨⟨(R Z649 u93 93),(R Z5304 u22 22),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1704 65),Z5862,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,Z7060,Z2683,Z2683⟩,Z3841⟩,⟨⟨(R u1 Z817 1),(R (R Z5408 u26 26) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u104 104),Z6138,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2946 57),Z7813,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4500 u100 100) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R Z5443 u100 100),Z899,Z899⟩,⟨(R u40 Z2044 40),Z6226,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z296,Z4861,Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5636 u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6502,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3372⟩,⟨⟨Z505,(R (R Z5197 u22 22) u26 26),Z505,Z505⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5714,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2547 121),Z6859,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R u7 Z714 7),(R (R Z5346 u26 26) u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z5978,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u126 Z2813 126),Z7227,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u23 23),Z5485,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2128 121),Z6300,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4937 u14 14) u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R Z5653 u100 100),Z1217,Z1217⟩,⟨(R u126 Z2388 126),Z6614,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3427⟩,⟨⟨Z551,(R (R Z5239 u22 22) u32 32),Z551,Z551⟩,⟨Z1586,(R Z5770 u117 117),Z1586,Z1586⟩,⟨Z2611,Z6897,Z2611,Z2611⟩,Z3763⟩,⟨⟨(R u71 Z751 71),(R Z5363 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1883,Z6028,Z1883,Z1883⟩,⟨(R Z2850 u23 23),Z7376,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4240 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4772 u22 22) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z5588 u32 32) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5671 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2432 107),Z6710,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3505⟩,⟨⟨(R u92 Z589 92),(R (R Z5257 u22 22) u100 100),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1659,Z5840,Z1659,Z1659⟩,⟨(R u99 Z2659 99),Z7014,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3821⟩,⟨⟨Z800,(R Z5395 u26 26),Z800,Z800⟩,⟨(R u40 Z1928 40),Z6092,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2888 40),Z7658,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4293 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4826 u32 32) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,(R Z5610 u32 32),Z1109,Z1109⟩,⟨Z2258,Z6436,Z2258,Z2258⟩,Z3322⟩,⟨⟨Z476,(R (R Z4999 u14 14) u100 100),Z476,Z476⟩,⟨(R u92 Z1370 92),(R Z5695 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6762,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3596⟩,⟨⟨Z680,(R (R Z5309 u22 22) u117 117),Z680,Z680⟩,⟨Z1726,Z5868,Z1726,Z1726⟩,⟨(R u84 Z2699 84),Z7137,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3860⟩,⟨⟨(R u65 Z845 65),(R (R Z5412 u26 26) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6164,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2950 121),Z7851,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4452 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R Z5431 u32 32) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z6180,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4836 u32 32),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1123 u94 94),(R Z5615 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2269 107),Z6448,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3328⟩,⟨⟨Z484,(R Z5036 u14 14),Z484,Z484⟩,⟨Z1384,(R Z5700 u100 100),Z1384,Z1384⟩,⟨(R Z2503 u128 128),Z6773,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3627⟩,⟨⟨Z693,(R Z5316 u26 26),Z693,Z693⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R u84 Z2710 84),Z7175,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4533,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5449 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z6244,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z315 7),Z4887,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5642 u32 32),Z1182,Z1182⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5204 u22 22) u26 26) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u30 (R u29 Z1449 29) 30),Z5732,(R u30 (R u29 Z1449 29) 30),(R u30 (R u29 Z1449 29) 30)⟩,⟨Z2576,Z6883,Z2576,Z2576⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5351 u26 26) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1830 40),Z5996,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2825,Z7270,Z2825,Z2825⟩,(R Z4112 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z5493,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6334,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4944 u14 14) u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1223,(R (R Z5659 u100 100) u117 117),Z1223,Z1223⟩,⟨Z2401,Z6662,Z2401,Z2401⟩,Z3449⟩,⟨⟨Z564,(R (R Z5244 u22 22) u32 32),Z564,Z564⟩,⟨(R Z1600 u93 93),(R Z5779 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2631,Z6905,Z2631,Z2631⟩,Z3782⟩,⟨⟨(R (R Z783 u8 8) u32 32),(R Z5370 u26 26),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1895,Z6040,Z1895,Z1895⟩,⟨Z2868,Z7459,Z2868,Z2868⟩,(R (R Z4263 u26 26) u32 32)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4786 u26 26) u32 32),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1019 84),(R (R (R Z5594 u32 32) u100 100) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6392,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),(R Z5684 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u107 Z2438 107),Z6730,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3524⟩,⟨⟨Z599,(R Z5296 u22 22),Z599,Z599⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5854,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2669,Z7040,Z2669,Z2669⟩,Z3829⟩,⟨⟨Z806,(R Z5401 u26 26),Z806,Z806⟩,⟨Z1957,Z6112,Z1957,Z1957⟩,⟨(R Z2926 u128 128),Z7772,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4304 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4464 u32 32),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5436 u32 32),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6192,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2959 121)⟩,⟨⟨Z289,(R Z4842 u100 100),Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5627 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2275 107),Z6472,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3341⟩,⟨⟨Z488,(R Z5046 u14 14),Z488,Z488⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5704 u100 100) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2507,Z6827,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R Z702 u94 94),(R Z5324 u26 26),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,Z5962,Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z7187,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨Z909,(R Z5453 u100 100),Z909,Z909⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z321 71),(R Z4899 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32),(R Z5646 u32 32),(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1206 u8 8) u22 22) u23 23) u32 32)⟩,⟨Z2346,Z6580,Z2346,Z2346⟩,Z3388⟩,⟨⟨(R u107 Z535 107),(R (R Z5209 u22 22) u32 32),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u29 Z1461 29),Z5740,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6887,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u71 Z739 71),(R (R Z5356 u26 26) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1834,Z6014,Z1834,Z1834⟩,⟨Z2830,Z7326,Z2830,Z2830⟩,(R (R Z4204 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4735 u14 14) u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5500,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2173,Z6344,Z2173,Z2173⟩,(R Z3118 u128 128)⟩,⟨⟨Z387,(R (R (R Z4948 u14 14) u26 26) u117 117),Z387,Z387⟩,⟨(R u84 Z1227 84),(R Z5664 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2425,Z6672,Z2425,Z2425⟩,Z3488⟩,⟨⟨Z577,(R (R Z5248 u22 22) u100 100),Z577,Z577⟩,⟨Z1604,Z5822,Z1604,Z1604⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,Z3801⟩,⟨⟨Z791,(R (R Z5378 u26 26) u117 117),Z791,Z791⟩,⟨Z1908,Z6052,Z1908,Z1908⟩,⟨(R Z2874 u117 117),Z7531,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4792 u26 26),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1072 u117 117),(R Z5598 u32 32),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2238 107),Z6404,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3259 u128 128)⟩,⟨⟨Z440,(R (R Z4991 u14 14) u100 100),Z440,Z440⟩,⟨Z1341,(R Z5688 u100 100),Z1341,Z1341⟩,⟨(R u107 Z2444 107),Z6742,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3548⟩,⟨⟨Z629,(R Z5301 u22 22),Z629,Z629⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5859 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2677,Z7052,Z2677,Z2677⟩,Z3837⟩,⟨⟨Z810,(R Z5405 u26 26),Z810,Z810⟩,⟨(R Z1971 u104 104),Z6126,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),Z7792,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4317 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4484 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z5440 u32 32),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z2036 40),Z6218,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,(R Z4847 u100 100),Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5631 u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6488,Z2310,Z2310⟩,Z3355⟩,⟨⟨Z492,(R (R Z5193 u22 22) u26 26),Z492,Z492⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5710,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2535 121),Z6854,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R u7 Z707 7),(R (R Z5342 u26 26) u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z5972,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2745 u61 61),Z7221,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4655,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u23 23),Z5471,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6288,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5650 u32 32),Z1212,Z1212⟩,⟨(R u126 Z2382 126),Z6594,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3422⟩,⟨⟨Z547,(R (R (R Z5235 u22 22) u32 32) u100 100),Z547,Z547⟩,⟨(R u29 Z1566 29),Z5750,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R (R Z5360 u26 26) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨Z2839,Z7347,Z2839,Z2839⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z5505 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2183,Z6356,Z2183,Z2183⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z402 1),(R (R Z4953 u14 14) u32 32),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5668 u100 100) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2429,Z6700,Z2429,Z2429⟩,Z3500⟩,⟨⟨(R u92 Z584 92),(R (R (R Z5254 u22 22) u100 100) u117 117),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1640,(R Z5834 u117 117),Z1640,Z1640⟩,⟨(R u99 Z2655 99),Z7005,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3808⟩,⟨⟨Z797,(R Z5391 u26 26),Z797,Z797⟩,⟨(R Z1923 u117 117),Z6068,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z7597,Z2878,Z2878⟩,(R Z4289 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4797 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5605 u32 32),Z1103,Z1103⟩,⟨Z2255,Z6418,Z2255,Z2255⟩,Z3318⟩,⟨⟨Z470,(R (R Z4996 u14 14) u100 100),Z470,Z470⟩,⟨(R Z1364 u28 28),(R Z5692 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,Z6752,Z2461,Z2461⟩,Z3574⟩,⟨⟨(R Z650 u93 93),(R Z5305 u22 22),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1712,(R Z5863 u117 117),Z1712,Z1712⟩,⟨(R Z2689 u20 20),Z7062,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3854⟩,⟨⟨(R u1 Z823 1),(R Z5409 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z7814,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4504 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5444 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 Z2047 40),Z6228,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z308 7),Z4862,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5638 u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6510,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3373⟩,⟨⟨Z514,(R (R Z5200 u22 22) u26 26),Z514,Z514⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5715,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2548 121),Z6861,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R (R Z5347 u26 26) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5980,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u126 Z2815 126),Z7230,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4072 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4693 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z5487,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2138,Z6304,Z2138,Z2138⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4939 u14 14) u26 26) u32 32),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1219 84),(R Z5655 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2390 126),Z6618,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3428⟩,⟨⟨Z553,(R (R Z5240 u22 22) u32 32),Z553,Z553⟩,⟨Z1588,Z5772,Z1588,Z1588⟩,⟨Z2612,Z6898,Z2612,Z2612⟩,Z3775⟩,⟨⟨Z754,(R Z5366 u26 26),Z754,Z754⟩,⟨Z1885,Z6030,Z1885,Z1885⟩,⟨Z2856,Z7384,Z2856,Z2856⟩,(R Z4244 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4774 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5590 u32 32) u100 100),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2188,Z6370,Z2188,Z2188⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4980 u14 14) u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5680 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2433 107),Z6712,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨Z590,(R Z5261 u22 22),Z590,Z590⟩,⟨(R u1 Z1666 1),Z5842,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z7032,Z2661,Z2661⟩,Z3822⟩,⟨⟨Z802,(R Z5397 u26 26),Z802,Z802⟩,⟨Z1931,Z6094,Z1931,Z1931⟩,⟨(R u40 Z2897 40),Z7701,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4828 u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5611 u32 32),Z1114,Z1114⟩,⟨Z2259,Z6440,Z2259,Z2259⟩,Z3323⟩,⟨⟨Z478,(R (R Z5000 u14 14) u100 100),Z478,Z478⟩,⟨(R u92 Z1372 92),(R Z5696 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2484,Z6763,Z2484,Z2484⟩,Z3609⟩,⟨⟨Z682,(R Z5310 u22 22),Z682,Z682⟩,⟨Z1729,(R Z5869 u117 117),Z1729,Z1729⟩,⟨(R u84 Z2701 84),Z7141,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3861⟩,⟨⟨(R u65 Z847 65),(R (R Z5413 u26 26) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6168,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2951 121),Z7852,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4424 u32 32) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30860 ok30860)
