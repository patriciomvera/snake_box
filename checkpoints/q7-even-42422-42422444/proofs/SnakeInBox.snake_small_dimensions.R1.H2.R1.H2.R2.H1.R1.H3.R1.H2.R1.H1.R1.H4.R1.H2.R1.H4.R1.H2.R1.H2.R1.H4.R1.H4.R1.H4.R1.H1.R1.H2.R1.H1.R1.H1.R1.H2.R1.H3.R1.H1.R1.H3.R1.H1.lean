import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855301930079440338968) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 837768491569725492) (lf 15503532199) (lf 15503532199)) (node (lf 1008921229322190992) (lf 1130493675819008012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803))) (node (node (lf 614411) (lf 864776895194464284) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 1053941277307781172) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853149) (lf 1130525563267301412) (lf 14832853149) (lf 14832853149)) (lf 3383707)) (node (node (lf 1220629) (lf 837761898123837480) (lf 1220629) (lf 1220629)) (node (lf 12953567408) (lf 8486511185782886891584) (lf 12953567408) (lf 12953567408)) (node (lf 7449960523) (lf 7305586267904576503816) (lf 7449960523) (lf 7449960523)) (lf 1053936880133685292)) (node (node (lf 8043618172539877081226) (lf 8486313016404165951532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 129206375243971) (lf 8855473099850629562452) (lf 129206375243971) (lf 129206375243971)) (node (lf 1720444884563640414) (lf 7453223273088327909388) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 131950455947364))) (node (node (node (lf 1597575) (lf 8855392002071987912728) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 918833285130944564) (lf 11342766245) (lf 11342766245)) (node (lf 8043744303020015894674) (lf 1130507970007253012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211601) (lf 122059347443786) (lf 3211601) (lf 3211601))) (node (node (lf 112710479093893) (lf 8855401011470265925660) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 8855401027962940342330) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 1130517867088445482) (lf 123710025195679) (lf 123710025195679)) (lf 954846692946640920)) (node (node (lf 117110136348821) (lf 1008898681950765096) (lf 117110136348821) (lf 117110136348821)) (node (lf 1613893) (lf 981902372551442504) (lf 1613893) (lf 1613893)) (node (lf 827469) (lf 7305649318299359805448) (lf 827469) (lf 827469)) (lf 105562176553024)) (node (node (lf 4228112407) (lf 7822284272944942678060) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 1035945570495938646) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 111060607123476) (lf 3195149) (lf 3195149)) (lf 6641584554839210524696))) (node (node (node (lf 2483200005) (lf 83571340247064) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 8043735278220454035508) (lf 129205167022243) (lf 129205167022243)) (node (lf 12618104422856248672326) (lf 1130534358420930582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440987) (lf 7453367401470543560740) (lf 3440987) (lf 3440987))) (node (node (lf 1302667) (lf 774711499716657192) (lf 1302667) (lf 1302667)) (node (lf 12752142486) (lf 1053944575842664506) (lf 12752142486) (lf 12752142486)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (lf 981870490002604060)) (node (node (lf 14429642899) (lf 8855392010868080934952) (lf 14429642899) (lf 14429642899)) (node (lf 56630151028807) (lf 131948912345160) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436268750) (lf 7453340364479616499720) (lf 131957436268750) (lf 131957436268750)) (lf 131950455947336)) (node (node (lf 12013838499) (lf 8633995055385167888428) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1053965465221365856) (lf 7449731147) (lf 7449731147)) (node (lf 3195163) (lf 107762206408726) (lf 3195163) (lf 3195163)) (lf 7527046284777389129752))) (node (node (node (lf 22541666230281) (lf 7822194192156302082076) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 8634058110177997701172) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843413) (lf 16845766704) (lf 1843413) (lf 1843413)) (node (lf 3162479) (lf 8191246189211708604484) (lf 3162479) (lf 3162479))) (node (node (lf 11879456905) (lf 7896017203845363302440) (lf 11879456905) (lf 11879456905)) (node (lf 1126004372998078618) (lf 954868680830386240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400242012121219142) (lf 6272523563778688778248) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1008898684836642856)) (node (node (lf 50029725442067) (lf 1035920280117870632) (lf 50029725442067) (lf 50029725442067)) (node (lf 1477224663142154308) (lf 1080976068271964236) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419)) (lf 117657073123414)) (node (node (lf 99517413499043) (lf 8634058105779951190060) (lf 99517413499043) (lf 99517413499043)) (node (lf 53331750412361) (lf 1130484879457419272) (lf 53331750412361) (lf 53331750412361)) (node (lf 3506473) (lf 8191246163922941165590) (lf 3506473) (lf 3506473)) (lf 810731502521712664)))) (node (node (node (node (lf 286739) (lf 1008889885857742872) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 8855274923874838855732) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 3178821) (lf 111061815083046) (lf 3178821) (lf 3178821))) (node (node (lf 1663115) (lf 864776897073512476) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 8486367067296275890234) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804045) (lf 1130507971215212582) (lf 14832804045) (lf 14832804045)) (lf 3506559)) (node (node (lf 46732801155093) (lf 7896071247040891846696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 1080969471202197568) (lf 1597507) (lf 1597507)) (node (lf 1126030764498763978) (lf 84671522357256) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 954862086377865268)) (node (node (lf 86322065875085) (lf 837764093523214380) (lf 86322065875085) (lf 86322065875085)) (node (lf 8043708269824413548682) (lf 1080980467258097748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371)) (lf 1080990363466727526))) (node (node (node (lf 1335443) (lf 8855401009271242670104) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 1008905279020531764) (lf 97318121808009) (lf 97318121808009)) (node (lf 186922681647124) (lf 1130517865612050452) (lf 186922681647124) (lf 186922681647124)) (node (lf 3391829) (lf 6494001601647080685604) (lf 3391829) (lf 3391829))) (node (node (lf 7527046280383705464964) (lf 1035913683048103964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 8634058113476532584506) (lf 3557072917) (lf 3557072917)) (node (lf 1008928926708973726) (lf 1130511270421233712) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 1008889888475185176)) (node (node (lf 7822230220957885309074) (lf 92367433039912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 55531042054213) (lf 1053959967663112264) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7231871349203642138632) (lf 62129856929895) (lf 62129856929895)) (lf 105562176782400)) (node (node (lf 12819095707) (lf 8486367059599694495788) (lf 12819095707) (lf 12819095707)) (node (lf 990906280989769924) (lf 8634085152666482901082) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3211535) (lf 6493992585651732906004) (lf 3211535) (lf 3211535)) (lf 7822176175558769311768))) (node (node (node (lf 13221568645) (lf 6346436651858344083484) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 8634031088580233429044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134471) (lf 1130496975293464602) (lf 14430134471) (lf 14430134471)) (node (lf 3408225) (lf 8191246171619522560036) (lf 3408225) (lf 3408225))) (node (node (lf 1695903) (lf 8043555127638289121320) (lf 1695903) (lf 1695903)) (node (lf 4362510377) (lf 963875879145504832) (lf 4362510377) (lf 4362510377)) (node (lf 6913024035) (lf 1130514570432561222) (lf 6913024035) (lf 6913024035)) (lf 810740301231980584)) (node (node (lf 13745439023113) (lf 963862685945610280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504451858498) (lf 128651317035080) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584211025) (lf 8191237149027105013768) (lf 7584211025) (lf 7584211025)) (lf 1053954472319729740)) (node (node (lf 15235080355) (lf 954857685714108460) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 8855491120846208843872) (lf 14027448523) (lf 14027448523)) (node (lf 3391773) (lf 6272631657866327261206) (lf 3391773) (lf 3391773)) (lf 774702705502683160))) (node (node (node (lf 9740205143287027277828) (lf 8486276978811053899804) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 95119165653132) (lf 8486511179185817124916) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232909840411) (lf 16845979722) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342703) (lf 8781650092559614853200) (lf 3342703) (lf 3342703))) (node (node (lf 1543675923) (lf 8486313014205142695976) (lf 1543675923) (lf 1543675923)) (node (lf 1432179870104240158) (lf 954868682575216704) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15504007335) (lf 7453115184498247565320) (lf 15504007335) (lf 15504007335)) (lf 1035920282600914984)) (node (node (lf 85231410240267290920763402) (lf 1035920281728499752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 50032947060803) (lf 1080976069211586636) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763)) (lf 1053962168901124186)) (node (node (lf 99517413499013) (lf 8634085127377715462188) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192777) (lf 1130493675550572552) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260715) (lf 8191291199919214952470) (lf 3260715) (lf 3260715)) (lf 810731504266543128)))) (node (node (node (node (lf 1106053) (lf 7822338305145354944536) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 7896071253637961613364) (lf 2751782921) (lf 2751782921)) (node (lf 14698586323) (lf 1130517865075179532) (lf 14698586323) (lf 14698586323)) (node (lf 3293511) (lf 108864805060676) (lf 3293511) (lf 3293511))) (node (node (lf 81000833945388945089052676) (lf 85768618442780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1053944574500208698) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (lf 756688309610414104)) (node (node (lf 99516071190675) (lf 8486367057400671240232) (lf 99516071190675) (lf 99516071190675)) (node (lf 13624713411) (lf 1035933475868033088) (lf 13624713411) (lf 13624713411)) (node (lf 9224444022773874507946) (lf 108860778528776) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98965375451188)) (node (node (lf 120956816408724) (lf 8264979109117012951084) (lf 120956816408724) (lf 120956816408724)) (node (lf 1679437) (lf 981902374967394390) (lf 1679437) (lf 1679437)) (node (lf 3252619) (lf 8781650055176219508748) (lf 3252619) (lf 3252619)) (lf 131950456062064))) (node (node (node (lf 1089541) (lf 8855419023669752184856) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 1080962874132201524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832804037) (lf 1130496975025029142) (lf 14832804037) (lf 14832804037)) (node (lf 3539285) (lf 7453250307880231714852) (lf 3539285) (lf 3539285))) (node (node (lf 253969) (lf 8634112140179386712092) (lf 253969) (lf 253969)) (node (lf 12148162708) (lf 8855446063959214129210) (lf 12148162708) (lf 12148162708)) (node (lf 1843297) (lf 1130525564072607792) (lf 1843297) (lf 1843297)) (lf 1053925885017407512)) (node (node (lf 1237015) (lf 8633995053186144632872) (lf 1237015) (lf 1237015)) (node (lf 117111747289221) (lf 1053962166686400584) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324303) (lf 6494019600652427411464) (lf 69826438324303) (lf 69826438324303)) (lf 112159514787912)) (node (node (lf 14966841503) (lf 918828887084433452) (lf 14966841503) (lf 14966841503)) (node (lf 990906280989720716) (lf 119855223963738) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3326223) (lf 8191093040436098662420) (lf 3326223) (lf 3326223)) (lf 756688306993168408))) (node (node (node (lf 11074183301) (lf 8043537106642709839900) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8265105214304626065460) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430036119) (lf 1130512368456482842) (lf 14430036119) (lf 14430036119)) (node (lf 3309923) (lf 7674737338654227218470) (lf 3309923) (lf 3309923))) (node (node (lf 3288473613) (lf 8633850937998068514856) (lf 3288473613) (lf 3288473613)) (node (lf 171528109326360) (lf 1080969471201968192) (lf 171528109326360) (lf 171528109326360)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331)) (lf 92368037019688)) (node (node (lf 84122774184073) (lf 963862687690440744) (lf 84122774184073) (lf 84122774184073)) (node (lf 963883583311200390) (lf 963882477154910284) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194289) (lf 7674755336560062316552) (lf 16175194289) (lf 16175194289)) (lf 1008922873824018516)) (node (node (lf 29140078370853) (lf 954857687458938924) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 126452293746788) (lf 13893198023) (lf 13893198023)) (node (lf 3227941) (lf 8191102048734865047574) (lf 3227941) (lf 3227941)) (lf 6862999526919656341528))) (node (node (node (lf 6198790635083801870468) (lf 7084360458003596869660) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446957) (lf 1035926877187637300) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245001371) (lf 1130494776941264932) (lf 122610245001371) (lf 122610245001371)) (lf 3473779)) (node (node (lf 10403094675) (lf 7084387486198430908456) (lf 10403094675) (lf 10403094675)) (node (lf 12953575611) (lf 8486466149786613104704) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 6493920521460625080328) (lf 131407143297191) (lf 131407143297191)) (lf 1080956278874701864)) (node (node (lf 120407194837147) (lf 7084360466799689891884) (lf 120407194837147) (lf 120407194837147)) (node (lf 99739700883462732043010058) (lf 8855419056655101018196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800663) (lf 6272586616372495335436) (lf 8523800663) (lf 8523800663)) (lf 123154362826848)) (node (node (lf 810740302977712260) (lf 1053936877919043628) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 101553901350691461298487312) (lf 1130511267736879112) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326257) (lf 108861986488346) (lf 3326257) (lf 3326257)) (lf 7527136356769936703512)))) (node (node (node (node (lf 1597573) (lf 8855355973274968883224) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 8486367063997741006900) (lf 3288670217) (lf 3288670217)) (node (lf 14430134467) (lf 1130493676355878932) (lf 14430134467) (lf 14430134467)) (node (lf 3195211) (lf 111063962566726) (lf 3195211) (lf 3195211))) (node (node (lf 95118293082253) (lf 8043735265026314502172) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170915) (lf 8633995063081749282874) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001951) (lf 1130507971483648042) (lf 53332690001951) (lf 53332690001951)) (lf 864774700399067160)) (node (node (lf 99516339658901) (lf 918826688061177896) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161600707) (lf 1080976068271767624) (lf 14161600707) (lf 14161600707)) (node (lf 876589) (lf 6125057697579801018376) (lf 876589) (lf 876589)) (lf 98965107228724)) (node (node (lf 1302559) (lf 8855274919476792344620) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 1053959967663226966) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761)) (lf 8043483061248158040088))) (node (node (node (lf 4630585349) (lf 1008889887871205400) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 918833286741590068) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990909030104334484) (lf 1130512368188047382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3473751) (lf 7674638258362913259556) (lf 3473751) (lf 3473751))) (node (node (lf 1187979) (lf 1053928083168247836) (lf 1187979) (lf 1187979)) (node (lf 12819259543) (lf 8634112156672061128762) (lf 12819259543) (lf 12819259543)) (node (lf 23623114832) (lf 1130514569895690302) (lf 23623114832) (lf 23623114832)) (lf 810733703893778460)) (node (node (lf 1252047977422446610) (lf 8265096200508301541416) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 116561454579844) (lf 1080987063388209224) (lf 116561454579844) (lf 116561454579844)) (node (lf 13503584176538450182222) (lf 7305703361494888349704) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 6711476235)) (node (node (lf 6644080675) (lf 1080958476085690412) (lf 6644080675) (lf 6644080675)) (node (lf 6376005711) (lf 8855491117547673960538) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 7453367392674450538516) (lf 3277079) (lf 3277079)) (lf 756688308737998872))) (node (node (node (lf 1237127) (lf 8855193845887406506012) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 8855401024664405458996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761493) (lf 1130534358689366042) (lf 1761493) (lf 1761493)) (node (lf 3359079) (lf 7674737344151785357360) (lf 3359079) (lf 3359079))) (node (node (lf 5436219409) (lf 7084360464600666636328) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 8855355995265201438784) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778560549) (lf 1130534362313244752) (lf 6778560549) (lf 6778560549)) (lf 963862688294420520)) (node (node (lf 84122707067016) (lf 1008898682219397160) (lf 84122707067016) (lf 84122707067016)) (node (lf 44535120453701) (lf 1008918473428697164) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 8781587002582412951560) (lf 974947) (lf 974947)) (lf 1080980467862077524)) (node (node (lf 88253503491431971867082756) (lf 8855401020266358947884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714439) (lf 8855491124144743727206) (lf 16040714439) (lf 16040714439)) (node (lf 3260711) (lf 7453367393773962166294) (lf 3260711) (lf 3260711)) (lf 7822230218754297856024))) (node (node (node (lf 756688309946753158) (lf 8855247889082935050268) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11216124835161333628944) (lf 8634112153373526245428) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224362949183415074970) (lf 1130511269615927332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3187075)) (node (node (lf 12013723795) (lf 8043618178033072422952) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 8634058116775067467840) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892521) (lf 8191020976244990836744) (lf 1892521) (lf 1892521)) (lf 954857688062918700)) (node (node (lf 6862900449933387776138) (lf 7896017206044386557996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113813212455107) (lf 1053958868151599188) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056379) (lf 107761535320076) (lf 2056379) (lf 2056379)) (lf 123154363039840)) (node (node (lf 1324114368224616482) (lf 8855473077860397006892) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 123709085556881) (lf 1130525561388253192) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178809) (lf 7453223280784909303834) (lf 3178809) (lf 3178809)) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 286725) (lf 864774699795087384) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 7822257255745224917044) (lf 15503515811) (lf 15503515811)) (node (lf 1080978823360118928) (lf 1130494775330652172) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3277119) (lf 111061680865316) (lf 3277119) (lf 3277119))) (node (node (lf 1155211) (lf 7822284264148849655836) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 1080962875072053300) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (lf 3408255)) (node (node (lf 46732801122323) (lf 864783492264230952) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581246) (lf 8855446067257749012544) (lf 1581246) (lf 1581246)) (node (lf 7449960491) (lf 7453160220494521352200) (lf 7449960491) (lf 7449960491)) (lf 864790093561856052)) (node (node (lf 1286173) (lf 8633886968994110799916) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 1035944470984310868) (lf 129207314784459) (lf 129207314784459)) (node (lf 1720444884563640382) (lf 7674584201973245181964) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 131950724382820))) (node (node (node (lf 1204363) (lf 8043744270026546003992) (lf 1204363) (lf 1204363)) (node (lf 97318121824393) (lf 954862082686779444) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 3244369) (lf 130855440597066) (lf 3244369) (lf 3244369))) (node (node (lf 112711552966797) (lf 8634058096983858167836) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 963872583295090746) (lf 1482805) (lf 1482805)) (node (lf 122610245099727) (lf 1130525563669954602) (lf 122610245099727) (lf 122610245099727)) (lf 954846693215076376)) (node (node (lf 117110136283269) (lf 92365688209448) (lf 117110136283269) (lf 117110136283269)) (node (lf 46734143692867) (lf 1008923970718318664) (lf 46734143692867) (lf 46734143692867)) (node (lf 827437) (lf 7674584199774221926408) (lf 827437) (lf 827437)) (lf 954868683179196480)) (node (node (lf 6375596055) (lf 7896071249239915102252) (lf 6375596055) (lf 6375596055)) (node (lf 114912724033677) (lf 8855491115348650704982) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244301) (lf 122055723565076) (lf 3244301) (lf 3244301)) (lf 6862945483724127797272))) (node (node (node (lf 9463472261) (lf 8855473066865280729112) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 8265096207105371308084) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856248672278) (lf 16845586458) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277151) (lf 7674728330355460833316) (lf 3277151) (lf 3277151))) (node (node (lf 1695883) (lf 7527046293573482151976) (lf 1695883) (lf 1695883)) (node (lf 11946737814) (lf 1080966173606936634) (lf 11946737814) (lf 11946737814)) (node (lf 6913040483) (lf 1130517868833275972) (lf 6913040483) (lf 6913040483)) (lf 1053928084040663068)) (node (node (lf 14429708439) (lf 954855488435683368) (lf 14429708439) (lf 14429708439)) (node (lf 56630687899719) (lf 8456536136) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235982) (lf 7305793433487435923464) (lf 131957436235982) (lf 131957436235982)) (lf 9060728904)) (node (node (lf 15235063971) (lf 8855355984270085161004) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1080987063388242016) (lf 6375989319) (lf 6375989319)) (node (lf 3244315) (lf 111060741341206) (lf 3244315) (lf 3244315)) (lf 7822194189957278826520))) (node (node (node (lf 40133852274697) (lf 7895981168451274506268) (lf 40133852274697) (lf 40133852274697)) (node (lf 792728653582860428) (lf 8855419039062914973748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745049) (lf 16845881406) (lf 1745049) (lf 1745049)) (node (lf 3211631) (lf 8191291225207982391364) (lf 3211631) (lf 3211631))) (node (node (lf 14026940553) (lf 8043591156435308150824) (lf 14026940553) (lf 14026940553)) (node (lf 1126002723126591642) (lf 8486457142587358347328) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13208400238163494748198) (lf 6493884492663606050824) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 92368037249064)) (node (node (lf 50031738724379) (lf 1053934678895788072) (lf 50031738724379) (lf 50031738724379)) (node (lf 1477220814650114056) (lf 112158642569292) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403)) (lf 1080981567373705302)) (node (node (lf 99517413531813) (lf 8855419034664868462636) (lf 99517413531813) (lf 99517413531813)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411)) (lf 8486313005409049673752)))) (node (node (node (node (lf 548883) (lf 83569595187224) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 864790089333997620) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1130511268005314572) (lf 5839167571) (lf 5839167571)) (node (lf 3162439) (lf 111062083518506) (lf 3162439) (lf 3162439))) (node (node (lf 1155085) (lf 8486367050803601473564) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 8633941019886220738618) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832803997) (lf 1130511269750145062) (lf 14832803997) (lf 14832803997)) (lf 702645113813434392)) (node (node (lf 46732801187861) (lf 8043645199630836695080) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 105561572802624) (lf 4765294659) (lf 4765294659)) (node (lf 1126030764498763946) (lf 90169080578056) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 963869285364187188)) (node (node (lf 121506572230805) (lf 7822257251347178405932) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478226456714) (lf 981902373222563926) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3187075) (lf 7453376395475658784780) (lf 3187075) (lf 3187075)) (lf 126452897923174))) (node (node (node (lf 1597587) (lf 963853891597418520) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 98962757976116) (lf 11879653541) (lf 11879653541)) (node (lf 1531270608053633044) (lf 1130534358286712852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3424597) (lf 7674593222366639472676) (lf 3424597) (lf 3424597))) (node (node (lf 7527046286980976582794) (lf 1053928081826021404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 8855419042361449857082) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008928926708908190) (lf 1130512369932877872) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 83571944226840)) (node (node (lf 7822230218758660702340) (lf 7822338313941447966760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 55531042086981) (lf 1080981565829988424) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574827) (lf 7305658325498614562824) (lf 69826572574827) (lf 69826572574827)) (lf 105562445217856)) (node (node (lf 14966579355) (lf 8633941012189639344172) (lf 14966579355) (lf 14966579355)) (node (lf 936861435992506508) (lf 8855446081551400173658) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244303) (lf 7231862348601457147924) (lf 3244303) (lf 3244303)) (lf 7895963151853741735960))) (node (node (node (lf 10000375941) (lf 6641584557038233780252) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 8855392017465150701620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134423) (lf 1130500273828397082) (lf 14430134423) (lf 14430134423)) (node (lf 3440993) (lf 8191147093527231856678) (lf 3440993) (lf 3440993))) (node (node (lf 927828394321723526) (lf 8264916056523206393896) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 4362510361) (lf 1008911876090298432) (lf 4362510361) (lf 4362510361)) (node (lf 106993846205060452603936802) (lf 1130517868967493702) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 837761898996252712)) (node (node (lf 1677910037) (lf 8486466136592473571368) (lf 1677910037) (lf 1677910037)) (node (lf 12027736550504854519879) (lf 131949851967560) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7584210993) (lf 8781532959386884407304) (lf 7584210993) (lf 7584210993)) (lf 1080976069815566412)) (node (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 1080987064327864416) (lf 14027448519) (lf 14027448519)) (node (lf 3440925) (lf 6493992586751244533782) (lf 3440925) (lf 3440925)) (lf 8486276976612030644248))) (node (node (node (lf 9740205152083120300036) (lf 8633850931400998748188) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 96768634421388) (lf 8634085131775761973300) (lf 96768634421388) (lf 96768634421388)) (node (lf 1558297154224275530) (lf 16846028880) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3482023)) (node (node (lf 1812111379) (lf 8633886966795087544360) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719620923932702) (lf 8043744292016778559552) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047)) (lf 1053934680841994280)) (node (node (lf 85232590831888008332066826) (lf 8855491090059883266088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 58829979623499) (lf 963886875201421396) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 7453160222693544607756) (lf 1728691) (lf 1728691)) (lf 1080983766665396314)) (node (node (lf 6641602578041397330052) (lf 8855446056262632734764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750363153) (lf 1130494775062216712) (lf 53331750363153) (lf 53331750363153)) (node (lf 3309867) (lf 90170288537626) (lf 3309867) (lf 3309867)) (lf 7084387477402337886232)))) (node (node (node (node (lf 1138821) (lf 8265060162915189489688) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 8043645206227906461748) (lf 3288670245) (lf 3288670245)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 3342663) (lf 111063828348996) (lf 3342663) (lf 3342663))) (node (node (lf 81000834017446539126980612) (lf 1080949679992668188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1080966172667084858) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (lf 774702707851493400)) (node (node (lf 99516339626131) (lf 8633941009990616088616) (lf 99516339626131) (lf 99516339626131)) (node (lf 14161584323) (lf 8855491103254022799424) (lf 14161584323) (lf 14161584323)) (node (lf 925803) (lf 111059801817096) (lf 925803) (lf 925803)) (lf 1035926879402246196)) (node (node (lf 120956816408716) (lf 837764095402262572) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535388921925) (lf 1008923970986836054) (lf 44535388921925) (lf 44535388921925)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163)) (lf 6346382606463792283672))) (node (node (node (lf 872488965) (lf 981868290106933272) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 98964502806580) (lf 1400875) (lf 1400875)) (node (lf 14832803989) (lf 1130500273559961622) (lf 14832803989) (lf 14832803989)) (node (lf 3359063) (lf 7674611236765148987428) (lf 3359063) (lf 3359063))) (node (node (lf 647185) (lf 8855473069064303984668) (lf 647185) (lf 647185)) (node (lf 99517749035156) (lf 1035930175722520634) (lf 99517749035156) (lf 99517749035156)) (node (lf 193520556818512) (lf 1130534360165761072) (lf 193520556818512) (lf 193520556818512)) (lf 1080947482513244184)) (node (node (lf 1252017190694215698) (lf 8855355982071061905448) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 116561924366530) (lf 119855223881800) (lf 116561924366530) (lf 116561924366530)) (node (lf 13503521126143666995278) (lf 7231889363602151653384) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 117656804573256)) (node (node (lf 1335331) (lf 954857684640268332) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8634112174264247173210) (lf 1695823) (lf 1695823)) (node (lf 3195157) (lf 6494019607249497178132) (lf 3195157) (lf 3195157)) (lf 8486258962213521129496))) (node (node (node (lf 13221666949) (lf 8264898035527627112476) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 963869283015376948) (lf 3288703019) (lf 3288703019)) (node (lf 122609976533143) (lf 1130514567479771162) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391845) (lf 8191246172719034187814) (lf 3391845) (lf 3391845))) (node (node (lf 5435957261) (lf 8855211866882985787432) (lf 5435957261) (lf 5435957261)) (node (lf 171528109228056) (lf 105561572573248) (lf 171528109228056) (lf 171528109228056)) (node (lf 15772442819) (lf 1130525565817438282) (lf 15772442819) (lf 15772442819)) (lf 92368305455144)) (node (node (lf 10268893333) (lf 981877084455125032) (lf 10268893333) (lf 10268893333)) (node (lf 1035941177349128326) (lf 8855401037858544992332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507191877809) (lf 8191264170624869285896) (lf 132507191877809) (lf 132507191877809)) (lf 116557293060180)) (node (node (lf 55528357437477) (lf 8043744281021662281772) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 1080992560946430052) (lf 14966972619) (lf 14966972619)) (node (lf 3162407) (lf 6494019608349008805910) (lf 3162407) (lf 3162407)) (lf 7084360455804573614104))) (node (node (node (lf 684626317392527492) (lf 8043591149838238384156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132547092496) (lf 1053941275965554740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9224371956933029675210) (lf 1130496975964553252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506547)) (node (node (lf 12013707411) (lf 837761894499958824) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405471) (lf 8855401031261475225664) (lf 106115691405471) (lf 106115691405471)) (node (lf 1071983720075411622) (lf 7231790284410349322248) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 92368037462056)) (node (node (lf 102814874558611) (lf 810742495758942252) (lf 102814874558611) (lf 102814874558611)) (node (lf 99740291179273090748661770) (lf 1008922871475208276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679)) (lf 123154631262304)) (node (node (lf 810742502202318980) (lf 1080958476085919788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101553901350691461298454544) (lf 1130512367248523272) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3391797) (lf 111061009776666) (lf 3391797) (lf 3391797)) (lf 7822284261949826400280)))) (node (node (node (node (lf 1138823) (lf 8043735262827291246616) (lf 1138823) (lf 1138823)) (node (lf 10920688686960707141640) (lf 8633941016587685855284) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 3244363) (lf 114362497499206) (lf 3244363) (lf 3244363))) (node (node (lf 112710479126669) (lf 954848889621086236) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 918836587021303866) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 1130511270018580522) (lf 69825364451415) (lf 69825364451415)) (lf 83571943997464)) (node (node (lf 99516071190661) (lf 954855485617012776) (lf 99516071190661) (lf 99516071190661)) (node (lf 15235342531) (lf 116554944118856) (lf 15235342531) (lf 15235342531)) (node (lf 925797) (lf 6272631650169745866760) (lf 925797) (lf 925797)) (lf 981886982677020730)) (node (node (lf 2080595991) (lf 837764097147093036) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 1080981565830103126) (lf 44535388872717) (lf 44535388872717)) (node (lf 3227913) (lf 91269397528596) (lf 3227913) (lf 3227913)) (lf 702645111464624152))) (node (node (node (lf 1409392645) (lf 1035911484024848408) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380184383498) (lf 8633995059783214399540) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1761367) (lf 1130514567211335702) (lf 1761367) (lf 1761367)) (node (lf 3490135) (lf 8191147092427720228900) (lf 3490135) (lf 3490135))) (node (node (lf 1187975) (lf 1080949680932519964) (lf 1187975) (lf 1187975)) (node (lf 12013854871) (lf 8855473085556978401338) (lf 12013854871) (lf 12013854871)) (node (lf 15101321425) (lf 1130517868430622782) (lf 15101321425) (lf 15101321425)) (lf 810733704162213916)) (node (node (lf 10268893331) (lf 954855486690852904) (lf 10268893331) (lf 10268893331)) (node (lf 116561924366468) (lf 123153758814280) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407411994831) (lf 7674638242969750470664) (lf 131407411994831) (lf 131407411994831)) (lf 9328951368)) (node (node (lf 2886000675) (lf 7822338316140471222316) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 1053962168028708954) (lf 7449747535) (lf 7449747535)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463)) (lf 6641602569237720039448))) (node (node (node (lf 1368199) (lf 756690507761254428) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 963869284760207412) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843415) (lf 16845668388) (lf 1843415) (lf 1843415)) (node (lf 3408231) (lf 7674755366246876266558) (lf 3408231) (lf 3408231))) (node (node (lf 9731940489) (lf 810740296735686696) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 7896161332227578953792) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603336999258325028) (lf 1130534363252768862) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 963862688562855976)) (node (node (lf 1269787) (lf 8486511172588747358248) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091)) (lf 981902375571374166)) (node (node (lf 88255274378863047984037892) (lf 963864886713696300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845519) (lf 1053968765098475622) (lf 16040845519) (lf 16040845519)) (node (lf 3309863) (lf 7674728322658879438870) (lf 3309863) (lf 3309863)) (lf 7896017195049270280216))) (node (node (node (lf 106507) (lf 7527109337371195686940) (lf 106507) (lf 106507)) (node (lf 106114751766697) (lf 8855473082258443518004) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101305051) (lf 1130512369127571492) (lf 15101305051) (lf 15101305051)) (lf 3219847)) (node (node (lf 14161207443) (lf 837761896379007016) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 8855419045659984740416) (lf 1581121) (lf 1581121)) (node (lf 1974441) (lf 82472499068936) (lf 1974441) (lf 1974441)) (lf 963864887317676076)) (node (node (lf 8043492070650799079562) (lf 8043591158634331406380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 120410416455883) (lf 1080980466318475348) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056413) (lf 108861046964236) (lf 2056413) (lf 2056413)) (lf 126452897726564)) (node (node (lf 161635054714919) (lf 8855491092258906521644) (lf 161635054714919) (lf 161635054714919)) (node (lf 132505178579089) (lf 1130484879725854732) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211577) (lf 8191120065332397817882) (lf 3211577) (lf 3211577)) (lf 864774698050256920))))) (node (node (node (node (node (lf 548869) (lf 918817891968155672) (lf 548869) (lf 548869)) (node (lf 1035920284480454790) (lf 7896044232040197341236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898670224) (lf 1130496974353940492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3350935) (lf 122056797306916) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 7896071240443822080028) (lf 1269899) (lf 1269899)) (node (lf 106114751733905) (lf 864793387868880954) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101305037) (lf 1130496976098770982) (lf 15101305037) (lf 15101305037)) (lf 3441023)) (node (node (lf 29139004497941) (lf 7527136365566029725736) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953567408) (lf 1035933474257403968) (lf 12953567408) (lf 12953567408)) (node (lf 7181262891) (lf 7674521149379438624776) (lf 7181262891) (lf 7181262891)) (lf 98965106786356)) (node (node (lf 15944730714125) (lf 8855247897879028072492) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 8855491114249139077204) (lf 129207314800843) (lf 129207314800843)) (node (lf 1720444884563509310) (lf 8191120057635816423436) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 9060728932))) (node (node (node (lf 1335435) (lf 8265105198911463276568) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 963869282075738164) (lf 11879653543) (lf 11879653543)) (node (lf 46734814781461) (lf 1130512368053829652) (lf 46734814781461) (lf 46734814781461)) (node (lf 3342673) (lf 122059750096976) (lf 3342673) (lf 3342673))) (node (node (lf 6346382602072256233604) (lf 1008892085149630492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557187621) (lf 8265123232001670463546) (lf 3557187621) (lf 3557187621)) (node (lf 1008928926708973774) (lf 1130534359763107882) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 963853892201398296)) (node (node (lf 6641530511650192507012) (lf 1035920280117641256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 46734412161093) (lf 117654455763016) (lf 46734412161093) (lf 46734412161093)) (node (lf 630829) (lf 8191093033839028895752) (lf 630829) (lf 630829)) (lf 963875882433953856)) (node (node (lf 6375858207) (lf 8265006130714777223212) (lf 6375858207) (lf 6375858207)) (node (lf 121510062301325) (lf 1080981566769725526) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293453) (lf 130851816718356) (lf 3293453) (lf 3293453)) (lf 756688305114120216))) (node (node (node (lf 10000343173) (lf 8855491081263790243864) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 954862083760619572) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12618104419007622332438) (lf 1130493676758532122) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 7822194198753371848744) (lf 1302663) (lf 1302663)) (node (lf 12752044182) (lf 918839882200711232) (lf 12752044182) (lf 12752044182)) (node (lf 7181492323) (lf 1130525565414785092) (lf 7181492323) (lf 7181492323)) (lf 774711504212951080)) (node (node (lf 7895918115861830975622) (lf 8043744278822639026216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12027664488512367419458) (lf 1080990361923141704) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407344877774) (lf 7453367386077380771848) (lf 131407344877774) (lf 131407344877774)) (lf 963882479503720524)) (node (node (lf 11476983971) (lf 7896161321232462676012) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 123153758847072) (lf 7449731143) (lf 7449731143)) (node (lf 3277083) (lf 114359276273686) (lf 3277083) (lf 3277083)) (lf 8043555118842196099096))) (node (node (node (lf 40134926016521) (lf 8264916049926136627228) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634470564) (lf 981883683269722164) (lf 96768634470564) (lf 96768634470564)) (node (lf 1843353) (lf 16845930564) (lf 1843353) (lf 1843353)) (node (lf 3285391) (lf 7674755370644922777670) (lf 3285391) (lf 3285391))) (node (node (lf 14027202705) (lf 8264952085320225423400) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 8634031095177303195712) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 92368305684520)) (node (node (lf 50031738740763) (lf 1080956277062664232) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 6272568601973985820684) (lf 2056371) (lf 2056371)) (lf 117656804900950)) (node (node (lf 95119098552453) (lf 981879285223211052) (lf 95119098552453) (lf 95119098552453)) (node (lf 62127843418185) (lf 1130488177992351752) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195179) (lf 8191264178321450680342) (lf 3195179) (lf 3195179)) (lf 8633886957998994522136)))) (node (node (node (node (lf 548899) (lf 1053925882802536472) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 7527136372163099492404) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 1130512367516958732) (lf 6107603027) (lf 6107603027)) (node (lf 3211591) (lf 111062486171696) (lf 3211591) (lf 3211591))) (node (node (lf 42334217805837) (lf 8855301932278463594524) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961228892078224) (lf 864793391492759610) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (lf 702645114081869848)) (node (node (lf 46732801122309) (lf 8265006128515753967656) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033746499) (lf 8634112159970596012096) (lf 5033746499) (lf 5033746499)) (node (lf 1126030764498567338) (lf 91268592222216) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 1008905281637974068)) (node (node (lf 121506572181645) (lf 7896044227642150830124) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058123378647646346) (lf 8634058128869695373398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139)) (lf 126452293746699))) (node (node (node (lf 1597603) (lf 8265123213309972791320) (lf 1597603) (lf 1597603)) (node (lf 11342749833) (lf 1035926877187407924) (lf 11342749833) (lf 11342749833)) (node (lf 186922681532436) (lf 1130488178931875862) (lf 186922681532436) (lf 186922681532436)) (node (lf 3473749) (lf 8191102056431446442020) (lf 3473749) (lf 3473749))) (node (node (lf 7527046286980775231620) (lf 1080949679992897564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 981886981804605498) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926440472734) (lf 1130514568956166192) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 83572212662296)) (node (node (lf 7822230220957683957892) (lf 7896125290236420390952) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97926681079912863791333380) (lf 117656200593480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 7674593206973476683784) (lf 69826572574823) (lf 69826572574823)) (lf 1035933476472012864)) (node (node (lf 12819095703) (lf 8855301941074556616748) (lf 12819095703) (lf 12819095703)) (node (lf 990906280989769868) (lf 1053962166686482522) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3260687) (lf 7305649324896429572116) (lf 3260687) (lf 3260687)) (lf 8043537104443686584344))) (node (node (node (lf 11074117765) (lf 7084306414808068325404) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 954862085505450036) (lf 1417261) (lf 1417261)) (node (lf 14967038151) (lf 1130507970409906202) (lf 14967038151) (lf 14967038151)) (node (lf 3490145) (lf 7305793449980110340134) (lf 3490145) (lf 3490145))) (node (node (lf 1187857) (lf 774711501595705384) (lf 1187857) (lf 1187857)) (node (lf 3557105689) (lf 105559827742784) (lf 3557105689) (lf 3557105689)) (node (lf 15772475619) (lf 1130525565549002822) (lf 15772475619) (lf 15772475619)) (lf 864783496492089384)) (node (node (lf 1677910025) (lf 8634040089182418419752) (lf 1677910025) (lf 1677910025)) (node (lf 12027736550504854511682) (lf 954875277900152908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856716849) (lf 8191246156226359771144) (lf 62129856716849) (lf 62129856716849)) (lf 112159246762060)) (node (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1053968763756265572) (lf 14966989007) (lf 14966989007)) (node (lf 3522845) (lf 7231862349700968775702) (lf 3522845) (lf 3522845)) (lf 8633850929201975492632))) (node (node (node (lf 9740205152083657170948) (lf 8855211860285916020764) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450033) (lf 8855446060660679245876) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 16846143582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359091)) (node (node (lf 1812127763) (lf 8855247895680004816936) (lf 1812127763) (lf 1812127763)) (node (lf 1432213955031851038) (lf 8265105220901695832128) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015)) (lf 1053934681110429736)) (node (node (lf 85232590957989897477251082) (lf 1053934680238014504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 58829979639883) (lf 8486466160781729382484) (lf 58829979639883) (lf 58829979639883)) (node (lf 137454121795762) (lf 7674521151578461880332) (lf 137454121795762) (lf 137454121795762)) (lf 119855828156506)) (node (node (lf 810742502202319010) (lf 1008900882987483180) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 101553310987325458780586000) (lf 1130496974085505032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178801) (lf 91269800181786) (lf 3178801) (lf 3178801)) (lf 8855274908481676066840)))) (node (node (node (node (lf 1204357) (lf 918817893578801176) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 8265006135112823734324) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 3408201) (lf 114362363281476) (lf 3408201) (lf 3408201))) (node (node (lf 81000834017453136398098442) (lf 918820092602056732) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1482931) (lf 102263037689914) (lf 1482931) (lf 1482931)) (node (lf 69825498701915) (lf 1130534359494672422) (lf 69825498701915) (lf 69825498701915)) (lf 810731504870522904)) (node (node (lf 117110136283283) (lf 8855301938875533361192) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 1080969472141819968) (lf 15235326147) (lf 15235326147)) (node (lf 876645) (lf 114358336749576) (lf 876645) (lf 876645)) (lf 1080962875676033076)) (node (node (lf 990878240020267148) (lf 8486340038001930223660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436448843) (lf 8855446079352376918102) (lf 5436448843) (lf 5436448843)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935)) (lf 6641530511643681980440))) (node (node (node (lf 1409359877) (lf 1008889886126374936) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295802005) (lf 1130507970141470742) (lf 14295802005) (lf 14295802005)) (node (lf 3408215) (lf 7231916400593078714404) (lf 3408215) (lf 3408215))) (node (node (lf 647199) (lf 1035913684658733084) (lf 647199) (lf 647199)) (node (lf 12148048020) (lf 1080966172667314234) (lf 12148048020) (lf 12148048020)) (node (lf 23623114846) (lf 1130511271360757822) (lf 23623114846) (lf 23623114846)) (lf 83571944439832)) (node (node (lf 10256777031044749778962) (lf 7896161319033439420456) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 954875284410613892) (lf 123152013983816) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503584177088541573198) (lf 7674611221371986198536) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 123154362794056)) (node (node (lf 2617548835) (lf 963864884029227052) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 8855473103149164445786) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391)) (lf 8633832914803465977880))) (node (node (node (lf 13221798021) (lf 756690506016423964) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8486466143189543338036) (lf 24741897609229) (lf 24741897609229)) (node (lf 999917328870719638) (lf 1130517866014703642) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3457381) (lf 8191291208715307974694) (lf 3457381) (lf 3457381))) (node (node (lf 3288473609) (lf 774711503340535848) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 1130534361910591562) (lf 15772442787) (lf 15772442787)) (lf 954855489039663144)) (node (node (lf 10268893321) (lf 8634058103580927934504) (lf 10268893321) (lf 10268893321)) (node (lf 1035945575395639430) (lf 981896875664425036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16174948529) (lf 8781559980984648679432) (lf 16174948529) (lf 16174948529)) (lf 116557561495636)) (node (node (lf 55528894308389) (lf 8265105209906579554348) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 128651317035108) (lf 16040714443) (lf 16040714443)) (node (lf 3211559) (lf 7453340372176197894166) (lf 3211559) (lf 3211559)) (lf 810731500642664472))) (node (node (node (lf 756683911430455428) (lf 810733701544968220) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914660876304) (lf 1080962874132430900) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956933029675162) (lf 1130500274499485732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3252619)) (node (node (lf 14161191059) (lf 7822257249148155150376) (lf 14161191059) (lf 14161191059)) (node (lf 12953575583) (lf 963875881829974080) (lf 12953575583) (lf 12953575583)) (node (lf 1974503) (lf 7305577260705321746440) (lf 1974503) (lf 1974503)) (lf 92368305897512)) (node (node (lf 120409073885339) (lf 7527082324569524437036) (lf 120409073885339) (lf 120409073885339)) (node (lf 99740291233317385855918090) (lf 8855446078252865290324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056427) (lf 90169349013516) (lf 2056427) (lf 2056427)) (lf 1035951068658057312)) (node (node (lf 1368103) (lf 94566456524844) (lf 1368103) (lf 1368103)) (node (lf 132505178595533) (lf 1130514566271811592) (lf 132505178595533) (lf 132505178595533)) (node (lf 3506485) (lf 6272631660065350516762) (lf 3506485) (lf 3506485)) (lf 7896071238244798824472)))) (node (node (node (node (lf 1204359) (lf 954846690597830680) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 8855301945472603127860) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569923) (lf 1130496974890811412) (lf 14698569923) (lf 14698569923)) (node (lf 3342667) (lf 122059079008326) (lf 3342667) (lf 3342667))) (node (node (lf 112711552868493) (lf 8855392004271011168284) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532083) (lf 8855392020763685584954) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664121374) (lf 1130512369530224682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 83572212432920)) (node (node (lf 117110136316053) (lf 963862685005971496) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161633475) (lf 1053958868151468104) (lf 14161633475) (lf 14161633475)) (node (lf 925773) (lf 6493992579054663139336) (lf 925773) (lf 925773)) (lf 1053944576446644282)) (node (node (lf 4228112411) (lf 864785691287486508) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 117656200708182) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449)) (lf 8855139800492854706200))) (node (node (node (lf 2483134469) (lf 1053925882802765848) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 8855355988668131672116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 52232641470487) (lf 1130517865746268182) (lf 52232641470487) (lf 52232641470487)) (node (lf 3359067) (lf 7453340379872779288612) (lf 3359067) (lf 3359067))) (node (node (lf 1302673) (lf 6641602578033813061672) (lf 1302673) (lf 1302673)) (node (lf 12819161239) (lf 1035930177333149754) (lf 12819161239) (lf 12819161239)) (node (lf 15101305041) (lf 1130525565012131902) (lf 15101305041) (lf 15101305041)) (lf 954848891969896476)) (node (node (lf 10671562903) (lf 8486457129393218813992) (lf 10671562903) (lf 10671562903)) (node (lf 1630279) (lf 126450683117640) (lf 1630279) (lf 1630279)) (node (lf 1080995317913796814) (lf 8191147077034557440008) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 126452897726536)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1080983765792981082) (lf 5302214727) (lf 5302214727)) (node (lf 3326231) (lf 7674737328758622568468) (lf 3326231) (lf 3326231)) (lf 7084324427007554584600))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 8265123228703135580212) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101255833) (lf 16845684774) (lf 15101255833) (lf 15101255833)) (node (lf 3424615) (lf 8191264200311683235902) (lf 3424615) (lf 3424615))) (node (node (lf 11879456909) (lf 7527082322370501181480) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 8043735284817523802176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (lf 981877087072370728)) (node (node (lf 50029859676187) (lf 8634085125178692206632) (lf 50029859676187) (lf 50029859676187)) (node (lf 44535120453641) (lf 1035940071327170636) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 7231790286609372577804) (lf 679987) (lf 679987)) (lf 1008923973335646294)) (node (node (lf 95119098552483) (lf 981879283478380588) (lf 95119098552483) (lf 95119098552483)) (node (lf 8781650092566125297862) (lf 1080990362862747750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326247) (lf 7453376400973216923670) (lf 3326247) (lf 3326247)) (lf 8043591147639215128600))) (node (node (node (lf 221195) (lf 8043618171436002656284) (lf 221195) (lf 221195)) (node (lf 97318390276241) (lf 1035926878798266420) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853205) (lf 1130514568150859812) (lf 14832853205) (lf 14832853205)) (lf 3416479)) (node (node (lf 12013756563) (lf 8633913988392851816488) (lf 12013756563) (lf 12013756563)) (node (lf 4362592305) (lf 981890280339488832) (lf 4362592305) (lf 4362592305)) (node (lf 16108011688) (lf 6051207670890045292552) (lf 16108011688) (lf 16108011688)) (lf 94567328940076)) (node (node (lf 8043618172539944263818) (lf 8264952087519248678956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 129206509478091) (lf 116556689080404) (lf 129206509478091) (lf 129206509478091)) (node (lf 2048220) (lf 111060070252556) (lf 2048220) (lf 2048220)) (lf 126453166162020)) (node (node (lf 161635054706722) (lf 1053936879261270060) (lf 161635054706722) (lf 161635054706722)) (node (lf 132506252353681) (lf 1130488178260787212) (lf 132506252353681) (lf 132506252353681)) (node (lf 3309881) (lf 91270471270436) (lf 3309881) (lf 3309881)) (lf 8486367048604578218008))))) (node (node (node (node (node (lf 286731) (lf 954846689523990552) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 8633913994989921583156) (lf 1384489) (lf 1384489)) (node (lf 1080987069898653840) (lf 1130500272888872972) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 1400971) (lf 8265006121918684200988) (lf 1400971) (lf 1400971)) (node (lf 132504104607913) (lf 7822284280641524072506) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (lf 3473791)) (node (node (lf 46731190542357) (lf 7822284270745919422504) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581232) (lf 1053947873035321408) (lf 1581232) (lf 1581232)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459)) (lf 954862086109429812)) (node (node (lf 156132597514260) (lf 810742499382820908) (lf 156132597514260) (lf 156132597514260)) (node (lf 8634058124478226456770) (lf 1053958869493825620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1720444884026638398) (lf 7453340366678639755276) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 9329164388))) (node (node (node (lf 1597579) (lf 963853889852588056) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 981883680853655604) (lf 11342766217) (lf 11342766217)) (node (lf 186922681647172) (lf 1130514567077117972) (lf 186922681647172) (lf 186922681647172)) (node (lf 3375445) (lf 130856782774366) (lf 3375445) (lf 3375445))) (node (node (lf 7526974222789667537028) (lf 8855446047466539712540) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187605) (lf 8486484160886587736122) (lf 3557187605) (lf 3557187605)) (node (lf 8265145767599913156766) (lf 1130507971886301232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 981868290710913048)) (node (node (lf 7822122132367603810436) (lf 1080956277062434856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55530505183301) (lf 1035945568885194824) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999)) (lf 1008911878707740736)) (node (node (lf 10671579287) (lf 864785693166534700) (lf 10671579287) (lf 10671579287)) (node (lf 121509793800333) (lf 1008926170010091610) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162383) (lf 6272631656766815633428) (lf 3162383) (lf 3162383)) (lf 7527028270378879615000))) (node (node (node (lf 11074084997) (lf 1080947481909264408) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204810) (lf 8486457135990288580660) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14967038163) (lf 1130494776270176282) (lf 14967038163) (lf 14967038163)) (node (lf 3375457) (lf 7453376408669798318116) (lf 3375457) (lf 3375457))) (node (node (lf 1695879) (lf 7895981175048344272936) (lf 1695879) (lf 1695879)) (node (lf 104465551376534) (lf 954868679756546112) (lf 104465551376534) (lf 104465551376534)) (node (lf 6913024067) (lf 1130534361507938372) (lf 6913024067) (lf 6913024067)) (lf 810740300963545128)) (node (node (lf 1253401) (lf 8265105207707556298792) (lf 1253401) (lf 1253401)) (node (lf 12027736546106405347394) (lf 1080992560946430024) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1974385) (lf 7674728314962298044424) (lf 1974385) (lf 1974385)) (lf 112159514984524)) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 8855473106447699329120) (lf 7449862223) (lf 7449862223)) (node (lf 3375389) (lf 122055857782806) (lf 3375389) (lf 3375389)) (lf 8264916047727113371672))) (node (node (node (lf 9740061028098951421956) (lf 774704904525938716) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96768634470540) (lf 1008905279289163828) (lf 96768634470540) (lf 96768634470540)) (node (lf 123159665344664) (lf 16845946950) (lf 123159665344664) (lf 123159665344664)) (node (lf 3309935) (lf 8191291226307494019142) (lf 3309935) (lf 3309935))) (node (node (lf 1204243) (lf 810740298614734888) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 8855392024062220468288) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007367) (lf 7305541231908302716936) (lf 15504007367) (lf 15504007367)) (lf 1035920282332479528)) (node (node (lf 50031738707987) (lf 92367433269288) (lf 50031738707987) (lf 50031738707987)) (node (lf 50033081294923) (lf 8855491109851092566092) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 6493929530858903093260) (lf 1859795) (lf 1859795)) (lf 1035947767908483083)) (node (node (lf 99517145063557) (lf 1008900881242652716) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192781) (lf 16845438984) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244331) (lf 8781559988681230073878) (lf 3244331) (lf 3244331)) (lf 8855247886883911794712)))) (node (node (node (node (lf 9518817198302440800260) (lf 1080947480969412632) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 26940786663433) (lf 7822284277342989189172) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 1130514566540247052) (lf 6107619411) (lf 6107619411)) (node (lf 3227975) (lf 111063425695806) (lf 3227975) (lf 3227975))) (node (node (lf 80999653353768227677749252) (lf 864776898818342940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564830864) (lf 981886979388538938) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8265136760400524181660) (lf 1130514568285077542) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 756688309341978648)) (node (node (lf 83417800140907063963435012) (lf 864783494143279144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 1126029114627145898) (lf 107761266884616) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 98965107015732)) (node (node (lf 86321998758028) (lf 8043618180232095678508) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634058124478159274122) (lf 8855419057754612645974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3227907) (lf 8191264172823892541452) (lf 3227907) (lf 3227907)) (lf 1080992562758418538))) (node (node (node (lf 7158066364012550996100) (lf 981868288362102808) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653513) (lf 1053941275965325364) (lf 11879653513) (lf 11879653513)) (node (lf 14832804051) (lf 16845553686) (lf 14832804051) (lf 14832804051)) (node (lf 3490133) (lf 7231889378995314442276) (lf 3490133) (lf 3490133))) (node (node (lf 139275) (lf 85770363502620) (lf 139275) (lf 139275)) (node (lf 12148162724) (lf 1008908577824047162) (lf 12148162724) (lf 12148162724)) (node (lf 1004422578034032798) (lf 1130517867491098672) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 1035911486239457304)) (node (node (lf 7822230220957885309060) (lf 918826689671823400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 117111747289283) (lf 1008926169741606984) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 8191102041038283653128) (lf 69826438324327) (lf 69826438324327)) (lf 1080969472745799744)) (node (node (lf 14966579351) (lf 864785694911365164) (lf 14966579351) (lf 14966579351)) (node (lf 990904631520952460) (lf 1080983764853358682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455)) (lf 8264898033328603856920))) (node (node (node (lf 13221601413) (lf 7895963154052764991516) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8043744285419708792884) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038103) (lf 1130511268944838682) (lf 14967038103) (lf 14967038103)) (node (lf 3514795) (lf 7674728331454972461094) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 8486276985408123666472) (lf 1140957193) (lf 1140957193)) (node (lf 4362412057) (lf 1053947873035092032) (lf 4362412057) (lf 4362412057)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (lf 864783496760524840)) (node (node (lf 1677893641) (lf 8855401018067335692328) (lf 1677893641) (lf 1677893641)) (node (lf 127008023044291) (lf 8855392030659290234956) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194321) (lf 8781541966586139164680) (lf 16175194321) (lf 16175194321)) (lf 963886877550231636)) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 1080990361923141732) (lf 16040730831) (lf 16040730831)) (node (lf 3178789) (lf 7453223278585886048278) (lf 3178789) (lf 3178789)) (lf 8855211858086892765208))) (node (node (node (lf 9740205152083657228297) (lf 774704906270769180) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 62125695672361) (lf 1008905281033994292) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066907) (lf 16846274670) (lf 122610245066907) (lf 122610245066907)) (lf 3391859)) (node (node (lf 10134659219) (lf 810740300359565352) (lf 10134659219) (lf 10134659219)) (node (lf 1432213954964701214) (lf 963875880085143616) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15503777959) (lf 6051198663690790535176) (lf 15503777959) (lf 15503777959)) (lf 1080956278606266408)) (node (node (lf 85232590957989897410068490) (lf 1080956278002286632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979607107) (lf 8855401042256591503444) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800679) (lf 6051225687487578062860) (lf 8523800679) (lf 8523800679)) (lf 119856096591962)) (node (node (lf 774711505958748292) (lf 1035922479141126188) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 101553901283135817486237712) (lf 1130500272620437512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3309873) (lf 107762474844186) (lf 3309873) (lf 3309873)) (lf 864774696171208728)))) (node (node (node (node (lf 1335429) (lf 8633995044390051610648) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 864790091213045812) (lf 2751766537) (lf 2751766537)) (node (lf 14698602707) (lf 16845537300) (lf 14698602707) (lf 14698602707)) (node (lf 3457353) (lf 130855037943876) (lf 3457353) (lf 3457353))) (node (node (lf 112709673787525) (lf 8633995046589074866204) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550840499) (lf 8486421110491804434490) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701911) (lf 1130500274902138922) (lf 69825498701911) (lf 69825498701911)) (lf 810731505138958360)) (node (node (lf 86321931657349) (lf 864783495888109608) (lf 86321931657349) (lf 86321931657349)) (node (lf 13624729795) (lf 112156897542216) (lf 13624729795) (lf 13624729795)) (node (lf 876621) (lf 122054918258696) (lf 876621) (lf 876621)) (lf 1080962875944468532)) (node (node (lf 120956816359564) (lf 8633913990591875072044) (lf 120956816359564) (lf 120956816359564)) (node (lf 44535388921869) (lf 1035945568885309526) (lf 44535388921869) (lf 44535388921869)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707)) (lf 7084252369413516525592))) (node (node (node (lf 2483101701) (lf 8855446045267516456984) (lf 2483101701) (lf 2483101701)) (node (lf 10994520700901422022666) (lf 7896125296833490157620) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510330671253) (lf 1130511268676403222) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424599) (lf 7453277329477995986980) (lf 3424599) (lf 3424599))) (node (node (lf 1216014782356914186) (lf 8855491083462813499420) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 12819259559) (lf 102263037919290) (lf 12819259559) (lf 12819259559)) (node (lf 193520556818512) (lf 1130512370872401982) (lf 193520556818512) (lf 193520556818512)) (lf 756690508633669660)) (node (node (lf 1252047977422454807) (lf 8043735271623384268840) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 112163408068740) (lf 1053965465221333064) (lf 112163408068740) (lf 112163408068740)) (node (lf 13503584177088541540430) (lf 7231916385199915925512) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 9060515912)) (node (node (lf 2885984291) (lf 94564711465004) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 1035947769519194202) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927)) (lf 8855193843688383250456))) (node (node (node (lf 1122439) (lf 8633832917002489233436) (lf 1122439) (lf 1122439)) (node (lf 3020251149) (lf 8634040095779488186420) (lf 3020251149) (lf 3020251149)) (node (lf 15101255893) (lf 1130525562596212762) (lf 15101255893) (lf 15101255893)) (node (lf 3506533) (lf 7674728336952530599984) (lf 3506533) (lf 3506533))) (node (node (lf 5435957257) (lf 6862999535715749363752) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 918839883811356736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1053968771877191842) (lf 1130525566220091472) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 954855489308098600)) (node (node (lf 10268876937) (lf 8855419032465845207080) (lf 10268876937) (lf 10268876937)) (node (lf 1035945575865442438) (lf 8855419052257054507084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507124760752) (lf 8191291192222633558024) (lf 132507124760752) (lf 132507124760752)) (lf 1035944471588290644)) (node (node (lf 55528894341157) (lf 963864884968865836) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 131949851967588) (lf 14966972615) (lf 14966972615)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943)) (lf 7527082313574408159256))) (node (node (node (lf 756688309476966532) (lf 8633886960198017777692) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333661712) (lf 98964503035956) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9224371956933029609626) (lf 1130507971080994852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3449251)) (node (node (lf 10403111059) (lf 7896044225443127574568) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 981890278594658368) (lf 12819325087) (lf 12819325087)) (node (lf 16175128745) (lf 7674512142180183867400) (lf 16175128745) (lf 16175128745)) (lf 94567060275244)) (node (node (lf 120409073868947) (lf 7822230229749414133804) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291233317385788735498) (lf 1035944469373681748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056411) (lf 91268860657676) (lf 2056411) (lf 2056411)) (lf 1080987064931844192)) (node (node (lf 161630893957154) (lf 8634112148975479734316) (lf 161630893957154) (lf 161630893957154)) (node (lf 132506252353741) (lf 1130517864806744072) (lf 132506252353741) (lf 132506252353741)) (node (lf 3522869) (lf 6493992588950267789338) (lf 3522869) (lf 3522869)) (lf 8043645190834743672856)))) (node (node (node (node (lf 1335431) (lf 8634031073187070640152) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 864790092957876276) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 1130500273425743892) (lf 14698569875) (lf 14698569875)) (node (lf 3178833) (lf 114362765934666) (lf 3178833) (lf 3178833))) (node (node (lf 95118293049477) (lf 963856088875843612) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 8043744288718243676218) (lf 1466531) (lf 1466531)) (node (lf 123710025195727) (lf 1130514568553513002) (lf 123710025195727) (lf 123710025195727)) (lf 918817895927611416)) (node (node (lf 99516339626117) (lf 981877083783888936) (lf 99516339626117) (lf 99516339626117)) (node (lf 8338874188302428700867) (lf 1080980466318344264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925741) (lf 7231862342004387381256) (lf 925741) (lf 925741)) (lf 1053944576715079738)) (node (node (lf 6375596059) (lf 7527136367765052981292) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082829) (lf 8855473100950141190230) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178765) (lf 108861583835156) (lf 3178765) (lf 3178765)) (lf 6346436649659320827928))) (node (node (node (lf 4630618117) (lf 1080947480969642008) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 7896161325630509187124) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391835) (lf 7305793448880598712356) (lf 3391835) (lf 3391835))) (node (node (lf 1695889) (lf 7084324435803647606824) (lf 1695889) (lf 1695889)) (node (lf 12752142502) (lf 8855491099955487916090) (lf 12752142502) (lf 12752142502)) (node (lf 123709958095056) (lf 1130534361105285182) (lf 123709958095056) (lf 123709958095056)) (lf 954848892238331932)) (node (node (lf 14429659287) (lf 8634031081983163662376) (lf 14429659287) (lf 14429659287)) (node (lf 56629748359235) (lf 128649974808648) (lf 56629748359235) (lf 56629748359235)) (node (lf 131957436268774) (lf 8781442887394336833544) (lf 131957436268774) (lf 131957436268774)) (lf 128652189450312)) (node (node (lf 11476967587) (lf 918828888695078956) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1035951066443448416) (lf 6375989323) (lf 6375989323)) (node (lf 3162395) (lf 7674755343157132083220) (lf 3162395) (lf 3162395)) (lf 774702703623634968))) (node (node (node (lf 1122313) (lf 774704902646890524) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 981883681524891700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761433) (lf 16845717546) (lf 1761433) (lf 1761433)) (node (lf 3457383) (lf 7674737355146901635140) (lf 3457383) (lf 3457383))) (node (node (lf 14026940557) (lf 7822230227550390878248) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998078634) (lf 8265096213702441074752) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029808136231) (lf 6051162634893771505672) (lf 61029808136231) (lf 61029808136231)) (lf 1008898684568207400)) (node (node (lf 32437539397651) (lf 8855446054063609479208) (lf 32437539397651) (lf 32437539397651)) (node (lf 44535120437257) (lf 1053954470105088076) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 7453151215494289850380) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117656804687958)) (node (node (lf 99517145063587) (lf 8486484153190006341676) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 1080992561886003306) (lf 1712209) (lf 1712209)) (node (lf 3408169) (lf 7674737329858134196246) (lf 3408169) (lf 3408169)) (lf 8264952076524132401176))) (node (node (node (lf 352267) (lf 8633913981795782049820) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 8855491096656953032756) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853197) (lf 1130517866685792292) (lf 14832853197) (lf 14832853197)) (lf 3359103)) (node (node (lf 14161240211) (lf 8855274917277769089064) (lf 14161240211) (lf 14161240211)) (node (lf 12953567408) (lf 1008911876358930496) (lf 12953567408) (lf 12953567408)) (node (lf 1925227) (lf 7231799291609604079624) (lf 1925227) (lf 1925227)) (lf 1035922481355735084)) (node (node (lf 8043618171440365453450) (lf 810742497637990444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410282221763) (lf 8634112170965712289876) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438225983) (lf 7231862344203410636812) (lf 69826438225983) (lf 69826438225983)) (lf 128652189450340)) (node (node (lf 11342766243) (lf 7084387492795500675124) (lf 11342766243) (lf 11342766243)) (node (lf 1080987069898670284) (lf 16845471756) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035)) (lf 8633941001194523066392))))))
set_option maxRecDepth 524288 in
private def p26145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x524099459b8cea166a7bac20f1ee93de605b8f39027117fe34085fe873f15dc2ba80891d420e2c606839f19953dde0cd8c429eeb00d40334f73991e137c6644f718cf616827b7c5790aee2ef4561823502ca3bbe77782748cff15dc2ba8c4718a6137c7508c508b2f165c33f85849edb332c7a68cd69ed701340524f099e123d827b4c07f03763d4c11c85d51ecf19ec2f24f379e6e175a7a6c3d71e993d962958bb69ec7169c33c859e9ec3020c02180a49ebf15e42ba8abd0a562ae2459c5790aee2ed455d816311653c2602c857b1e123d762bd8043008a06522c5c0331e6201ac0fc8599001a162c30583469df70f2477d4f5187820f1466445939eba3d4c2ed8f310b262fd43088f509ebb15e42bb8575188e323c283830d15722ecc1a381650b2b184c05b85950b613cc62e985db0b16164c2cc86111e6116462c885ab016d036606c85790aee3cb46248c9d19422fb41e2854d176a2aec0b28f5b816e169c2d5858b0b2216643078f319e6201aa7acc25f048d3d5e2ed86450c212f6603f85790aee15d47ab83bb0a9a2f645da8abb046a09d42f6858b0b4e174c05b8f5302ca311a7abc5771922332c7a983c50bb6164c308834706960c3421d8cd107a612ba7aac1b304953d4e0dd81f89e9f3d3c0d68f149ea30c341a34efb810615dc2ba8efa9e9f03447684f4d8aee114a7a5c02904953d262bc857503ee3bd40d9824b192d114e22984ae9e7f32b47508caa9d3b141c186846906ed07ce04281f281a315e406881991db103466378e9d01a215e418382f9057a06c40d48c6100fe31b461783c7044e3cfa795cea119993a7674e8f111dfe317a068ce9d1e223bfc0688c5e93c316dc099413781ce03b42ec8c4881a331bc74e8f1100b615e4630830705f20af405e8199036206a45ff8c6d078e03441288c2f00fe02dc2d585910b6e2784099813701da315a4f0c1470296305c7958f3e826f15dc2ba8133026e03b421f89e118a23a846294f4781da3cf27a2c0d50432053405b85a70b56162c2c885990b6e3d0e0338f41800204ca741c0471d0509de13b80b69e5701140384f2581120f240654e9d9e5631bc7928f15036206b41108e9c9e7f310c5f380ed01aa053479ec5ef016d3cee33a85b69d3b3a740418f23037a016c2b1820509de11546178c6d0aea317c633843f0a06253279cc5b71e6f19d42d54e9d809a016c1038c6100ea08645f345ef8b5a3a7409942778b5e09dc2c985ee9e6b3ccc62b81a318593cce0cd819f187d3cc600283469e5f141c61d4f2d80fa01fc62440d981b203545fb4f2b8af23cac76c45b58cf216d2795cc5b1e563182776ceed0b313cae63780831e46317c0d481ad036206640648265049e3cac04185770aea03644f08c6b1df631a2795c07f0aee15d46218c2f18da03b41e389e1016e31a42d58ea10b22319c2db8f29887e04e24f0c5770aea141c4f08c431e4f11a46364f258af202f476c4c7998f22fa41ad8c7a9e4715e42ba81c504953c8605b8f1f8b563c762c885d71de93c6e13d80749df33be405b4f19841a3bd278bc19b026501ce02b807284e709cc74f81f69e2b15e476c4f1380ae01c2788c5790aea099c1358f0f810e06fc1254e81872215dc2ba8ea107420e7c6678cc719b20edc18583591e16336c1e984ab095e12c421d8e809e1b19e43054f0b876e067c05b85a70b56162c2c8861f0c1e0fb424983449df33be42d74edb8af23b6a784c19102a201ca783c5790aee3c16042817c9e07159402c805b058517660d48ed48b7316e433285d89e0304cc03385b50cf216622d9c67b0b653bfe2bc85751dfb021c1234efb873e0e2a74ac0891d293be60fb8ef78b26176a779c5db016e164c2d741f38af215dc77941ed83da005c0f94ef5837607da779c0f703013bc61398eef816e17b4776c6790b4d3bae11583069dd3012c0524ee78aee15d41e183bf1dcb333c7508cd49dc7015c03b4ee1886a04aa76fc05b037a081276ec57900ea02f476dc0e11db30c1c17c4ed7809201d276ac5790aee3b4e04281809da3159416141c98af215d42a280c905f1071e0e381c90ad93aa62468ea89d9f04fc1614ecd82c6061a2f9c67d0be53b2e08c8ec69d9315cc1a184409d8f0a541584ec583620be2761c2c912fd3b0675d84b49d7f18ac2144ebd852e0ac275dc6290cfa192275cc40d08513ade23f857c9d6b0fec2ab45cb8b9618ae33b862a9d67189c31ec6810c793ac62208eaf8c4e18ce34086329d5b0a240654eab805200ac26b4ea98136064a203c47f07060ea21ffc3ff017e101a753c40b084d3a961718087037e0912751c05701c208a40384ea181120f4418b838e9d3f174c33c85ec85c715e41714e9d8cca16e274dc297055d3a6606180c7005d07060e081c30ad93a5e02e83d106a13a561e9838e9d270f6c0654e91890a0eb2747c3b507e13a360158313062a04b4156856c896f125425b4e8b81de049a744c48507613a1e1e684049d0b015c070822900e93a0e02b822d00e93a061a283ed1cff182c33c861e9cfb04440f0802e9cf72fd42348bf89cef02241888e76895301741878352894b12a406484a49cf30f2c2024e77873a0f241c44e75891a15f2739c1c50485194e33e86529ce312142be4e6f8ad6069c0d482c09cdb1a0433f441581fe05ea209c413082a00ba735c34306c1) (q (ReplayFast.packedGroup 6 0x19d42f2860f047a141c6698ea1071e3334184831109be3f7c6624f439fca315c03e81990192031406085770aea15e4125802d036606fc1c78c8119a6082c1e08ef309ba137c1a98ccc8e0340347aa8701201231747a19011041e082c63a4f43818215d42bc8f42a0230f1c0cc807d1df140267f28c428e033f943808c429eab0f1c8068fe50332032406085770aea3d540be8c4720123cb46248f97016e141c750838f0b5619fc6288309062219d4627860f1fbd40267f281990192031406085750af2092c12e8fb9005a06cc5fe8c4500f6082c77984dd09be0d4c6284f55878e40340cc807d016e16ac33a85d70e0231747e6820b1ea91c061e3900d033201f405b85ab0cea183c2d4867b0c32179476881ad019203042bb85750e023a841c78309062231746338c6509be3f7a380c07d078e40446448701197211a42839008a02315d42bc857f05aa140c560500b8aee15d42bc900b18c5403e2838aa8a01b3b440d690071fca15dc2ba857901aa033c06b8c4318c631b46378c6117fe31ac12e8efb18be402e63482d50a0e11a45544ef39de607e2804c2390a4a0dd2803c565036206bc16350058aea3f0a801c5770aea0f041e28fd09d3f3a7c0fd50018a0e326274fce9f04f13ffe1258c5e9ffb06c4631466f8cfa19bc2af4ffb829a3e7a7fcc24d046d3fde2aa828e9feb09347744ff3841600dc0334ff185aa0ba2380c0c10aea15e40d981bb0e013fbe2268cb69fdb10ec25884a49fd713742a24fe9994a3ee46414fe780fe317a7f2c1a91f4d3f8e0648575077a0f046668cdb09e313c42a24fe18a0e334a7efc35b068d3f7626e82049fb70bec1474fd981923f5e2ba8fd589da15127aac0c10aea15e477a81f71e873d5462f4f019e8619142ed81f70012000c7804f438b3a16ec7a14ee7878e3b9a79bcf3703f53f4e2a88c6e9fa331a47e7cea118cd3f3662f8fb918b53f2e17d824d0515170e076819b00fe0b540b48f9f1e76170a787c5510a7d31d62ba857918ea3c3c64b4fc79f8e31627dcc1bf1f713f2602c81af089e05127e3c2d519493f16302861284bb020c2ba857904ba091a7e1c5510a813f067b180b69f7f16a405b4fbd992e0b546534fbb810e3c8a7dcc5750af2021c12d82489f630b540b44c19819e3ec25fdc033006a30645fd8f6b183d3ede05e828a9f63023c034859b0b453e7e076813298f30b5411b46019daa03c40cb417d82fa310c02f81f30aca05647c682c08bd319f430042018cca17a20f5ced501e207cc7cf417d9f62310c0f980850402081c2bd85770aca15e418382c11f1a06a4158817d03d6065c63c8f9f9f3e30ba63cc0dd0aca310c0f982c11e060b0c10082070bb200a4102802b002a02142bb8579035205f47c682b100be15d43f284f509de203441e828d03aa028c19b8c789f63310c0f985650af20b040d482f89f5317ac32285a49ed7020c06e82611ed53e961ae8eed816e3bb40344fa385ca0c0a7c4c5530a8107ae04285770af206040be857b0052005407881eb04c2065a794c46d0d0618fe33e863e93fb16bc05b46eb989a07cc61a42018aea15e410088fd12da1bac17282e713f91bae2ba8579040223f4376857b0aee15947d88c4303e63e340d485d902fa30bc60b8015032e1bac79482b10d0623ac33e82930c020b62375c5750dd61ed47c4814917cd3e8631d864f0d1118a633e86289e5315d44b6845f08ca25347da895c93fb0c0c48949f785260b62100c9f71f4e08024cbc5750af2092a380c24b193108064fb82011f461c047948c468e03313438085750af23c8c7d0899713fa0b9c18089aa9f4308841324f2983ea3ca2380c575010e020c13387009e5327dc76cc565057d27de1008ed91e52312a100cfa30aca15d42bc8fa51f52310c0f981a905f20b0c13d8287040227ec29f8fa113ed3ea67d285650aea15e44fe827b05f206b411282c29e3b3c742f34fa58aca3ea276cc57903523b627d1c5650af23e9462181f303520b0c17c83070af206a410082f90aea0874143853f18de3edc7d18c5b03ae2f342968bd29f6f15d428f8bde9f6b15c424b85849f6708841614fa59f4a3ec67d38c4c9f5f15941634fad99720f0465f4fab836609227d2c2e51f4a3e9c12685750af23bf46244fa585ca3e947d5856504420afa7d5c565188a093c6258fa9844a0afa7d2c1f305ca3e927d3c1f31f4b159416041f3834e07ca0c4c0850aee15e4019803518123084078818902fd3e8e2bc81a905f206a40f98f8d0aca15d4183828705620b0c1008a7f0a7e29e47d0c52d18dd3e7e0a48c169f3b15d47cdc3cf0a9e150276ec5751e523b74468851511993e5e624850718a53b761368f9701a23ca4781820d042608646388beb008e3b7276dc0bd1db53e5e13685791f2e3b627ccce7b17c93e5e2ba80c9035a15142768ed09f2b03b47bc4f299e5209b42b28579058606b476c4f938aea151427b85409f230f3c0654f2984da3d3c1838f90826f328c64e813703463ca27c8c20103913e3e0228ee29ec3036c7b04f8d81e21762774c0bd01823ba27c5cc17188606145ff42778aea14fc2a28547076609da7bbcf77185d178e33c85e29f13036c0384f878aee15d464f8ea119393e1604385790aea092c0d98ef89f0706ec26f81fc9f033bd40fd84df19393dfe33a85d69efb30c460e8bed1ef7) (ReplayFast.packedGroup 6 0x3f943808fbb1e5a066405b85a90cf6186461185770aea316c61b8ea11dca002c076901b18753b962ba8577186e3a8462d8fe50e023eec7968199016e16ac33a85b70b5219ec30c8c23185e31a40a6901b026a10ec06480c506120d4274ecc5f18de318c2bb85750af20b546338aad15523a842bf8fe09547141c1b78aa298e730fc2348c3a98471c040648c23186e13c474e4c2398e6308c0d781b102be3f943808fbb1e5a066406485770aea02dc2d4867b0b8217947728ea109e2316c7d88169001203b411e8f2f18813ec66118c5b05aa3ff2772cc39193a32dc0768fb098e731cc7e98e9da00631ba65fcf8707823292639cc231fa6058c0c1815f1fca1c047dd8f2d033202f406085770aea02dc2d4867b0b82179430c8c5b18ce3a846378ffd18d20dbc283837304760e44046824d01562ffa61bc15f18cd308e636815f0aee15d42348fd0981703242bb857518163b9c6668fe32011302e2ba854109e2154c66683b919952fee2bb85751dc90ba62bb8575196e32f475084691971059e7c384691945057e7f287011f763cb40cc901502be2fec05b415f8aee057c2ba857902ce2aa45568c731fa62a2c637852b1556302c0768555151e0d7461e416785d23ff480a8fe50e023eec7968199016e308c0768c3682bf057c80a8fe50e023eec796819902ce02dc6398fe50e023eec79681990b5219ec2e0816b01da30ba0b3d0151fca1c047dd8f2d0332059c05b8c238b5619d42db8c7305d2308a61bcc73202a1c0406480c5018215dc2ba8c3f08d230ec1c79019062230da639c2e9202a3f4c7f287011f763cb40cc8131035a3ffc64c8cbf016e16a433d861918e63a7465c4c739fca1c047dd8f2d202a066417480b70192031406085770aea0e3c80c83111969057e0af8c0b981606b438082e9202a3f947dd8f2d033202dc2d586750b6e308e0cc900d185e10fc8084c0b98c60ba680a8fe50e023eec7968199016e0ba45fdd0151fa61c047f280c9018a03042bb857520420e3c80c8311189d0ba63808fbb18be0ba47f287011f763cb480a8199016e16b433286030b5219ec2f285c1151602f416a8169001208dc1269026873b0e441c542e99fca1c047dd8f2d202a066405b85a90cf617942e08a8b017a0314060818317f60ba47c58c5f05aa40940b7800901d608dc611824d009e0292174cbfb03060e747f287011f763cb480a8199016e16b433286030b5219ec2f285c1151602f40608c5b05aa0ba40b78fdb0012302c11b824d014a40a41ae8c1098b71c0460bcfbb18bd2fee0c18fe50e023eec7969015033202dc2d686650c0616a433d85e5151609b40b182e91fb6305c001803717f631cc6008ff5046d305e1ce8fe50e023eec7969015033202dc2d386790b3215ec62d84bf035e3fe46358c2f182e40ae1ae814900d13fe61ce8c5b09621c047dd8fe51e5a40540cc80b70b5219ec2f28163151616b4332860305d23f6c0c185a70cf2187c05e80c1181631ac5ff835d014e31961c883ec98b71c047dd8fe51e5a40540cc80b70b5219ec2f28163151616ac33a85ad0cca180c1748fdb02c2060c2db857718ca06bc252843b18b630bc60b8ee9829204d262dcfe50e023eec7968bff18be316c77481b71ff13f6e62f8c5b036e095411b4c6582c63192605c7011f7640545458fe51e5a066405e80c500a6012c6029025181531963808fbb1fa60b9480a8a8b1fca3cb40cc80c9017a031406085770aea31bc62f8c6d204a402c6328311071d0ba63808199017a03140de821d040a0ba417d84f5051d0e763808fbb18be3f4c1ce902105aa3f943808fbb1e5a40540cc80b70b5a19943018a8b017a08942aa8fdb05d1409e1129026a0533f943808fbb1e5a40540cc80b70b5a199430185a70cf2166454580bd204e081c10e806b006e316a813c28b05f60ba2812c0b70b5a199430185ab0cea183c2d4867b0bca169c33c859900720d6c185834700d613741038205036608dc7e5cfcb05d1405e00b8031202d408e21f8c3aa0431c047dd8fe5203f05f47cb8c58a03b303c60a84692037141c1bb439d819203042bb857507160e3c1ce90151fca1c047dd8f2d0332031405b8c65203316ac33a860f0b4e19e42cc8309005a00e41ad806b068e3f761038fdca02f01ac1038204a02b3f4c1e28c6ea0270e3c64f5011829a04d2806cffd18d92a8e11d852506e513c62ba84f086df0b54005800d02de0dbc11e4a8b95163182546c43f0afe2a8a545cfd30e02034463190110e023eec0688fe51e5a06642ba857918de400c05b85ab1886317c182867505aa2a34545860f0a0e4032808c70101a20bf4631500da006032406085770aea14bc6348ea1071e319c1848311068e0d6c63250099d42334a803c43f1ef13d467a88ccf077a33527ffccbd035e30d27efc5a7016d3f6677d8cb89fa73f64380cc5d200e31b47f2870118853d0e7968c4903763bca380cf43019215d4380854509ba15040cc857700fa3f4c7ef8ef3077e0f0c7e84fdf81aa035c630855318d53f4e06085750af206cc0dd8ffe9eab13ac6554f43819215d438085410a4e083c7e98c609da30d741f9470198de403476881ad200e3f942bb85750e02324c65e8c571e86328c16a8f5507820f14795cf2b19a53d567a18ca303763f9462b807d0332032406085770aea02dc2d485ab0cf6))) (q (q (ReplayFast.packedGroup 6 0x33c06b8c36916b32540dd85750aee3a840448ee7016e169c2d485ab0b5a19e433d86750cca166430f85e50c1e180c11b88b519663c2c1288311182a0e841c648b58aea15dc7508ccf01123b9c0af82ef02ce33642c8c3c901ca3f841c7416786ba02242bb8575093612541a283ed06120e441c640959fa2006c773819f00fa02542c88fbb02ce326454582bd186222ce07690068b23164400d8c6f1fa22a2c2bb8575011215e4125802d071a0e441c783c9037e091c1268ea10ac213cc773819f00fa02dc2d386790b3e187c8149025074209740518557116a125445888b307e23e0664884df199522c62ba852b0a5a3d7c0b188b08b2315d42bb8fd11d42006c773819f00fa32946428a8b0b22175c1088f80a0333ff477d8cae916b15ec2ba85790762155c05188b502c62b0455e8529158522d62ba88b49e1732546678cb3198e083c01c835b00d502567e8808900363b9c0cf807d0aee15d4545809500b63eec0b380b71e1639dc1e48c9b20320e3a785cfbb011215dc2ba8ca11d0202fc785502d8af22a52740cfbb19420d74773807d033e02dc2d786450cce16b433286030b4e19e430f8ca50afe15d45ed84dd1d02155c64b854d17be408628b83ee9d03016c04485770aea0894102802d05da0e3417d8391051e151c1f74bdba04214e2545c08902be15d42bc80cd01aa033c06b8a8b0496007c06583c9195e09746084095803615d42bb8fd11d42158427980891dce067c03e8579016e169c33c859f1d0215fc5ed82470496093401681bf071e0e341e48391012a058c5608abd0a522b0c2ab825d204a40a60198092812b0e4412680b70b4e19e42cf856109e615d404a902504ba028c2ab88b5917622e429488b4a04b30446018c0d18020d7426f820b1eb52f6e2bf801b1dce01f40cf80b70b5e191433385750aee3f44750856109e6059c64284df17b6408628985369d03022403e815f0aee15d42bc8ca5048e092c126802d037e0e3464183911d0200dc0498c14a02b0bf41755013991e084477a50118afe0bba806c59b0bcd3f4e04483d50aee15d41c780211fa61502805c3b701ae15d42a085450a8e13741f78e7f200540261da830d20070d741a3401b803631b27ffcef50ba63cc47f1c67909ba17b47f1853e9ffb03540678c069feb183c2eb834706b6322c65481bb041e07e27edc253046d3c2e1c5838f07223c2a380c701016d3ec630f83ee9f37083c7794c738aee15d46394f0b86123c2a00dc5751f36006a639c089071e00847e94c0f8aea15e4043824b003e3f6a00dc5770aea3ff47d88ff508d2067c00d807d0aea31cc66880ed01ae0ee405b85a70b5216ac33c867b0cea166430f85c10bca183c2eb8169181e15042a2854709ba3fe466484f1191e06ec0fe4c0f99a20ee406b80c3018e02fc1ec8cc906ba3f7460782369feb11a40af857500b23fd41e7854118d23f4e2bb857501123f4c1c54fdb8aea15e404382470496032c0df8fda9feb006c2bb85751f623fd47fec0891d420f541c5838f07220c246338f0b18d53fd6234819f00fa15d466880d7077202dc2d385ab0cf219d430f860f1fea15042a2854709ba3fe42758cc89ff30ee406b835d07e6124c1a54ff580fa11a466880d7033e0ee405b85ab0cea183c2d4867b0bca17042d386790c3e166402c815f018602fc1ec8cc906ba3f7411b8c0f02d2039c00580011fcb0d14034843b028e05127eec1b3001a000c0dd834700d63f746474c0f830615ec1268c0f014a02ac02783a8981f33441dc857b0af20eb4607808d153612541f64fb188d231a47ec8fb11f0d006e00d8c6c9fc7151c13c401b80360f3c0af85770aea15047e8808907160e3c1fd8fe18042032a00dc5751fa202242bb83d5071615ec1c7831107620c2400c8021005a0e447ec8ea10036057c065809d01ba3e4c0f78c5f1fc23c2c63f8cbb1dba32ba7f0c2e918f632ac76ec24f1db93f462348c68803711a42bb85750af20b547e8801f00360084063824b20253f4e1fd80ca9fa311a40b2807d02be15d42bc82d51fa2059c0438f23048e092c0d981bf1fb233247e983cb0a82032c2a98fdb81be09aa7ecc579010e15d4125802d0aee0f541c74fd38aea33246688c8f18fa0f6406b83b90416151426e8ef29fa30b547d8cf9d08d215ec2bb85750af231a404483d507160e3c1c8802d06120c441d8808b1e16092c5454f0b80fa035c1ae8f0a8e0316ac2cd806a82bf15d40648fe502be035406780d70e02312c5fe8c551df63e248104f2f8aea15042788cab0aa6332a772ccdb087e310262dcc131df6335a546c579151930de60a8efb19b12cc665e8cbb181211a47ec4a8b9946301465084691df6327a380c15f01ae033c06a87011f7615dc2ba8c6118be2ffc6358efb18d23f4c637850715160b9480684691662019411289549517057c0678bff01ae31ac77d87011f76317c7e98c6f0aca402c63681af0581057e3808fe5019215dc2ba815f1516314475084f12041308e16a816e95173f4c54581b11846057c2bb85750af2316c61b8c671d423eb474ec2d5155a2aa42988c6e986f316c7e9870102be2a2c0d881af18463f947dd8f2d033215dc2ba80b70b5219ec2e085e50c3231bc6338ea1181603b40b782d518c5302e61a8c3b06de406a545cfd30e022a2c0af8c0b18463eec74e81ad18de) (ReplayFast.packedGroup 6 0x183c30181db1f76327c10a8c03193908567dd8577061a0bb41e682151942325c2a6835d16630fcc7f6834485db057c2bb84af095610ec1a2835d06d108561868fbb0aee02fc1e68ca106ba40241a2843b094a089425883f30a8e14b414782fb05d9076e7e8819d00363e0404a82150036067403e81db04eb057c2bb8c031919076e05b808702be15dc2ba8579048e092c12681b3037e300c2d386790bda173c6558c7b041e00dc0ed851b04e90856043807d033a02dc2d586750bae15d42bc833d02c2323c7b98b311959058603e80b7061a058410a8c86983712ec6484215810e16a433d858d0b4e19e42e7859900fa15d42bc82470496093400b8029036606fc6388037042a003c03381d900d603ac0a382a306b6306c7708c8a82c30c3404380b70b5619d4307815f0aee15d42bc84df20120d3421d84af079a092c65781b31f350256043807d016e006c0af85750af23ee412e8247049609340d98095181a05846644c0d8aee300e1eb8c01889a12ba0b0c5a90cf616342d386790b3e01f463d8c0d006e058204ac07d016e16a433d858d0b4e19e42cf8c01006e31f46478c03061a025263ec4df04163bca600c5a90cf616342d386790b3e01f463e8c01061a00cc04ac095011d3e0603e819d016e16ac33a860f02be15dc64f8c851fd632747a683d71f0230c27f5c15f0aee0c3426f834d201210ec65083cd095d3f4600d853905ca057c2b28ca5010e3c8c7e88f511fd33d341634fd1994a021c7918c95033a01f40af8577016e169c33c85991cee32cc1078f59199e3d341eb8c411f0312bc0768f7988763de27acc15f0aee3d641ae8cd91edf0f3425d84aa9eb3021c2ba857900d600cc01b8c151eb2320a73bc5ab0cea175c65280871e4632547f4820b036a07da29cc57507b63f542bb815f07b612bc29c844d198b32a466483b51f3a332a654c3bd076e316e7ce8cd08a730bbc1ed819d00fa15d405b85ab0cea183c2eb853918b631967f58bda98b70f6c61bc57509d615125edc5750af2323464e8cab010e2cc6125820f036607e229cc57702be0f6c257843b0aea31a41868feb06990da625d8ca085df0f6c80242eb85de01f40ce82d505d50bbe06780d718b50bae66d82eb0aea15dc7508ccd078a022405b85a70b5619e433a859f0bae0da41778cb10a722ae466b8efb079214d46094ab98aea15e41ef854d0aae2b0c2978abe8a7302dc2d586750c1e16a433d85e51eb60d1c1038215001a0c2c6408237198a06f402a824d03dd0bbe2ba85771d420bac66d8ccd078a02dc2d386790b5619d430785d706d2016c2d686650c0616a433d85e50c3e057c2c88cd70a72400c26e8225040a06cc11e852f05dd14e604485770aea0c24006838d047a0e44816852b07dd0da666d8ccd1f06324a175c5750aee3a84666835b06ba331473b8cd685d313cc138c4df1571006e00d8c6c82c340a40478369012b0584007401b8036057c7e880950a7209c417480cf01ae2cc445a80d085d3025400d8fd10a7209c463780891dce067c03e85770aea02dc2d385ab0b5e19e433a86450b3e187c307866705d6034465382e902ce32ec7fa8b308a6b09447c0416782ce15345ed853485d7006c7738fd105d631ba5edc0890aee15d41ae89010a522f6a480c35d011215dc2ba8c6485d7057c03e819f116a15d42bb8ea118ce02dc2d386790c3e16ac33a860f05d602242bb857506ba240454a8bdb87e60fbc2498391068a0c241c64a958aea14a45a44901816e169c33c861f0b5619d430782eb0b5e19143338bda85d7057c81888b484e3067c03e82d500b602240af8271019a035406780d7019630dc1e4857f195e15e4112890100ca2a52138c2330aea15dc7508ee702be15e405b85a70b5616b433c86750cca187c30786031ede3fe42bf82eb2022405477d8e77204a099c561899b04e232a454a835b1955405617e8caea02315d42bc8ac10aee3a840448ee707be155c56185290a9a32ac1ae8c65a0060d2c184849318ca0e327fccee7016e16b433286030b5619d430785a70cf2187c2cf85750aee3a846678cb31ff2059c80a4ff9811215dc2ba8c3719b23fd612883c91f030e748144f6f9dce02dc2d686650c0640440af85911dce02dc2d686650c0616ac33a860f0b4e19e430f85750aee3a846678cd902ce0bba29ccfd102be14e455ec0d501ae406445ac59118d514e604a801b116a31bc2ba85771fa23a840448ee7033e01f405b85a70b5619e433a861f0bae3e0481790330a722af473b83c9071e0c245458ff48a733b9c03e819f18de02dc2d786450cce16ac33a860f0b4e19e430f8f6f09be3fe428985389edf0f7c2ab8c6f00fa15d4643854d17be08647b750338bae183c044815f0aee15d424a8167157a39dc1e4902507160e3c010830901963fd41fc852f0a5a2f22817cf4f196d3e0600d8ee700fa067c04a8c6f016e16ac33a85d70c1e169c33c861f0aea15dc7e88ea102be1644817903100fa067c05b8f8118b940c62ba85771d42059c633502f957a332a7c0cc670b5e191433384df17b5164604485770aea164255ecf83192122d600d85750aee3f44750856109e602540cf807d02be15e416a88b50afe2af456085291586409481780d71f0140be2bf8ee7016e16b4332860305dd40961e48c729fc30c4406e83b09517137c62e48b5916a)) (q (ReplayFast.packedGroup 6 0x25400d857702be12bc21d84ab09620cf48028c6f06ba18841c383c50ac213cc03e8a9515330f147af8a97869639fc1f94387878a0cf42bb85750b4e16ac33c86750c3e183c1f6834506960e4418483871ee518861ae833d012a401463783c50ac213cc2bb801b02be12ac25884af087601f418683450c16183c33c86750c3e16ac1f983ed06d6188454ac165016d18862a385750af22b0429682e8812b006c1eb8c6700360f3404a8c6a8b470ba4560852d157d16860af8cad191e3dcc1078bd88b2716ac33a860f0b4e19e430f835d0aee0c34804834509be10ec64384a50a9a3e0204ac1db00360f4c1d9807d02b6164c04a8cb9057a3ddc61d814d1e8d02562d0801b07b631bc04a835d0b45168600d83d318d20ecc03e801b07b631bc0b280b70b5619d430785a70cf2187c1ae8577061a40241a2843b094a12c41f9852d1529164e00d83db18de02541ae83d307ae0ecc03e815b00be158427985a10c42323c7b982110b25188600d83db18de168e2ba85790a0e2a422d0c01b07b631bc04a83b300fa059405b85ab0cea175c7c18c5c812b006c1ed81db012a16847dd80d11931168600d83db079a02542ab835d18de0f4c1eb83b30186056c2b085750af213cc06c8247049a05840b282e905db137c55c8c8685d315e47af8aba82c301f40b08cad191e083c2a68eee81b3017c64b8c85041e137c06c4095982e076c00d83db18de0f4c1eb83cd0186057c2b084f3012a0bb41b6857b01160e5c1d682e885db15d42bc8c9f1ee632e41238f5f05f20a0455d42e98aea15e454c8a9b0a5e2a5a04ac01b076601f40b2816305da0ba404a825d18bd025600d83db18de0f4c1d9809518090bb600d83db18de0f4c1d98095193d0ba6019830d072e02442d185a10cea19ec307862105d9076e00d815f0aca0b940ed80cd019e035c5ff808305d22a8c47e8fe918cd2a8e1e683d719950ba60ed80cf01ae2ffc04180d518c20db416a80cd02be0ba447e82711df631aa47ec05b01950ba600d83d305d109c619e85610aea15e480284f318d231bc62e850704e10db662f825d17fd0ba60ed80d7019e035400d85750af20f341ed8c7b19a232bc608825d19420b5428382e91522035406b8caf0aea15e4032822511f90d9e2e085e50c322a8a174c33d0ac215d42bc82e91921076e1b381db06d93a3e2ba83bb1faa2fea62dc519046d0db62ba85771f9d076e1b6801b06ce0f4c0ed8575078a0edc6378fd5180702242bb857507a60e3c188815f0956401425d8c91195e330c107803906b601ac38fc5990e3b19e42e98ef486db15dc00d815f06ce0f4c25584b1095e10ec0448575071e0c44184838b07223a840ed819d00fa02dc2d385ab0cf219d42cf861f0c1e0db4660803907f232ac38e839f04a2024a38ec35f07d90fe604485770aea0e3c18880210716164406580dd1d110db6176834506b612ec66143678036057c2bb8c03076612bc62d8367089a33221b3c01b03b6300c62d857702be0ecc25582d50aea15e41e083b506ce0db454c871d0e3e3a3c66c83f901953a3e2ba85410a8a0fdc2758cca98b70cf41de83b718b63d42601c1db033a006c03e815f0aee02dc2d4867b0b82179430c8ed11d1e2a8c6018cc89d1f3b4400d815f0aee3b84257843b1f363f5c7478feb19923d3461d4f9b8aee057c7708f9b095d3a3e2bb801b02be3b8425584b1095e10ec0ed807d033a02dc2d4867b0bca169c33c861f05aa12442ba8275037608f41b58feb1fda3f747fa853d0a8e3a3c25d8f6d18793fd626e8ef3041e3d527f6cccf1e9a31027f5c19d00fa3e527eecee102be40146068cce9f3711346674ee187ae0f6c6674ed183b601f40ce80b70b5619d430785a90cf618642f285c105aa006c0af85771da22a8c77084af095610ec7e98f9b06893f4e1ae8fd1897633427cdc5e500fa0034281823c9dc3076c03e819d016e16a433d85c10bca18647688aa31dc2016c2d586750c1e169c33c861f0b320b5400d83cd19a20d747ee823d046e09347cd8cad0a9a40827cdc0bf00fa067405b85ad0cca180c8134f8189620fca770ced1067a076c03e819d016e16a433d86190bca17045518c8f1ee606ec1088ef295470b540ce807d15453b4600d85751da23e6c66a83db1fa93b4676881db00fa067405b85ab0cea175c7708c8f195a083c77a4ed180fa067405b85a70cf2187c00d815f0aee15d47c08f9b19aa0f6c2a08f9d0956151c66884b11da13e6e02d81db00fa067405b85ab0cea183c2d4867b0bca17042d386790c3e166416a801b02be15dc2ba857906de322c1ae900905da0d1426e839106d60e5c21d90170e3e08ec257824d017e0f6c0548c149f03006c2ba8ee119aa0f6c7e14ee183b601f40ce80b70b5619d430785a90cf617942e085a70cf2187c16a801b06de322c0af857706ba0bb41a2836b087608f425781bb07b63252645c15f0aee15d463d84af095610ec1a684dd0a8a12ec66c4c7b879a0f6c66c42ed8aee0d741a28fed07d9076e0ce801b00fa15dc2ba857903b602241e9838f005a0bb41258c7182be0d947c383c5076e32947e98ca085db15dc1e980890aea0e3c0168579049615dc1e980890aea0e3c18483651f0e165417641db8036057c29c81db181a3d420edcfd1033a006c03e815f0aee02dc2d385ab0b5a19e433a86650c3e) (ReplayFast.packedGroup 6 0x15dc2ba8cb517520e5265ac0052009308e2d586750c1e16a433d86190b8207f47dd801b00fa057c2bb82eb095e12ac21d83f9068a08540058c2285d7006c03e8cdb19460bac54f8cd2975307f47dd801b08af15dc2bc8c6f0afe2ab416a8c5e870f318c0fe8fbb06ba006c2bb8579070e317a002c1fd000a0b9422b8b8d857a01f405b85ab0cea16dc552cffb185d2a7e186901a82730d14005830d027230ea548cbbb1752125c5c643ed8aee15e45568aa5092e2a7a002c00507da067460d83d7196d0fb600281fd1f762a4400d807d0aee15d405b85a90cf618641f68395993232dc6378ea11972141c1ca837487db07f47dd8a9100fa02dc002801b0aee15d42bc83ed18ee32d416a8aa9155a141c2978aa709de33341e98cc8996b328c1eb8c9c98ef3eec2bb85750af215fc5568bbb05aa14047c3400583fa00142f8c19d08ad0016548801b00fa02dc00285a90cf6186463b8cbd18de0f4c65c830d0be131de0fe8a9100fa02dc2d686650c0616a433d85e50b82169c33c8599000a0d7405f801b17220b540b78001001201ac11b82071f952e467dd8ca307a608562d686650c0616ac33a860f0b4e19e430f8fbb1cee085464f400586ba2a4406181fd00b6006c03e80b70b4e16ac33c86750b32183c6618c6f1722001426e8225040a06f463b8037042e01aa002c0b70b5619d430785a70cf216641ae805b1eb6400c10b8309000a0c2c63b8069196a06f402a814f005e03bc6104b9189220cf42bb85750ac6115461a843f171a0d2c2978b9099870f7c19e849107ba0d7405f801b0aee15e41c383df1d0207f2548c1fd1f76006c2bb85750af20f6c1ea83d918362a44639ccb7193a14146644c1b833a067c65e4a9180fa02dc1ea8575012a024219ac01b0aee15e40b282d5092e2ab2048c5ab0cea183c048900283fb057c2b282c303fa0ecc19a900518de3b9c1e283c11eda16447a88f4d19a50cd61d983b7066a18820fec1fd02be0cd462e8ac118e507f60fe8a9115820f346354a9183fa01f45488c1b19220f2c64641fd82be07f46618ac1181a319a661cc7318b932b600181f698e701f460dc0b70b5619d42eb8c05842207dc77a81b51f9907f60fe8c6f06ba317426f82111e6207ea548c1fd18de317403e84df04222f620fec07d07b60f3c56081fd192208445488bd99e6e02da0fec3db15820f640fe8c669583067c63641fd98ba01f405b85ab0cea183c2eb8a91200600340fe4abf8aee15d404390010ed12ae62ba8f88953315dc1d9815f095612ec6654a978aee2cca282c2d50a0a2aa2548c5750129189633d86188c4702241c5434986ba0d22310c5770aea0ee41da8f2a8c2702dc2d386790b3201ac0018ef2850715d42bc8087048e0a0c06545f1a0360dc464c839704ba30221f6c5a90cf617942e0819d00fa2fec73b836f0b5219ec30c85c1033a0ecc05f80c3003601f45fd8e7706e20b541c88393072e05b46638c150306013c053438785aa2a3a1b4c57f176d0d2619e834506960c241868abb1ee633520b2c5ab0cea183c0488344812b13747874091861a31a200dc15f0036024406680cf01ae2ffc0418c6b079a2a52048c165012215dc00d815f012a12ac25784bb089a332a0edc15f1e2905960ed8095003615dc0af84af01220d247eb8c6f077610ec03e8165057a115c2268f9518710d2600d815f012a0cd62bb84af0aca113c16142ed816e3ce409a427182be15d42bc82f90a82151417d854709ba13ac7aa8c8d041e3a7a0b2c091003615dc0af8095095e076c7f74091803615dc0af80950956076c048816505da3f5c068827085db02440ed82ed1e9e318a176c1650aee006c0af8095095615d41b483bd05da0d6c7e98089071e0c442a08c7319850bb604a809102ca006c2bb815f095e10ec0ed815f0aea15e42a085450a8e13742a78cbb192232bc17682f9041e0d2417d833486d30594048801b0aee057c04a84af087612ac0ed85750af209c417c85410a8a0bec2a384dd0a9e0bb46488caf069a083c19ac61304f218142f842ed86120c3455d8cd084e312ec65d4165812215dc00d815f012a12ac25884af0876076c03e83b706ba0bb41388c6f01a2329c2a683f30c46189433a86050c1e16c41a580b702ca2ae2176c35d076e02442bb801b02be025425584b1095e10ec03e833518de0bb40b280b70b260e1a176c33d0ac213cc1768a98866b0d741384091867a15dc00d815f012a12ac25781db00fa02441fc83ed200a31bc7a8836908ae02dc7e885070669115e0ad8f77057a318a19ac30d00b610ec0af85a90b5619ec33a86190c1e0dcc1a2834d07220d6c26e8225040a005c012802d11fa0394661845706690da67dd857706d212aa1f6c15f0aee006c04a84ab07f231a404a801b0aee057c257843b095612c41ae83b700fa15d42bc830d068a182c30786790cea187c2d583ed06d602dc0b28a9084e30edc2ba85410a8a151c0aec4dd152d02460af8621012222d46344091812a401463783c500fa188400d8a8b0c1e19d42d580b702ba059430586790b3e056c2bd85750af20d94138836d011600cc048836b032621fa545c3c5067a15dc0af84af087612ac5458309061a2aec7b98fd306952aee2bb8575153702241c74a959e06032a545c3c50aee057c257843b09560d3426f8c1a8c4302548028c6f1516)))) (q (q (ReplayFast.packedGroup 6 0xf7c00283350aae02441ae801b02be15dc06c8fbb03fa0d2460d8c6f095e12ac2a683a1087612c40ae4349866a03647dd801b000a0f7c2ab81fd01220d7403e85770aea02dc2d385a90cf219ec30f8619069231bc64c854d153e1dac1f7839d19710d2619a80d91f7601f405b85a90cf617942e085a70cf2187c2cc801b000a0f7c2ab81fd01220d740af834905aa08521a4c577194a15345de83f30afe12c42558ca281b30f7c00283350aae024419e801b00fa158427980d9016e067463783a1194d036619e856109e60f7c2ab835d02be15dc2d385ab0cf219d42cc860f0bae0d2421d84af06ee03641d0c54d05d1036606c8c9486ef0cf42b084f30aee329c6438cb3196215fc26f8bb6866b02441ae8005003615dc7eb8f93123e08641088c86826f006c2bb8579151d03661078cad00d502461ef8005003615dc2ba80d91f760244068855703fa04dc0ce8c1b18de32641e9854d04e732e42838bb8826f006c00280d91f76024406883df0aae07f403e85770aea02dc2d586750c1e04dc637854d0a062ee210ac01b00fa15dc2bc816f15560004004806b04de08da0fec5770aea15e47de8cb315522ab409cc52b155504de1ef85570aee15d464c8c97194a15345de8bb90afe14bc651900907a6327a048c0d907b6024460d82bd1e6502461ea83db01b23eec1ae815f0af2024417c82fb057a04dc1ae800500fa02dc2d586750c1e16dc09c816503fa3d1461f41fd86ee408a0b2ccb1087e30ca09bc33d1946327c618830d026e10fc2de8fc5068902461ea83db01b202fc06380c306ba006c03e857502ca02dc2d385a9012219e433d84dd0b32187c2e0853f202e151c1f983ef072207f46698cbd072e0b54609816d0306029a0fec5ab0cea183c1ae801b0aee0cd465c830d03fa0d120b2c3d507b603647dd835d003601f42bb857502ca328a06cc35d067a0f7c002801b02b615dc2b08575042a155c27980d9033e31bc174854d190e32c413984df07a62ecc28385a085d315dc2ba8bbd177214bc5da4273990e31d41fc84df04163cc206cc005042a3d3c002821501b208cc03e80b7067a158427983df0aae0d7400d83a107da09cc6498c89192a0f4c16a85931ee60ba21f6c33d0ac213cc2bb8579190e3ef465984df154d0e86002801b02c209cc64488b3192909ce03e820f0c26137c6374161994e22cc65940d9800a15d4061857902b60f7c1ae821501b2091c12581bf04d60934016833d00fa02dc2d386790b32187c13983a107ba058464a820f1eb10e861ae833d0aee15d41c6839107420fbc2a68f0a81b30cf42b084f30aae03646524273990e31d465981b518f908561ae800502be15d42bc83db042a067c60d8c9319620be410782fb04e63ffc6514273818615d42bc824b048e06cc1268272842b0f6c002807d1db20fb46498cb1041e02dc78f821487db14c40af85791db20be417d83d5000a01f405b85ab0cea175c2f8901306ef01f405b85ab0cea183c2d4867b0c32169c33c861f06ba006c2ba830d20120ddc1a284dd087614fc13b8547046a0fcc25883ec8be3030c64382111e9114c676c800500fa08562ba80c30af20d740af82f905f60854123824d07aa02dc2d586750c1e175c1fc82771de213741079009191d0fe60618c8718ea082c7a442158aea325c642820f016e184c7f185a682cb02dc2d3809102ca19e426e861f0a7e151c1f981fd892e2cca002c01b02be15dc2ba826d03fa016c00283b3042a13c47978ee718de0f041fc80e501961dbc298876889e308541d9833d077a0f0c1fc859115723d421fcc57719ae33441fc84aa842b0ecc2bb83b707760ed43108bfb095613c41fc8cc8800b07f42f8800503fa3eec02d826d0036057c2bb8575042a2a8c7978c6f18be31ac072859101961da45c6c50718d12a8e63583cb18cd0e1e5518387072a14145c688b317512e3665d83cb196d22ce2bb857905aa15fc5564505870e33641e58cce872b32841e58c9c870f0f3c1ec8cca842b01f40af8577042a401463788b301da0e546368f79095d085610a81fd057a00147dd801b00fa0e1c63788b3072a31b41e683d31942141466848b3842a07f40af82bd000a3eec00d807d187a30c42c88c3b0a0b02dc54f86250b510e5603e88b2870f01f41e78501116630f210ac00503fa3eec00d807d02be15dc1c39005016e16a42d5867b0cea18643078505072a308c17584ab07f208547e9830d153e322a1cac07d03fa00141c39005016e016c00d815f0aee15e41ca82d5155a1c6c2bf80cb01ca33621c3c00500fa0e1c05b8b8d19760f3465e4b8d8b5219ec30c80050a0207f47dd801b00fa2e4417583cd07a631ec54f8cd08a030f6c1e78cd6870f00140fe8fbb003601f40af8387016e16a433d86190a02141664c8cbb18de164454f8cb88a0301f405b85a90cf617942e0801b0aee15d42bc839505aa2aa40b7800918b50e5600281fd1f76006c0af85770aea39dc650857f0b222eec2808c9e870f15dc2ba857907aa0f3c6688cbb0a0a3282002c1fd0be200145c681fc800b00140fe815f070e0e547eb8cb5197a303465b4cb59f76006c0af85770aea15e45d484af09563e6c1fc844d05aa2aa42838c0d199111362268c9c975315dc2ba8579199a328c66d8ea105aa403c669439580fa07f41c380b70b5219ec30c8fbb0036) (q (ReplayFast.packedGroup 6 0x317c1e583cf18ce31bc54f861b0cea16dc2eb8c0518ba0af4552400d800a03546308c6300ca0b5400d8ed90af215dc00640918796032a032c00501aa318400280cf06d90036006822511f10036002801b0aee15e40328a8e800b00140ed800d003615dc2ba85790272057474e800d02ba3b9c04885770aea3eb46378cbd1d420f1454c415d9f3a04e400683b30122057c2bb85650aea3f5c0ae8ccb1d4233441df8f6d058d057600683b31fae02441de83c319a2300c66b4139801a02440af856502723b9c0ae83c5078232fc0438f2302c23fa454c41618aee15d4795415d8aca32940438f23057d04e60068139193205747c38365077e14e4651415d98e232a209cc3b31fb230dc662400d800a076c0ae8091000a006c03e815f0aee15d40b08ed91f7602dc2d4867b0b82179430c827104e609d409c8cbb18de32dc7508cb9157e141c80d8375001600341c8816b0472060c12682511812037c0554139870e058403e85770aea15e416a8aa90e3605bc0b68139001203ac0768183046e0934128824f073e092460588b30a0e2ea47a68cc884eb09cc138809102c201f40ae80b70b5219ec30c85a70cf2167c00d85770aea09d465d8c6f153e32e40448efb079214d4604427584e609c4048816100fa05740028ed91f7602dc2d586750c1e16a433d86190bca170400d815f0aee15d42bc82d515522ab438d816f02da002c00480eb030608dc1268251049e04e413a8249116614bc175834d087612ba124cc2b182a320c028824884eb15e42bb801b05aa1c6c556807d017e0f341e482eb203a15fc0528c2b00a2320a09cc5790aee2ab42ba8aa90aae04e466c427384e2058403e815d000a3b647dd80b70b4e19e42f6801b194a32642bb857506020bf410c8af915fa14ac13c42718122058403e815d1db202dc2d4867b0bca17042ba827304ea09c465d42758122006c03e85770af20b5438d816f02da00240758183046e0934128824f1f3a30a46088c7f1fae014405f80a484e73eec2ba8ca104e30f3c7ea424981be029210ac249049a3bba0fec54f0a7905860ce8c6282bb057400281da82bb02440028caf02ba07f465583cb0036057c1a48cb102c2303c64b41fd800a329c0ce807d02ba02dc2d586750c1e16a433d8619012232bc00d815f0aee07f47dd8c9702c23dbc17541fd996632bc1bb83cd1515057600280911f3a32ba09bc435024d0246002815f0aca02441d983b707760ed43108bfb1d1e09c47f483bb076e0ed45fd83b3003615dc2ba8579196e3324044838f1fb231c418882d519820d7c54740d98aee15d479f4091800a03647a783df000a03642ab80910036057c2bb857902ba04dc0fe8fbb04e608542a6823315562ea416a844d095d085606c81fd1f7601f400d809107be00142ab815d04e6067405b85a90cf618642f285c10b4e19e42cc815b0aee15e410a41fd826e05741ef800501b2155c048801b02be15dc0fe8275033a066c1ce8c1a84eb03640ae83df000a155c048801b00fa15d42bc827518de3224139854d0742083c04384dd1dde3bcc1268faa84eb036403e80b70b4e19e42f6815d07be00142ab8091003615dc2bc830f0a9a08cc5de8aab05ce09e4107827519250c3e06c807d016e169c33c8599003602441ef80050aae05740fe805d026e3254107833500d60d7c663830f06a210ec2288feb18810cd600183ec826f05741ef800501b2155c048801b026e3eec139819d066909ce2bb857518de32dc64c854d1d4209ca19ac07d016e16a433d86190bca17042d386790b323eec1ef800501b2155c048801b02b615dc2bc83f307ae2ea463b821597f632947e3836f066a08521f9c5770af2333c64e854d05aa2aaa09bc15d07be001406c85570122006c0fe83d7183615d42bb801b012203641ef80050aae05740fe8ea1018601f42bc813718de322465c854d041e2ee47778507049a091c64c41378036024406c83df000a155c0fe83d7018615d42bc8137049606cc1f68c950466324a1f6c07d016e16ac33a85d7041e07da09bc07d016e16a433d86190bca17041ef800501b2155c048801b02b615dc2bc8ba904662fec6528fc706de04dc19acaab07ca0dc2119c5770a9a15fc5de41fd8ac2333c27983a082bb0f7c00280d90aae024400d85770aea329c6558cb303fa08cc1a48cb10afe057419a434982be15dc6004335833a01f405b85af0c8a199c2d686650c86006c2bf849d0a6e0fa454b4233800a021c7918c870466067400d807d0aee15d42bc83d7049631d465881b3041615fc779815d977614a45de40d98122001403e815b02ba036419a8fd7057a0f6c1ec8f351e8a30e219ac00501b209c403e83db07b23234666820f033e3e1405b8f1f19390576048801b0aee15d42bc815d1f763f5c1ea83d918e50576048815d02be15dc19a8349033a066c60d8cb7073b114c61a43498122057419a8349186e32da1a4c09102ba006c03e80b70b5219ec2e085e506920b540b780091fb50d26002807d0122057405b85ab0cea175c19a8575186e319219ac00500fa15d42bc80c307b60f6460d8c8d041e02dc2d586750bae0cd426e853f0a8e3bbc12682471dea327219acc8d1ea62f6a0aec00501b332ac1ec8c3681230f7c002801b0aee15842ba833d066a155c04880d118de13cc1d082e9190e137c7b28bb28123) (ReplayFast.packedGroup 6 0x7cc0ae827902d615dc2bc808502be060407881f3067a3d44124801b193e30ec613807f006a052405b85a70cf21664034835d1fa60cd4255401b8aee15e4042815f0302039c0f9800502fa020411b80b70b5619d42db801b095e10ec0f581348037020405b85a70cf21664002817d03e615dc2bc808502be060407883cd003609762838c6e849305ac2bb8579010a057c0c080f101ce07cc19e8f51000a05f412e8081016e16ac33a85b7046e09242838ee51dd230aa124cc1d0492328a11bc2371881097664f8c3b184e334c03f8149087e0bb2123c2eb036b00146214139810e00142ba8579049606cc77981f900ca3cc41ae8334801b00347eb8095001a04e4123808503e6057c0ae85770af2060407881b4834b30e40d28c24836b15d42a284eb1eaa32340c48c39036a3092123c005186e314209cc00d1fae0bac09c41b5841e06960a48f0083130684617415d81aa318209cc00d000a15d46298fd5012a00146258005188e083c186800502fa15dc2ba85411f26153c62a835d20160dac48f400d812a3e9c006401b84e630746188ca1006a40aa006c00507b601941e7827307b20ecc05f80c31896314c62a8c510102006c006839107260e5c26e8c4f17fa013c054824d05fa09da04ac00502fa057c2bb85750af202540ae8c4d0dd631bc0428181031200ac0788c21029204e403f850719723a841c78cb707660f241e98273197632f41ae81a31dd904e609c815d812a057c2bd85770aea05740da8fbb04ea06940b583df01120e2c1c78fe111f906d60ae800502be15dc2ba8579069206d40448ea1071e31440158180836b0d2404a815d02be09d4002817d02be15d42bc8c5118b2311c629816b00ba02041e080871f7209741238283181a31145fe80cb00ca315c0da820b019e09f42bf8ef30a5225ba1a4c09502ba00140af85770aea0d24257843b06d20d94044838b071e0e44015830906223b546278c590cfe00e41ad83c5069a182c33c8609065a001428a817c86d305742bb815f069212bc21d809504ea0cf47a8800518b2311c629816b09be0c347dc834d188a18440da820b0c8a176c0fc4349812a158419e84f302ba00140af85770aea01941a4836501120e3c015830906223b546278c5918ae19fc1ad83c50afe0d1c3c6860f0cea16ac05b80cf04e63bec5fe4349812a05740af834904ea158419e84f3000a057c62a8c59188e315c0b580e50afe137c043878b01950d2604a800500ca05740af827501ae0cf47a8800518b2311c62984df001909d62bd85770af209d20b5c005203d05760b5815d012a3eec7d381a5800a05f40af8c5518b216447cb415d800a05ac19a8065018602540be815f0aee15d42bc81a50a0a0d240f981810052039c078824b072a141c0ae8ea10b22332a0aec15d04e60f2c664434998aa0f2c6284335818600140be815f0aee15d42bc83cd18f60f4c62a8cd10302141c014824b1941069604a8561067a13cc0b5800502be158c0d2859119b231546488cd709be07cc2bf8c3d08aa10fc5d041a5800a019404a8565034a0c3e0f982c6834b0ecc061800502fa15d42bc8c59188e314c7cb80811f7209741258c4517fa06cc0678c7c82d700140d2816b00ca0254187416b818600140be815f1dc230341e9816b0a0e3322187c0d70766030c0af85770aea15e418781f3030200a407380f1049605741b28ea11f0e30e4612807f02923cf20aec3b3000a05f40ae807f016e16ac33a85b7066a141c61d8f7b184d0cd66208f7b185505761d980c300be057404080b71e723df2187c0d70766030c002817d0aee15d42bc8c5118b23a847cb8c531f7209741238081188a2ff412680b7006e0e5c7b18092834b02547d381a485d707cc7d742798342310461d82378a0e30c20d2c00502fa31640d28fbb0a0631220d2c00518b20d7419e80d7076605f42bb856109e6311c26f81a51f2e0f4c62b816f06d106960028fb904ba31145fe820b0b1505be0028c59188e137c19e856109e6035c1ef83b300ca0f7462b857f0f1a02dc2d385ab0cf219d430f860f12010256002815f0af615dc2bc816d04e602546268cbb010a3c1c0c0801d01e2069400286eb189a15dc2bc808502be06040788c21029206241d983d507b60f6465c8cbd196e0c340b740958aea3f0c0b68273000a057c2bb857901860ecc1ea83db00ca09e404a8c550a0233440f98181010208dc61e4279800a0f6c03283d90766030c0b6827302be15dc2bc816b18a201fc0f98181016e30e407380f10b56309433a814913c1092621f8ee8812b00141ed806507aa0ecc061816d04e6057c2bb8579012a05746298cd300fe092204ac00507b601941d9816d04e615d404a800c84eb02147838181003a03c40d2c1a5019509ce06b8c6a84e310fc7748c28849307cc0c08c3b046f039c80341a581ba065a0b7c35d087e01a41a28f0d0b3105b61e78ab8827300140af85770aea15e46268c99010a04e20b5c00502be15dc2ba857918a204e464e415d800a057c2bb85750af2314c64f81399e960602032c1a1034a30fc0f98c56803702041ae8575001a02dc26e85a70a7e19e42a38fb0801b02042ca9008800b057c00280cd01aa035c006801b1ffa32bc0418f4f079e2a5200dc00d000a035c06780b30162033400d807d02be22d46358c6917fe020c12e8f030196))) (q (q (ReplayFast.packedGroup 6 0x1712032c56500ca01c205bc49713a501c600385650af23c0c16181ad05f2006c07080b7010e3bfc4cb827b002e01c205bc01b01c215e40038565058606b417c8f030af615842ba80d9032602dc62181391e9a0bbc2798c6f02920a1c0068f8b0d8601ac1d6815c829315dc2ba814902be15d40b188b9116222da0afc5750af2168a0aecc430af6064c07085770aea00347c588a31172225c45888b7050214944354139845e04e20a4cbbb05d214b45d94139988615ec0c980e11e0615dc2ba800d1f163c9c45140d98aca0b0c7818139000e06b407080430af23c6c17c40b7816e0bbc06c40b7988615ec0038193003603842bc8565058606b417c8f030aee15d405b80c318da317c23485070d8231bc7c58541050e003205bc0071582006c0708565058606b4781808101960ecc6368c5f17fe11a42838c6f02da0f640b08c6b18ce02dc1cb830d0b620dc4302861c826b011c751400d808a003204ac6790b7d001e7d3800680eb015c03a4077808e3a12003cc4318c6001c634405f837a07ba003ced90036089c76c801b1f76001c62f82d500be057c02d80750aee02f405f84af0956117403b405f8af615dc2ba8579008a010c7ae80491f160ebc43e887f06d621ea003ced9000e006c7dd805b1fae02fc1ed81490086089c03a400798c631a40b38ed90036001c60b80b301c2088c02d816b0a8e31bc28383670cf6198c29984dd00bd001e76c801b000e15540b5405f826a0812003ced91f763cb40038167003603840ce805b012a05ac0ae816507ae017c277801906a505967a880b682bb0b54070822300b616a42d6867b0cca179430181650516093411d8c79036606dc102815d008e141c6414165833a0bec7f8409584463eec02d8ca519420f040b28c9d012a13bc102416581c2088c2bb830d016e169c2d586790cea187c307816b0a8e2cc47dd805b06b205920b5c0e104460c0c147416785de001a0b2ced71935058663580d317fd001e0038c6280e30554038400798d23b647dd800702bf31b42348456800f3b6400d80e104460c0c003415d89ee01d20a4c26718be0b546308f270aee15e44c7825117fd04e606d8f08826b005c03a409581c2007c00b805e81230394048406b81ca0f3406540699f82024a02fc22f00e9006e0028be6801b054403840078aa20a3a002c15f000e006c00682bd000a017c7bb806907a609d2002c00702be15e417c8307036a00340af8fbb04ea001403483db18dd0016002817d171a317a034c1f3003630bc0d18c6c8037001c04a800d00d2006c0684069812a04d4006806b02be02540038135001a164415e8fbb0aea15dc750800518a23cb46168c5509e205341ae80b70b4e16ac33c86750b3216dc7a08068826b057c55e4095800a05f40068fbb012a09cc634815d02da036612e8c5e812b001c006815f0af20be40da830700d715dc2bc808502be06040738007057a3eec13a81eb18be0ecc03f80b70bde30ba032c1f30585017e0ed8006801b00142b280650585001e6318095000a0034003805b1f76006c02f818900cb07cc621405f8aea15dc750808906ca00140af85790ac6017c5fd80d918a23e1c06a81f3030201fc015838f071a0ecc1e483d3072202dc665855702c211542d3854d046615fc33c8ba50c3e124c1f8405f8aea15dc750808902be15e42b1806500be3c1c0c0815d0056039c078838f071a0ecc1e483d307221154035813502723f9c05b41398b4e16ac33c86750c3e16dc09c8c3d04e2335a09cc35d0a9a0fba09acca5188230ac66c807f006a05247d2406b830600140be8cb11866059460f8c97196632bc2bf8a8d006a052403f835d046a30644ed80a3180d017e002815f0aee312c6168f2d18b203541e280b70b4e16ac2d786790cea191430f860f0cce017c55d83090622313c1ad8345087610fc2578c5680cb00140af81f318963cb462c80d5078a02dc2d385ab0b5e19e433a86450b32187c307866700be2aec01583090622313c01c835b1fc9017e0028c59078a312c06a83c907a631542ab8c5702ce08ca00dc3d51fad001e2bb800d000a057c003806507a612bc2278188800f02542ba8577001a3a840448365000a057c2bc800701b2314464680d503e6060410780f10349001e04a800d0aca0c3c00d8365000a31646258c470cfe0f1406a820f1e86017c55d8311189e0d6c3098f31000e07e202fc00518b20f141b2867f188e15d42bb8ea10ac213cc1e483d3027231540b78766803715d42bb8ea1000a057c1ea8fd9157600ac1888ed5189e312c6288c471e5a312401c835b01aa083c03585990cf2169c2e980b71ea60edc26e81fd18a90036002817d001a08547dd816b03e609e400682151f7605ac2bb8579010a057c0c080f101ce02540ae81f30036017c6648c3b184e327c0a4807f0bde02dc1d98ee71802334a02fc00d042a3eec0b585770af202140af818101e2039c015809502ba07cc00d808100be02dc1d98f51077e0f046008cda80bf00140be8fbb046e017c2d586750b6e04d42838f7c826b16ac33a85b700b630ac6678149026a10ec2778354842b003404a801b05d600140af8c5902d6312c6298c51188e02041e08215034201947a68c2c842b083c06a8087000a05f42ba8579016e16ac33a85d717b207dc29481b30429006e0068095000a05f41238fbb02d6) (ReplayFast.packedGroup 6 0x3fcc033806f1ea60ecc01c834109ba39042548e46824b093413081b71c79025600281c0807b382406a80951be604e401e8d1281c7121c2be403d81c605a401e8252801b08a4023800d031e11dc42b403d811606ec0c18161008a03bc0068151040e08a40928e03054600f412a871d0b9e07620b4c16904a7023c03b8e0282d70fc46e74169811605846e1804504a5038e0718d7d02d2015c0d6808301960ecc0b5819f1c423a4c1eb8e231c32137c7b48f53049a17741a685330a8e08bc146416b80ae06b4041814881c7038c0b5820900ee3602071c0e302d331a423a82091c05038e041815f00ae01fc1f881491e4206c46f280c9078e0f0c1dc8de71bba114c2a980e3080612141f9414981960ecc0a4415f8336370a0a4c1bb00fe3be204ac0d5012a04e60708d12812b02546f940e7891a0ea204ace090376035404a80e70272057c6a04139811e04e403b8e3c8273023c0dd83a10b86370c6d08151026a380a073c08b0376060c0b08d131c1e011416a823d0bce3cec1bb81491b86039c0a8800d026a04941038e03054600f412a81d8812b02546898e091c1e06ec16a81390b8608f407585e71efe370c0b48da084a70fc40cec20700e9025606a8e09037601fc00480951a8233a416a8083047a179c7b38f3b1f7e05241d98d0300b2032c0d78d5307720f1c6a88d550aa60fe204ac1bb033a02520b4c169001906760c18f61049a010c03a81bb0472179c7bf8169840e3bd204acd8702c20b54022823d0bce3cec0a482531ad500260ce8e0e800712242be4001801216640338001000604e2004c2d5012a178c0b48009047905a616a819d02d111de13a856903860ac40f840a7814e15f2035c1b100d511d602180e108e73dac1308e75015111760d88e9288af049c09780f3055d0fe62a18541068b133413a410f86160d1201dc03b021d0efe0198136874b06b402c8f9081ab0354706410f84aa0efa020c0410552043a189c3130671035606a8e0a87470f6c2a1434b857215b216bcf570695094e0a8807283ef06b406540d581aa37ca0e0c04b014a05b60c6857c811f0954047415d85260b5a09bc71f00cd029e06f818d074a029a06dc1c103dd0356704820d1c1206ec0ae80db01aa04dc6be8251006608e42f3859b02ca019a09bc0db01aa38240ae813702cb01fc0a78da1028e05346e181ad01de05147e484511c423bd470c819f1dee0fe209bc0db01aa38240ae816d1c0605941f88dc304a6054c077804d1dea3bdc2ce806703ee00e404d81371c25094e1f88dc301de05b470180d502a606b402c804d010600140dd814505723bd42ea8ef71ece167411c806700de093401c80a91c260e8c1898e1f005e0d740e084491c3107de03380391c2610d419d407182d201c411e416581b638240dd8da102ca16642f18253047105b606a824f036d036e70481bb03ee036c0a3816d1a250fbe0a383ee83fb07f4701445387e2378a06dce090376036c0fbcd7d04a207da0b5c3f11ad5036e704816b0096344c06d844d80e6054420a416b9c12344c02180db02d606ec12681f78472179c7bf81f6882b0fc46e143f9878627f21f9cc3b0af90fc677a85b901d90fbe021807287db0da419e43c181b601d218ac3a3015106de0db803704724034033408f807a06dc0478fa9047105ae7b0816b01510c4e18a83130ad90efe0db82a9047207641bb85e682bf095c0af43a1830a0e821dec36b09650ed60238072874303ac09c4347847a0b5470741fb83f63d5c1a3406980f601a21cfc0531d190e760228072872b046c73e409180ba02421c7c07b20510e360028f9886e7001473d416980fa05a2049c07b012508e603f8238811f01ec047408181020dca11ec07f0479003602c800c871719dc32e43898cee18da1c3c67d0b91003e33a800e86ef19d42e843758cf23f7a176c67905d90dc633c866086df181c2fb436d8c0e17321b5c64f0c990da6327863a86cf193c31743578cd6197a1aac66b0c2d0d4e3358654861f1a0418743518d0219621a6c6050cd10bf632282fc869319142fe42ef8cf60bba19ec6730abd0cd6338855e861f19b42af42fd8ca2132a007c58f001d0bbe2c6800e85db162400740ed81da3c5a175c0db00863c4a071c0e31cf10ba60448388815b020c05640a9810602a2170c08907190b7e2ba850a840b016c102424b810e092a121c0870485091604382448507021c73942798af20b8213bc57708e909d62ba850e84e715dc23b42718aee11e212ec57708e5092602e835280f3015c03c40a78106029a052c083014902ae04180aa828b01640a242478aea143211dc5750a2108de2ba8508846715e416f4227810a10520bdc08502f505e6042817882ff02140bf422380ba0d5210ac05d06ad083e02e835080cb0d940324201862e3a5a0fec0e31d0507e60028bf883e700145fb41eb800a2fd20edc00517e506d60028bf0836700145f741a5800a2fb20d1c00517d506260028be8830300145f1417d800a2f820b7c00517c905b602180db00e505ae246819082cf134c017416581aa3dd2073c0e701de04e40b0cd7d030a36820afc07f05aa08f42f586450b4a04e4000808e827301fc0ce82d5027205a20aece0f1c1a38247058df3037601fc16a823d0bce19d42eb8f18829306747cf413980e208f206cc4ab095a105c23c40718402)) (q (ReplayFast.packedGroup 6 0x16c36886d50dc61b9c1948e171c0e137c70845398a7214f436682cb0d8d14f616782cd0e0514e634a868f05921a6229bc05900ae34540a68dc48a6b1acc28d86aa8a631b641a186d08a233adc200450d8042004419c80570a1a14443ab877b0dce0ca410682111a6d144602b851109be0d0c36c820d042234fa288c50f0db21b54371840b06523b241b083550c71143e02e8057041a084469c450d80ba015c368873d041a084469f84df1a71142e3a085098a361cda1f6c57307da3b22282c40b1d9212cc281c6330c8d10de368872105921c12124c0c7017610da03cc22f00f1068674c8248826702fc2a240e9834203a40a5813280c311fc1bd80608a03145c28a8b6089e3064c03580f11da5132e5b28521179d0b660ad82d8896312c4265879b0212226a265c10502162072258c7e110ea041c52244a98d161a8408586948947128c35c81090d79128e08381050e0d127602c81450046032a241c05b040a009406544798af215f223bc487097d11d60c98191009602a2239c383075d11be24a846a88a7028c13343458112021c1a2444d889a35b41c98d68889b0e5c1cc8dda886f153c20243d7890a0f5a1f7c0890106009c00983ee882b0cf41b3842687f312341d643f3866e10e21f7c339075d0f46041808507a10f661ec81d103ae1b921ecc6c903a61c421ebc08901060fdc1d643d1890e064a1e1c089010a11f41e143cb87960f4434b810b0d450f4608381050e110f2e34686bb02121afa1b7c36f0c610f1e0418087010a35bc6fa82511bed0f0e2088270877f020c043828104cd0ee61dc851b0a2a1e3a1dcc77f0a261e0a1a4c3490b3901de03b8306874b125423643a18112021420b8270873b0714102421d837a08741024387927624ac193891a86ef15642ad84408397072c0e6856c869b15bc2c1434784b606fc121434180560ccc2098126867f0e5c1c98d5c867701440954333899e15b218dc0bf0a810c6605f8205002e01d20cec3d103390c5e06e80a8862b0bc414e8232860b1234051819685df39b42c042d79f4607f216ac40b085107f620581fc850f102c24b82579d8210a2129c497047b3ed411cc4b504530dac34441fd9f6a10a4315868483ef120c2be412f81e205e2094c12f002a04a20ecc3870c9107067d18fb4837718fc32484b4836f15dc0cfc4810af9067618b824883070ccc00c833a82db125425a416b852e0b8a0b4c40b0c52109a0b3c5770af905962ba857c827f04fc22a4161852a04fc160415f847e0b8a0a8c47f070609720a4c629092e04e632484b2826f103409acebf0c810496143830681ff078c00440eb87be12ca06ac281060d03361408304816b17fc2e340b3847e0b7a058c23f046502be13d8300814f123475480cb012b020c0c9409388fe09c2048c62315360c44744408f9ee21832037c4cd046d01ae243819680c7344c0678d7c80c3128c20b825c8093069c07b8178807b11bc113403b81c2012401e403381a600fc1cd8092801f05e478280ff04b900067058001028e382400780cd016600ec030806301ae033c6f98e1f1afa020c035814d0066370c70780ef074a02540d68e230796051470c843b09be0b5c77a403b801e000406a803b1a26003c0668001028e0e7201dc1471a2604d4066814700f201cc103804300763682007cdf3001e3824000806f1c12003c0198e0e80e313540b3406f84220592035c14f1b4100ce1088032801f003c6894035891615f2007c0d501c200040a3839d1be6051c09a80e107de05846be808f1c05003618d83190ad9001624283a88003382c6f98001001a033c6be8001001a035c002800f0096029c70f400f8002003470480d5001e084404180d7037602bc0668da11c3e03ac01a8415035a0e940488e231c32137c7a98f690baa0934177830b1c26013c18a400f8002003406b8e09037602bc05880d51c1e368470f82d501d600d411e80710bce060c2cd8f7f001e3dac1848e03041601b47a9833f09ba38641e58248801b37cc0008e0901aa00340358d1300de0114066844c80d70034689804b019a1134066819c801b01ac68980cd02c236840378415001a00ee6be803b1c0501be037820903f901be6be80d31c3d01ae6898043019a00f61178074806706ec16a8f1d047900060008e0a80630f641244009852a0aba000ce0901aa00f40008009006235cc108803280cf03947fb4033806606ec03385990bc6095c11c403184220024002871d0b323fcc0338df9006a3dac0b68d968013084400483bf1af9002600480dd0106067c05a819902be388402c80951d2601ac1eb8e231c3e386426f835d1e623d4a004c211001206ec0378239049a1c7c0028067024a00c401c8033006a36246af822b03de00b419c84370af904967f9806700663602004c2110e3e002204ac05903ed00261088ff301ba0014033803108e6020c0b58059035a0522000cdf3007a382403f80d5000203740728009012a361c72d803304220fc409b80671baa36d42cc80ef02a63f241ba83b91cb9025600481bb05aa08f4108806e800300f470482110012382401e81bb00020d1c037c07f0bce3d9c2cd8f7f1f7e019c0378f53076600e4019834109ba36242548d8a80030354704803d0002049409b80951b6904de01a8136800306ec03f82d5000208f40c185e71ece3dac2cd8f7f1f7e) (ReplayFast.packedGroup 6 0xfdc25f45f186ce195a2f7c2c10abb069c07b817a88df15742144137826e11ba2f6c56f0a5a16022f5c27b060d179e5c2852d16fd17962bc829d0ad914ae295852f170111be206846e8bc7109c22083590965177620d856c8bb711bc75984268baf042c08487968bab2c2416489648a5314a45c145d3868613822e8c2e71541173e1948ea68b9b083c279459b8216166c16a45c98a262dea1a6c52d0699171e28d8a6c8b8b096c17f45c38a2a2b922e0c4b903b2061a0e2c1c5049516fe28985151159059e23f81668b7b144c28a8bc28b73144c28a8b7a8b2b1654539851314e9165628d851514fd13c624384f08b1b15bc2c6447388fe11ca0bac48102e910de0d5859487df123421b438f890a0fba067c0cf071d169e2bb857902fe00ac2ba8f0501922a6c0d48006878313a42d3404380860f0201ec1ab007905d60ba82728b6f15ac16140df81be02aa0d8c1b10955140628085b70a3a146c5af45b78a022f4c2908b668a03144c28045b185c6096c75245af94562c6c08588908b5b042c0fe43bb86560ca448c41bf837e07ba069c41104ed01a606983bb00d116ae268802e848b071412245a98b5216ac42e81d510cd16ae0e881d310e916a6424885503ae212a2d3c5610ace08942d2c1c70409168e02780a480f3038403c45a1891a065a2c7c0590b1e0d6c1ae8dda8b3f122421c459d881a109a2cdc6290c9212e22cac47102f512f625e857c8b2711fc1d645919a1e34541ac8d108b1f016402b8cff06b234122c6c52d09c115fe76e81a483d710d429e406580ca07aa2afcd51073233aa1bbc37709c11566708835d1c2914e6712835d1c3914c66f881851af514261c18236886f028c1d84349825a0562036cced19ba061468440398072142421b806d09f60d242a085310b1e0b2c38a83e90e1914c622f846300da13e421b805b00b20b0c2af82910a621d443ae87710eea102c2ac453188be118c01c843700da13ec27c83e90eb21e043c487630a62164419484c30cae14d615484da86931c9c1f4872e80db10dc284803900ba0084008801f0a7214d4231845f069215fc39387230e4a0fa42a0872f09ea0ce439481f100da1cb419483431c7d15fe28485350592157e22f8463086e00e402d80590a820b0c38687070e160a441f4840b0e2a13d438787130ab3130c1f64539828e14d62a08538869310dc01c868f0dbe1b5422f83490dc61b6437383290816157c76444378a82142421b850b89f6142a298c05900ae0d9c16a810102b1142629a803900ba015c284845908c61aa434d83e30a621a7c24484f50a9a1562284c57f003a004428485410255142629a857f020200e428485930042004419c80c7018a017402b845f0b1a13d43a087590f020f8c194874b036a15f423f84a71a920d74730458d88be15fc08085950e6e1dec3af858d0ea5165628485950e82035429186f68b2b15fc22f81010072142401080110672017402b801f0b2a1d5c3a78759068613ec06a86d503de1be40e98e3f06be34822cac591065210b4313863301aa165429186fb0b33102c76445958a461bfa2c9c6a90e6a1d443b8877708be0ca427a875d0eea102c7648eaf0855142601c85090a361dc2284c3e90a1116463c487630b1b102c7648eaf05a915fe02c80570afe056429a80390b1e1a3c108858c8b1f13ec298869a8b1b00e402e805b0042004434d835d06be0ce4726457f8a6a016402b857f02b21a6a2bfc5350072017402d8057004200442bf86a10a6213ec27a868f0d5e0ce435583291a8634a410684df1a6e15446a5457f88be15fc06380c500ae008400884ad067235222bfc039018e031402e805706b212b46a645358a8214d42bf458980ba16242c5c35d06be36da2c4c05d00ae160e67a835919e515fe00e8147002204ac288453580b2016c16282e50072031c0628459095a14d439a8733047a1d0a29ac53500b2015c1ae83591a0e35240a5843519f115660ed857c869313e427a83488a7b008400883388a6b017402c80571a9a05346f045318d520fa435943498da20fa4377406d8e060754394403980720d24036451180b2143402b850f99f6052c676450d829e05346c94349818e03141a484aa895315dc06380bb0a210d262bb80c70176144429b4249886615f2036c24900ae07e401c80c70176156402c805700d9092601c814708ce016402e845500b6159c1a480c7017614dc124840509e613ec29e821100ae345a1a4c05b00b2015c697814d1ba101b66f4814d1aad00e601c805b00b201b422f86a90d6a15bc25986471cda161417282c480db00e406380c500ba016c02b84ad00da13ec1a48e551a5e394c2aa8e4b043214c21a4c039018a031c256806d09f613741a482490aaa12a4287850d08c61a3a254c4dd0a9a118c286434980ba015c6ab8e67042214c2036c4dd018e02ec02e805b080a150c72a8e6709be39a201cc0390d5e13d429a4039818e031405d805d00b6016402b80210022118c22f84ad095210146ab8e551cce084416282c3053a0ce417c8e6305f600e41ad82d3069201b2254c0210022007c27d84f50dce1cf43ab877b0672150419481f10e26075472242ef85de191a1dec585077a1a22251c4a30951157e75784268ab3000c200455388fa15f22a6c6af0d360d0c352454180b6016414a82c28a7b0084008833900ba))))) (q (q (q (ReplayFast.packedGroup 6 0x27623d0c52311791e4629087d68f1f053c10b82a90f4119864728a6703a625f20e8c66113ce07444ac478d8a362082381c51b0a3a2d42357c6af0e0620e23c5c4cd05bd1e2611f824103dd122624481648f0309f4135477b89e60adc2b647798a3620da0bac38302e908d64d48b0d046a2a223bbc19b19f51dd62bb85528d8f15c436385848ee33a9c2058eb0896f3ae475d84b68873122c21c400587ee00122e8caf30ba22e923b7cdef030a35e23b1c1a905ba003a3aec1cb04851d6e28f851b136d1d4e05e80c908051d460be857c8e8706ac0bc42ff857a0bfa39ac07f00fa35c20d3c0e1060d03de07b81a68e5f07b402f8719852a014415847158706024a386c49309691c2e14d802f02220ac2379c10708591b6614a87530e5d1a1e0908ec68b1f0bd417f44a986ae1a1a0e6cefd0486073411b40d388fa034a0cfc6290c2904b60108039087e1bcc0cf80390d520084385812d0b1e0b3436c84a909f61c343b1412d9e060074008812c833f14440cf46f3833e008401c86a9092e1c6421f82cd0de613ec25487910e1b0fa429b419f80720cd43868f03003a0044354812d88c6067c096470d866a016402b8158866b00842c78038818b016c19a85e501891b7e20584408d53008438a8497092a1d6a2c7c6b5092e1a9221fc733092e1d0a21ec10b08590cd602d805903d715a416140218072124421f86df00ba016c02c802109f60b0c3bb84f90ad60a443ba87710e6a1154261875d0ae60d0c21e833506ae16343bc402183d61aa421f86df018e02ec02e805900ae008400884fb0b1e1cd42028ddf1a020d7c6eb8463067107ae21f86df018e02ec02e805900ae13ec39a84050b1e377c680835f029e375c0f58d948b1f10fc36f84fb018e02ec202873509f21dd401080110b1e0d0c19c84590eb910fe01c8491040e017402d80590042004400f85410e1a07c43b882c303aa0b3439a856b0d521154231875d0ea20ce4194843e8edb02cc11f86548ed73b1c0f846f781461bda2ecc5790bb10d0601683408ed3078c157446d82c611b23b3c1e31d35172e20681070852172c7664765849609a22e2c31505e217123acc2df050613ca04ac085012905060a082c2827704ec161433b832e064c078833a8eaf014c09544018176031c2004753837a3b3a199c29506651d0624885848aff360471b82511c6112b60448740836706cc003857f03110f361e684ac851702e414546018afa18040c940d981b209ca0d3c1a702891d3e0d48ed28e973c0c0c98197010a17640788f8d00a6001c3a0c311005d15fe2ba8efd0afd176601680290aee3b4c2ec80c91576001a39ec56b05611cde16182bf035a0512257c0bd095d1cbe1028ece8ce719cc138472d852a0afa394c2950ad91c9e69d8e5706b639620c8c1910ad91c9616180fb81f615b2391c0bd05f11c8612182748e3f044c017429b85320a6c0174191853e064238ec44b0ad91c6e4f689e50926276a0c8c2a1005d05c60b881908e2b1de43b684930ec9106e20d82a10ad91c4e207849b1d910fe605183f88e1f12544714707859623ba357c6af105a126c41247039066124c41546ff892e12544a240f381e603d42b646fb85420afa37cc2c9059a200a37bc48d075d1bbe2ba8e7486f30b9c1a640c580b2031417c82c481233a4404883791d291bae206840b171d1b9e20589448dc710342058aea895f02fc25746d58a4625da2d5c56d099f133c2d544d189a200ba366c52312f91b1e7d084428d87148c4bd46c188320cca35fc523134918de29186371355178e29185e28ba7075c2e946bd86560ca458c46bb859225622d0c571081e126c7948584814302842d0465d83aa197211cc2390b09174e2e989868d73014402f46638cc6144c28c851513e50bbe17784b48d67125424b8b8e816f125405b46af892a125c41146a195ee0b2c417469f96160b2c420469985961e7a34bc5fd0c391a2e0e987a08d030b2c41f467f805a108233ecae112760b3c40e467b959a202c1678922809706440c9804b0255188e05f84ac87a70f4c3114679883215b21e4c3c90c4505260a48ea68cef125c2f646098ade2c9a196c3251d4d0bb61768609065919d6206846c874b10341d2467387a612b2338c145058919b61f383e9144119ae3348a650926296a334c497092a293a333c0dd0519065604280830329176e20685da887f38fc21f8dcc8ccb0bc418146638cc6147c28d89f08cc72f4c29189fa8c171254305466183ae075446544d189a215b2308c04b01ba0292171c29d0c2203c4171465f83aa233a32ec1d71191196624d8b928cab15a4119465183ae075445f464f821210a2326c329084d18de28a86368c8b148c4c14611853a0b8c308817a8c33186432b45d383aa2352122c29d062a0bc412282be8b03125c2c044c5898a14bc2e945e38a2a27321b4c36b06d20d9c2b8840b092e178a237c46f0555190e16687bc8c830b24466463b9d5a0c1a31bc519134d1886310862f9306148c53946218a2a14644bf461d8c3a1882315c29d05e209e2310c6210a4614844e0462193e214945af461f88f615f230ec5170a2a14644df461b879212fa30cc3670859185e53986138a4228ea308c29d0c1f0bdc119460d87921012305c4971715181e0158019025518165a3851b167d180e20c802e8bfb123423c45f7890a) (q (ReplayFast.packedGroup 6 0x83468e49f380b2015c451c8a31a1d1866261861909b5131e284856702a10bb626382ec911f27cc2928b608cc31d7413a435589860d520e8c1d10cc1223628d8a4a9117146c518466b8cd627dc52e488985ea0c0a10fc48f0af906f621e810b0555011e10f8047139a06f40ab876a8733363473283991cbd01f603e8f4682f70214737888102f501fe03f807d1bf5221e060816b05f1221614a82c09107103c56e424f8112113412748818aee15b420fc41f083a00ba226c31d06650eee22683bb1ad60e6c6f1484d88ca221c22f888508c6220c440884d111613d444683e914920524447484d88be22142318883110215cc1a18a57111a13ec4268889145e0ca4530c4c30c5a0d561a9835506ae136c1b1820b09c5295e232888708be2214231888311020d0c1f4819f14930ca44444a3b86d21a2433b4a2f9106117c44085cf11090ff61fe855694372f0c5cd849717ad1dde1a1882c8d0329d43408b08821f1ddc684408f847e099a019c10f011e00ca50bc0871d250b6e0d482db01f909467198d8304a238e2503c4c303aa136a4fbca6f0936294232cc659178924ce24a84931659245626488ef11d7074c0ea89869133041c3ce810b0fcd212e4258d5a8e9f11ec24f8272835b06b41818fb68b47063c0cb84810e9d0396072840486c30eb42d183a8833f3a9c0cf836090ef103c24983ec8ceb15bc24a858482db3aec0b641bb837619d240fc08304c5079628e851b16c507760ee81e5005d206e44c881b02161f723fdc51b14791f96497851b12651f8640e8515103d18be3a5851b0c2f18bc30b474b8e96245450e82cd10011d2e3a587b7059623b23a5c2c9059e1f9a3a0c741107e145442247418a36144c41e4735902a1c9628d881886df10b41b78a968c8b0b9c3a042ab86de0aaa317c62f11ce0b2c3d8462f859e0b243f04617942e1fec166890e816b061c05a858185ce27da0e5c5650ad6072a138c25d04e10dfe2b8858081270dfc04943b78af21d2a087c3b7021d184e2ba80e280f701ec39a4341804e0d022e9c2a10e49132615185d2836715e40d94171890205c2235cb211666125c59740e7896611ac1ef836501cd0ef624b83bc8503052c6e340cd8b2a13243f280cd14360b3c14044c988be295c51784f514f215cc1a18a57153229ac5408497096a192c1c486450882103c53042ed8986132417645a7850a0c1a066c595019a29ca140c4fb11d5033614082f101990a0627a8a79050215bc540428194f2184c5178a07153229ac1408a490652185c3f2845f14ae0d0c3b8849715010a0614085a70005185e14088770b4e172c75b8a60850318bc14086168c8b15dc53985211d6e28ea066c0cd0c892a7e0fa84e2953711940a24a998b2a185c54c83f7090a11dc2be85a790ee15e42bb85a71886281c0b18a609533116c27a8a5708c229242058a2f092229e476486350c52173c53944e189861382385c10b030d013e0c18339009e3a420fdc3c509be07ea127c70b02363b1a11bc543046d022e045824f1ac92a5e14982aa952b15e44c1c29d05e2260c3154a8f8b4a0b0a0eccecd03b21c32236c49b08d91b6636c8008951b3b1c004811b00bd2a2e46384fb13b12a2622f87f294ff0b9c7da4a6580e209d235ec6bd163e0c9c5a74a218326065c7c6857c86ef15cc319835106ed09760bc817f035609721cbcd47072e35121ddc44d1bb10e1e1dd8387125d181e02986070671022e045824f1b9209646e9400d801a083a4fec0170052049a1c3c38707760c9449149fb823e044c26749f180a60c4a4f6c25904a238ba1ddc3bb070d279602783128c0703d430144d1852a0ccc268417b81e205ea111c00d04450bbe24a82ee93c300b412149d3805200540f749cd808e3b8a134c23f04d11b0e3618a5e93830cc42cf47198e3200224dbc2951d9d041e4db8107021221e24dbc89d020a292a44cc873113204145204873820e042443949ab96ae14845d749a589262e924cecbab0d662ef24cbcdc7029a345a4c7c56b058113961a184e493070afc160830107821c7407b492b844a0c0248cc0610a85135611f8274848300bc26a824112030e0c13a453f83d2048c15941c78896071a1eac53f0a860f5413a48f986fa01ba464c57d0806121420248b984f2092a087c359021d072e0e5824a8e03032405e840481f7096c14640d781ae1c0207cc0f901f522de04c8196916b0abc76388b380a2049a458cb0514e20b2c41d48618f92217629288148f8314843e0444992860b9c47a4255889215b2127c85d04aa093c6b3485d9ac609446e547938f2622c4430810910b922c6082810712ed1e4e3e1879302161eea451c14d1b810cfe19f8dba912f225c6df83991ac1225e1cd83931abd04d6206813508d503f607e817890ff148c4ce460991b21944487450f8ae21822286c50d0a1d21f6232845f09490656090848b032921ee1a283b890d7020c043826890af051416040d98aee030c0608089010a0362425c25504a236a20c2cd751bd606146cc4839818603041e1846108b2129a419c1851aed20b62988d9e8e871d0c4168cdf049e338a416c25104aa3472415c089010e09d20b5c087010a05aa3a1cce11a360964698409380561074049874304b90a0605182811e2239d23c4ce9b1d7a01443c44825873a0f0416f480389e6080411b47bd8a46) (ReplayFast.packedGroup 6 0x2e405f827f095a017c0f7802d0636173207dcd2906b234aa034c99d02b2054c156806909da0b0a034c30703960a340f481e101f60bec0ac899d02a60ab40808f6b028e073c15185c505860bd416881a909d217ec2fc8f710b6a01a4076c16f01da0602034c1f5049a09b4232857d049e15b4204806911fa144c28a878280d3030c26884a5091e0e4403485df065e033c28988331b1e36442838d84865f086c01f40698c52145421485c8807f144c412401d931e043c45a832f003a0d6401f80691a9d056615882b902b126760e584fc8e8b08441aec74506be0d7472647458e8a39424c7cce519d60d646734457856a011422b48b59a66352c2838d4480ab014c02a82b4876b055c15a432f9ab235442838d348397072c33141f383e606d41ac81da82470ed4039812305690a6e21a832f053522067c789cd056920ce41988809167002414a82f51dbe0eb244ccec701e61d6a441c0e5060d22065ca8bcb09362672419c6b3134a2672412c51512c9204615782b100a23a2a0fecb29163a2d240fe8b368f7f17ac331478597922e8c5c281fd17bd04e622f83e90a3614045bc8b9902ce0b545d68629092604e23c0c8ad02c62eba3b3c087010602e4147826684d7146c589403b808600ec13547598a362b9a371c6e30eb10a6e14d82b08ca3258c28d896a88270fbc20983f88c13194430481d312e1041e44c810710411d8e1f48b58853715ac14d43fb88f60fea3afc3f71d11024e23f8092876f15ec1db475b852a22d2132c2251049078e77f875c83971da43b381e304f6072c132409d813a1e02193c329064e204214dc299066e270414d475991062b6a3a6c40f0cdd0136026831784c20c5a32cc5131799182e305865889470a5c2518ebc83cf366c4198dec83530b6c0d4812f0561077e39f81e703be1cca39fc2af056a047c14d4733853600e4158471f855e0ac4382c9d31165144614c85108da30a6c19b82b08d8f1674531427188f609c235ac29303791aae2b280e28d530c945b044bf92c61464466419781e6049a026c04d00a2065a250c569151d02f605e828c87f7128425f413d85ea04f21fac3fb07ea032a046c79b102a02343e446a785ce08e2352c02d0d3700640f74695802a02a2349c98f0b49196632c8ba6839b0734123468f8a2a234233fc65d11c5188e05e86228c57132447743978aee10442b64191872e06420b4c1690d0504f609e82c4857715ac15d8454868300641a043ad85860a540a280ef05610cde091867e84f30a7419b827887530ea44f283ac8bdf0a7417885ef0c5519fe08a802e8cab126c20782bf05860b9409886c682770a8409d41bb82c612540dd45d38ba61cda327c2e7092e08e2155c40b02160aac214463b852a3b1c251c395055d106620c84a28c3f148c46046038aee187a2d5c46b092a126c591455d8aea39c2163c53b019508ce14e8035046609e43ba839d0aba0b1a2c9c2cd0fdd162616782c90fa9157e16587a48a9b0b3c3ea4541859228aa29ec2891d690eee29187be850b0a14065439b823a3b1a11dc05904750e4e1dd814d003b00742af8393073633a229bc53711b5098e14782628a6f075c460451193fa0aca285c0dd015500460088a1682f700440bd44d18022220220fc011083d093e008824e83bb00440ee44cf8022180a256c011099d128e00885aa88bb00444fd443f8022134221cc0111e490646008819088270044256429b80220a6a200c0110c750d060088340814f004405343a380223ab21cac0110729032e00880ca805f004401743978022104a195c32b10090cde07b82c0866b145439f40df81be02ac06e85568663056c13942dd870609ca007c00f04e509062908ac4801b0a540064231881a0424155864e83ef148c4b9417780323a520bac4cd0eb103e607c812d8a36148c4dc40f98eb62d02063c51b15a10316014867e80bb0cbc198805c812f004438a817702a20e0c16e8a65048e11741fd80970b2502ee11f865509a9013e02784068133026416e871481330e0c4808247099a0e8a047c15102ea159c038c47f070624043b1827280bb004419b871502ee090202dc56d00b3004403840578132023a01cc011023e1c7a010c0ef0289007e07c8144803b0e5c67240118a8200e422d80391e0600740088465003e118401084bb025614f42c480e30945007e01c8465003e016c02b801d0022118409585110d2a1a9402c805d0d1e292467c82a91a49017601c8465003e031402e805b00ae08c427c827b0a9a1aac34981d71c91016601c84651e061ad424d861f0d4d008601c84650a15007e0108541145e00e422d80bb003e1cca01cc54100720164096402183ee031c21d8461004200e42008537087d07de21d86a9066a031c78181f6818f150421d86a9025a142c00f80bb9e06038a00fc53d00221aa400e812b1e06031c05d84a30b12007c21c88c88a171a6c38282cd0a161b423a2c35b1c9d1aa623280390042117c3548745092e1e1429081670e991d1622f846500721aa43af852102ce1d1229bc511086a27cc02e80570a6e0d641af8d1088033c0c001840080b3124402c458980ba015c2c48dbd1b760d6c67b4a49842e0844716401f8022007c0f8473d86b6386a21cc1250189016602e805b00b216dc22a412182421cf421c40c580b2016c2db80c4945f118422c812c93ef))) (q (q (ReplayFast.packedGroup 6 0x273a18ac315052a3b2c763800902260e0218acec706be0c541ae435f9d8e0e541af8466872b0a5408a811d062a1cda1afc46108ca0d7a1c9c79b10761ddc413438184421cda1bac3e50ec50dce27d816e86bf0d64004435d852a033a1acc29510223eca1a3c4fb01fe05ba19fc56709a60fca19ac76f1b3905ae5e1852116b505660b58158862b088400440dd814a037418a432f809a1a32192c32506522252195c51b0a4627e2156c48d012a0ab218ec31d0a36148c4cc431d9326147c55a40db9786147c4f3406980d2036a18dc31b0a3e148c584431b935a146c4d343178a42148c4de431582660ff2188c5210a46267a184c5910ab20d7c39e429980c20e0c11b4019886a00620cec19d006200b414c4045900e0cac405401980320112179c5230a3627aa12ec43704b901a6034851b0f910b8628d852310d90ae630683ae856b1da434b84d30cf10a8e151852b0bcd0ab60ef823b89a6278411d42a3971214a45c3429b8536148429189ba83cb07945eb429b939214945a6429989a61c8213bc52310b909d628d884680cb1cd428e8064829b1d0c0a6808a84db0ec430e4031806206740e6426189da0b7a12dc51f0a361f244c989c913ba172c433424f8486043a11dc38104e9072e339827682df05bc28f851d0a3626fa0b7c88f0a42148c4e140db80d21f3a03bc10f0cc501a628f8523107d007600e80770011007600d806901aa01a4763801d052a1c6400484fb01b501a600e816f0d0e3b2c14a8719047603fc189824f011202e406186f7119213f41a2825b00d20cd439d4069852a072c044808304c213a438e826d072601a43a4426d8d5a145435842618e8a164212dc6e50a2a1bb2127c295003a05bc11d80ff044e1b0427e423b8e320a5400e8ec7001208ec06dc0db00be159c126c71d058508ee775800881030204000422d81aa13f2115c08901061a741c98730844f1cfc0f081e90e65065e3548b7a82df00740cb856505620abc22f845913fa2044161822102de08120cbc01d08be11640048ec70e320a540cb4195868a0652072c0bf01c900fe01f8650832f065c40882c3044213a476f420b8416085c1088e2a841b01b410881e68417348c1048d2c83fb20fc1948820817f02fc1464123824601b20e5c4e704a906562ba84cd02490136416806d06b61dbc02641258bba106401741218b1636ec1ad8dbc8233160c67b40fb912e0cfc6dc404d9b3a0d6c6cf401d803a013403b82b4803b013400e8119023e3e3c2d38072809b0074092804d01f6048423381fd060e065413080dd04560a320cac01d009a123451083028243065414d8120809b00740e5820b060e121c15a804d00d5082e00e811f03960c0c183848703fa0c5c51041fd8d560aba0e5c01d01f60716343846683530ca40a44125803a03ec27a812511660c0a07dc11901f50566407880507ce2022091c1850416079a00ec01d08c6056409185a71101014e3a9805282d705ac41b83e51025069e05c828c8303015410687451a721c9c1ac8d3682ff1d140c0416b87c60fa440c4159803a3b1c219801b0af9007600e800880a7100c1e78439018608ea00eceeb003a220412d801d82b205fc2888053003a035418382af1d361544121816a82ff0564029801d01aa0c1c2a887051d7a0ac41a3816b8ad20b7a0acc01d00a605641578e9b0ad20a6418380d50aa2090c16f4159860e03ec06a855100a204440df80ec8273146c407405380a60022087c3d505bd014e029801d0f120c52076c2df048e022402c405380a600742ba84fd099a2262029c307068e00742ba80fb09fa0ab4266856d01da13341a28395063a09d200ec01d001101160298338803b3b1c00e8125008a0ab406a871e81f705641814045803a13ec02240db80a2036a022c045001101ee1d5861c808b03b406a801d80f60074022822d08ad01ee12d801c808b00740228077003901561ae80fa803b1efc00e805509f9018e41e8521102d01560b781a6803b015415a8101003a018c232830305ca07f2031c30305ca007423281010f0a146c09c8bc080ab018c02a801d09fa060c19c802d005607bc03d816702fe0a5419c831108ca0c4c621887d06e62a440fc4063803a1814031866281db3b1c14a872f019f054c161407b83d215e475e816b052e044418184a3095a15b418382f3083a089c2d8406389fa11940f481e1049a0a8c17d81471d8e0a541688153060617ec2fc82c30b8a0c1c0d486251ee216d427781c51ed603b47638111003a093c03183ab0a01018e03d83ff11060e441d98e990612020403180cf021e0dd2067c0cf1b120d6c6c540198056006409341a7852a0afc17a82950759011615a8045034e01d200ec1cb003a220412dc0770769080610c8217042238a20c0cd211a460d6468f40fb81f634b200ec01d001103ce2d5846b12662cea00ec01d060d01a628a8746803b072c4ce8069003a13b414a8180803b0c0c0b780f3003a080415882b90a1a144c4074201855a060640882c281e70a3438f80bf0ad20a6434d85cc803b119c00e82b10aca0ae4738850d0a262064032c521107d007612d81e9049a05bc7b582ad024e204401580f10672007410084e700ca03ca00ec46709e615842be84bd1ce211ec170801d0e8a00fa0b7c4e91d8e1d6c00d80f280d30c0c1838159023604444ce81cb00d2) (ReplayFast.packedGroup 6 0x2b42075c1390986135c2b783290a4203ac50e8a3d03fa298c0b6841e83fb105c1fd81511412124435340eb8aea0b2c27980c715b2192457d841707060a6423f81510ad2124407583a881b313ec02e845b01be03fc27c845908d6146c3c684c3101e211c3f3880103fa15bc279806900ca1a0c0638831082e03640a886450fd9031e20682a480bb13ec06f80ff00ba031c27c83cd08f6146c26184d70ade10ac52c840b14620d0c194856f0986108c2ba8521147a121420a8771033e0a4424d83df14c60e0c1d4442b859604245688af30652102c19e842a88f711ec1e6c46b0a36130c211880f03fa211c3f388290ade102c2908819090a105414984790fd9031e02e84fb09f2031a152c4150b3a0a94316835309b5031e06f80ff018e11ec28d84d7079a104653682cb16050f361e682cb15a209d457943cd9462296413ac32905b104e658782cb14f5031e23582750a36108c40781fd106e0b64414405d89f6037c07f805d08c20f3202ec4f909f615d407f841100ba04e424f888b0596031a24fc13901fe13ec24f84a10a362c0a24fc0ff01be13ec24f81390986129427b851b1066149c57d8af309c22872293c2cb14c6296438685038a061c4a27bc51b09af2a0c1658b14827303fc06f84fb093e129435781390ef2130c27d80df01fe09d426b851b0fce20a4270c34310ee0a4415282230caa088472444d78a3620c2250c2cb0b8d127e235847b88f6146c587447b8596146c53d446b8a36210a208c0df01fe0f363c6835f911a0b2c3ac405d81be13ec07f805d0a42128439282cb087d0176208801102a21c542b4862301ee3a1c160805d1d890cae27b887a85e711ec24f861b0e9d037e23284fb01bd04b60858a9681bf117c06f85eb08c603fc27c835f05e6146c195812d065211ac16c87bc82d305a41bf40df89f6037a1a8cea7055318a41514171853a02c206fc45f0a3613e40b880ff01be0ca45a28b2b167228c45a584c30ae6136421282a38c9214fa06fc2a309f2118c57380df16e90a8e23181710a360d74194812c82e3117c28d82a309f203fc0b88b95178e1384536417181fe118c15184d709f2149c29a84c30a2a11ac2b7817114622cac205835082e3130c16c8a5917460aa426d865706ce193421e842d08121bac4508101070605440b883cd07f10aa616c8ba30ade130c15282a9082a036437542d98ade0d0c24b8770855315bc26184f305520a9431a842d082a14f431384090dd62e8c2e88aa10bfe0b6438a446b89862a0c2358ba48a6b2e7c29a86290c9214fc5ee42dd88fe0b7229fc4970969149e22f851b01fe081c291837b06562a2c270c4c308d7102c2b983519d4e0cf6316836706a60cf2151c46309f20d7c28d8ae716ea117c06fcb8916de037c24b86470969037e5c08b890ade0d4473680df16de138453f8fb50a4e0a8c2358a9c867b136c152833c89af118c26b853e87c70f8c0a4453f82d6146c2908b1908c62d3c07f843f047e13e426584f30c6a14f422f8b528a7b102c24b8ec88a6b2e7c7538b808a1311f429a43d785260f5a008c1510a12240438a86230356004229ac411039514ae0eb868a8a530df40e645118a2a1ed2077c2c301de1cda283c0ff151913ce3298629084e10b42ad8534876315dc1d844e7924e0ca44a044d78a361af226ac29500460304443885681eb0a543ad881101ea0b0c16084ed09de13a43bd857901a21c8c14744d18aea1134037446f83e221aa157c295055e2044209cedf05850bc6089841284f30bc413c41f1804a004c0f8426b8a2a09aa212c6290be6194c26d846f054e10943374437810e207a0ffc029053e07fc39b43058986146c26540f18146123418280f10325045e16388f881e303c43ab40a1822e028221ac435086e3b4a203c523117d0fee28d85230e2e023c4c243d7898621da02ec41100ba101a06cc47f01b2023a1bdc51b0a462612027c383009d02ee1fb83fb07ae121429e855706c20dec1d1408f8706135405d8567011d128e28a80cc8943146c56c446b85ca1db20b5c51b02d50c9e21f846a808b0c9c02244758a4614844ba446b94ea147451c425d84120e1a119c293055500f601e825c833703fc440417b8ad605ea04cc5790465025e2ba8660811f025c04c808e80fb066c03e43bd8ae20ef222bc02501061d9221fc5210ff508fe290851b16d1043e2458164816708fc059860f058e043a20cc1d51309100e20c840284ef218413b87c0887310b42ce887310361e6220ec5670ac212821cbc41108fa10741cb44378d2a13c221ac48708e9034e0d780d2883f1b1c525441d81fa072a1edc3830a1211fc26a823707b603240074133895e17da06fcb8116de0d0c58f40ab815604cc06f44198a42148c4614403919a149449740b7816e1c6a02dc57500b50ff6041818e87e703fc36c43e593d214544f343d58a461a3a1dac2c302a63b1a1d8c41f087d098e04380830172098a1d7c025004e135a1d6c5bf11550e5626688028703044408d802e86b305ac28e8b58868f147428d8ad6862b147c28d88cc855b103437341df83be0ab215ac51b12810ab64b2851d125d0a5e29f82af03c21b420efc5210fc903fe1a3831506b2123404a81df01fe15e414b82b481ff0d641a384fb01fe0ab433140db85e6036a1acc31508be00241ac845906290d7e28d835d8a46)) (q (ReplayFast.packedGroup 6 0x257a10cc05d03310856019805d03320c6c1678068842300cc10885230427084c16782c90f75084e32189708423017420385230d3222f2105c20b04220b3c16487de8423285416687f884171ebc47282cb121907ee0fd82cf05921e520fdc797059a21c20e8c589038f164c505408b839e0024019805d0c12022c16582cf0f4104b64fe80b7840a03ba01bc2b907fd00ce02e803308be118c00e81ed025a00dc0db80b70a460c5c37783e4816f12942918521038e02dc6408e75030626c41948e448357198c377816e806f00cc096801d08c6117c02e81d1035613d448a852309b2071c01b82010a6d00de0ea80370dde11d20e3c5e30dde0a6a0d7c56f0ae22db2096c05d006606bc332801d08c6117c0e3812d0a4625f44ea8865138e08cc4c8412d89ea199402e801d03da118c22f852303f604b4437898713b6266c11989d083f726d442f8973136608cc4c4412d8a46007422f81fb065204b44bc82d9130104b619484f30c6a04b44c686b510c504b61b4853d0bea21a409689948403233c16c88c683f7148c00e846308be178c4e289cb053625dc4c58575033a125c1a184c3052639241f6887d0c46102423f838306c21d742a78246838f00740d8c51b0a460dec170831d139e08cc4ec41af803a118c22f81d1035613d40d785370c56148c26c88c7119e0b6446241ab835606620d7c1d111d6074c0ea81ad930225cc4bb827512f106ae0ea837a8333146c29188d280670074019417588ce006c01a414f83a223ac0e98213042e07544bd84951a79052e0a7814b19f9048606681d711a1035e28d87b6806700cc02e83d5032200cc28a85230f99032634982c480ff062407281c70409006627a807900ba07b422c8019006e062406482cd00fe062400f80d3035e19ac70240c980f2062422c8553094a1abc702403783aa188200cc07900ba07b400c81890a2200dc03fc2490a1900de02e807903da00640c4845909ea06b400f401988b215442aa84f500f2091477e808b006e14342198611003209b201bc01b048a012400f80d3019206640d7867f042a05d403f8d171c3a389471380370a720f1406b4045830601140904191859a128a0bac1d10cd61254264417380ba04a40f680b305fe1434291851b0f9d056607584e9072d05160c183871c6a27b46bf4123825206446ad884b04b236ca06ccda9043233ba019c05d03da15d44c1803309ea067406c86ef006a060c18385510aaa01e4132812301ca074c10481d500aa25ca091c05d0805036601984f50aea260c06c8459060e154413281cd021e0e8c1be8385043d043e17a8143058903ce71a82191a3d037e109821719e1036601984f50aea260c0ce805d03da119c183855100f2099406c875d05be05943ba8003083a10c4219850b0092037c09185a901c9037e25281ed01be03cc0c2810f10a6216c24a885081e712942d4882d03ce0cd4026830b03f603cc71340df83da1abc0458e04816702cc06f40338aea01740f680330dde0ffc05784cd028a11640ac830700f20c0c0ee817301ca060c1c38dfe82e7060c0f681d102e6228c1c386bd041607543364159815e13bc2ba898309da05d20a2c575006600d423340e59bfa084468540df840227dc68c40b38426082410b8d26811714ac0d540338aea02bc2668145011602bc2ba84cd016600cc0a284590252260c02e80bd02f201e407280bf0486037c3c584eb060607742db845503621c541154033815e13342ba81450066022e14f8203049900ce0a28459025210ec2ba80af099a02cc4c1805d03da0c0417a824302f2037c3c5853b09d607742db845503621c541ff818304560bac12780330f26022c128814b02b100ce6ad8da71b5a36bc6d5884b0065093e0c185a9066a09740f3422b830607b42868159008a05cc72141dd88960d2a0d5c79f03aa1eea0c8c7930f1e1d0a0b9c1ed02b214ac105879e828b119c244816e81bf133413040b380520054015841b0322119a057c05d09f9014e00980270672008c09580b90182030c22d849d00a6184c1e5409f8442089421b40538172004c0398023010e0e3c02980df0455017602e84fb0772017427d80c309f202240438543048d015e14e815f013e02cc13e8056813f134c0b9805903ba027c134405d89f601742f580af0283198c2ae8372815f13ec05785eb00b902be33184fb00ba02bc37785eb06e504860ac8e4281fb1c540a88049035603f416040af80ba17ac057411985420502057c0af06e611fc0b240df82420462057c0af01be01742f586650a36148c03482e1063a0d742e589e280e30e0c23f815104e6159c2b580f700e20b02097c2811b45007e00f8eab028902be057805d09f61efa057c05d01be15d44c18489015d043e6d8814f1a4902be087857501be017422c84fb09f202bc17a812f060a03fc27d824f094a146c29084cb02d608fc21f89ab163213845a9424f8a3620ca097c47d072e14240978179002a0cfa0fec3ff1c4a368c68b814f02b103ae23e80eb072d02be495845909f613e40e582c501a60bd405780c90a860734174802d09a6093a0e5c6fb0ce103ae2b381eb01ee072a06cc5670ad6174a02ec0d909f6017407f826b05961652069c0f701a6142206cc4fb01be1d0402ec4fb00ba116c07f80d909f211641af851b01d504e61f484b881d710440758a310596) (ReplayFast.packedGroup 6 0x241c49a893d0ae601744a184970a2a24fc11c82e502e21122031c01108be016c02e80af00c6087c28d81ac80c7035c031851b03d2075c0e780d283d32bcc1648a58839f0aa42e741c1944a0b2456441bd9cea0902031c0d70a36018a0ddca4d05922ba20b5ca2305922b1a0b1ca3f05922b6a06bc05d02c6035c28d84e706a2253a0b1c05d056902be05784dd00b6004402e866502c6087c0d4851b172a29b4558851503aa0a4c5e482ab0aea05ac73a88a68353146c5ba41638cca051c0dd81630a3606a45418ba51586075428a829317be08fc15586ef117506a617d81bd14b228c416883290a2a06a42fc816907c20dc429941bd83aa07045958aa106520a4c28a81bd1746228429086ef16a5070628a852103822c645a38a930dde0a4c155889283830da434481c082c7199428d8b6f17122a7428a8521170a2d3c0b386ef16e222740b18fa30b4106ee17d814700ba0b4c2fc83710a3625bc4a084e7124e253c0a481690a2a0f8429941ad96060b24536419594860b2456f40d395060b2458a406394960b24573405b88c600460ca805d006600440698ec70012078400e81e9039e040414a8467099e06b427a82af0226016c1058063059e06ec28a83290c322c32031c19b00c606ee28a81ba80c7145419480631cea028c1db81b484171f8416785c28393146c28a8845059e2c4a0ddcacf059e20320cac05d0066004406981bb001207840f48ec7052a14544ae8467099e065402d8113055d06ee02e80d300663b1c00481e103d20a540088467099e06b427a82af036e044c02d81bb0a42072428a896c8393040428a8955126212dc1ef82f08377250c49e8937127e15bc29782ee835b00cc069805d0022119c00e8ec7001207a40f084cf033613f407a845d00361ca20b6c1c91221057e41487ed04661e72069c01100ba034c23381ad04160914128815f035a034c27a80330022119c02e820b048a094404c80f7065205b41678521141a1454066857502ce06ec73a8a1313fe10e414e80b10c4e0b94736867503a506ee2ba81671cea284c2e5887082db06b4069801108ce0174105824504a203dc0e98329037611e43c885fd08fe10e40b687dc83771f4428a8521019a1f5c2ba81671cea1f740dd879484a313d416682c90fde2a243fe8329140e195c1b3842d0b3a175c0db87f6848b13d402e824511b623a40e988df0a422374194825108f2237c2fe847f087205b447142518ade236446b852105ce237411c81670e1d091627a805d04a2076c12281d284a3157c48142458652148412282cb12222414261856f02ce031c48542458f661e9c261856f02ce031c3d641db920e0b2c3d441ad80660354069c05d01a618ba0afc54d141503de50782cf0fb1034e008805d152a034c07b8a950a36292c3f38a090a2a033421f81670dde298c2e5887881ef0b340ea851b1042203c3f6832906de1d0408386ef00c9034e069851b11d9035e28d896e81a7035c28d894109ce23fc0848515085a25ac0ef86310dde059c1b6885912ae058c38540118066017400882951d8e0a5c01680d3052a116427a80b681a70044343803303360a5414b8ec700ba13f400d8340813306b416787e2802300cc02e81db08b213d40088579053a026423c82f7085e2a3c07b815f003d0046122805d01aa074c10584f508b200440e3877501a5071e3ed82cf1421034e2b880d3059e06b40e38a1309860d0c38988770c720a441ab8a9f0ca9034e3e987d50fc61f443ee8a7f1f421c4a008c05d03a6082c16682c90fde1fd43fe87eb0a42125c28a84c305261fc43ff83ed10ee10243fb801101a61072122c05d01aa074c10584f508b208d412880990eea0b94122425180ba116427a80d503a608d4105825111b2238432788d684a3017422c84f5046a09643ba825084b31eac165890884a309441658911120623c41eb890a84a31ecc3d187ad0546130c149874c849319a411c856f0ae22952122c6ff047108d62b785711295074e0e9822b8df21fa41678a1e83a7074c48b42158f4a240c16588da83b701740ed8211059a1654244843e84230194244874084032224051860083b7077c244803e83a71c1c3dc41c98f660b2c47441ad8ffa0b3450c40398cbe2602019c03900660a5428383b4806700cc0e48039033213d422f805d03a606b435f82c90d9906b60d6887f059207da0d6c1db0592148c0d6898683b7148c4d089a9135e09d44d141d3848a187c0e983290a46080446a41d38a4623120ccc05d03a606620ebca3105922b420e9c31b05920dea0e4c4630071070e0e1841911a5070e0e981d711d906fe33f865d03a625ea096c295011604b415989d3034b3b7c39b408b852a0024763811f0226017c39b4039811600cc10a822b00721afc16785230f8d00e6019808b0422085411584f500ba092401c82cf0776145429182770f861f2c3e683290986136c32b836706d612d4326859d092210240a887c48073119c27a82950e3e0a540048ec70d4a273408f8039037e017c0e182bf0586114438e85790aea07240d281a303b631bc26f82348493022c10a822b04920b3c13b85150a4612243e64249806618dc2448310848b148c465422b89ea017411585150a46100c46088c50f3e233c4688329098615d426d8e750cae21241b386f28457017428a852308061224468421f8a36)))) (q (q (ReplayFast.packedGroup 6 0x1ea01ac035003200fc00780b900ba004c78980450742120423781a702e50116007805d09fa2a540f88045068a115a022c00f011200640098027006a0ce404180b9018610141d5805d09fa008c095803f03e23c4c06081a7036602cc27484ef0956053c15d804501b21c740a540358032119a019c6a3059a1c2200cc45900ba003c1e18019006600fc05c80131e26030c0608089004a021424e84a7071a00d427a8205083a03242db85e505f100d60f880b90112020c04382630e960a3c10983d9078e09bc2bf84691c75006601f805d001e07c405c80131e26030c0608023004a116424e804f077e13d4102841d0e6e02cc4158565006a0062027c00f00ba21ec27e403f801e02e402e80131e26030c0418027010a00fc22d83d108c21adc09486d3041e0ce4026403f801e0174364869105961b3c54a86cb0dc200fc36b81090da60ca4279836f0c920f6409c86c5077e1bc201fc6e10d2202e40098f13018603041e1883908b21b7436d849d0926265a008c09300e212ec027400f801e180c007846108b6119402e803f09ea02c400880b50072026406a81d08133034c19484270c5a189c1a9863301aa00cc11580b7038e1c4c04c40b7859a0b2450387fc8073119422d805d08c213d405880d30072031c19480b7144d031e213862d06a6148c3618a0713bd00e601c81f7016f0b341dd40398652109c316862706a618cc291803909b6130c3e582cd130100e648a81d500721c4c4bc40b580ba003c232845b08c200fc27a80b10022035c06a86d5059a148c3e140b1852a04b476380b703c20022008c00f08b6017401f84f500220ab423280b1006608540b681d30652130c11a8427018e189c47086330e2502c62328a9501aa116c27a846103da02d428a80b1090e0c1c03c81650afa04840c440b58a6e247c3d288db11e60a4c11840b1865210e4316862706a618cc05884c309b6148c48a88c70e2606fa058c523119d0046230845b08ca0174008893711be246c49a893d152a103c26188f505260fb424d8942807f003c232805d09fa00fc058801d1d8e033430981c88163003c01f80b508c2116c232805d0162146c3a58a9501ee222418384f101c601e405181830d7a06d207bc0d3020e10a4313863d01fa03dc53140fd859a07540af40f794b22a0c504846d10f1034e206840b149e0b3441140b1801e1184232851b016102d602e846108b6119406982950169034e232805d01a602bc31740d781ee0b3416487f281a70174232862f00ba118422d8465152a146c0e181b0816320841668a4a807f003c02e84fd01623b1c0668613007d033600e846108ca03d205ac08b0e3d02c6007846500ba08640588613016a1454066891305961ed205ac46108ca2a54444830709e2038c03c80a3070e060c0da40b1801e0174232862f001e1184232805d152a146c3db894112ae21642e588fe815f119454a8889060e199c278406391120562019c03300c60b3416487f680c7284c16787dc80671eb448582cb11c500460ed88de801f00cc02e8011001e3b1c00480b1015e3b1c00480b10c7600b408d81110736117c0a9888500c60b941d880b50a362f2a05ac1a90a362e5459c88330b9e15c42cb8626816313d404740af8066003c00880090c7600b4763811b022204041cd805d08be054c0ab888500c60b941d880af0a362e2437584290c52192441984b4815f117c1cd887d0a361acc0fc83330812095c11e8b6e811f054c031c2950825016e2b780d2801f0044019805d00b6018c27a845f001e035404780af016228a41648aca81630ca40588a5114d2173c1a1857314c102c619482c916022bb450385f10b9d02be4ad894711ca248426185730816173c194833c811f065449c400f80c6004422f803309ea02bc05a80d7001e0704205808f1466282c516850f0546130c33785150522033412982e505ce02c4500408f88be07040ea82c915a6023c2bc829d037a21342d6851505ca02c4567408f950a14542908293159e2b14155857502c5003e06b80b5015e018c008845f006613d407e816b14b62844007829d0a2a14840668a37011e02c41728248801f29542b78a0505ce145429080cd146e15d473a8239049212441c1847f02a209cc737800e82d70ca42e7862d0c520a8c53e83430ae60d5207ec32908be13d416480fd15e22bd4261856f140e031c32b8aeb06ce10f40db884c82c739d442640fd865213cc32482c90b9e18b41a98a070a7e2c4206bc0b5015e018c008805b02d6117c0b184f5037606bc24b80d7148e148451a80fd08f211fc5208503096903f650786a71405035e22f81630376125c0b584f500ba07541648ae30686148456a80d70af20a7423c822308fe21f456e8e491dbe195206bc4c3150e14541498ae507da15d420486e31cea03f47628150816b018c06a8032815f018c008845f09ea016c019805d01aa02bc05a88db12522474492850f01a70a8c261842509b213ca05ac0330022016c03184f508be0354057814700ba0ca405a88e111de0b6447440b5865213cc30a86350cb602d44a8896908160d0c2b986df098639ac1b1844509c612641f58f00816b0ca42798635046a034c151894b0986031c4a2832909e60a8c32485150a42253449685751cea213c1c1808f08fe042c25a88f7016a124419840d3922214f448440af80ba) (q (ReplayFast.packedGroup 6 0x154403c82650a160154782803e802b00042308465001e12c40948099152a07b400a8179153600ac7718043002e212c1028243049e369a015c50d00b61ec200ac1ed0052005410282431dc602b405981230289001603f84fd000211940028307006239d2002c00108c2119454a83f7090a00142ae85f7007a00ac257809106c205dc06e402b81760bcc2a24005802a00ac19c875f000a037405283830265028649d8a45059a207204cc8cd12fe0b343e44097903a2b841658a4480ff13ec0a0800080ef12a42624061892610342b98ec9068618d41c487710c7e192c19080e680bb0da43448a7e804329141648ae0800300040108061001e013e4918541159900860308001001e020400080770042018402e800f010a13d422f807b012601fc2928095059224bc0b3804e812b29dc522806914e1013e4b388e712c224bc4a9804f12760ab411a82a306861c4c3b882870c7e0e24190810b0c96039c42a409396162c145708069892e01a2042c5d514e9020653386bb15fd01fe320897e80ef003c000806100ed01ee5298aef0592252203bc54706360c5428f8ec280e30bb4337406d896608a42f640618042117c27d805d01b613ec07c84fb001e13e40308bcf17362f5c50d8b7b00d316641c4864b0a7d0186007851f13ea27244f78a3b13ad0176231802080731a8452f4021801e000401c8020809b294c57782cb104d012e34f8a768093205451c82cb15ad00e600784fb0c2d00ce5338aff059620d2010c31b00d20b2c0254001800213d40d580390cca003c00084f508c613e4019845f03da01343318049072a0b1c18380e1004101364b388e712b221544a4893b02160b5a01cc00f000213d427c803900d20b34025c97f0a3e29d2024c4cd0506098201cc31512c9000600081ed1dd60006007800109f600e4024845f08c619941838303051215440db804d00ba04ec025804302ae168a025c04b004212fa02ec20500da005c2ec857b0152064a025c265009600844ac404d9cea028403a801a809300e400084fb001e2a5402983070aa201e40db817508b2012430e804b84ca07341b2802112ce24ec1c385db12a5012673a86ef091a062425f82090346081401485d9009500e600084fb001e00e422f8463009a0c0c18382f50746142c024815702aa0c6416182db049e01c40c288a480ab0e140e6404d8002003c01c84630cca117c27d8303060e0bd42a883a30a5201dc0b3800f05ca017478280491ec2055c18c81850412079a024c00f05ca01740108205057a005c01483488073000427d800f152a0c0c02a812908ce12c401c8183060e01e42858d5b011a143415e804908a2093c03f804c8073000400780550962119c09484fb06060bd40298a9507ea0c1c200855100f2018429484bf0072008203bc8670a3222aa01cc07902fa003c15b82bd0782169412a850d088e0f741b2803880ab000427d830305ea003c54a845900aa0c1c28587751e0a187403c855102ca06741328433086200fe01f804c80ab000c020c307006301e400d402181ca082410b8d0c8017082402a400189fa06ac03b8021060e089409e8665027605e414283b3045e081c17d814705a617ec2d9862508c6117c1b9866301f20e440b2823b06fa13fc0188421039a025c0f183cf03d60004040815300160c341848d9f1c020e9c298804080ef059c1b9402183562a541838021044a043c142822f08b2003c03b806106e501de258812900d214342278da301b6096c5eb8495175d008654a81ff060e0894117824303560c0c17a8467152a03ac18182f508ce2a5400784a5006a00840f58076804307e400f8021091207f2026c923009a2152036c06d040901c61278185113622544578891113e0c941f1406d818a169202ec96711ce21544ac89490b5a24ea02dc0df01b1014e5338959059a20d2027c967092a254a01cc8410072207201fc03f041a0b3443a404592c6145c497403f8726202a01cc137105d00d6305866b0d5e22bc08288af156e2f145d881d9173900ce05e858e80330c84239400f80ba003c0128013003200cc14a804f09ea081416181530ed60aca019c00f0172004c012805d03e200d4019803909ea01d410280b310d60a2a019c00f0032117c02e86db001e017400c84650dc200cc36b86c9007213d4374805b0de900e601a805d001e07c41318198806b00cc02e800f03e202e40448083004e008c0098087004a01d419c803500720efc27a8205016615442aa80ed00f500e6007805d08de003c02e81a7060d00d6291846f0d8900ce2318019801e017400c80350046004c012800903de3b1c093801d052a02240418087012a1d9c2bd826709ea00cc2a8821d048e1cb416183af03b900d622c8033803a135200cc00f017201740098f130186030404180270046021401f801908b62a6c230820f067204ac019803503a20ca401c84f5083a20ac0c8818f065d00e60f880b900263c4c131828f04260f640794035801e00fc00c84610066116c060802315360224012805d152a0f4401a83bf09ea00e410285b704e100d6007801908c2116c0618027041e014c1dc4019807e017400781f10172004c78980830046021400c812b006a0ff40fd8185042e01b201ac00f0026006401f805d03e202e478980890106009c0438025067200d41df84f5040a02cc2a88555048e) (ReplayFast.packedGroup 6 0xec4113845d0d0e000c00d861309de00842b18579002200a40c1831f07920f4c23b402981fe0bc403384528043006c0718018803f2bdc167882e803700040e28019800203fc0018005002a03d40028001052a03bc10183370682066c00d40178012000200acec700010016000800501fe3b1c0478008800b0a5407f80b11d8e04540d2800880070074000c00308ca000c22d8005000100462b28fbb049600a439b40058006001400784f5007200d40078461002e00543018031002201040714011893602842b8840b096210a409a851d0c4e0d9400f8e6d090a15f42c282e5000d00060028001001e08b430b40038022001400780330022000c0028001001e117c11684f50072006428e801f902a24bc1668a38803312341004011803e000c0028001001e00ac30b807b09ea118c04280110032102c040804f010a0fa4051848d0042125c0a484b3064219241f78629006e10a408088b68057007c00180010056003c27a888906060b9401d8359007a1c0c5cd403d83ca3ed41de8683007a18a45b08b7b065a2d0201dc0a3091a1802015c0030916000400f84f502ca00ac280403992ca29d4166883e8057122c100401f800a003c00f80810c2e01ec027802108c600440498095059201a44b0401f800a08b4000400b801605fa001c005001e000c015861709ea118c22f804f00f60044040802101260254164801e8057000c06a8000800700140078003005600ce22f86168043259c0108a768057000c002802b08be059c1938065059a077a015c00f000a000c01c802b006500e622f80528067003c2f7845f096202840188eb90c4e18f401a83a500661e0455a403592ce29dc1668840806300c452f4033892a3ae431386291cda192418184b305ca15242c3403192a60b34417402b88b2000a010c2c91615007e42a810b050d00660ef834705920c9a00bc94914a60b344134003801e00140018081010a013c1f4807b09fa137430b846300aa004424b8571077a102c1b481490966144c17286890bc20c8c324864b0c8e0dfc31483890a960b54221844101d204c41ad85bb058a0b040fa8291053a0c3c17e81b90436243c02e88fa8023008449d4003800a000427e800302ce1404183830304fe0bd416380cb070a01ba001c00308c6001427e8001001e005c0b28011091d005e026830305ca006400b83ad0b2a16b40188b9a803316e45bc4011860e0c0c13f82f5022e032a001c00509fa000413c846700c6003c13c84670006129401a82110a0213f42ba8165099a10bc2198303069604ba001c0030eea158c252803503f23e3c4e6803b0b3d001627d801108b6001400c801108be00aa00cc0050002004422c845f001e006424680a301e20cec1f7809d006d006609484b1009600cc27c8681116214b42b78da505de246401c401189f60064232801080330064007803f0086007c01f801900921c0c007835909f2003c5a183750a3a06dc5ae8b4d16aa124c282404980321c0c007801906b213e424b800f003200f4000801f0bd600fc02b806d1679007e01f8019001e007c021cbc317362d045b0819716f60f8c5eb401f807e00640078055001e13e400f403d86ea0f9c58b401f86b2010c381401980221194008800f00322f0c5cd8b4108c613e401e8b7a80330124000800f09f200645c98b9d164a2e5c1f4806d0922182c2898b9902a20e0c263856707f20f3c11b401980020124008801f08c613e40a38207001e00645338b35178a2dcc5df8aff0816016c2fe8aae80b70d0c296857106f20b9c34186850bd20e241c5858102ba11141f884e480330004024800f0022007c23184f901460e4402d8b4307d22f445be8513068601845ea819f00322ec202dc00f0ae2015c5158739167a2c6c296867708160a1c0b4868302060434153807080af125c007800107d201b402d80570cb1016e1f4849700da0ef404982e7156501260078011028e00fc27c804917862e6c5bd8b4114ea22b45e7840b0216166c2b9834308520f841f586270c6218cc1b6844500fa061a024c00f0002012402acb43178a22bc5ce8a7716fa0fa42cd4049809201340218030809b16f45e0404980922e4c5b58a53113e2c945cb810b07d21704036815b09220b7430540498086299c59a88a516e62efc085840b0a5a0d0c214862d0c4e0d5c1bb858d0c1613041ed404380862c6c2d782868087125c1f4806d16ee22a42cd8a70807f118c008403d97ae01a45e740318a262e6200bcbd70a262f52008c00f000a004400b402b801e005e340851d0091004600b81ff08c2000424284790022184c051833b0ec90046002800f002e121423c84f90096003c0268461012e102c25884290c4e39b445886810bda144c24d803900221d042ca82cb160d007e24680a304f63c442be4017800a003c026804b0066125c34084b50c8e39b433b84f9116100162f580018002116c002800100fe005427a816f09ea00042308465002e0c1c0578889017e15dc25e828d014e11dc04d847100d6181c1d540178002003c2328461096204a42328485060e01e43a84005800201fc0028015801e119430b400580fe13f4002800108ca2a5400a8307111206dc1448434802b00042308465001e12c409480150156356c0468889060e01e40be801f0a190056444800108ca2a540ce8461001e04a40c180150746))) (q (q (ReplayFast.packedGroup 4 0x64001845b09ea116433d80f5002e0784113834f00360bc405187010c01006e0c183ff03e5005e00a801109ea15d43314015800a000414a80110d82005c00a805100360784017812509d2046200dc00101fe00440028295002a005c02889d300be12b412640199e26011c76d82be80230014000829501fe00442bc800900063b7c16182bf02860be2008c00500020fcc0028001052a03fc00780150202007422d84591f1e19ec4f8867d0022046416182bf02861c7422882e50afa0abc73a8009036e062c08f805905f216c4022801f03023ae41ef86271cda00641678b0b096e2bfa00cc83b106a19d442040118002001407f801508b20e74008857d055e00240c6821d04cd004600080ff0d72005a002c00509ea00040088015052a033c008800500020054088811b003218ec01683b1095a000c004800f08ca3b2c08e802d0236040414a84ed09a2006c2bc85e505c60e7c226840902f6097c45c82e508f2123c1d583df004210a431386291cda192401484b9178900a630584b30b0a15c45c9402196d62df41de8b728037002427784ed008e003c232811d1d9603fc0a9888505ca1c8c17c828f0e0203441cf830916862c941298b34803300040088015052a033c000850700230014000829500323b1c0778113001203fc04581e100a2) (ReplayFast.packedGroup 3 0x117c23184fb0ee61df439d81a10ec20ce43c1840507d20d0c1d583990e8d000e000800f0d5a00143958003001200743884009859a13e4372400585960b3c38880ff0dc9000e00e800f00021ab406180b90112020c013802300261c4416686e509f6000c22d8459080a1d5409583390756042407d87468007000400980b9001e1ab416686e500e61cec27d87830efa030c0608761093a15cc00181cb03d60b9441587870efe01dc1a640038106021c04f8221044a053437e400180020a540028011002a158c2bc82b1000600740b089b704063b141c0834f027d000e00080150012001414a82b100a215ec00880ff001e)) (q (ReplayFast.packedGroup 2 0x101403a800d00260c4c184873a8017000406180c1000a0024443829501fe02e424182be80130074002c003000a000406180c10172009c009800f0dca07c422f846306721cec03a820f001213d443d4009890613f4059855500150016002832b0001001600080c30172022404180270046004c012800f08ca) (ReplayFast.packedGroup 1 0x2022406080030af2001c00482f88007000c22f800308ca002c0008003000a0a5407f80c30172004c007839b09ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26145 : (runProg 6 (evenMask 217) (s26145,get4 s26145 0) p26145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h3 h16 h23 h28 h46 h54 h64 h80 h87 h91 h94 h100 h114 h124 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s26145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R Z5328 u100 100),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z2078 u100 100),Z6048,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3591,(R (R Z7404 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5414 u127 127),Z1223,Z1223⟩,⟨(R u126 Z2384 126),Z6392,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3881⟩,⟨⟨Z440,(R Z5114 u127 127),Z440,Z440⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5633,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2722 54),Z6757,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4240⟩,⟨⟨Z651,Z5203,Z651,Z651⟩,⟨Z1903,Z5780,Z1903,Z1903⟩,⟨(R (R Z3232 u61 61) u64 64),Z6953,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4865,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1000 116),(R Z5352 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2131,Z6136,Z2131,Z2131⟩,⟨Z3690,(R (R Z7476 u16 16) u80 80),Z3690,Z3690⟩⟩,⟨⟨Z291,Z5026,Z291,Z291⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5556,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2431,Z6476,Z2431,Z2431⟩,Z4010⟩,⟨⟨Z485,(R Z5131 u100 100),Z485,Z485⟩,⟨Z1712,(R Z5672 u100 100),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6799,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u7 Z722 7),Z5237,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,(R Z5810 u127 127),Z1957,Z1957⟩,⟨Z3373,(R (R Z7076 u16 16) u80 80),Z3373,Z3373⟩,Z4752⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4893 u114 114) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,Z5374,Z1067,Z1067⟩,⟨(R Z2210 u44 44),Z6232,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3737,Z7540,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z324 71),(R Z5061 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z5583 u127 127),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,Z4092⟩,⟨⟨(R u91 Z535 91),Z5154,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1771,(R (R Z5695 u100 100) u114 114),Z1771,Z1771⟩,⟨(R (R Z2875 u87 87) u127 127),Z6850,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4502 u100 100)⟩,⟨⟨(R u65 Z845 65),Z5264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z5839 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3443,(R (R Z7194 u16 16) u80 80),Z3443,Z3443⟩,Z4773⟩⟩,⟨⟨⟨Z158,Z4927,Z158,Z158⟩,⟨Z1114,Z5393,Z1114,Z1114⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6308 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3818,Z7800,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z366 71),Z5079,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1496 u94 94),(R Z5611 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2634 u52 52),Z6719,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4164⟩,⟨⟨Z606,(R Z5178 u114 114),Z606,Z606⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5740 u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2958 121),Z6896,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4600 u114 114)⟩,⟨⟨Z895,Z5288,Z895,Z895⟩,⟨Z2035,Z5960,Z2035,Z2035⟩,⟨Z3514,Z7275,Z3514,Z3514⟩,(R Z4793 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z972 28),Z5337,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3632,(R (R Z7417 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,Z5516,Z1228,Z1228⟩,⟨(R u126 Z2391 126),Z6416,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3885⟩,⟨⟨Z456,Z5118,Z456,Z456⟩,⟨Z1659,(R Z5640 u114 114),Z1659,Z1659⟩,⟨(R Z2766 u118 118),(R (R Z6764 u16 16) u80 80),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4276⟩,⟨⟨Z683,(R Z5223 u100 100),Z683,Z683⟩,⟨Z1919,(R Z5787 u127 127),Z1919,Z1919⟩,⟨Z3317,Z7010,Z3317,Z3317⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R Z5356 u100 100),Z1008,Z1008⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6152,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩,⟨⟨Z296,(R Z5042 u114 114),Z296,Z296⟩,⟨(R u28 Z1302 28),Z5562,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2450 u127 127),Z6504,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z4022⟩,⟨⟨Z489,(R (R Z5137 u100 100) u127 127),Z489,Z489⟩,⟨Z1726,(R Z5676 u100 100),Z1726,Z1726⟩,⟨Z2826,Z6810,Z2826,Z2826⟩,(R Z4446 u114 114)⟩,⟨⟨(R u71 Z745 71),Z5242,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1971 u118 118),Z5819,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3384,Z7084,Z3384,Z3384⟩,Z4758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4904,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5378,Z1074,Z1074⟩,⟨(R u108 Z2217 108),Z6248,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3759,Z7549,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z331 71),Z5065,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1405 28),(R Z5589 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2522 57),Z6632,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4128⟩,⟨⟨Z548,(R Z5159 u114 114),Z548,Z548⟩,⟨(R Z1789 u3 3),(R (R Z5704 u100 100) u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u54 Z2881 54),Z6860,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z4540⟩,⟨⟨(R u65 Z853 65),(R Z5271 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z5847,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3452,Z7203,Z3452,Z3452⟩,(R Z4778 u114 114)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4932,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5398,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2310,(R (R Z6328 u16 16) u80 80),Z2310,Z2310⟩,⟨Z3825,Z7847,Z3825,Z3825⟩⟩,⟨⟨(R u1 Z389 1),Z5083,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5616 u127 127),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R u116 Z2643 116),Z6725,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4172⟩,⟨⟨Z620,(R Z5186 u127 127),Z620,Z620⟩,⟨Z1876,(R Z5751 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6909,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4636⟩,⟨⟨Z907,Z5294,Z907,Z907⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨Z3522,Z7284,Z3522,Z3522⟩,(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4849,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),Z5343,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2115 121),Z6084,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3649,(R (R Z7461 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z269,(R (R Z4996 u100 100) u114 114),Z269,Z269⟩,⟨Z1235,(R Z5528 u100 100),Z1235,Z1235⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,Z3980⟩,⟨⟨Z469,Z5122,Z469,Z469⟩,⟨(R u65 Z1692 65),(R Z5646 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2771,(R (R Z6786 u16 16) u80 80),Z2771,Z2771⟩,(R Z4292 u114 114)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5228,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1924,(R Z5795 u127 127),Z1924,Z1924⟩,⟨Z3322,Z7035,Z3322,Z3322⟩,(R Z4726 u127 127)⟩⟩,⟨⟨⟨Z35,Z4880,Z35,Z35⟩,⟨(R Z1017 u92 92),(R Z5360 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u108 Z2173 108),Z6188,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3715,Z7506,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z304 7),Z5047,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5569,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2454,Z6524,Z2454,Z2454⟩,Z4036⟩,⟨⟨Z493,Z5144,Z493,Z493⟩,⟨Z1756,(R Z5683 u100 100),Z1756,Z1756⟩,⟨Z2839,Z6818,Z2839,Z2839⟩,(R Z4472 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5247 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1976 u118 118),(R (R Z5827 u114 114) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3390,Z7092,Z3390,Z3390⟩,(R Z4762 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4913,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5383,Z1079,Z1079⟩,⟨(R u108 Z2224 108),Z6268,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3773,Z7613,Z3773,Z3773⟩⟩,⟨⟨(R u7 Z337 7),Z5069,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R Z5595 u100 100),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4142 u100 100)⟩,⟨⟨Z574,(R Z5164 u127 127),Z574,Z574⟩,⟨(R Z1813 u100 100),(R Z5719 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2911 116),Z6869,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4562⟩,⟨⟨Z875,(R Z5276 u127 127),Z875,Z875⟩,⟨(R u71 Z2016 71),(R (R Z5856 u114 114) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3491,Z7224,Z3491,Z3491⟩,Z4785⟩⟩,⟨⟨⟨Z188,Z4939,Z188,Z188⟩,⟨Z1197,(R Z5403 u114 114),Z1197,Z1197⟩,⟨Z2336,Z6352,Z2336,Z2336⟩,Z3839⟩,⟨⟨(R u65 Z418 65),Z5102,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1580 91),Z5620,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2658,Z6737,Z2658,Z2658⟩,Z4180⟩,⟨⟨Z629,Z5195,Z629,Z629⟩,⟨Z1893,Z5765,Z1893,Z1893⟩,⟨(R u57 Z3030 57),Z6920,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4650 u114 114)⟩,⟨⟨(R Z914 u114 114),(R Z5299 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2054,Z6000,Z2054,Z2054⟩,⟨Z3551,(R (R Z7300 u16 16) u80 80),Z3551,Z3551⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z987 28),Z5347,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2123 121),Z6116,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3663,(R (R Z7468 u16 16) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z287,Z5013,Z287,Z287⟩,⟨(R u121 Z1270 121),Z5538,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2408,Z6460,Z2408,Z2408⟩,Z3998⟩,⟨⟨Z478,(R Z5127 u100 100),Z478,Z478⟩,⟨(R u65 Z1700 65),(R Z5660 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6793,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4310 u127 127)⟩,⟨⟨Z705,Z5232,Z705,Z705⟩,⟨Z1931,(R Z5803 u114 114),Z1931,Z1931⟩,⟨Z3351,(R (R Z7068 u16 16) u80 80),Z3351,Z3351⟩,Z4743⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4888 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u23 23),(R Z5367 u114 114),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2187 u122 122),Z6208,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3721,Z7517,Z3721,Z3721⟩⟩,⟨⟨(R u71 Z318 71),(R Z5053 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1379 91),Z5577,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6580,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z4058⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5150,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5690 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2851 u23 23),Z6832,(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u1 Z821 1),(R Z5255 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1986 7),Z5832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩,(R Z4767 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5387,Z1088,Z1088⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6292,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3784,Z7713,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z344 7),Z5075,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5605,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2579 54),Z6688,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z4154⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5172 u114 114),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1819,(R Z5732 u114 114),Z1819,Z1819⟩,⟨(R u57 Z2939 57),Z6877,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4578⟩,⟨⟨Z885,Z5282,Z885,Z885⟩,⟨(R u71 Z2022 71),Z5863,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3503,Z7266,Z3503,Z3503⟩,Z4789⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4949,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1207 u23 23),Z5408,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2346,Z6372,Z2346,Z2346⟩,Z3866⟩,⟨⟨(R u65 Z427 65),Z5107,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5628,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6745,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z4214⟩,⟨⟨Z646,Z5199,Z646,Z646⟩,⟨Z1898,(R Z5775 u114 114),Z1898,Z1898⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6938 u16 16) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4670 u127 127)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5304,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2071,Z6020,Z2071,Z2071⟩,⟨Z3581,Z7314,Z3581,Z3581⟩,Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4837 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z958 91),Z5330,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2079 u100 100),Z6052,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3610,(R (R Z7405 u16 16) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4981,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R Z5416 u127 127),Z1224,Z1224⟩,⟨(R u126 Z2386 126),Z6400,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3882⟩,⟨⟨Z450,(R Z5115 u100 100),Z450,Z450⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5635,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2723 54),Z6758,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4262⟩,⟨⟨Z652,Z5204,Z652,Z652⟩,⟨Z1905,(R Z5782 u127 127),Z1905,Z1905⟩,⟨(R (R Z3233 u61 61) u64 64),Z6954,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,(R Z5353 u100 100),Z1002,Z1002⟩,⟨Z2136,Z6140,Z2136,Z2136⟩,⟨Z3691,(R (R Z7478 u16 16) u80 80),Z3691,Z3691⟩⟩,⟨⟨Z293,Z5032,Z293,Z293⟩,⟨Z1288,(R Z5558 u127 127),Z1288,Z1288⟩,⟨Z2438,Z6484,Z2438,Z2438⟩,Z4012⟩,⟨⟨Z486,(R (R Z5132 u100 100) u114 114),Z486,Z486⟩,⟨Z1714,(R Z5673 u100 100),Z1714,Z1714⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6801,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4430⟩,⟨⟨(R u7 Z723 7),Z5238,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1963,Z5811,Z1963,Z1963⟩,⟨Z3375,(R (R Z7079 u16 16) u80 80),Z3375,Z3375⟩,Z4754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4895,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u87 87),Z5375,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2212 u44 44),(R (R Z6236 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3754,Z7541,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z326 71),Z5062,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5585 u127 127),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u57 Z2509 57),Z6612,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4108⟩,⟨⟨(R u91 Z538 91),(R Z5156 u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1773,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1773,Z1773⟩,⟨(R (R Z2876 u87 87) u127 127),Z6856,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5265,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5840 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3445,(R (R Z7196 u16 16) u80 80),Z3445,Z3445⟩,Z4774⟩⟩,⟨⟨⟨Z159,Z4928,Z159,Z159⟩,⟨(R Z1123 u94 94),Z5394,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6316 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3820,Z7809,Z3820,Z3820⟩⟩,⟨⟨(R u71 Z367 71),Z5080,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1498 u94 94),Z5612,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2637 u52 52),Z6720,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4166 u114 114)⟩,⟨⟨Z609,(R Z5179 u114 114),Z609,Z609⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5742 u114 114) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2959 121),Z6903,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4610⟩,⟨⟨Z901,Z5289,Z901,Z901⟩,⟨Z2041,Z5964,Z2041,Z2041⟩,⟨Z3517,Z7278,Z3517,Z3517⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4843 u100 100) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5340 u100 100),Z973,Z973⟩,⟨(R u57 Z2086 57),Z6072,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3642,(R (R Z7428 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z247,Z4986,Z247,Z247⟩,⟨(R Z1229 u87 87),Z5517,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u126 Z2393 126),Z6420,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3974⟩,⟨⟨Z459,Z5119,Z459,Z459⟩,⟨(R u1 Z1663 1),(R (R Z5642 u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u118 118),(R (R Z6779 u16 16) u80 80),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4278⟩,⟨⟨Z685,Z5225,Z685,Z685⟩,⟨Z1921,(R Z5790 u114 114),Z1921,Z1921⟩,⟨Z3318,Z7016,Z3318,Z3318⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4875 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1009 116),(R (R Z5357 u100 100) u114 114),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6168,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3710,Z7496,Z3710,Z3710⟩⟩,⟨⟨Z297,(R Z5043 u114 114),Z297,Z297⟩,⟨(R (R Z1313 u30 30) u58 58),Z5563,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2451 u127 127),Z6508,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4026 u114 114)⟩,⟨⟨Z490,Z5138,Z490,Z490⟩,⟨Z1729,(R Z5677 u100 100),Z1729,Z1729⟩,⟨Z2827,Z6811,Z2827,Z2827⟩,(R Z4448 u114 114)⟩,⟨⟨(R u71 Z746 71),Z5243,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1973 u118 118),Z5820,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩,Z4759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4905,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),Z5379,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2219 108),Z6252,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3760,Z7585,Z3760,Z3760⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5066,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1406 28),(R Z5591 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2530,Z6636,Z2530,Z2530⟩,Z4136⟩,⟨⟨(R u28 Z549 28),Z5160,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1790 u3 3),(R (R Z5706 u100 100) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u54 Z2882 54),Z6862,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4542⟩,⟨⟨(R u65 Z854 65),Z5272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),(R Z5851 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3454,Z7204,Z3454,Z3454⟩,Z4779⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4933,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5399,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6332 u16 16) u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3830⟩,⟨⟨(R u1 Z392 1),Z5084,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1577 u23 23),Z5617,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u116 Z2645 116),Z6726,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4174⟩,⟨⟨Z621,Z5187,Z621,Z621⟩,⟨Z1879,(R Z5755 u114 114),Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6911,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4640⟩,⟨⟨Z911,Z5295,Z911,Z911⟩,⟨Z2048,Z5980,Z2048,Z2048⟩,⟨Z3524,(R (R Z7293 u16 16) u80 80),Z3524,Z3524⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z981 28),Z5344,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3651,(R (R Z7462 u16 16) u80 80),Z3651,Z3651⟩⟩,⟨⟨Z270,(R Z4999 u100 100),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5529 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,Z3982⟩,⟨⟨Z472,Z5123,Z472,Z472⟩,⟨(R u65 Z1694 65),Z5647,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z6787 u16 16) u80 80),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4294⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5229 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1925,(R Z5796 u114 114),Z1925,Z1925⟩,⟨Z3326,(R (R Z7038 u16 16) u80 80),Z3326,Z3326⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4882 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5362 u100 100) u127 127),Z1023,Z1023⟩,⟨(R u108 Z2175 108),Z6192,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3716,Z7507,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z306 7),Z5048,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5572 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6532,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z4038⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z5145,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5686 u100 100) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2848 u23 23),Z6821,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4478 u100 100)⟩,⟨⟨Z811,(R Z5248 u100 100),Z811,Z811⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨Z3413,Z7107,Z3413,Z3413⟩,Z4763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1080 54),(R Z5384 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨Z3776,Z7615,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z338 7),Z5070,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z5597 u100 100) u127 127),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R u121 Z2550 121),Z6664,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4144 u100 100)⟩,⟨⟨(R u108 Z576 108),(R Z5166 u114 114),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1814 u100 100),Z5722,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2914,Z6871,Z2914,Z2914⟩,(R Z4566 u114 114)⟩,⟨⟨Z877,Z5277,Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z5857 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3498,Z7227,Z3498,Z3498⟩,Z4786⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4944,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1203 u23 23),(R Z5404 u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2342,Z6356,Z2342,Z2342⟩,Z3840⟩,⟨⟨(R u65 Z421 65),(R Z5103 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1582,Z5622,Z1582,Z1582⟩,⟨(R Z2665 u123 123),Z6740,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4186 u127 127)⟩,⟨⟨Z631,(R Z5196 u100 100),Z631,Z631⟩,⟨Z1894,(R Z5768 u114 114),Z1894,Z1894⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4652 u114 114)⟩,⟨⟨(R Z916 u114 114),(R Z5300 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2055,Z6004,Z2055,Z2055⟩,⟨Z3564,(R (R Z7301 u16 16) u80 80),Z3564,Z3564⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z993 u52 52),Z5348,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u121 Z2125 121),Z6120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3665,(R (R Z7469 u16 16) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z288,(R Z5015 u114 114),Z288,Z288⟩,⟨(R u121 Z1271 121),(R Z5541 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,Z6464,Z2413,Z2413⟩,(R Z4002 u100 100)⟩,⟨⟨Z480,(R Z5128 u100 100),Z480,Z480⟩,⟨(R u65 Z1701 65),(R (R Z5666 u100 100) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6794,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4392⟩,⟨⟨(R u7 Z716 7),(R Z5234 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,(R Z5804 u114 114),Z1937,Z1937⟩,⟨Z3353,(R (R Z7069 u16 16) u80 80),Z3353,Z3353⟩,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4889 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u23 23),Z5369,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z3722,Z7519,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z319 71),(R Z5055 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1381 91),Z5578,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2485 108),Z6584,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4060⟩,⟨⟨(R u91 Z522 91),(R Z5151 u114 114),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5692 u100 100) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2863,Z6834,Z2863,Z2863⟩,(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u1 Z823 1),Z5258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z5834 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3428,Z7147,Z3428,Z3428⟩,Z4768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4920 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5389 u127 127),Z1103,Z1103⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6296 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3786,Z7782,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z361 71),(R Z5076 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5608,Z1485,Z1485⟩,⟨(R (R Z2584 u52 52) u58 58),Z6708,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4156⟩,⟨⟨Z599,Z5173,Z599,Z599⟩,⟨Z1822,Z5735,Z1822,Z1822⟩,⟨(R u57 Z2945 57),(R (R Z6886 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4590⟩,⟨⟨Z887,(R Z5284 u127 127),Z887,Z887⟩,⟨(R u71 Z2023 71),(R Z5865 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩,Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4968,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1219,Z5409,Z1219,Z1219⟩,⟨(R u126 Z2377 126),Z6376,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3868⟩,⟨⟨(R u65 Z428 65),(R Z5109 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z5629,Z1606,Z1606⟩,⟨(R u124 (R u116 Z2710 116) 124),(R (R Z6749 u16 16) u80 80),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z4218⟩,⟨⟨Z647,Z5200,Z647,Z647⟩,⟨Z1899,(R Z5776 u114 114),Z1899,Z1899⟩,⟨(R u126 Z3198 126),(R (R Z6939 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4674 u114 114)⟩,⟨⟨(R (R (R Z942 u3 3) u23 23) u27 27),Z5307,(R (R (R Z942 u3 3) u23 23) u27 27),(R (R (R Z942 u3 3) u23 23) u27 27)⟩,⟨Z2072,Z6032,Z2072,Z2072⟩,⟨Z3582,Z7340,Z3582,Z3582⟩,(R Z4832 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4838 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u87 87),Z5331,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2081 u100 100),Z6056,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3613,(R (R Z7408 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4982,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1225,(R Z5509 u100 100),Z1225,Z1225⟩,⟨(R u126 Z2388 126),Z6404,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3883⟩,⟨⟨Z452,Z5116,Z452,Z452⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5638 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u54 Z2729 54),Z6759,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4266 u100 100)⟩,⟨⟨Z657,Z5205,Z657,Z657⟩,⟨Z1911,Z5783,Z1911,Z1911⟩,⟨(R (R Z3234 u61 61) u64 64),Z6979,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4690 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4869,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1003 116),(R Z5354 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2145,Z6144,Z2145,Z2145⟩,⟨Z3696,(R (R Z7480 u16 16) u80 80),Z3696,Z3696⟩⟩,⟨⟨Z294,(R Z5036 u114 114),Z294,Z294⟩,⟨(R u28 Z1290 28),Z5559,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2448 u127 127),Z6492,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z4014⟩,⟨⟨Z487,(R Z5133 u100 100),Z487,Z487⟩,⟨Z1723,(R (R Z5674 u100 100) u114 114),Z1723,Z1723⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6803,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4434⟩,⟨⟨(R u7 Z725 7),Z5240,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1965,(R Z5815 u127 127),Z1965,Z1965⟩,⟨Z3378,(R (R Z7081 u16 16) u80 80),Z3378,Z3378⟩,(R Z4756 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4898,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),(R Z5376 u114 114),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2213 u44 44),Z6240,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3756,Z7543,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z327 71),Z5063,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5587 u100 100),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u57 Z2518 57),Z6620,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4124⟩,⟨⟨Z541,Z5157,Z541,Z541⟩,⟨(R Z1787 u3 3),(R Z5699 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6857,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4518⟩,⟨⟨(R u65 Z849 65),Z5268,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R (R Z5842 u114 114) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3446,(R (R Z7197 u16 16) u80 80),Z3446,Z3446⟩,Z4776⟩⟩,⟨⟨⟨Z160,Z4930,Z160,Z160⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5396 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6320 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3823,Z7818,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z370 71),Z5081,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,Z5613,Z1553,Z1553⟩,⟨(R Z2638 u52 52),Z6723,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4168 u114 114)⟩,⟨⟨Z615,(R Z5180 u114 114),Z615,Z615⟩,⟨Z1871,Z5744,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6905,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4618 u127 127)⟩,⟨⟨Z902,(R Z5291 u127 127),Z902,Z902⟩,⟨Z2042,Z5968,Z2042,Z2042⟩,⟨Z3519,Z7280,Z3519,Z3519⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4845 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z975 28),Z5341,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2089 57),Z6076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3644,(R (R Z7438 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z267,Z4988,Z267,Z267⟩,⟨(R Z1231 u87 87),(R Z5520 u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2394 126),Z6424,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3976⟩,⟨⟨Z460,Z5120,Z460,Z460⟩,⟨(R u1 Z1672 1),Z5643,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u118 118),(R (R Z6780 u16 16) u80 80),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4286⟩,⟨⟨Z696,Z5226,Z696,Z696⟩,⟨Z1922,Z5792,Z1922,Z1922⟩,⟨Z3319,Z7017,Z3319,Z3319⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1012 116),(R Z5358 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6172,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3712,Z7498,Z3712,Z3712⟩⟩,⟨⟨Z298,(R Z5044 u114 114),Z298,Z298⟩,⟨Z1322,(R Z5565 u127 127),Z1322,Z1322⟩,⟨(R Z2452 u127 127),Z6512,(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R Z4028 u114 114)⟩,⟨⟨Z491,Z5139,Z491,Z491⟩,⟨Z1735,(R (R Z5679 u100 100) u127 127),Z1735,Z1735⟩,⟨Z2830,Z6813,Z2830,Z2830⟩,Z4450⟩,⟨⟨(R u71 Z748 71),Z5244,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1974 u118 118),(R Z5824 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3386,Z7088,Z3386,Z3386⟩,Z4760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4908,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5381 u127 127),Z1076,Z1076⟩,⟨(R u108 Z2220 108),Z6260,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3762,Z7605,Z3762,Z3762⟩⟩,⟨⟨Z334,(R Z5067 u114 114),Z334,Z334⟩,⟨(R u28 Z1408 28),(R (R Z5592 u100 100) u114 114),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u121 Z2544 121),Z6644,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4138⟩,⟨⟨(R u28 Z554 28),Z5161,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1791 u3 3),(R Z5711 u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2888,Z6866,Z2888,Z2888⟩,(R Z4550 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z5853 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3458,Z7207,Z3458,Z3458⟩,Z4780⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4934,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1182,Z5400,Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6340 u16 16) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3833⟩,⟨⟨(R u1 Z398 1),Z5085,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1578 u23 23) u27 27),Z5618,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨(R u116 Z2646 116),(R (R Z6733 u16 16) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4176⟩,⟨⟨Z623,(R Z5189 u127 127),Z623,Z623⟩,⟨Z1885,Z5756,Z1885,Z1885⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),Z6912,(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩,(R Z4646 u127 127)⟩,⟨⟨(R Z912 u114 114),(R Z5297 u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2052,Z5984,Z2052,Z2052⟩,⟨Z3545,(R (R Z7294 u16 16) u80 80),Z3545,Z3545⟩,Z4823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4853 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5345,Z982,Z982⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3653,(R (R Z7463 u16 16) u80 80),Z3653,Z3653⟩⟩,⟨⟨Z271,(R Z5006 u114 114),Z271,Z271⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5531 u100 100) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2404,Z6448,Z2404,Z2404⟩,Z3986⟩,⟨⟨Z476,Z5124,Z476,Z476⟩,⟨(R u65 Z1695 65),(R Z5651 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4302⟩,⟨⟨(R Z703 u94 94),Z5230,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u54 Z1927 54),Z5799,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3328,Z7046,Z3328,Z3328⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4883 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨(R u108 Z2177 108),Z6200,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3718,Z7514,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z315 7),(R Z5050 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5574 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6572,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,(R Z4046 u127 127)⟩,⟨⟨(R Z515 u3 3),Z5148,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1760 u100 100),(R (R Z5687 u100 100) u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2849 u23 23),Z6824,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5249 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),Z5829,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩,Z4764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4915 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5385,Z1082,Z1082⟩,⟨(R Z2241 u123 123),Z6276,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3780,Z7624,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z340 7),(R Z5072 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z6672,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4150⟩,⟨⟨(R u108 Z581 108),Z5168,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1815 u100 100),(R Z5726 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2923 116),Z6873,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4568 u114 114)⟩,⟨⟨Z879,Z5278,Z879,Z879⟩,⟨(R u71 Z2019 71),(R (R Z5859 u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4946 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1205 u23 23),(R Z5405 u114 114),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2344,Z6360,Z2344,Z2344⟩,Z3854⟩,⟨⟨(R u65 Z422 65),Z5105,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1585 91),(R Z5624 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6741,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,(R Z4188 u127 127)⟩,⟨⟨Z635,Z5197,Z635,Z635⟩,⟨Z1895,Z5771,Z1895,Z1895⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6932 u16 16) u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4654⟩,⟨⟨Z917,(R (R Z5302 u114 114) u127 127),Z917,Z917⟩,⟨Z2059,Z6008,Z2059,Z2059⟩,⟨Z3569,Z7308,Z3569,Z3569⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4862 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z5349,Z997,Z997⟩,⟨(R u121 Z2126 121),Z6124,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3670,(R (R Z7471 u16 16) u80 80),Z3670,Z3670⟩⟩,⟨⟨Z289,Z5018,Z289,Z289⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5548,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2425,Z6468,Z2425,Z2425⟩,(R Z4004 u100 100)⟩,⟨⟨Z482,(R Z5129 u100 100),Z482,Z482⟩,⟨(R u65 Z1703 65),(R Z5668 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6795,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4406⟩,⟨⟨(R u7 Z719 7),(R Z5235 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,(R (R Z5806 u114 114) u127 127),Z1951,Z1951⟩,⟨Z3357,(R (R Z7074 u16 16) u80 80),Z3357,Z3357⟩,Z4748⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4890 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u23 23),Z5370,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2202,Z6216,Z2202,Z2202⟩,⟨Z3733,Z7533,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z320 71),Z5057,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1384 91),(R Z5580 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2491 108),Z6592,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z4082⟩,⟨⟨(R u91 Z525 91),Z5152,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1765,(R (R Z5693 u100 100) u114 114),Z1765,Z1765⟩,⟨(R Z2872 u127 127),Z6836,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4494 u100 100)⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z5836 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3430,Z7153,Z3430,Z3430⟩,Z4771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5390,Z1105,Z1105⟩,⟨(R u108 Z2275 108),(R (R Z6300 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3787,Z7784,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z363 71),Z5077,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z5609,Z1487,Z1487⟩,⟨Z2613,(R (R Z6716 u16 16) u80 80),Z2613,Z2613⟩,Z4160⟩,⟨⟨Z603,Z5174,Z603,Z603⟩,⟨Z1825,(R Z5738 u114 114),Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z6893,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4594⟩,⟨⟨Z891,(R Z5286 u114 114),Z891,Z891⟩,⟨Z2024,(R Z5867 u127 127),Z2024,Z2024⟩,⟨Z3506,Z7272,Z3506,Z3506⟩,Z4791⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4971,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1220,(R Z5411 u127 127),Z1220,Z1220⟩,⟨(R u126 Z2380 126),Z6380,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3875⟩,⟨⟨(R u65 Z430 65),Z5111,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1611 28),(R Z5631 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6750,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,(R Z4232 u114 114)⟩,⟨⟨Z649,Z5201,Z649,Z649⟩,⟨Z1900,(R (R Z5778 u114 114) u127 127),Z1900,Z1900⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z6940 u16 16) u80 80),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,(R Z4676 u114 114)⟩,⟨⟨(R (R (R Z943 u3 3) u23 23) u27 27),(R Z5309 u127 127),(R (R (R Z943 u3 3) u23 23) u27 27),(R (R (R Z943 u3 3) u23 23) u27 27)⟩,⟨Z2076,Z6040,Z2076,Z2076⟩,⟨Z3586,(R (R Z7398 u16 16) u80 80),Z3586,Z3586⟩,Z4833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4839 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5336,Z970,Z970⟩,⟨(R Z2082 u100 100),Z6060,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3620,(R (R Z7415 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4984,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1226,Z5511,Z1226,Z1226⟩,⟨(R u126 Z2390 126),Z6408,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3884⟩,⟨⟨Z453,Z5117,Z453,Z453⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5639 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2735,Z6761,Z2735,Z2735⟩,Z4274⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5207 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1918,(R Z5785 u127 127),Z1918,Z1918⟩,⟨(R (R Z3235 u61 61) u64 64),Z7003,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4692 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4870 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1006 116),(R Z5355 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6148,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3707,(R (R Z7487 u16 16) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z295,Z5039,Z295,Z295⟩,⟨(R u28 Z1291 28),Z5561,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2449,Z6500,Z2449,Z2449⟩,Z4018⟩,⟨⟨Z488,(R Z5135 u100 100),Z488,Z488⟩,⟨Z1724,(R Z5675 u100 100),Z1724,Z1724⟩,⟨Z2825,Z6807,Z2825,Z2825⟩,Z4442⟩,⟨⟨(R u71 Z742 71),(R Z5241 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1968,(R Z5817 u114 114),Z1968,Z1968⟩,⟨Z3382,Z7083,Z3382,Z3382⟩,Z4757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4902 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u87 87),Z5377,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u108 Z2216 108),Z6244,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3758,Z7546,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z329 71),Z5064,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5588 u100 100),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 Z2521 57),Z6628,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4126⟩,⟨⟨Z546,Z5158,Z546,Z546⟩,⟨(R Z1788 u3 3),(R Z5702 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2878,Z6858,Z2878,Z2878⟩,(R Z4532 u114 114)⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5844,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3451,(R (R Z7199 u16 16) u80 80),Z3451,Z3451⟩,Z4777⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4931 u114 114),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5397 u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6324 u16 16) u80 80),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3824,Z7824,Z3824,Z3824⟩⟩,⟨⟨Z387,(R Z5082 u114 114),Z387,Z387⟩,⟨Z1557,Z5614,Z1557,Z1557⟩,⟨(R u116 Z2642 116),Z6724,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4170⟩,⟨⟨Z618,(R (R Z5182 u114 114) u127 127),Z618,Z618⟩,⟨Z1873,Z5747,Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z6906,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4631⟩,⟨⟨Z904,(R Z5292 u114 114),Z904,Z904⟩,⟨Z2044,(R (R Z5972 u16 16) u80 80),Z2044,Z2044⟩,⟨Z3521,Z7282,Z3521,Z3521⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4846 u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z976,Z5342,Z976,Z976⟩,⟨(R u57 Z2095 57),Z6080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3645,(R (R Z7455 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z268,(R Z4990 u127 127),Z268,Z268⟩,⟨(R Z1233 u87 87),(R Z5524 u100 100),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2396,Z6428,Z2396,Z2396⟩,Z3978⟩,⟨⟨Z461,(R Z5121 u114 114),Z461,Z461⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2770 u118 118),(R (R Z6785 u16 16) u80 80),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4290 u114 114)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5227,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1923,Z5793,Z1923,Z1923⟩,⟨Z3321,Z7024,Z3321,Z3321⟩,Z4712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4877 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1015 116),(R Z5359 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u108 Z2163 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3713,Z7504,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5046 u114 114) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5566 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2453 u127 127),Z6516,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z4030⟩,⟨⟨Z492,(R Z5142 u114 114),Z492,Z492⟩,⟨Z1743,(R Z5680 u100 100),Z1743,Z1743⟩,⟨Z2836,Z6815,Z2836,Z2836⟩,Z4458⟩,⟨⟨(R u71 Z749 71),(R Z5246 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1975 u118 118),(R Z5825 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3388,Z7090,Z3388,Z3388⟩,Z4761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4912,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5382,Z1077,Z1077⟩,⟨(R u108 Z2222 108),Z6264,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3763,Z7607,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z335 7),Z5068,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1411 28),(R Z5594 u100 100),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4140⟩,⟨⟨(R u28 Z560 28),Z5162,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1805,Z5714,Z1805,Z1805⟩,⟨(R u116 Z2910 116),Z6868,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4554⟩,⟨⟨Z864,Z5274,Z864,Z864⟩,⟨(R u71 Z2013 71),(R Z5854 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3488,Z7209,Z3488,Z3488⟩,Z4781⟩⟩,⟨⟨⟨(R Z166 u3 3),(R Z4936 u127 127),(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1195,(R Z5402 u127 127),Z1195,Z1195⟩,⟨Z2334,(R (R Z6348 u16 16) u80 80),Z2334,Z2334⟩,Z3835⟩,⟨⟨(R u65 Z415 65),(R Z5087 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1579 u23 23) u27 27),(R Z5619 u114 114),(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R u116 Z2649 116),Z6734,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4178⟩,⟨⟨Z625,(R Z5191 u127 127),Z625,Z625⟩,⟨Z1888,Z5758,Z1888,Z1888⟩,⟨(R u57 Z3029 57),Z6918,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4648 u127 127)⟩,⟨⟨(R Z913 u114 114),(R Z5298 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2053,Z5988,Z2053,Z2053⟩,⟨Z3550,(R (R Z7299 u16 16) u80 80),Z3550,Z3550⟩,(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z984 28),(R Z5346 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2121 121),(R (R Z6112 u16 16) u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3656,(R (R Z7467 u16 16) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z286,Z5008,Z286,Z286⟩,⟨(R u121 Z1268 121),Z5537,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2407,Z6452,Z2407,Z2407⟩,Z3988⟩,⟨⟨Z477,(R Z5126 u127 127),Z477,Z477⟩,⟨(R u65 Z1698 65),(R (R Z5657 u100 100) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6790 u16 16) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4304⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5231,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1928,(R Z5802 u114 114),Z1928,Z1928⟩,⟨Z3341,Z7062,Z3341,Z3341⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u23 23),Z5364,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨Z3719,Z7516,Z3719,Z3719⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z5051,(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u91 Z1378 91),(R (R Z5576 u114 114) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6576,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z4052⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z5149,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5689 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2850 u23 23),Z6831,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z5252 u100 100) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R Z5831 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,Z7145,Z3425,Z3425⟩,Z4765⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1086 54),Z5386,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z2269 108),Z6284,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3782,Z7707,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z341 7),Z5074,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5602 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2556 u114 114),Z6680,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z4152⟩,⟨⟨(R u108 Z587 108),Z5169,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1816 u100 100),Z5729,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6875,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4570⟩,⟨⟨Z882,(R Z5279 u114 114),Z882,Z882⟩,⟨(R u71 Z2021 71),(R (R Z5861 u114 114) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3501,Z7265,Z3501,Z3501⟩,Z4788⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4948,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1206 u23 23),(R (R Z5407 u114 114) u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,Z3861⟩,⟨⟨(R u65 Z424 65),Z5106,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1591 91),(R Z5626 u114 114),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2699 116),Z6743,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R Z4206 u100 100)⟩,⟨⟨Z644,Z5198,Z644,Z644⟩,⟨Z1897,(R Z5774 u114 114),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6933 u16 16) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4662⟩,⟨⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z5303,(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z2070,Z6012,Z2070,Z2070⟩,⟨Z3570,Z7309,Z3570,Z3570⟩,Z4830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z5351 u127 127),Z999,Z999⟩,⟨(R u121 Z2128 121),Z6128,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3689,(R (R Z7474 u16 16) u80 80),Z3689,Z3689⟩⟩,⟨⟨Z290,(R Z5023 u114 114),Z290,Z290⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5551,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2429,Z6472,Z2429,Z2429⟩,Z4006⟩,⟨⟨Z483,(R Z5130 u100 100),Z483,Z483⟩,⟨Z1706,(R Z5669 u100 100),Z1706,Z1706⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6798,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4408⟩,⟨⟨(R u7 Z720 7),Z5236,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1954,Z5808,Z1954,Z1954⟩,⟨Z3372,(R (R Z7075 u16 16) u80 80),Z3372,Z3372⟩,Z4751⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4891 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,Z5373,Z1058,Z1058⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨Z3735,Z7539,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z322 71),Z5060,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5581,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6600,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z4084⟩,⟨⟨(R u91 Z529 91),Z5153,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1768,(R (R Z5694 u100 100) u114 114),Z1768,Z1768⟩,⟨(R (R Z2873 u87 87) u127 127),Z6838,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R Z4500 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5262 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5838 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3441,Z7158,Z3441,Z3441⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4925 u100 100),Z141,Z141⟩,⟨Z1108,(R Z5391 u114 114),Z1108,Z1108⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6304 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3789,Z7798,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z364 71),Z5078,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1495 u94 94),Z5610,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,Z4162⟩,⟨⟨Z605,Z5175,Z605,Z605⟩,⟨Z1831,(R Z5739 u114 114),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6895,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4598 u114 114)⟩,⟨⟨Z892,Z5287,Z892,Z892⟩,⟨Z2030,(R Z5870 u127 127),Z2030,Z2030⟩,⟨Z3509,Z7273,Z3509,Z3509⟩,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4975,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z5412,Z1222,Z1222⟩,⟨(R u126 Z2382 126),Z6384,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3880⟩,⟨⟨(R u65 Z431 65),Z5112,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5632 u114 114),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2719,Z6756,Z2719,Z2719⟩,Z4234⟩,⟨⟨Z650,(R Z5202 u114 114),Z650,Z650⟩,⟨Z1902,Z5779,Z1902,Z1902⟩,⟨Z3231,Z6951,Z3231,Z3231⟩,(R Z4680 u114 114)⟩,⟨⟨(R u91 Z945 91),Z5327,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z2077 u100 100),(R (R Z6044 u16 16) u80 80),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3589,(R (R Z7403 u16 16) u80 80),Z3589,Z3589⟩,Z4834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26145 ok26145)
