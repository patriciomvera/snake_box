import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159514902604) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 864790091615698996) (lf 15503515811) (lf 15503515811)) (node (lf 62127843418185) (lf 1026938369496236104) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326223) (lf 138001460477984) (lf 3326223) (lf 3326223))) (node (node (lf 1400971) (lf 1026943869671735392) (lf 1400971) (lf 1400971)) (node (lf 91882494649641645491191824) (lf 1116991672091082804) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 8412679184486756958292) (lf 53332287332425) (lf 53332287332425)) (node (lf 3342673) (lf 1103490773510832196) (lf 3342673) (lf 3342673))) (node (node (lf 46732801122309) (lf 7527136358968959959068) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405471) (lf 123157517156448) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181475939) (lf 125352782102618) (lf 7181475939) (lf 7181475939)) (node (lf 1035913683047514123) (lf 8191291192222633558024) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 86322065875085) (lf 100067101720620) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 7822338327135587500096) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 1130484879725854732) (lf 2023669) (lf 2023669)) (node (lf 12214952026) (lf 855777391849848864) (lf 12214952026) (lf 12214952026)))) (node (node (node (lf 1204363) (lf 116557561413716) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 8412634130898297126964) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069898670224) (lf 1035953265466703944) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162407) (lf 1103486373316771876) (lf 3162407) (lf 3162407))) (node (node (lf 253969) (lf 1117018059967332363) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 1035933479626129472) (lf 12550840499) (lf 12550840499)) (node (lf 6376087579) (lf 9150593983432754987092) (lf 6376087579) (lf 6376087579)) (node (lf 3424613) (lf 1103500669920936016) (lf 3424613) (lf 3424613))) (node (node (lf 117110136283269) (lf 8855355975473992138780) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581246) (lf 864793389076840506) (lf 1581246) (lf 1581246)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455)) (node (lf 94564040146955) (lf 7969732107153134878732) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 10671579287) (lf 963864884029227052) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 963875879414054976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1130525561656688652) (lf 2040053) (lf 2040053)) (node (lf 954865381221548043) (lf 7969885242734605287460) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 13221568645) (lf 1026938371845161046) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 8412679166894570913844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544182333624451366932) (lf 8412670172889455689804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3309873) (lf 1130512369261789222) (lf 3309873) (lf 3309873))) (node (node (lf 1187857) (lf 131949851967499) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 112162400583756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 1117009264277127252) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506545) (lf 7453160220494521352200) (lf 3506545) (lf 3506545))) (node (node (lf 14563860617) (lf 1008892084881145884) (lf 14563860617) (lf 14563860617)) (node (lf 46734412161093) (lf 8265096210403906191418) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 1117019159479009382) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 918833285130780683) (lf 8191264172823892541452) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 2885984291) (lf 94565114265644) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323595) (lf 8486511185782886891584) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 1130494776001740822) (lf 2039929) (lf 2039929)) (node (lf 963875879145439243) (lf 7969876249829001691198) (lf 963875879145439243) (lf 963875879145439243)))) (node (node (node (lf 1630343) (lf 126452897726554) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 8855446060660679245876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 8412724216084984234060) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 1103489672657010736) (lf 3350935) (lf 3350935))) (node (node (lf 14027202705) (lf 864791194482769948) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814563866) (lf 117659958853718) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1035945570495938646) (lf 1843297) (lf 1843297)) (node (lf 3408255) (lf 7305658325498614562824) (lf 3408255) (lf 3408255))) (node (node (lf 85232590957989897410068490) (lf 1080949679992946716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 1116994970223198266) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523702319) (lf 1130494775062216712) (lf 8523702319) (lf 8523702319)) (node (lf 1116991671687872523) (lf 7010555464011580047382) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 11611185285) (lf 954863188640956468) (lf 11611185285) (lf 11611185285)) (node (lf 663631) (lf 1080969472141819968) (lf 663631) (lf 663631)) (node (lf 3350935) (lf 1130500273828397082) (lf 3350935) (lf 3350935)) (node (lf 112155286896651) (lf 8191327260602071187536) (lf 112155286896651) (lf 112155286896651))))) (node (node (node (node (lf 286739) (lf 1026932874555457612) (lf 286739) (lf 286739)) (node (lf 11879637157) (lf 963869282075738164) (lf 11879637157) (lf 11879637157)) (node (lf 101553901350691461298487312) (lf 117656200593480) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227927) (lf 138001997414432) (lf 3227927) (lf 3227927))) (node (node (lf 81000833945388945089052676) (lf 1080987064931844192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686381) (lf 1008908583326974010) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 963886876946251860) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408215) (lf 1130517868833275972) (lf 3408215) (lf 3408215))) (node (node (lf 14295408787) (lf 8265006121918684200988) (lf 14295408787) (lf 14295408787)) (node (lf 105565935583414) (lf 125356540412004) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789635) (lf 126452293746778) (lf 15369789635) (lf 15369789635)) (node (lf 1116978478555529244) (lf 7305586270103599759372) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 10537304204) (lf 837764095804915756) (lf 10537304204) (lf 10537304204)) (node (lf 44535120437257) (lf 8486421113790339317824) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 1130493675819008012) (lf 2007219) (lf 2007219)) (node (lf 125356540485732) (lf 891817184522125344) (lf 125356540485732) (lf 125356540485732)))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 126450951569480) (lf 6107603027) (lf 6107603027)) (node (lf 3309863) (lf 1130512369127571492) (lf 3309863) (lf 3309863))) (node (node (lf 647199) (lf 126450951569419) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 105565331112000) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 8855464092651374805076) (lf 794715) (lf 794715)) (node (lf 3457383) (lf 5534653800828964536328) (lf 3457383) (lf 3457383))) (node (node (lf 10256777031044682629126) (lf 8265096193911231774748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 8855301948771138011194) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 1117015860944126048) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035922481624170540) (lf 7305676342096147333132) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 14966579351) (lf 954857685043019820) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 963875880487796800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 1130493676355878932) (lf 8523817079) (lf 8523817079)) (node (lf 1035930178205564986) (lf 7969885243834116915238) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 11074183301) (lf 1080981565829988363) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070629994644) (lf 9150539935839179931724) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178809) (lf 1130525563401519142) (lf 3178809) (lf 3178809))) (node (node (lf 5435957261) (lf 7084324429206577840156) (lf 5435957261) (lf 5435957261)) (node (lf 855784546461073558) (lf 963886880704348244) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364418639) (lf 1080981565830021206) (lf 69825364418639) (lf 69825364418639)) (node (lf 3252619) (lf 7674539163777948139528) (lf 3252619) (lf 3252619))) (node (node (lf 14496743572) (lf 1080949679992815644) (lf 14496743572) (lf 14496743572)) (node (lf 117111747289283) (lf 1008908577555562554) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 136347898544234) (lf 15906676941) (lf 15906676941)) (node (lf 963869285632622644) (lf 855765297221861396) (lf 963869285632622644) (lf 963869285632622644))) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1008911878103760960) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056379) (lf 1130511268676403222) (lf 2056379) (lf 2056379)) (node (lf 1008911876090232843) (lf 7969903271426765963326) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 9740205138888510980100) (lf 7114276875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 401455) (lf 1026919678201331764) (lf 401455) (lf 401455)) (node (lf 8191327264458147414166) (lf 9150593979034708475980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211591) (lf 1103496269726875696) (lf 3211591) (lf 3211591))) (node (node (lf 1812127763) (lf 963870386285101084) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 123157516910682) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 1080981566769725526) (lf 53332690018337) (lf 53332690018337)) (node (lf 100066028216348) (lf 7305766411889671651336) (lf 100066028216348) (lf 100066028216348))) (node (node (lf 711654513434574986) (lf 1116978477951549468) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 1116994970625966138) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 1130500272620437512) (lf 1974385) (lf 1974385)) (node (lf 102266795671563) (lf 8191210135125922136086) (lf 102266795671563) (lf 102266795671563))) (node (node (lf 15369281669) (lf 1026920782679015476) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 1117004865827602504) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 1130512368456482842) (lf 3227913) (lf 3227913)) (lf 125351037042699)))) (node (node (node (node (lf 1106053) (lf 112157300195339) (lf 1106053) (lf 1106053)) (node (lf 1450151) (lf 1035926877187407924) (lf 1450151) (lf 1450151)) (node (lf 132506252353743) (lf 136347495645256) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195163) (lf 134704670638112) (lf 3195163) (lf 3195163))) (node (node (lf 112710479093893) (lf 1117015862219309152) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174817457) (lf 102266796228666) (lf 16174817457) (lf 16174817457)) (node (lf 15101272279) (lf 116555346821204) (lf 15101272279) (lf 15101272279)) (node (lf 3473755) (lf 1130514570432561222) (lf 3473755) (lf 3473755))) (node (node (lf 12147990677) (lf 85767947354140) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 126456052039782) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1117024657037197402) (lf 1876069) (lf 1876069)) (node (lf 85771236130844) (lf 8191048000041778364428) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 4228128799) (lf 7822284272944942678060) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 954868680159297600) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 1130507969470382092) (lf 2023603) (lf 2023603)) (node (lf 131953610285168) (lf 999903577189629984) (lf 131953610285168) (lf 131953610285168)))) (node (node (node (lf 872488965) (lf 1080980467862077524) (lf 872488965) (lf 872488965)) (node (lf 102266125508746) (lf 8412670159695316156468) (lf 102266125508746) (lf 102266125508746)) (node (lf 14295916691) (lf 131948912394312) (lf 14295916691) (lf 14295916691)) (node (lf 3375405) (lf 1103500666968145956) (lf 3375405) (lf 3375405))) (node (node (lf 1302673) (lf 126452897923174) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 123157516910664) (lf 1482805) (lf 1482805)) (node (lf 794709) (lf 8855473099850629562452) (lf 794709) (lf 794709)) (node (lf 3457387) (lf 7231754255613330292744) (lf 3457387) (lf 3457387))) (node (node (lf 12282159251) (lf 9150539909450900865052) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 102261695512634) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 1117015861346893920) (lf 16712081639) (lf 16712081639)) (node (lf 1116987274916986924) (lf 8191120057635816423436) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 10625612834976808796176) (lf 963864884297777196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1679437) (lf 1008911876090445888) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 1130507970007253012) (lf 8523800663) (lf 8523800663)) (node (lf 1080966174479351866) (lf 7674701312056231444522) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1105927) (lf 117657073336406) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1035926877187555380) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106488855) (lf 8855401037858544992332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3359035) (lf 1130511270018580522) (lf 3359035) (lf 3359035))) (node (node (lf 3288604689) (lf 819754098697338908) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220062870) (lf 1035944474742407252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025162959) (lf 8486511197877514797142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 882780298318970888) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 8486511165991677591580) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 1116994970223067194) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584178279) (lf 1130484879457419272) (lf 7584178279) (lf 7584178279)) (node (lf 1026919677798285323) (lf 855766396733489174) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 1351717) (lf 9150620983040286703660) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 1026926276613275712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523604031) (lf 1103496267982045206) (lf 8523604031) (lf 8523604031)) (node (lf 1035933476472012864) (lf 7674737355146901635140) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 1187977) (lf 136348502523994) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 1035926877456089140) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 9150611993433217990732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3342663) (lf 1130525564072607792) (lf 3342663) (lf 3342663))) (node (node (lf 10403111059) (lf 1035927980323160092) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 131953610063962) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 123152416637018) (lf 123710025179345) (lf 123710025179345)) (node (lf 954848891969896476) (lf 7674728314962298044424) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1286173) (lf 8486313016404165951532) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 105559156654144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507057660081) (lf 1130512367248523272) (lf 132507057660081) (lf 132507057660081)) (node (lf 12214919240) (lf 855768595756744730) (lf 12214919240) (lf 12214919240))) (node (node (lf 8412526040113556504708) (lf 1116992775226589236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027448519) (lf 1008922871206674504) (lf 14027448519) (lf 14027448519)) (node (lf 3195149) (lf 134701180551200) (lf 3195149) (lf 3195149)) (lf 131950455947336)))) (node (node (node (node (lf 1597573) (lf 112158642372619) (lf 1597573) (lf 1597573)) (node (lf 1351817) (lf 98964502806580) (lf 1351817) (lf 1351817)) (node (lf 132506252353681) (lf 123152416637000) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244321) (lf 1130494776941264932) (lf 3244321) (lf 3244321))) (node (node (lf 7526974222789667537028) (lf 1035953267949748324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 963875885588070464) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 8412724220483030745172) (lf 16711885013) (lf 16711885013)) (node (lf 3490145) (lf 1130525565549002822) (lf 3490145) (lf 3490145))) (node (node (lf 14295670933) (lf 8265060165114212745244) (lf 14295670933) (lf 14295670933)) (node (lf 4362477601) (lf 1117024661198012528) (lf 4362477601) (lf 4362477601)) (node (lf 195719848296484) (lf 8855464099248444571744) (lf 195719848296484) (lf 195719848296484)) (node (lf 94567060275244) (lf 855760899175350284) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 6375596059) (lf 8486367059599694495788) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 954868681233039424) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 1130514566540247052) (lf 1859795) (lf 1859795)) (node (lf 12214845451) (lf 972886377069330464) (lf 12214845451) (lf 12214845451)))) (node (node (node (lf 1409392645) (lf 117656804606038) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933397) (lf 131949851967560) (lf 5704933397) (lf 5704933397)) (node (lf 3522861) (lf 1130507971215212582) (lf 3522861) (lf 3522861))) (node (node (lf 1302663) (lf 136347495776267) (lf 1302663) (lf 1302663)) (node (lf 1387137825643986964) (lf 136351656640584) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 696349) (lf 1117009263874359380) (lf 696349) (lf 696349)) (node (lf 3408241) (lf 675614713043927048) (lf 3408241) (lf 3408241))) (node (node (lf 118209782145171) (lf 8412679153700431380508) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 9150503897146556252218) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1117018059967381604) (lf 2040037) (lf 2040037)) (node (lf 100067638149131) (lf 7969849200743446724620) (lf 100067638149131) (lf 100067638149131))) (node (node (lf 10625756967207516225552) (lf 9150548925446248644652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336231399437) (lf 1080969471202115648) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 134700240994326) (lf 16712130743) (lf 16712130743)) (node (lf 105557948629003) (lf 7969849220534656024624) (lf 105557948629003) (lf 105557948629003)))) (node (node (node (lf 581639) (lf 125353386082394) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 98964502954036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 112157300310092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3506491) (lf 1130517867088445482) (lf 3506491) (lf 3506491))) (node (node (lf 11879456909) (lf 8264952078723155656732) (lf 11879456909) (lf 11879456909)) (node (lf 20938948672) (lf 116560447389780) (lf 20938948672) (lf 20938948672)) (node (lf 123160269340830) (lf 8855464093750886432854) (lf 123160269340830) (lf 123160269340830)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 1008892086894460956) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026932878448541828) (lf 8855473085556978401338) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523751527) (lf 137997836353544) (lf 8523751527) (lf 8523751527)) (node (lf 98965107064884) (lf 7674584207470803320854) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 12148056227) (lf 9150666019036560490540) (lf 12148056227) (lf 12148056227)) (node (lf 1695823) (lf 1080969471202246720) (lf 1695823) (lf 1695823)) (node (lf 3219847) (lf 137999044313114) (lf 3219847) (lf 3219847)) (node (lf 1080969471201902599) (lf 7674755370644922777670) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 352267) (lf 8456454155) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1080976069211586636) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375437) (lf 1130514569895690302) (lf 3375437) (lf 3375437))) (node (node (lf 14161240211) (lf 100066028142620) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 1035951071812173920) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958062288) (lf 1035953265466703962) (lf 123709958062288) (lf 123709958062288)) (node (lf 1008892087766876188) (lf 7969885227341442498568) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 15944730714125) (lf 954863188104085548) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 105560230395968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974931) (lf 1130517864806744072) (lf 974931) (lf 974931)) (node (lf 116560447045643) (lf 891802890870751264) (lf 116560447045643) (lf 116560447045643))) (node (node (lf 1324114368157466630) (lf 7822284277342989189172) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14966972615) (lf 1117009263874179144) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 134701583253536) (lf 3211535) (lf 3211535)) (lf 954875280517398604))))) (node (node (node (node (node (lf 286725) (lf 1008918473160097803) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 9150449850652492824628) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 1035945568885194824) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178773) (lf 134703328296992) (lf 3178773) (lf 3178773))) (node (node (lf 1663115) (lf 1035951068658057312) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678096) (lf 864793395250855994) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769429) (lf 963886875604074580) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391829) (lf 1130512371275055172) (lf 3391829) (lf 3391829))) (node (node (lf 10182836931262867980292) (lf 7822284264148849655836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691372703) (lf 125356540248164) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 126450951569498) (lf 6778806339) (lf 6778806339)) (node (lf 1035913685531148316) (lf 8191327221019652587528) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 86321998758028) (lf 1116992774689718316) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120453641) (lf 918839883140268096) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 1130485979237498892) (lf 2056437) (lf 2056437)) (node (lf 123157517230176) (lf 891809487940616224) (lf 123157517230176) (lf 123157517230176)))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 8486421107193269551156) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898653840) (lf 1080989262411497544) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211559) (lf 1130507971080994852) (lf 3211559) (lf 3211559))) (node (node (lf 385041) (lf 1117018061242564708) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 105565330948160) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 1008922873220038740) (lf 6107521051) (lf 6107521051)) (node (lf 3457381) (lf 1130525566220091472) (lf 3457381) (lf 3457381))) (node (node (lf 7822230220957683957892) (lf 9150503880653881835548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953567408) (lf 8265006138411358617658) (lf 12953567408) (lf 12953567408)) (node (lf 6912794663) (lf 9150621011627589025888) (lf 6912794663) (lf 6912794663)) (node (lf 1008900880973791243) (lf 7453232280287582666764) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 12819095707) (lf 1116987273641525292) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 8265105220901695832128) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 1130488178797658132) (lf 2007269) (lf 2007269)) (node (lf 963872580610506763) (lf 7305793449980110340134) (lf 963872580610506763) (lf 963872580610506763)))) (node (node (node (lf 10000375941) (lf 1026938369496236043) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 8486466143189543338036) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1098997070630109380) (lf 8486457149184428113996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3375413) (lf 1130514568285077542) (lf 3375413) (lf 3375413))) (node (node (lf 1140957193) (lf 136348502573176) (lf 1140957193) (lf 1140957193)) (node (lf 134152566636692) (lf 1008918478931624012) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701911) (lf 1008923970718351446) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359091) (lf 7674521149379438624776) (lf 3359091) (lf 3359091))) (node (node (lf 14563844233) (lf 1026906483659063324) (lf 14563844233) (lf 14563844233)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 9150666050922397696102) (lf 16175177957) (lf 16175177957)) (node (lf 918833289358835764) (lf 6272586620770541846548) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 2886000675) (lf 1080958476085837868) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1008911876761583680) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 1130496975025029142) (lf 206716307161176) (lf 206716307161176)) (node (lf 963875882702389312) (lf 7674737351848366751806) (lf 963875882702389312) (lf 963875882702389312)))) (node (node (node (lf 1122313) (lf 126450683035659) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 9150593965840568942644) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 8486511192379956658252) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522881) (lf 1103490772168654896) (lf 3522881) (lf 3522881))) (node (node (lf 1204243) (lf 100066027700252) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 1080981570527821910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338129) (lf 1117010363385987158) (lf 6510338129) (lf 6510338129)) (node (lf 3441023) (lf 7674593206973476683784) (lf 3441023) (lf 3441023))) (node (node (lf 102815008792731) (lf 1116978477548781596) (lf 102815008792731) (lf 102815008792731)) (node (lf 98530627489893313900199942) (lf 102263037968442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523669583) (lf 1103475376321282056) (lf 8523669583) (lf 8523669583)) (node (lf 1116991672963498036) (lf 7305703369191469744150) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 15369347237) (lf 963870387895713844) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 1116998269160849472) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 1130507970409906202) (lf 3482023) (lf 3482023)) (lf 116557292929096)))) (node (node (node (node (lf 548883) (lf 1035940073541779532) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 98962086887476) (lf 11208532105) (lf 11208532105)) (node (lf 101553901350691461298454544) (lf 123151745499208) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3277079) (lf 138002265882656) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 1080987063388209163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607917) (lf 1035930181091246138) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043093) (lf 1008922871206723668) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424599) (lf 1103500669115629636) (lf 3424599) (lf 3424599))) (node (node (lf 99516339626131) (lf 8412580074508629049372) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565935583390) (lf 126456051875942) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369789603) (lf 131948912394330) (lf 15369789603) (lf 15369789603)) (node (lf 1116978477548142603) (lf 6272586616372495335436) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 1302559) (lf 9150422824656682041388) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 918839884214009920) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 1130494775330652172) (lf 2056439) (lf 2056439)) (node (lf 125356540198923) (lf 909831583300042784) (lf 125356540198923) (lf 125356540198923)))) (node (node (node (lf 1597603) (lf 1035944471588290644) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 7896161325630509187124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1080990361923141704) (lf 6107619411) (lf 6107619411)) (node (lf 3162411) (lf 1130514568150859812) (lf 3162411) (lf 3162411))) (node (node (lf 81605370723245044590002182) (lf 126453166194790) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 116560447045704) (lf 12282388627) (lf 12282388627)) (node (lf 745557) (lf 9150611997831264501844) (lf 745557) (lf 745557)) (node (lf 3359083) (lf 5682227753418909384712) (lf 3359083) (lf 3359083))) (node (node (lf 1252047976952643590) (lf 8412670146501176623132) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5033746499) (lf 864793391492759610) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 123153758896224) (lf 16175128805) (lf 16175128805)) (node (lf 94567328989228) (lf 7453250294686092181516) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 14966841503) (lf 8265096202707324796972) (lf 14966841503) (lf 14966841503)) (node (lf 113263389532298) (lf 8855401031261475225664) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147495) (lf 1130494775867523092) (lf 8121147495) (lf 8121147495)) (node (lf 102261695397895) (lf 8191291208715307974694) (lf 102261695397895) (lf 102261695397895)))) (node (node (node (lf 13221666949) (lf 1117010364392734806) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 963869284760207412) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 954875279644983372) (lf 1761367) (lf 1761367)) (node (lf 3227961) (lf 1130500274902138922) (lf 3227961) (lf 3227961))) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220161190) (lf 116560447094868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418591) (lf 1117010363385856086) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375481) (lf 738665108095631368) (lf 3375481) (lf 3375481))) (node (node (lf 118757323341960) (lf 1116978477548650524) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907840311491) (lf 1035930175722438714) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 1117024657439916144) (lf 15906676909) (lf 15906676909)) (node (lf 98965106933812) (lf 7969849205141493235732) (lf 98965106933812) (lf 98965106933812))) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 8486529200181396406336) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 1103490770423824406) (lf 2056429) (lf 2056429)) (node (lf 1008911878976176192) (lf 7969930293024530235454) (lf 1008911878976176192) (lf 1008911878976176192)))) (node (node (node (lf 1188989884648439812) (lf 9329000538) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468903) (lf 8855464075059188760628) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 1008918475173527628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227975) (lf 1130517867491098672) (lf 3227975) (lf 3227975))) (node (node (lf 10134659219) (lf 100066027847708) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 125356540199002) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 1117010363788755030) (lf 53332689952801) (lf 53332689952801)) (node (lf 100066027339787) (lf 7674701293364533772296) (lf 100066027339787) (lf 100066027339787))) (node (node (lf 837756402579759242) (lf 810742495758942252) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 98531217821735768159698950) (lf 918839882200711232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7583965233) (lf 1130507969201946632) (lf 7583965233) (lf 7583965233)) (node (lf 105565331185728) (lf 7674737329858134196246) (lf 105565331185728) (lf 105565331185728))) (node (node (lf 99517413499013) (lf 1035927981933772852) (lf 99517413499013) (lf 99517413499013)) (node (lf 647239) (lf 112158642372680) (lf 647239) (lf 647239)) (node (lf 3260681) (lf 1130514567479771162) (lf 3260681) (lf 3260681)) (lf 125353654517832)))) (node (node (node (node (lf 1138821) (lf 1080976069815566412) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 98963160629300) (lf 1368201) (lf 1368201)) (node (lf 132506252353741) (lf 8456454216) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244315) (lf 134705073340448) (lf 3244315) (lf 3244315))) (node (node (lf 112711552835717) (lf 123154363039840) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 105565330669632) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 1080980466318393428) (lf 16711885015) (lf 16711885015)) (node (lf 3490139) (lf 1103496271203270726) (lf 3490139) (lf 3490139))) (node (node (lf 14295474325) (lf 7822338307344378200092) (lf 14295474325) (lf 14295474325)) (node (lf 4362592305) (lf 131953610063978) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542276) (lf 131949851967578) (lf 195719848542276) (lf 195719848542276)) (node (lf 810742500255236140) (lf 738667307118886924) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 6375612447) (lf 7896071249239915102252) (lf 6375612447) (lf 6375612447)) (node (lf 50032947060803) (lf 8265096213702441074752) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056419) (lf 1103489670241091596) (lf 2056419) (lf 2056419)) (node (lf 136351656763512) (lf 891820483057057824) (lf 136351656763512) (lf 136351656763512)))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 8486457135990288580660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430134467) (lf 136347495776328) (lf 14430134467) (lf 14430134467)) (node (lf 3391789) (lf 1130525563267301412) (lf 3391789) (lf 3391789))) (node (node (lf 1695889) (lf 126452293746699) (lf 1695889) (lf 1695889)) (node (lf 3557187621) (lf 125356540198984) (lf 3557187621) (lf 3557187621)) (node (lf 794701) (lf 9150621005030519259220) (lf 794701) (lf 794701)) (node (lf 3539307) (lf 7453115184498247565320) (lf 3539307) (lf 3539307))) (node (node (lf 12282224791) (lf 954848891365916700) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 1116994970222919738) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 8855473108646722584676) (lf 1974503) (lf 1974503)) (node (lf 94566456066059) (lf 7453277316283856453644) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 10625756950164884652048) (lf 8265105209906579554348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921925) (lf 1026926274868363328) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 1103490770289606676) (lf 7986798679) (lf 7986798679)) (node (lf 1116994970222805003) (lf 7969849217236121141290) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 73735) (lf 123154362794074) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 98963160776756) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 1008918473160212556) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391803) (lf 1103490771766001706) (lf 3391803) (lf 3391803))) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 116560447225940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 8855446079352376918102) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473785) (lf 891787497707929608) (lf 3473785) (lf 3473785))) (node (node (lf 50029859676187) (lf 1008892085552283676) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 102263037837370) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523751531) (lf 1130485978969063432) (lf 8523751531) (lf 8523751531)) (node (lf 1026919680415924276) (lf 891795194289324054) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 55528894341157) (lf 1080958476085968940) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697804) (lf 1035933474525855808) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1720444884563509310) (lf 1130517865746268182) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1035933476740448320) (lf 7969885260326791331908) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1138699) (lf 136347495645195) (lf 1138699) (lf 1138699)) (node (lf 385063) (lf 8855473082258443518004) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 1035940071595622476) (lf 1777753) (lf 1777753)) (node (lf 3457353) (lf 1130511271360757822) (lf 3457353) (lf 3457353))) (node (node (lf 12013723795) (lf 100066027978780) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 136351656640602) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 1080987063388209242) (lf 123709958062288) (lf 123709958062288)) (node (lf 954848892238331932) (lf 7969876220142187741192) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 18143888236565) (lf 810742499382820908) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 1008911876090298432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16174948529) (lf 1103492968507588616) (lf 16174948529) (lf 16174948529)) (node (lf 12214952008) (lf 7674611231267590848538) (lf 12214952008) (lf 12214952008))) (node (node (lf 1368103) (lf 100067638755380) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1026937269984591944) (lf 14966989007) (lf 14966989007)) (node (lf 3244301) (lf 137999715434528) (lf 3244301) (lf 3244301)) (lf 9060728904)))) (node (node (node (node (lf 1204359) (lf 963886877550231636) (lf 1204359) (lf 1204359)) (node (lf 1450121) (lf 7822338320538517733428) (lf 1450121) (lf 1450121)) (node (lf 1080987069898670284) (lf 1080987063388209224) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277089) (lf 1130496975964553252) (lf 3277089) (lf 3277089))) (node (node (lf 7527046280383705464964) (lf 125353654567012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 105565330817088) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 8486511196778003169364) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 1130517869235929162) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626117) (lf 8412634117704157593628) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441187619047604256) (lf 131953610178672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906676933) (lf 9150612004428334268512) (lf 15906676933) (lf 15906676933)) (node (lf 918828887084204043) (lf 909804095509102604) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 4228112407) (lf 864785693569187884) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 8855392024062220468288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 1103496267310956556) (lf 1859763) (lf 1859763)) (node (lf 12214952062) (lf 999917870841004064) (lf 12214952062) (lf 12214952062)))) (node (node (node (lf 2483134469) (lf 1008923973335646294) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 954862085505450036) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973385237) (lf 136347898544200) (lf 5973385237) (lf 5973385237)) (node (lf 3178801) (lf 1103489671985922086) (lf 3178801) (lf 3178801))) (node (node (lf 1695879) (lf 9329164394) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 12214845512) (lf 99517816152213) (lf 99517816152213)) (node (lf 630813) (lf 116556689129556) (lf 630813) (lf 630813)) (node (lf 3441009) (lf 6051207670890045292552) (lf 3441009) (lf 3441009))) (node (node (lf 118209782210711) (lf 8855401011470265925660) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235375299) (lf 918836587021303866) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 9150666049822886068324) (lf 2040049) (lf 2040049)) (node (lf 98965106786356) (lf 7453376395475658784780) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 10625756967207516209168) (lf 963864886713696300) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535388872717) (lf 1116998268757950528) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781975) (lf 137998775877654) (lf 16577781975) (lf 16577781975)) (node (lf 105562444988480) (lf 7969885249331675054128) (lf 105562444988480) (lf 105562444988480)))) (node (node (node (lf 1122439) (lf 125351037190155) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 8412724202890844700724) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 1080976068271882316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522875) (lf 1130522265135022122) (lf 3522875) (lf 3522875))) (node (node (lf 14026940557) (lf 8412526031313100505116) (lf 14026940557) (lf 14026940557)) (node (lf 171531867521076) (lf 117659958722646) (lf 171531867521076) (lf 171531867521076)) (node (lf 123160269275294) (lf 9150611998930776129622) (lf 123160269275294) (lf 123160269275294)) (node (lf 3416479) (lf 7305649318299359805448) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 9150611967044938924060) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276495052932) (lf 9150620990736868098106) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523751503) (lf 1103472077786349576) (lf 8523751503) (lf 8523751503)) (node (lf 98963160465419) (lf 7305658333195195957270) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 15369281699) (lf 1116987274044571692) (lf 15369281699) (lf 15369281699)) (node (lf 5436465227) (lf 1116998268758081600) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 1130493676758532122) (lf 3252619) (lf 3252619)) (node (lf 1116998268757737479) (lf 7969930297422576746566) (lf 1116998268757737479) (lf 1116998268757737479)))) (node (node (node (lf 614411) (lf 9329164378) (lf 614411) (lf 614411)) (node (lf 62125695672337) (lf 98964503085108) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348809) (lf 1117004866230616140) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178833) (lf 1130517868430622782) (lf 3178833) (lf 3178833))) (node (node (lf 1220629) (lf 837755298638151708) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608856825886) (lf 123157516992608) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101264080) (lf 125351439925338) (lf 15101264080) (lf 15101264080)) (node (lf 1026906486007955484) (lf 8191246156226359771144) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 1946378261) (lf 100067101589548) (lf 1946378261) (lf 1946378261)) (node (lf 44535120453701) (lf 1080969471201968192) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 1103500665089097736) (lf 811091) (lf 811091)) (node (lf 117659959091286) (lf 936838887815544864) (lf 117659959091286) (lf 117659959091286))) (node (node (lf 1324114368627269638) (lf 7896071253637961613364) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 999913480378728646) (lf 116556688949320) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3244303) (lf 138000118136864) (lf 3244303) (lf 3244303)) (lf 963882479503720524))))) (node (node (node (node (node (lf 548869) (lf 1008918476045942860) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 918833285130944564) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553310987325458780586000) (lf 117654858416200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 138001863180320) (lf 3195157) (lf 3195157))) (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 954865387798429754) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 8855401042256591503444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490133) (lf 1103492972534120516) (lf 3490133) (lf 3490133))) (node (node (lf 10537312403) (lf 7896071240443822080028) (lf 10537312403) (lf 10537312403)) (node (lf 105015911309471) (lf 1080989267109216356) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806307) (lf 1080990361923141722) (lf 6778806307) (lf 6778806307)) (node (lf 85771235967004) (lf 6272559594774731063308) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 10537353364) (lf 100067101884460) (lf 10537353364) (lf 10537353364)) (node (lf 48933166964745) (lf 8265060184905422045248) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 1130488178260787212) (lf 2007267) (lf 2007267)) (node (lf 123157516910603) (lf 972874282441244704) (lf 123157516910603) (lf 123157516910603)))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 918833287144243252) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1117018059967332424) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 1103489671851704356) (lf 3227943) (lf 3227943))) (node (node (lf 647185) (lf 125352782102539) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 1080969475899916352) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 8486529211176512684116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506533) (lf 1103503968992739416) (lf 3506533) (lf 3506533))) (node (node (lf 1237015) (lf 918820094346887196) (lf 1237015) (lf 1237015)) (node (lf 1581232) (lf 8486367067296275890234) (lf 1581232) (lf 1581232)) (node (lf 13208400238163494748198) (lf 1035951068054077536) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 1026915279751708683) (lf 7010528436916257636364) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 14966579355) (lf 8265060173910305767468) (lf 14966579355) (lf 14966579355)) (node (lf 113263389532354) (lf 8412679173491640680512) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 137998641659924) (lf 2007253) (lf 2007253)) (node (lf 102260621656075) (lf 7674728331454972461094) (lf 102260621656075) (lf 102260621656075)))) (node (node (node (lf 11074117765) (lf 1026938372113596502) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 963869283418030132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1098997070630109332) (lf 954875278302806092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3391797) (lf 1130517866820010022) (lf 3391797) (lf 3391797))) (node (node (lf 2214731789) (lf 136347898544139) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 112162400714828) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 1026938369496268886) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391859) (lf 8191029983444245594120) (lf 3391859) (lf 3391859))) (node (node (lf 10067542152) (lf 1035913683048022044) (lf 10067542152) (lf 10067542152)) (node (lf 55531042054213) (lf 9150548933142830039098) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177933) (lf 1117019159881777254) (lf 16175177933) (lf 16175177933)) (node (lf 954862086109429812) (lf 7010456383720266088468) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 11208532131) (lf 1116987273641672748) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130777) (lf 1130500273559961622) (lf 16712130777) (lf 16712130777)) (node (lf 105559156588555) (lf 7969885257028256448574) (lf 105559156588555) (lf 105559156588555)))) (node (node (node (lf 1188959098322862084) (lf 126453166162010) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 1008905281033994292) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 1008918473831350348) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 1130512369932877872) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 918834390011314204) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 1117010367546851414) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338081) (lf 117656200757334) (lf 6510338081) (lf 6510338081)) (node (lf 3539327) (lf 7453250292487068925960) (lf 3539327) (lf 3539327))) (node (node (lf 102814874558611) (lf 85770363551772) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217785703672605851654) (lf 9150666026733141884986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584177088205799470) (lf 1130496974085505032) (lf 13503584177088205799470) (lf 13503584177088205799470)) (node (lf 98964502642699) (lf 7305766419586253045782) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 12148056197) (lf 100067638460468) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 112156226453576) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 1130511268944838682) (lf 3178761) (lf 3178761)) (lf 116553870278667)))) (node (node (node (node (lf 548899) (lf 1035940071326973963) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 1008905279020531764) (lf 1368229) (lf 1368229)) (node (lf 123709085573325) (lf 126450683035720) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293463) (lf 134704133701664) (lf 3293463) (lf 3293463))) (node (node (lf 112711552868493) (lf 1117015861950873696) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 102266796064826) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384981) (lf 1026937269984641108) (lf 14564384981) (lf 14564384981)) (node (lf 3490135) (lf 1130522266879852612) (lf 3490135) (lf 3490135))) (node (node (lf 117110136283283) (lf 918820090991411228) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565935550622) (lf 1080990366620844134) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007363) (lf 136347495776346) (lf 15504007363) (lf 15504007363)) (node (lf 1116978478823964700) (lf 7010456379322219577356) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 2214846491) (lf 837764097147093036) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 918839885556187200) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023651) (lf 1130496974353940492) (lf 2023651) (lf 2023651)) (node (lf 126456052113510) (lf 936853181466918944) (lf 126456052113510) (lf 126456052113510)))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 954862083089530932) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430150867) (lf 1117019159478976584) (lf 14430150867) (lf 14430150867)) (node (lf 3195179) (lf 1103496268921569316) (lf 3195179) (lf 3195179))) (node (node (lf 1187979) (lf 1080990361923141643) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 117659958689864) (lf 12550824099) (lf 12550824099)) (node (lf 745549) (lf 1026937271729553492) (lf 745549) (lf 745549)) (node (lf 3391851) (lf 630578716770140168) (lf 3391851) (lf 3391851))) (node (node (lf 1252047977422446598) (lf 954848890023739420) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 13356277955) (lf 954865381221662778) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 9150666047623862812768) (lf 16711999717) (lf 16711999717)) (node (lf 1080958477897957420) (lf 7674611223571009454092) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 999903581552459926) (lf 9150539918246993887276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112163810721930) (lf 9150548936441364922432) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147479) (lf 1130496974890811412) (lf 8121147479) (lf 8121147479)) (node (lf 102261695397899) (lf 7969786166841337839658) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 13221798021) (lf 117656804900950) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 1008905279020679220) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775721031) (lf 963882476483821644) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277113) (lf 1130507971483648042) (lf 3277113) (lf 3277113))) (node (node (lf 3288473609) (lf 774704903854850076) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161174) (lf 1008922876978135124) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105785658228184424664121374) (lf 117656200626262) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408249) (lf 747672307484590088) (lf 3408249) (lf 3408249))) (node (node (lf 14496743560) (lf 85770363420700) (lf 14496743560) (lf 14496743560)) (node (lf 125908377182403) (lf 102261695660090) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 1103458883646619656) (lf 15906480301) (lf 15906480301)) (node (lf 1008905281637974068) (lf 7305604289999667413014) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 15235113123) (lf 1008900882987483180) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 8855464081656258527296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007277) (lf 1130512368188047382) (lf 2007277) (lf 2007277)) (node (lf 1026926274868150283) (lf 8191291221909447508030) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 1188989885118226438) (lf 131948912263179) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4228243499) (lf 9150611980239078457396) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 1026932872340865100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260743) (lf 1103500667773452336) (lf 3260743) (lf 3260743))) (node (node (lf 10403094675) (lf 1008906382558887964) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 126456051843162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287299617) (lf 1026943867054456922) (lf 53332287299617) (lf 53332287299617)) (node (lf 100066028249116) (lf 7305793433487435923464) (lf 100066028249116) (lf 100066028249116))) (node (node (lf 837755303000948874) (lf 7896017206044386557996) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 127008023044291) (lf 954868679756546112) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723467824) (lf 1103489669972656136) (lf 202317723467824) (lf 202317723467824)) (node (lf 105565330604043) (lf 8191246163922941165590) (lf 105565330604043) (lf 105565330604043))) (node (node (lf 125906229502117) (lf 100067638591540) (lf 125906229502117) (lf 125906229502117)) (node (lf 778319) (lf 963886874261880904) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1130517866014703642) (lf 3293449) (lf 3293449)) (lf 126452897726536)))) (node (node (node (node (lf 1204357) (lf 1080976068271767563) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 1080962874132201524) (lf 11879620745) (lf 11879620745)) (node (lf 123709085556881) (lf 1026943867054456904) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178785) (lf 138003608223776) (lf 3178785) (lf 3178785))) (node (node (lf 112711552966797) (lf 123153758814219) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607889) (lf 918839889314283584) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 1117009263874228308) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277151) (lf 1130517868967493702) (lf 3277151) (lf 3277151))) (node (node (lf 12147925125) (lf 7896125283639350624284) (lf 12147925125) (lf 12147925125)) (node (lf 4362592289) (lf 136351656640618) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542244) (lf 136347898544218) (lf 195719848542244) (lf 195719848542244)) (node (lf 864785690750451719) (lf 747674506507845644) (lf 864785690750451719) (lf 864785690750451719))) (node (node (lf 2080595991) (lf 864785692495446060) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 8412670166292385923136) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 1103490769752735756) (lf 2056403) (lf 2056403)) (node (lf 136351656640523) (lf 936856480001851424) (lf 136351656640523) (lf 136351656640523)))) (node (node (node (lf 2483101701) (lf 1117009265149542484) (lf 2483101701) (lf 2483101701)) (node (lf 102266058326154) (lf 954862084163272756) (lf 102266058326154) (lf 102266058326154)) (node (lf 14430134419) (lf 8456585288) (lf 14430134419) (lf 14430134419)) (node (lf 3440941) (lf 1130496976098770982) (lf 3440941) (lf 3440941))) (node (node (lf 1302667) (lf 131950724382826) (lf 1302667) (lf 1302667)) (node (lf 3557187605) (lf 12214681672) (lf 3557187605) (lf 3557187605)) (node (lf 794653) (lf 1035944470984310868) (lf 794653) (lf 794653)) (node (lf 3285391) (lf 7674476113383164837896) (lf 3285391) (lf 3285391))) (node (node (lf 14429708439) (lf 963856088204754972) (lf 14429708439) (lf 14429708439)) (node (lf 13624729795) (lf 8486421110491804434490) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 9150621013826612281444) (lf 2040039) (lf 2040039)) (node (lf 94567329153068) (lf 7969786150348663422988) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 10625756967207516225564) (lf 963864885371519020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5436448843) (lf 1035933474257322048) (lf 5436448843) (lf 5436448843)) (node (lf 16712130791) (lf 1130514567077117972) (lf 16712130791) (lf 16712130791)) (node (lf 102263037575179) (lf 8191210146121038413866) (lf 102263037575179) (lf 102263037575179)))) (node (node (node (lf 188423) (lf 123151745499147) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1080962874132348980) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 1026932871938129996) (lf 52232641470487) (lf 52232641470487)) (node (lf 3440955) (lf 1130512369530224682) (lf 3440955) (lf 3440955))) (node (node (lf 5436219409) (lf 7822230220953321111580) (lf 5436219409) (lf 5436219409)) (node (lf 8120705077) (lf 1080980471016194132) (lf 8120705077) (lf 8120705077)) (node (lf 123160269340878) (lf 9150593984532266614870) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506553) (lf 909801896485847048) (lf 3506553) (lf 3506553))) (node (node (lf 50029725442067) (lf 8855446047466539712540) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276964839618) (lf 1008908579568877626) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584178255) (lf 1130488177992351752) (lf 7584178255) (lf 7584178255)) (node (lf 1035926877187244043) (lf 999881586956828694) (lf 1035926877187244043) (lf 1035926877187244043))) (node (node (lf 10773132750418740527108) (lf 1116987273641803820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1062962225558880396) (lf 8855473088855513284672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3187075) (lf 1130525562327777302) (lf 3187075) (lf 3187075)) (node (lf 105560230330375) (lf 7969930296323065118788) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 106507) (lf 136348770959450) (lf 106507) (lf 106507)) (node (lf 516143) (lf 9150620987438333214772) (lf 516143) (lf 516143)) (node (lf 53332287348821) (lf 8855473095452583051340) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195211) (lf 1103490773108179006) (lf 3195211) (lf 3195211))) (node (node (lf 14161207443) (lf 1080963976596946972) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244527) (lf 12214845530) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101313240) (lf 1117015860944044122) (lf 15101313240) (lf 15101313240)) (node (lf 85770967400476) (lf 7453376393276635529224) (lf 85770967400476) (lf 85770967400476))) (node (node (lf 18143888236557) (lf 837769597792239660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575395639430) (lf 1026926274868215872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506990543024) (lf 1130514566271811592) (lf 132506990543024) (lf 132506990543024)) (node (lf 112162400469003) (lf 8191120065332397817882) (lf 112162400469003) (lf 112162400469003))) (node (node (lf 1324083581831888902) (lf 837768493851426868) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13893198023) (lf 116555346772040) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 134701314785312) (lf 3260685) (lf 3260685)) (lf 954875280248963148)))) (node (node (node (node (lf 1335431) (lf 116557292978260) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 918833286070501428) (lf 96768164659336) (lf 96768164659336)) (node (lf 1008921229322190992) (lf 1117015860944044104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293473) (lf 1103478676735262756) (lf 3293473) (lf 3293473))) (node (node (lf 7527046286980976582794) (lf 1080989262411497483) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 1008911881861857344) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867454570708) (lf 1008922871877861460) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375461) (lf 1130522267282505802) (lf 3375461) (lf 3375461))) (node (node (lf 117108525670533) (lf 8486421093999130017820) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953567408) (lf 136351656689784) (lf 12953567408) (lf 12953567408)) (node (lf 15906676901) (lf 1026943868799320160) (lf 15906676901) (lf 15906676901)) (node (lf 954857688062918700) (lf 936825693675978764) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 6375596055) (lf 864785694911365164) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 9150539929242110165056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 1130517865075179532) (lf 1728691) (lf 1728691)) (node (lf 102259413696523) (lf 7969759141945038684196) (lf 102259413696523) (lf 102259413696523)))) (node (node (node (lf 2483200005) (lf 1008923970718318603) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 963869282344288308) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 954875277229064268) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244337) (lf 1130511269750145062) (lf 3244337) (lf 3244337))) (node (node (lf 1695903) (lf 1117024658043895920) (lf 1695903) (lf 1695903)) (node (lf 134152566751396) (lf 954875283403079756) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 3457393) (lf 6124994647185017716744) (lf 3457393) (lf 3457393))) (node (node (lf 7896026205551422750854) (lf 9150548916650155622428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8338874188302428700867) (lf 7896161328929044070458) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549855972) (lf 1080989263351119972) (lf 136355549855972) (lf 136355549855972)) (node (lf 98960878764043) (lf 7674737324360576057356) (lf 98960878764043) (lf 98960878764043))) (node (node (lf 1335331) (lf 1008900880974168108) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 105561572720704) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781943) (lf 1103472078725873686) (lf 16577781943) (lf 16577781943)) (node (lf 918839886428602432) (lf 7305793463174249873470) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 1237127) (lf 125353654517850) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 8486511179185817124916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215052822) (lf 1117004865827717196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244351) (lf 1130525563669954602) (lf 3244351) (lf 3244351))) (node (node (lf 11879456905) (lf 810733701947621404) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 1008923976489762902) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1026938371241181270) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359103) (lf 7674584199774221926408) (lf 3359103) (lf 3359103))) (node (node (lf 85231410240267290920763402) (lf 1026906485403975708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839556) (lf 1035930177333149754) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523702375) (lf 1130493675550572552) (lf 8523702375) (lf 8523702375)) (node (lf 98965375500340) (lf 7674593214670058078230) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 125906229436579) (lf 100067638313012) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465223) (lf 105561572851776) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 1130494776270176282) (lf 3293443) (lf 3293443)) (node (lf 105562176995392) (lf 8191291226307494019142) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 1155211) (lf 1026943869403299936) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 9150666023434607001652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 963886874530332756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211601) (lf 1130522266477199422) (lf 3211601) (lf 3211601))) (node (node (lf 46732801122323) (lf 8264979100320919928860) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732696719620923834398) (lf 1080987068085960800) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1859683) (lf 1080989262411497562) (lf 1859683) (lf 1859683)) (node (lf 1026906486276390940) (lf 7674755336560062316552) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 18143888187405) (lf 1008906383632629804) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1116998268757803072) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 1130522262853320712) (lf 811059) (lf 811059)) (node (lf 117659959124054) (lf 891803990382395424) (lf 117659959124054) (lf 117659959124054))) (node (node (lf 10847144907794593103878) (lf 864790090541957172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 117653784674376) (lf 1712209) (lf 1712209)) (node (lf 3260687) (lf 134701985955872) (lf 3260687) (lf 3260687)) (lf 963882476215304203))))) (node (node (node (node (node (lf 286731) (lf 1026932871938015243) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 954862082686779444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901283135817486237712) (lf 1117010363385823304) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162391) (lf 134703462531104) (lf 3162391) (lf 3162391))) (node (node (lf 80999653353768227677749252) (lf 123152416636939) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 102266795933754) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 9150548947436481200212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359063) (lf 1103496271069052996) (lf 3359063) (lf 3359063))) (node (node (lf 12147925139) (lf 864776896402423836) (lf 12147925139) (lf 12147925139)) (node (lf 864796144299327646) (lf 1117018064128245860) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 1117019159478976602) (lf 15504023779) (lf 15504023779)) (node (lf 1080949681804935196) (lf 7010429357724455305228) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10537353356) (lf 7084387488397454164012) (lf 10537353356) (lf 10537353356)) (node (lf 48933703852101) (lf 8412634137495366893632) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007251) (lf 137998104789004) (lf 2007251) (lf 2007251)) (node (lf 123157517262944) (lf 999895880608120864) (lf 123157517262944) (lf 123157517262944)))) (node (node (node (lf 1335443) (lf 1026937272333533268) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 125352782102600) (lf 5839167571) (lf 5839167571)) (node (lf 3260711) (lf 1103490771363348516) (lf 3260711) (lf 3260711))) (node (node (lf 385055) (lf 125353654730852) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 1116998272918945856) (lf 12550856883) (lf 12550856883)) (node (lf 12765570287405265141786) (lf 1026937270387376212) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3539301) (lf 1130525566756962392) (lf 3539301) (lf 3539301))) (node (node (lf 1252017190627065862) (lf 954848888949997596) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1597507) (lf 864793390150582330) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1080987063388291168) (lf 15503777959) (lf 15503777959)) (node (lf 1035922479140667403) (lf 7231889365801174908940) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 12819095703) (lf 7896161321232462676012) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 8486466149786613104704) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 1103472078591655956) (lf 2007221) (lf 2007221)) (node (lf 1008908580172857402) (lf 7674737338654227218470) (lf 1008908580172857402) (lf 1008908580172857402)))) (node (node (node (lf 13221601413) (lf 1035945568885194763) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 8855401024664405458996) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1098995421161226388) (lf 8855392030659290234956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3473717) (lf 1130522264866586662) (lf 3473717) (lf 3473717))) (node (node (lf 3288473613) (lf 136348771008632) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1117004869988712524) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 1035945568885227606) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506547) (lf 693629111553441800) (lf 3506547) (lf 3506547))) (node (node (lf 118757323341960) (lf 85769021243420) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042086981) (lf 963872583295090746) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 1117024657037197418) (lf 16175177901) (lf 16175177901)) (node (lf 954862086377865268) (lf 765693303332274196) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 11476967587) (lf 94566456442924) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 9150593972437638709312) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905708437720) (lf 1130507970141470742) (lf 136905708437720) (lf 136905708437720)) (node (lf 1008911878707740736) (lf 8191246185913173721150) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 9740205138888510980100) (lf 9060565082) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 8486529193584326639668) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 8855446073854818779212) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162439) (lf 1130514568956166192) (lf 3162439) (lf 3162439))) (node (node (lf 1812111379) (lf 954863187030343708) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 117659959017558) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018385) (lf 9150666042126304673878) (lf 53332690018385) (lf 53332690018385)) (node (lf 123154362793995) (lf 7231979435594699227144) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 6862900449933387776138) (lf 9150666010240467468316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821732469624815622) (lf 1080966173606936634) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584177087937364014) (lf 1103478674856214536) (lf 13503584177087937364014) (lf 13503584177087937364014)) (node (lf 98965375664180) (lf 7969849206241004863510) (lf 98965375664180) (lf 98965375664180))) (node (node (lf 15369412773) (lf 1008906384169500724) (lf 15369412773) (lf 15369412773)) (node (lf 647243) (lf 1026932871938015304) (lf 647243) (lf 647243)) (node (lf 3211529) (lf 1103490770692259866) (lf 3211529) (lf 3211529)) (lf 123154362794056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246598220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 1026919677798449204) (lf 11879637129) (lf 11879637129)) (node (lf 132505178595533) (lf 131948912263240) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162395) (lf 138002668584992) (lf 3162395) (lf 3162395))) (node (node (lf 95118293049477) (lf 1117015860944044043) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 1116994974384062522) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930391) (lf 1035944469373599828) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359067) (lf 1130525565414785092) (lf 3359067) (lf 3359067))) (node (node (lf 10537312389) (lf 963856087936204828) (lf 10537312389) (lf 10537312389)) (node (lf 105015844192414) (lf 1117019163639873638) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007331) (lf 8456585306) (lf 15504007331) (lf 15504007331)) (node (lf 85770967695388) (lf 7453178237092054122508) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 2214846487) (lf 864785691287486508) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 7896161332227578953792) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023635) (lf 1130500272888872972) (lf 2023635) (lf 2023635)) (node (lf 131953610252400) (lf 972881979022753824) (lf 131953610252400) (lf 131953610252400)))) (node (node (node (lf 1089541) (lf 116555346771979) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 8265096207105371308084) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 126452293746760) (lf 14295916739) (lf 14295916739)) (node (lf 3244331) (lf 1130517866685792292) (lf 3244331) (lf 3244331))) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 12214550600) (lf 12550824083) (lf 12550824083)) (node (lf 745501) (lf 1035944469642133588) (lf 745501) (lf 745501)) (node (lf 3441003) (lf 6124949611188743929864) (lf 3441003) (lf 3441003))) (node (node (lf 10256777031044682629126) (lf 8855392004271011168284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 963872580610621498) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 1080987064327864416) (lf 1892581) (lf 1892581)) (node (lf 1116987273641295883) (lf 7969759128750899150860) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 53330676293661) (lf 954857687458938924) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263322349706) (lf 963875881829974080) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 1130500273425743892) (lf 8523800679) (lf 8523800679)) (node (lf 102263910383674) (lf 7231979454286396899370) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 7231862348606289805445) (lf 117656200593419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1026919677798596660) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 8265105227498765598796) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309881) (lf 1103489672254357546) (lf 3309881) (lf 3309881))) (node (node (lf 5435957257) (lf 8264916049926136627228) (lf 5435957257) (lf 5435957257)) (node (lf 1107986125593821334) (lf 1026937275487649876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658223678075989245982) (lf 8412724221582542372950) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424633) (lf 765686706262507528) (lf 3424633) (lf 3424633))) (node (node (lf 14496727176) (lf 8412724189696705167388) (lf 14496727176) (lf 14496727176)) (node (lf 125908377247941) (lf 1080966172667232314) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080994217999302828) (lf 1130480481410842632) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1008905281906409524) (lf 792716001010778134) (lf 1008905281906409524) (lf 1008905281906409524))) (node (node (lf 8338730055520019054755) (lf 1035922479409578028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697860) (lf 9150611986836148224064) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16779215084) (lf 1130514567211335702) (lf 16779215084) (lf 16779215084)) (node (lf 1026926277485690944) (lf 8191327250706466537534) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 1122437) (lf 131950724382810) (lf 1122437) (lf 1122437)) (node (lf 385067) (lf 1026919679543509044) (lf 385067) (lf 385067)) (node (lf 9076798002144061472918) (lf 8855464088253328293964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293511) (lf 1130522265537675312) (lf 3293511) (lf 3293511))) (node (node (lf 14161191059) (lf 1026920781068402716) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 12214681690) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738332016672) (lf 1035951066443415642) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 918820095219302428) (lf 7453367386077380771848) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 837756402512576650) (lf 810742496966901804) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023109831) (lf 963875879145504832) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177937) (lf 1103490769484300296) (lf 16175177937) (lf 16175177937)) (node (lf 105565331218496) (lf 765696601867157530) (lf 105565331218496) (lf 105565331218496))) (node (node (lf 125906229436549) (lf 1080963978207559732) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448523) (lf 116554273030216) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 1130525562596212762) (lf 3178765) (lf 3178765)) (lf 126450682888203)))) (node (node (node (node (lf 1335429) (lf 1117004865827602443) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 1116991671688036404) (lf 1450149) (lf 1450149)) (node (lf 132505178579089) (lf 1035951066443415624) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211553) (lf 1103473179177041956) (lf 3211553) (lf 3211553))) (node (node (lf 6346382602072256233604) (lf 1035953265466703883) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564863632) (lf 954868686333313088) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 116556688998484) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 1130522267014070342) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 918820091930968092) (lf 14295408773) (lf 14295408773)) (node (lf 35738356162593) (lf 12214845546) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 8486529217773582450784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 864785695783780396) (lf 765688905285763084) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 4228112411) (lf 8265006130714777223212) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 12214919294) (lf 936857579513495584) (lf 12214919294) (lf 12214919294)))) (node (node (node (lf 4630585349) (lf 116557293273172) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8855392017465150701620) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1117024657037197384) (lf 1744981) (lf 1744981)) (node (lf 3457325) (lf 1130500274633703462) (lf 3457325) (lf 3457325))) (node (node (lf 1695883) (lf 136348502524010) (lf 1695883) (lf 1695883)) (node (lf 3557072917) (lf 131953610063944) (lf 3557072917) (lf 3557072917)) (node (lf 696397) (lf 1080980466318524500) (lf 696397) (lf 696397)) (node (lf 3309935) (lf 5682272789415183171592) (lf 3309935) (lf 3309935))) (node (node (lf 14429905047) (lf 8265105201110486532124) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 918836585679126586) (lf 14161600707) (lf 14161600707)) (node (lf 1974501) (lf 1035953267077333092) (lf 1974501) (lf 1974501)) (node (lf 100067638829108) (lf 7453340366678639755276) (lf 100067638829108) (lf 100067638829108))) (node (node (lf 87046201075363972919820304) (lf 8855401020266358947884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 105560230543424) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 1130488178931875862) (lf 16712130775) (lf 16712130775)) (node (lf 102263910547514) (lf 7305766433879904206896) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 319495) (lf 123154631229530) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1116991671688183860) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1035940071327088716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473723) (lf 1130514568553513002) (lf 3473723) (lf 3473723))) (node (node (lf 9731940489) (lf 810733700873879580) (lf 9731940489) (lf 9731940489)) (node (lf 20938489908) (lf 1117009268035223636) (lf 20938489908) (lf 20938489908)) (node (lf 1008928926440472734) (lf 1008923972731666518) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3187075) (lf 936823494652723208) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284410613892) (lf 1035930175990972474) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584178223) (lf 134699301470216) (lf 7584178223) (lf 7584178223)) (node (lf 1035926879670681652) (lf 7305649325995941199894) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 11611185315) (lf 94566456573996) (lf 11611185315) (lf 11611185315)) (node (lf 1062963875027648652) (lf 1035933475868033088) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195139) (lf 134700509429786) (lf 3195139) (lf 3195139)) (node (lf 105562176831552) (lf 8191291225207982391364) (lf 105562176831552) (lf 105562176831552)))) (node (node (node (lf 221195) (lf 9060728922) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1080962874132480052) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 1117004865827848268) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244363) (lf 1130512370872401982) (lf 3244363) (lf 3244363))) (node (node (lf 12013756563) (lf 1116992773615976476) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1026943872557416544) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101313232) (lf 123153758814298) (lf 15101313232) (lf 15101313232)) (node (lf 1008892087498440732) (lf 7674737322161552801800) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 2214830107) (lf 864791195556511788) (lf 2214830107) (lf 2214830107)) (node (lf 1035945575865442438) (lf 1035933474257174592) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 974947) (lf 1103496267042521096) (lf 974947) (lf 974947)) (node (lf 116560447463508) (lf 7969849208440028119066) (lf 116560447463508) (lf 116560447463508))) (node (node (lf 10847144907794593103878) (lf 864790089333997620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 1080980466318344264) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 137999849668640) (lf 3162383) (lf 3162383)) (lf 954875276826345483)))) (node (node (node (node (lf 1597575) (lf 116554273030155) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8265060178308352278580) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 123153758814280) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195173) (lf 1130500274499485732) (lf 3195173) (lf 3195173))) (node (node (lf 139271) (lf 1080989264223535204) (lf 139271) (lf 139271)) (node (lf 12282405043) (lf 1026926280371372096) (lf 12282405043) (lf 12282405043)) (node (lf 6376087627) (lf 8855446078252865290324) (lf 6376087627) (lf 6376087627)) (node (lf 3391845) (lf 1130525565817438282) (lf 3391845) (lf 3391845))) (node (node (lf 117110136348821) (lf 918820093004709916) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953567408) (lf 7896071256936496496698) (lf 12953567408) (lf 12953567408)) (node (lf 9003074083391570215076) (lf 1035951066711900256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 954857684640038923) (lf 7231862344203410636812) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 6375858207) (lf 954857684640268332) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385855918090) (lf 954868682575216704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 1103500665357533196) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918836583665713163) (lf 7969786163542802956324) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 9463472261) (lf 1008923973604081750) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704818709) (lf 8265096220299510841420) (lf 5704818709) (lf 5704818709)) (node (lf 3260721) (lf 1103490771497566246) (lf 3260721) (lf 3260721))) (node (node (lf 927828394321723526) (lf 1117024657037197323) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 134152566751380) (lf 963882482657837132) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690034775) (lf 1080980467258097748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 7305586267904576503816) (lf 3482023) (lf 3482023))) (node (node (lf 10134659209) (lf 963856090620674076) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 954865381624414266) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1117018060370149476) (lf 7181262891) (lf 7181262891)) (node (lf 98965375221812) (lf 7969903243938975268876) (lf 98965375221812) (lf 98965375221812))) (node (node (lf 2617548835) (lf 1035922479141044268) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 8412724209487914467392) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577650871) (lf 1130493676490096662) (lf 16577650871) (lf 16577650871)) (node (lf 954868683447631936) (lf 7674728344649111994430) (lf 954868683447631936) (lf 954868683447631936)))) (node (node (node (lf 1368199) (lf 126450683035655) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 1008905279691817012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 112158642487372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277119) (lf 1130507971886301232) (lf 3277119) (lf 3277119))) (node (node (lf 14026940553) (lf 8855247889082935050268) (lf 14026940553) (lf 14026940553)) (node (lf 1414164371814629402) (lf 1035945574254035030) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609909481630) (lf 9150621006130030886998) (lf 122609909481630) (lf 122609909481630)) (node (lf 3383707) (lf 7231871349203642138632) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1035913683316555804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 1080966172667363386) (lf 1630279) (lf 1630279)) (node (lf 8523702351) (lf 1103473177297993736) (lf 8523702351) (lf 8523702351)) (node (lf 1080962874132037643) (lf 7305676347593705472022) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 12148121765) (lf 918834391621926964) (lf 12148121765) (lf 12148121765)) (node (lf 6376005711) (lf 9150666030031676768320) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 1130496975293464602) (lf 3318163) (lf 3318163)) (node (lf 105561572507659) (lf 8191327255104513048646) (lf 105561572507659) (lf 105561572507659)))) (node (node (node (lf 1269899) (lf 1026943867054456843) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 1080962875072053300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 8265105231896812109908) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244369) (lf 1130525565012131902) (lf 3244369) (lf 3244369))) (node (node (lf 46732801187861) (lf 837755299711893532) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405495) (lf 1117015865104990304) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 1117018059967332442) (lf 6913040483) (lf 6913040483)) (node (lf 1035913685262712860) (lf 7969930263337716285448) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 1946329101) (lf 1026920782142144556) (lf 1946329101) (lf 1946329101)) (node (lf 40136939708425) (lf 105561572573248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 1130525561388253192) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 12214550539) (lf 936839987327189024) (lf 12214550539) (lf 12214550539))) (node (node (lf 12282290339) (lf 8486367063997741006900) (lf 12282290339) (lf 12282290339)) (node (lf 53331750395977) (lf 1008923970718318664) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293455) (lf 138000520839200) (lf 3293455) (lf 3293455)) (lf 112156226453515))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414e829827ea1f337746f58523203637a287bcff10d3943d674a90e71d4543ce28a90738afe41cc34e50f18ab2154468750ef808a025a876c07900ae070c86b82290c4643ae36c862ca1d30fc405f5015a02a1892873c3f9215d43962a98d08a1c717dc36b85eea1c301f401f8096a1bf17245ae855316ad43561c081411cb5175601890dd00d207dc2f2800d0baa199c1b2506d87de41b2338c3e707d63a422efc67121ae18a486e85df1aea19bc86a46718b923774721853f06562d5c681836502b2178633880ab0bc2180286ec6210c5217542ef85e50cde42d2858d0b104d217248598ddf1caa39646b283eb0ad634145ac81590bb702ac2fb85fb0baa176c2f2866b216b42d403450db80ae016472050d9837a08d286bc1c303ed433686681a7212d43561958364a1a7032c6ff506d80fa41b2868c6410c4d433e31380e90c81433604f90a78b92165c2c582cf214d432e2918364a1934114860c027046942e602b85c903ea41640de82351c9542be23384dea12b00c4032508187ce0fac82bce6720363992464c07f20ad176680d8e98813f027c84a90710bb2363472580c700ea09a42e483251bf60c2418582c7031606ac0d18dc31cba42046ef45d9813e42542e4807904de4304192830906160b1c0c581ab0346061c857823b21720fb4063823b0bb236ec6db8319119142e670a8def217223260ba88c88bb301541378079015617ec2ed8609024e17640748dee8bb30154093812d001203a422b85d91bd2406c6f550af9b0e360c6d090af1b09431e03290c58002049a140c2810155430604f90c11b1d430e07490aca18309bc03c85c9064a37fc184830b018a0b1c0c581ab034637147388de121030fb40ba9080813f083404f50bfa16e02aa85ec6c90c112f565f08bd90aba2f5285dc0d10632415285cc3191c2942de30490158d9217ea320d015024d0a062ff82810bbe190285ac00506c942ce03b80791bbd42c606a80cd1af1027e2e4809f208d426e36b8606813f172c03e90a504b602c40c581ab034e068c858807904de027c70f8dbf1bb637cc71980d107da42046d4c07d02e205cc04b80431b51027e03e90a5216209bc03c81a70356062c04f8dff1b8a39c41f69051042635a2840c0552101414602a8035019618ae03280ab038341442f2409f80fa429485881c10346069c0d5818b017a172c12d8239013e0c94315409f80fa027c06880d50bb2383c8368e0a8c5709bc03c862b1bb236ec70a80e900aa0fb42ec80ab1c1617ec80d85db1c12182438ac457025d18ae1378079213618ec2ea85f70c5608a418c8715133a157c055509b84de426a858c1a3034e06ac0c58e4b1bbe370c72e8dfb04d201dc857c0e900aa0fb406890ad815642ae2fd85db2153182409345d984de01e41f3853f138208a431685d90bf202ac0688dd9094a3852853c325061142962e481c90469405e80b827ca147176c3129058a0d341a405550a181d2049a83bd0770c41427e0ca8126a13b00cc032509b863209f284cc6d70c41425e2e49046a12b172c2e4825d04c242460409090a1270984848c1c70469423e36b8666a0d341a42ff50498b924122846c5c9061602fc18883d9211706c4844c0ab210f414430a50858b9201fc0b550838b920c3a35ec5970b16017402f82cf0d79420607480ab0bee17e42fd85d50bb2176c30a86110c1206cc0af84bf025141fe0d19044a0fb07d483dc60b0d6a189a83cc12700ca181c83bc6d70bc941d61088324a0e71b7c36150718b9241be0408230a0db0f0c1d5500d81064032835c055024d075615b803d03a941a60fa90678bbe18a2832c3ef09ed1ab636d86aca0c7034c0d850618c5202ac2ef85fea0bf172418550578b92415a82ec5c90461416e03f9056a0b3070c0fa505781e205ba82ac27d20a702ac31d90518dae17da827c2170649413602180968d7b172405c830e8bc7178c35e504b897a13da824c0dd208f0c9418550458b92410e03f816ea0830fe426f503f8b4a122c2e3503d8932408281dc5a50b9d40e6038814ca06f04dc16750358b56170a819c5a90ba5191636d8644a0630444817c5a7205d11662d9836108b140be14f82bea05b16e4810502b8b6e168424985c6a05304442d082a1057d409e0898184a04b1694216848d02261112811c5a50542046415f50218b42171a347c6df0d1d1a1e36f86868847172417682ef055a08ba14ac295017d106e20d80b30845407e178901d8102071c11743a7866a0e9a80dc08307ea0cd41d750198b4e0af280bc6210dae18ea178c5c905e1405635a860aa0270a8415e5011816e02ec016500f80c20fd41b8500d87ee0eba805c5b709a940262c6859908d5401e1f98420a00b17245b1446f8cce1b5c33d43a781060fd41d3446988de163c234500387e6108405884daa00335d42528d7e9ffb020c1978ffc9fff0fc426cc061065a0dca26ac4d9017a13527fec3bf07de0e9a0f7c3f106e107760f781dd00593fee366869f8db61a7a7fcc5950b0e3fde2a685ce9feb16742c78203059d3fce2ce858f0342068c1664ff18dbe1b727f7cfef193e11e46694fef88fa120c6424fed885e10c401645578aaa155c0554feb84f215b27f4c1c9040d3f9e7f3847d08fe2dca7f3cb6f090e2e8a7f2cfe5155a121c56e4fe588fa11fc5584fe384f209021c7c361071d) (ReplayFast.packedGroup 6 0xa1414881a70356270483889d31bde377c26284c10c3a26d44e4820f092205322e3c103098e171c142829120e2274c6ef82110c3b3774135855921d9171e08182bd0b2e162c2e4830b034e0b3c2e4830b035637bc0d38db7031602d46ec8209041e42946ed8d551bbe42cc1f6826f20a1131e15e85970b1617244eb828506120c2c0d38211059d0af626385970b160af46f185c7050a42542c1460384060b2a2e3c5970b1642544c04583962e0bdc55142bd8c0a0c842cb858b059a2a8c2cb858b059a085c2c185970b160af44f682d5162a171c24c849b15a612c457d44c78b92262414482850c0617245af900506120c2c0d386510ab2080c5ab41038b2e162c2e48103200a131c30e862f0c0a41240d1830b059e0a441018b5f0ab22d5a317c23720e2131c2e481030f5a1eac6ef82111bba09ac0e1822b214618ba328c5970b1617241678a8c8c3b131c08186038b2e162c2e490951519131e08190cd098e18142cb858b0b920b3454644c7820643342e48de31bc20c7c14ec313164d08860d382ce825717240d190468207165c2c585c90256040c302904903460b3c83a830a82d7074c12341038206343c25584af1976409c4b24103846e04ac8388ddf044242cc35e829d0206196c33286e502d608e411e8de11b0a01f406c8dd9098e36dc88080550c061a5c31490591bba083c6aa80cb006a414403283d90bca02fc36b81ab0c0e37bc264812c8c0737646db80552202036403e85970b161724306861d223a04b4021809702e213940da81b30622032c1848d55041e0b3a272c5b10986174a263d0711bbe17240d3830f06160b1c1888ddd00ae416431486210d2e1b5c30e864900fa0b6416b9033056e064c6d184e5008606d40b8809682d708dc09590711bbe088485981030ca21b7c32185c91bb605ac0d3830f06160b1c6ee805720b218a434b85ed219a08546ec8d5501964514032829b00660ae20b5c5970b1617240b5830f041a0b3a0b5cdb70b2e162c0c581ab1bde37640b5860315dd05ae02a84c5098e04b430586b50bfa189c0559059019637741058d5482570a746f186051b8e015411b905d1c9a08848a58e3920b218a434b860d0b2e162c1698aef02d604ac822818b034a39fc262812c82570a746f186051b8e015411b905d1c9a08848a58e3920b218a434b860d02d6040c32d86650dca038c093812b033a16c42e9514b8c0a165c2c582cd0422397c18f8aa3063238028a0c3e71cf1417603f905ca273083471150498b9236060d1830e919306f4119410382060a76179829d1b0218144644d81846e17248378dde853b0bcc6c0904905ee0a7410b829d0b2e162c18f8aa3041a0b2a14ec5970b16376c11c8de1212a0a72824c2f3162e41246ed82391bc2165c2c5909584220b2a824c2f30b2e162c16582091bc20c7c1898bdc9b03181417988c982d60bdc30285970b160b3414ec321154505ae2cb858b059a2c5a081c5830b2e162c16f82e1053a0a6c1108103162e29ec15f82bd02d644c430282cc82d7165c2c585c91bc605ac6aa91450616069c301c2cf0412027a0b5c5970b16172410582152271040e0b581032282355411b90490b06165c3018185057e43846c088dc8c073764301818b034e36dc02a81270c0e182c36b86b50c92189c16b9059063237741078de08c07165c2c585c9061e0c2c192820f027e0b3a081c2371bc635ac4648d910c0a371c700818f228e36c402a81270c0e182c36b86b50c06189c0819059007a38e41058e22919308f411d8e23042a397a0b5d0951bc63804065816a8c0b0684464416ba292014c11b80650bca179c36b86d90c42181482c8e390206364411e823b1c46082472f410380fe17248a38db1020605c40b5816d0162005404b514780fe17248a3514980fe172401880331b2236c48a3c0ed030205b284ac05300f217248a09145061602f40c581a7035636dc6f78dd90196049c303860b0dae1ad42f285fd01560fa41f283df212a37aa8a2c05306220c946ec80cb05ae193c32686970d6a17b4313806520b200d46ee82091bb545062e481a322820c2a8a1c085031145060d188c92262160c2cb858b0b920c94148830f057e0b3c1018a77227f156453846dd8dbe1b74819513d9bbe14fc6f5504981624122800d0011aa944ee0749112a2730b3c0d39046a26f098c1328e34a26b09dc866511587d20f9488a513381ae4382898c0ed20fd413605880b52099360689891331b0205cc6c2513382fa05d46d151319b4a37640bc8d86a25f382c0c78dcea20344046db818d1b7519060c58dfb031a063c6ef88c91b85158e3208562a23b049c07480e51b45158e02b85fd0c4e02ac2b181fca1ff447487f8d8ca25b06ac05f5095a12a4412895ce5720363952894c3ab220a0ec4893c031011144960e1852303f9448e02b905903f6148c72a51218d92189288fc1271b85447611f823b1c35446e30c90c98d9217a284ec057213901ce2e4807300ee01e46ee8e350346432288cc53f1c85445e1f383eb222b390c80d8e40a2270154888c0ab216e04ba884c0e301d24422887c44b08ae137c724510d8dbe1942885c32f07ad442683f8ddca20f02f418751058106406c1d58d9707863a52881c0d1019a35625eacbd317aa15645ee5101831e06546ec50ff8472362287ece430a463a4287dc6d90be1)) (q (ReplayFast.packedGroup 6 0x1352017c0cb01ce062c029816d03e6377403b90a10c0e182c36b86b50bca17f488b80ab005e160e70c82fd806a0192017c0cb016202d40298065005e00c46c58253012e38dc1279136844700c411142f58196099483c422382ea021a0b6c16d03e7032c0c5827320f105b6073818702e2032c092818b017a02d40298ddd00ee03a485086070c16182436b86b50d9217942fe861302ba057c0b68e4320360eac83683c51c82391471e8383006e019a0b6c0770316165c2c584a51c9206ac1698e390b060bd41cb80aa81cf062c05e80b50b2e162c2e48605034606940f982fd04460b4c8ac8e391c9237dc8b991711c6a417411a8237004e00ac0b683af02e2390c03d80e7062e45b471b916922ba1ad46c585f5010d039e8b99159036243bc30d80e70d6a36ac2fa9147010e362a111c2fd034a18148aa9161107a0fb4111483d8b16165403c807500f637ec6c68e572256406c836845708e213dc72c84eb1079088e8aa82fd0346062c02982231c9a37ec0658275015617ec85f86c9000242a285fd1551bf6032c029917e8447460417e81a30316014c11180012292049c13690be8447460417e818b016a014c2e4822302da038c093860b0d6a17f48bd518181864602131c26d04c6397a111c17122c2062c0298223230245ec17e81a30c0a062c02985970b1617dc2fd85fd0dae1b2435a86150c12049c09680e5230645a40d984c3059a2bd28c1cd87228e36928c0c1510206032c0678e0f1b0e41b48bec53f1c15088e0b881510206062c02980c322fa088c315517f8bee1b5c2f28064a2fb030c0c58053010e17c436c85f922f709bc0555161a2aa0bf40d281a30316014c73f8e151cba032c03c826d22f602ac2fb85fb0dae1b2430a8609062a45828bdc1a522f30f9c74f901b07d63a628bbc53f1d3d45c60f99115034638e48ac81510206062c029807904da02ac2fd86c90cd645c488c5173806200cc6c591471b5545c60f9911505fa02f405a805320360ebc7208327065e115c1b1837f1c79459e18b8282a2c70dfc1b242fd8c0a06946ea83e90346371c0f98dc122aa370c1368dbb0196062c0298079015617f435a865f0ba20c5417e50d189d6102a0f9c1a5034618140c5805321a236ec6e38dd5019609c41f481f322c602ac2fd86c90c4a411e05a85c920b207d486c8dc283e718140d190d11b8e09c46dd80cb0b2e162c0f982d302a2040c02983231b8a0c5c3b69046a1a3018c86891670196440c6ff51678316459c8afc27120f1431e05a85c920b207d486c8dfaa0f3014c86386970c5207d4004800320f143460d2818b016a014c2e4916704e243448af90c70d2e18a482c81f521b23972863c0530bda183486350d1a2ce09c40c580530196030c6c3914722ba36946fd80e521a241628afd16704e2062c02991710d6a17f431381f5000e457a8b8d16704e218140d185970b1607cc16981510206062c029917122d217443cc917305122c6c2a8855722eb40540fd51738b922a4482e8985044a37ea8b8d1670c0a068c2cb858b03e60b4c8b7c5d115e9459e30281a30b2e162c0f982d3034a062c05a80530b9245247008e7f019601942f285e90bd61b5c36486b50c0e18648b48127025a2bd407184c322cd45b62e48af505ee2a1a8b5ce0b203638228b4c61b0c16062c05a80530b92049c09680e3097e459e0b68171036545966fd91531be545860c580b500a6172409381b101c64582843c4eb0156421c0dc50478c0a36ec0d18dc7062e06946ea83e90316172482a823720ba370c11290471655458e03c80751b86360e8ae8d8287d30f941f48dcf203637328b0c17102d942462e48e1f2122392a8afc3ed0155454e0e39152a2bb01f42e4824b0461456e87180aaa2b3032c6fb40e781ce03946ee86051b81455e72582dd1cbd455604090a4a2a7172404082490465454688d81b0a29f014c6fb8d8b019606c4018914f0c35453602980c32299453e03386b50bd545360438067229743242f95145897e347289ac0630c0a165c2c5814522620b3288ec6e10ca71b6c32950ef80a6032c0c781b1024e43b685e8618a147068c18550758b2e162c165425380fa036412990eea0a31a5c2ee50478c0a0694802c5d11ba9368e05581c18382019a4e9c2f30641266e2548a5e8d9f1b4436749899bc618146e346e589be1a0e1f984fa8b8f1b6c341429d892213d2095c29b05bd040e2e48103057a04ac2e3829d0c0a1b9472f8dc700aa38040c7899b017a069473f89891c9a08d4852802b1c720ebc1328e7900f60f9485d498987da26224cdc6050dca371c700818f00aa397c2e385c902de009c01487ad1c9a26241ec83e7075e39e24c4c26300f242ea3d6c5c904691eae11a8e4c8dcb18143d586e50b2e162c16647ab8b2e162c1668583862217242c18a8c8dcb0c7c30ec5c90c3919462e4898913ae0bdc4cd429d82560af40818651053a3772328cde30b8e172485286511312275c17b831f133519462e5862f841a096a30ec583164d0a7615e812b03e60c7c14e45c78b96020403e825d0e550a7615e8de10256378c2e4829d0256378c2cb858b0596160a263c0570b9241640fa90d91bbd04ae15e812b226a378215ec1030b2e162c2e482bd098e171c302904903460c2c16782850522080c4e98559139d171e08184c7057a17242e38309061e) (ReplayFast.packedGroup 6 0x27c19185f50c5e15a4073802f22aa42cc0c580530bd2261c6d481a9010a00c40c3863d047619446f18dc7217e05d48a64651862e1944140855f133918f607381a9005e45546ef8e4d1b8605d418b80e921dd17a6029803500ca17a4364863d04fe459c11c8e4c9b5300bc8aa80e7031602c40298987035238f46df8e231bb636246d48e1b05ba42a271ec20d005d261e1068e328f5717dc055465d862e0b744c343e987da15a4073802f22aa42cc0c58053013e0fa42fac26304ce39321f4c0ab0bee1b5c31d831905050be68598ddf02ef070c8304073816a17240de81c300e500be01781a702ee088e13982751c7105de32e802f034e0be407381771c9239fc6f782231cba0b748bc83e88bb3176474f43e9844639740e180e71bde01dc0c580bd016a014c05585f90bf61b64364862d0cd608ac29f8e9f20360ebc74c8327065e148c8b18e8e8447039c6f78077031602f405c80b500a6172411a802b037a0ebc74f83e720c2148429183731d3105de32e802f034e062c02983ed04460c8c0bb85f500ee02ac2fd86c90cd60fa43d58df71c72390c71b85d11c79372618b8bbc8f5737240d38323016a17240de81bf0f5608d484885d11bf6395c71ec317094a2ef26e4c3ed03162d76029807720d117d601781a706460fb4073818b016a17246ee8de31bb237846ef85d1062e08d43ef81bd0be905de01781a704460c8c1f680e7031601e40bb8ddd1bc637646f081c3062e17d2111c3ed0cba039c0c580bd016a014c11181031bba2d748598ddf227a02ac29f901b075e17ec87c8de9064e0cbc3648de50cd6458a5aec0e7031602f405c80b500a6172411a915d005606f46c2807520c2148429183731bd1088e1f6865d0316014c03b80ab0bee1b5c2f281770446093c8b2422387da19740c5805300ee02ac2fd86c90cd605dc1f485fd0d6a1a542fb86d70bca17bc01781a7016a17246e485d116ba129472b823122ba08dc1118d989b9301dc05a85c91c9a08c48ae8237044636425aec65d031602f405884cd09c213ac5ae8e590ae610825aec0e722ba454c0c3894d02ea093c6c44b559c9a395c2e884a51a110fa605e80b500a617241c883af00560c9c19782351ca238d45aa912a82ef0fb432e818b00a601dc05585fb0d92189433585f90db219d430885f70dae17bc01781a7017a02d42c9858b02ee406c1d583af0a520ec419383e9065e0ff48368b5d1c7a37246cb8175225138f603b8e3d1b1600dc0ba80889b93014c8924b5d80a637dc7048e0516ab148c8b143e9816a02f401781a707da062c0298077015617e436c86110cea05dc1d78327203617ec364866b07d237dc7078e090706432a1f4c2f9005e13dc05a80bd034e0fb40c5805300ee02ac2fc86d90c2219d42fe86b50cbe05dc1d583b1203617dc36b867b0bde17241f485d105ba0bec5ae8b55035e13ac89485231c890fa673d8e7709d60e0c202417780ee0fb40c583e91b9239e4252853f02ed37262e485d105ba12845a943e98b920fa47004d838a7e2d3232ec02f034e0be407385c90196033406180cf1bb2380470a8dff1b0e383c8ae906d1bf60fa670582dd0a7e12945a6402f85f200bc073818b016a014c2e48db71b82375403b865d07d237246e18235005609cc8679061019a030c6c18dc4a19f02f405c85210a460dcc6e65061a0c207da6e4c02f1b8209ac17c8dd507d2039c6db80770316014c6e48dcf094a14fc6dd80cb015617e436c86110cea05de1d0800b02ee057a6e4c65d017a02d4029901b075e3734193832f0a4637241bf83650cde429e34b862903ed411e1f380aa85f300bc0d481ab1b8e36ec18a82f88cbb02d42e481bd038608d46e142f980a600bc0d481ab1b8e039c6db8dc11b76032c03b8271031602f405a85c9208e18a431286970d9217fc32e80ab05f20b746e1823500560ebc826c3e71b9d38661f383eb22d536ae11b82308d8b14fc72645f584e6014c06680ab0bee17ec36b86c90c76189414181f70ad215442908bd480e708d46fd402f805e039c0398dd883e71b6c362857e80e701cc017827300a6062c86790c6835b070c16e8237044d01ce6fb802f8bea00bc0d681f30356392488a910900e6039c6ee80cb0316014c85090ef0c1605d435a8d8b0bfa4574055826f1c6917d60d68125214d093e02982fc835b00bc06580e70316014c0d682f5049e378c72f80e9214243bc303817102ea1b5c85f8d910bca019c12980351c45093e0c581ad0196457a0d6c12501ce06b401780cb0316014c6ee8e3901d242842fa90ef0c12362c0b881730d9236ac32e904d049e38d413682dd05f1093e11b805322ba093c71b8e1904ce00d413e8065219218f22fac0e71bba01dc01780cb031602d402985c902ea06c4854861b05ba1ad471a85f5046208dc0188086a15303a403b90a902b91eae05a85c9037a070c3d550bf824a039c0d691271cf642fc739837f071639dc73e845f09e21352893c383071a44dc73b845f1cf942fe0738de301d201dc09281ad0196062c05e80b100a642fc09486070dae17bc30a91590366138420e83b10792449c6c85159816202d40b981751b62364402183c9013142fe05e80b9089613542788e7d08a242fc73b5137817a02e41c183891cee39cc85fc32d06e142a630986110d921b643048617025206cc0b6c44b09c2))) (q (q (ReplayFast.packedGroup 6 0x2c257815c82ef0bd41368077032e014c05584a302ee17dc36b867b01ce0fcc74d83830422399c2b584ad080d128602990ce82ef0d7c17a826d00ee065c02984a31c8643f40bb416d80a60e0c1b1816d08090bd60cb80e700ee172417a808307ee0ebc01584a1046a0e441f5912a89430fdc04183af0056172411a83f701060ebc193839100a644ac250866b0d9217ec13a80aa85eb065c073802f216a0fac33883e7200a01848738081214a413488b8e0b05ea175c73350b584ea065c0738077005e014c05585f70bf61b5c364867b0cd6182485a91551cae464c72a90e707f217a46e15193a2aa014c19584a107e6084472c8e4b0ad60e0c205816d06c51286017805309be136c2258363070a0e0c25050b584ea01dc0cb80e7005e46448c984a31d22439c1fc90b51b9d17a62f484dea32b014c0968dc4a32709d40cb8d8980ee014c0558d890b05391e72384f11c89160e04085f70dae179402985c9046a071c2c14d898102014c2e48523046a0e4e0de906082ab020403b80530156039c01785c922a645741188235046e00740de81550bae0e4c74845d787f2137c26d80bf08be038427d43938bf21b642eb85f70dae17bc03b80531c52365c01a839282ab01dc02980ab0bf21b642eb85f70dae17bc6c480351c56390c6c5832b02a938ae029852320c136262fc86d90bae17dc36b85ef00ee014c7158d89065600c40aac155010d464613a8077032e014c05585fb0d9219ac0178e571c6a458472a90e707f242d46e15161805e014c195852306d638cc2258e59224f0fcc26f50b589be03a422591129cb70fcc27884da9ca3099c1388e36894339642788e5a81cf12848b0901b1d32039c85a8e8f1cfe460413783eb00ee00bc02985c9015617ec3648609224e392418782c71ca1449e13783eb20d13a3e85a8077032e0b7474750b58186033c8934e8f84de3a3c80d8e9907d6020c02980ab0bee1b5c2f790b51ce2155c8c78ea320da0fbc8b58da0a31f172c2e483fd0ad615d45b3855d16bd42d680d8e8f1d320fac1378053015617dc36b85e50bf61b2433582111d320fac0298e490a4642d2073c4a122c2406c74c83eb1cba462407391609d1f406c74c837f07063a3c7fe8ea2a31b14a48c5c52316ad41a603b80531c2a0634834518980ee014c2e48081214a392411a8273037a07d431486970bfe02ac8c0c18d1c290e4e8b48087072605560aa800ea2d708ec8c04565a2d615ac2b291878106014c1c189870aa2461a4c3c3830106014c4c351878816101c25f83b106c60c9c1d651858aa230d24c3d15f06d20c9c25f8987075946065ec9168a2ff45647075179805e172471c830b062206c46fb5159810645628bbc32f22e303641eb515987de03848ac83aea2d7014c1c18083098a13041b18405064e0ec41d640e7810600bc2e480c1019a030c06780e7046a007405f83ef1cd645746ce51698062022a8b1c0530b92020485282351c86007401581bd04e64184290837321f9458625084a31d3d38ce1ed8053065638ca8afc0531c670e0c1b241c180a6172485282351c92071c13881c11c650a5635e8294a27317240408235003a44e232ecd9904ba08ec32e51398b9617240408231046a02fc0e39138a2b3007c05f5069838641a289cc0db04c107060558035038144de2258128a25316542c5835f08e239346e18e5d08ae174466651279b4241b475145db8b92176a073ce5d1b1a3964252906d1cad00be07380cd019600bc1088dfea22b0b745a9855f16994426704867107c205d488250cf800a019a115cdc71b9e08ac32850cb8bfa1ad434a85f90db219d4726912b1bf639741cd85d10762133427084eb083a396285fc5d122ed06be7268dfb1cba174426681af06422ef2854cdd5094a373a848c26f22aa09d4726500587ce44aa6d4c2751b5139468508dd49c7b39dc73f901b094a39e2702d12b094a39726d4c26f1c992f8685985c917c22d4c0b080e920092f8616e8dc31cba174422b84ce97b30ec41d54bd59bf605cc6d64b478706019a4c3c3b10809039e017821101cd197e89e81028ca314fc1d0463d8ba212944a6462f9bca00dc1bf80668bd3112c17ec0e90251039e01782fd01ce027c72f40e785fa420407342fb8a7e128c5a6422b84da0b74005800d02c20e6411540e781ce00bc8aa90b305fa392c136818b00a602ac2fe86b50cbe17ec364860901ce0bf46f0802f0316014c6ff82fb1ce206a48508dc485f74554725826d05ba174418a82fa8bb7115c2e88b468aaf014c2ed42fd85fa00bc04f8e010bd200bc8aa809f0bea0bf407390b30316014c2e48e19015617ec6ec8dfb06461b2416e8b2b164e19ac29f85568bd300bc17e809f062638022abce19017a02d4029855d1c16406c1d78e09064e0cbc1b2837f1c090fa680d8e9e85fb0c641f4802f013e0c8c2f482fd22aa17d4073802f22aa42cc0c5805320aa15562aa855b17b90bf6017915505fa393411c913885fb09e401782fd0c3a080c5ea42fd84f2172417e855316550bf6073802f22aa42cc0c58053044a155c2fb820d0dae386c2f282fc8bd300bc1f4809f0646455407385c90bd20c645f08bb916522f641128ddf1c9a17440ad81571cba06a48778dc28bd300bc8aa83e9013e17d419180e70316014c18c90b305022f842af8bd887d300bc8aa85cb07d2) (ReplayFast.packedGroup 6 0x88c300466189b6137c2cb858b0b920c3c27d8461059d18060a980e7005e026426f844b02ba01dc02981559cee439c6e380e9032a44420a9c0e7005e026426f844b09b6057403b805302a60554330809f07d6397c3008e0104d20e140c680ab0bee17ec36b86c90bca19ac33ec067000a0d8a330c15502a602640ae80e700ee014c1f5815b0be219ac36485fb015606348668e008c0339ec2788e7c82ab054c073802f0132136c27084df0896057403b805307ba0e0c0aa9155013e393472f826f0ad6102c33f86810d921984335860106d202ac0ac918e82a708440a9466d82a217240c691011c020b1c187446f892213ea1d2c5210749054e04c80e700ee00bc02983eb02aa11bc0ad866b0d9217ec055818d02a645fc705415381320fac03b802f02aa11bc02980e702b619ac36485fb0156054c0ac818d0cce1b5c2f781510b920e446ce898d010a00c40448395030e23fa0adc3eb06be00bc26f844b09b6014c0ad83270656177c87e8e9d06d1177e04183ae88df09bc13982231c6a391404080e102ef1af405f415b87d600bc26f844b09b6014c1b1836b070a148c723415581320fac073802f09b6138426f844b00ee014c1c1815502ee056c29185df04de02ac0c68df682b7014c04c80e7005e137c22584db09c205741af838302aa05dc1f5858b0b2614a403b836908de199c0ac81570dae02ac30a815a8bbf0d7c2e490fd0a46020c1d78e35005608d2237c3eb21be0e961b4846f081505de1f5835f0bee17ec36b86c90cf619ac202836306d20ec419383a521f905561c1815d06be02641f5858b0b2614a4073802f09b6138426f844b00ee014c19583630cce19ac36b86c90c2a19ec2fd840b080a0e540aa815902ae02ac0adc27322f105562b485c916c6156433e409982ba039c1fc80991cee433401785c902ba039c1fc80991cee0c3c1ec807700a638240c6815522aa0b1c72a81771b99055607383f9013238240c683f707b201dc0298e4104e605540559015224502660ae80e707e6026473d90cd005e17240ae80e707e6026473d830f07b201dc0298e0f031a056c8aa82c71cb2374c0bbc26f2185056e04c80e707e6383c0c683f707b201dc0298e4504e6148c0aa90610386396204cc15d01ce026413783f707b201dc0a8802f00a617240bb815b1cf20c3c16391012186373a0adc15b01320e0c336415b82ee039c1fb815d005e17240ab815b0bbe39e4187830b058e0c4470590ef1b9d177e1ec807701ce0264137805302b202ac2fd86c90cd617dc36b867b07060cac719836308961354270840b0ab246120bbc0e7013209bc1c183f707f20f6403b815100a6018c2c9858b0a5205dc33690fd0bbd19b62e4853f166105de0ae809904de0f6403b805302b2055c05585f70bf61b5c36486150c4a44948bc409982ba02640bb9155013e39320bbc0e707e6172c04c857507060fe41ec81510b26162c29481770cda056433e8523231e38da33ec5c921be2d62336cd890be309a41398e3682ef014c0318e4b1c6a148c858409981ce0fdc1ec80b3016e057401780530b9205dc8aa8e571c9a0cac187830b058e0c446fd86411b8603a4877812702e205d45ea86070c16363402186d70d6a026433d866d076205b20bbc15d01ce0fdc1fc83f307b202dc03b802f00a6164c2c5852902ee2cd433e85f122ba38d413991610c8217822f8c5f1031a361a33ec5cb010a0edc1e9867c966b172472b90fd1cf208c486f830b05162d6233ec5c90be72cdc59d855d166905de0ae80e707b202cc05d80b700ee00bc029815902ae17cc0bb85f122ba393471a8273211a37ea2f8c0e707ee0f646c685f11b1517ce07383f707b2395c72185f184e605520bbc03106560edc04485f30be21b2436c866b0cfa05b20aec0e7005e165c2c585c905e6057406080cb019a030c0678dff131a0b746c3807d02ee3a3474491051c16382487382d3219f14fc5464e8d87e60fe474a417782ba032c06180cf1b0e01f40668dff131a0b74060802f02ee3a246ce906d1c1d3a2602f80be82ef039c1fb81769b3b0d7c2c9858b0b9214a47058df70a7e462a4c6cdfb22ba361a17acd9d22ba39620bbc15d019e030c06680e707e63a6c7358d9d22ba396416e853f02ee033406782111cd505de1af85930b1617248c68e4482bb039c01785cb0b920bd410f82dd02ba406c1fb81771d1217a473283e1220a433c042823b0abe09744c64e8987d605da309c38506fe3a320bbc0e7005e05741fb84db09c2137c2258083075e0cbc19383ab0762406c17a826d032e01dc02980ab0bee17ec36b86c90bde19ec33581771d0600dc2f48e650c26441411d808a8c270e2420245e981060ebc197801f0756172c8ac9171017d05de029816d06c60e141bf8e8d09e23a220aec2f505ba065c0738077005e014c0bb83d909be136c22584e10bd2445c748806121ce373c07481290c0e182436b86c90c2a184c0ae8e0b037205d418b8d991cce01f42eb511787ce05da867c2f30b9239947048323216b0c5c59345e986be19c20bbc2f504da065c0738077005e014c05585fb0d9218240bb84a31d22439c1fc85e91b9d41360cb8077227505de17a826d00ee065c02980ab0bf61b2433585f90db20b74073802f094605dc26f84db08963a7482683629d3b0e141c18e9d09e23a6a826c61100ee)) (q (ReplayFast.packedGroup 6 0x365a0aac0990b26162c2e480b707e60fe41fb8e8d1c8a3a6c29485231a062d2c684853f05ee154c8c88bb51a0a0a2c1184153800a0264017815302aa392472285d101c221dc43d80be82ab00140a980990b92055480d81c105ba2d3485f8b528383406c1af8061032e01dc01781ad0382458c89541ad9d46397407081ac8383018404c802f0ba221ec05f815101c2036417a8e0f030e05d431e4155813200bc2c9858b0b9214a46c4852310c2340c5a58d0905ba17442a98e5d051a34120a9c197000a026403b80530b92088c05585f70dae17940a9860107e23a8c2e88b5305ba39648a9824f1c5d054e0cb807700a602ac2fe86b50d2a02642c9858b06be14a40a98e490ba219f468483611825054e0cb807700a602ac2fd86c90c4a02dc04c85c90a462d2c68482dd0ba2397486c81fc81cf112c0a9400587c2001471c80e7013201dc01780530382137c26d844b09c2088c0aa85930b160d7c1c1815d0a4614a43338d091a061b5c2a9867b0815070604c807707f20fdc73b8e790a460cac7198b370cd205b636c8674800b0f8407383fd005e001426f84db04461a040b641ad810202fa0b6c02f09be112c03b819700a602ac2fd86c90cd605742fc86d90cea17dc36b867b0bca136c270904d1b9a118474b838d080a0ec40b68e9102ef020c1d5416d813201dc25083b70ca2365c8ae8e5482bb014c1c1815c800b065c073809900ee014c1fc83f7044602ac2fb85f90bf61b5c36c86c90cf619d433580051c82390c19583a102d9001603b819700a602ac2fc86d90cea18b42fb86d70bde0fdc1fc80b7013217240e083831d2205dc1cf839b0a7e00140d641c180ee065c02980ab0bf21b6433a862d0bee1b5c2f283f907ee02640e08e9102ee12841cd41c180ee065c291855681cf026403b805301ce07041ed866d1cfe39dc0cc8061203639e411180ab0bee17e42fd86d70db21b242f286750c122cdc193800b09420e341b88e7d0896118c0948dc687b70f7c1ed85d88cdb065c0e080e7013201dc0178053044602ac2fe86b50d2a362459a901b00ee065c02980ab0bf21b6433a80990b9219b433f8be10bfa1ad434a85f90db219d40cb809900ee2f5233fc06100ee065c02980ab0bf61b243128327001a2d8c1b9466d8bf21b6430885f70dae17940cb809900ee014c336867f05ba2cee0b0800100d119fe80d85f90db219d404c80770cfe2cea6c4c5930b16172474c85290ba234245a98d0f10ee154416e8d13051a39521dac053015617dc36b85e500d2000c830428d8b920204118828d017d0706073809900ee014c05b83d9038239fc73b8199203639e411180ab0bee17e436b86d90bde19d459b80051b12393429f83b5073d36262e4915d0462364411b83b701152cde328839b1c9a0edc8ae8d9083830f64073809900ee014c2e48197044602ac2fc85fd0db21ad433a86950c02406c0e08b3717aa2f8616e865116a6174474f4bd587fa172c59d85d1099a0ffc1cd8c5f225645741e94b3b9d3e39741cd915d076e368259bc0e700a602641ec8077032e088c0558601005e17e436c86110bfa1ad434a8b3703820e342fd86c90c4a02ec193800d1676112c1ba8b638a4207da59dc19707b2413433e8dd51d4e118c0a94b37832e0f6459ace490ba213342758df68383406c2fc86d90cea026433681c10cff174460941c1832e0f6405b809900ee070474f86511cb919f62e884ce8cdb17dc36b85e50941180605b80990b26162c2e48e990a5217445a98d0f1a120b742a88e551a260a2411841ad9caa45741188d97046e022a0bbc271016602dc03b83b107660edc7418d9722ba011c72a81ad0135039e04c807700a6164c2c5835f07ba0e0c07382230a5205dc73f8e390332148c0558d091a0617dc2fd85530dae1b2433d866b0816130c0ae417781ce088c1ee807700a6065c0bb80aa874319441db8e3522ba362a1b4c5d11a1105de1ee83830bf61b2433585f90db219d42fb86d70cf6179404c817701060eac1d783b1064e101c878915e82ef0e0c1ee835f013201dc250915f21fa148c1d08e491bee1544868415d86be0d8c1b483270656177c87e40e787060f741af809900ee014c2c9858b01ce39fc71c8199044614a429180ab1a12340c2fb85fb0aa61b5c364867b0cd6102c261836881cf0e0c1ee807700a6065c11180ab0bf21b64308815d089605dc05d8099005e039a0bbc077032e014c05585fd0d6a1a542fc86d90c2202dc04c81510b922f840e0823508ae06f47158dc082bb17ec364866b0bee1b5c2f2838307ba014c33e41538176039e2cb858b01ce0b2c09e40e7832e02dc03b85c9004e038c075823502c2057c16e8bd4813300bc073815d0132030406580c3019e38046c3807d1c1e0fcc0bb40998cfe026404f80990cfe45540a9815d1cee397c80d85f52282180204cc67f0cda054c073802f0132136c26f80630b922cd418782c7166e13c40a64b378d023a5259ac0990cfe00bc2f4815d22822cd233fc67f01ce00bc04c84df0b2e162c2e49037061d19fe0a9815d1cee19fc80d914091ff00bc84b466d82ba0264073802f09be136c0a988ff07c245541fe844b00ee172459b830f058e19b427d845f1caa3734137913a966f23fc1f08b35a1221802598c49108d923fe1fe80e7005e02641f086610cfd1a0622f84fa8cff) (ReplayFast.packedGroup 6 0x57404c8077005e014c2e485670742102c8aa8da9166a065c05585fb0d9218242b58865169e158416e82fd09bd102e1d0856707fa00142e58575013200bc2f8887b032e0654205815490f7088c2b383fd000a172c2ba815d013201dc02985c910f638e459a856b17aa0204290905320c208dc464487b844601dc02980ab0bee1b5c31d856707fa00142e58575013217242b58d13169e0bdc14143a18ace0ff400285cb0aea057404c887b22aa36a459a819707412cd673b8e4d0ad6406c5b143a180ee014c05585fd0d6a1a548aa83fd000a172c2ba815d01322cd41fc83a10ac12cd62e48e550ad60b745a7487b8ace0ff400285cb0aea02642f883f902aa02641fe80050b9615d42b385f12036088c05b807700a6172443d8e790ad6342c829853f046e08c4726487b81320ff400285cb0aea17c41fc80b70b9221ec11a81bd16ba2194724487b87fa00142e5857502ba02642b088658ad6174468945f18b26162c2948bd48acf0ff400285cb0aea057404c807700a6397c732887b032e09d405585fb0d921824432886f1ce217442f8856690df00bc26f8467089646522b3c19700ee014c13a80ab0bfe1a5c35b85fd0d6a1a5404c85d1099a159c2018c1290cb001404090a51c6e09d40cb809900ee014c2e483f9046a39c40de85d120c217c668785511a25102e8578dc682bb0ff400280990b26162c2e5835f0aea057404f852917aa219471b8523074b4394681415d87fa00142e585750be20e0c04c802f00a605748aa887b0816055426f84db0ad62f5422584e10749102e0ae91551b52026400283fd0b9615d443d85f1070601dc02980ab0bee17e436b86d90cf619d42058e4d0ad60f74437840717b239e2205c15d22aa36a403b8053015617e436c86110bee1b5c33d85e5013200141fe85cb0aea21ec2f88383005e102c16e8b34881715ac689840b0ba2138426d8e5c82bb0ff400285cb0aea17c41af809900ee014c2c9858b044614a40ae80ab032e2f5472f415d86be162c2c9852907fa172c2ba802f0bf61b24335815d0896137c59d8bd58ad6219259dc35f0b16164c2948e5f1c6e39c459bc5d10a46342210fc07700a6001413180ab0bf21b6430885f70dae179410f809922ae2cea2f8c3fd000a02642e585f122aa027c2ba887b166e065c0aa8e4d07ee15ac5b1ce790a7e342a59bc099000a17c48aa809f07fa172c2ba887b1b520e0c03b8053015617dc36b867b0ad6102c2598406966b026403b8053167521ee2e49157169a2d4c435c553169d19f673884571b8917c61c1835f07fa001404c85930b16172c2ba85290be221942b5867c90cb344c685855d1a0919f60298e370cfa148c86e46818c7a397a33fc56b080d19f605b90b91c6d19b61f083d906be0f8c2f491590ce117a62f48e9a8cd33a3433086670c7a1582333ce7b07e239da31ec5c90c79198672c83f11ca918f616e85d116a50bf622580531caa119c17e8dc28ac3172474c8e5d20360b746c18e9e8aaf026403b8e5d1d1e0f7474f4463a1da06e21eec32b0ca10f6e72e83f91ca90e868aa85c90ba22d4c26682dd09d637ea002c2110009066627184cc82ab065c0cc8e7e800b00bc2cb858b0b92001418782cf02aa0a5614a83ed07d60f9c87a91590ce2439c74f429587b20ff41ee866107b50556002802f0d7a02641d0829502aa39140709159017e390c040886b0a7e38d20aac295074200142e4802f0d7a162c2cb830f059e02642c98667031a055470784df08ce03847048529017e148c432429587421724002802f061602641fe866109ee118c6fb8e4909d633dc6788857052a12862a98cf288c705542ab43a188c60e840c6815507e6383a1d0c46300ee0e8431e8e4507e23902001c05300050e862318005016e1724017830b074239148ac8e43065612841378e35050a08c2231c0b7000a00bc35e84630ac206340aa85d71c11158623183fd000a162c2cb85c9005e0c2c18782cf0622026403b80530cce39046fb90e709ee39242758cf719e206e42b090888ccf01dc31ec05304e602ac2fb85fb0dae1b242f286250007019400181f48aaf09cc03b8053015617ec36486250c0200bc2e4830b0622155c83491891cb9180602981f520b206fc8b2455780ee014c139908688c7014c1c18463014e06346fb852321ba07ea231c58b0b260d7c2948383000a1724017830b062202641d08df708c60fdc721832b094209bc71a915d1b1605d48a744a1800a37dc01780b3016e1af404c807700a602ac84685f902ea1b646c5867522ba194471a44639bee0ff427b8e4909d633dc67883e98aba33ba1d0c07700a609cc1cdc52304a745d40554155833246020a9c26b20b1001600281531cf6038404c802f02aa094c73b8061203639e405f828d81021b1443542539c72164c2c5835f0a4614a44308865017d055600281531cf638e404c85930b160fc473b85290a46340c68485530ae634120a9c005013200bc2cb858b02a605541f581c121ce0b4c57a855f15dd07061ec802f09b602640a886711d2a41b47fe84f1030e3a0c8848e97071624420aac3d907da0fac1f383e91b11054e0a9800502aa065c03b8053005e026411180ab0bf61b24335815b0bee1b5c30a85e509b6138426f844b0b2e162c82681c121ce0b4c6dd916d0371070670481b3049e05c40ba8e2904a6)))) (q (q (q (ReplayFast.packedGroup 6 0x17240cc860502de0b4c01380e3046a0304065917d0b16164c1af85291cba155c1b4419987b202dc00281030b9237746f5913d00f6457411a8d85037a030c715415b87b202ec05b8005005e014c2e480cf0332056c04c856722aa09d4202860502de009c07182070ac60ff429383fa8acf00140cc815b0132088c2b3415b817602dc0028103005e175c1fb815b0a7e3a422b3c0cf07b202dc01780530b921014302816f004e038c11a80c10ac70e4480d912b1b9a01e485640c187b200140818053018201e405585fb0d92182429f81271b9d03061ec80b700a6030403d80ab216e447a202c0cf07b202dc002810300a617246f4901b227a37ac8a9915d046201ec6ed8d85046e02ac01a83b721c6022a0ccc19904220f762e480b7005e05bc013823501c6181400281030b2e162c16983dd07ee10142b0c19b1b9e101e29f8dc2880b09d40028103080a155c2919118880b0d7c2c585930a52033c1ec80b700a6003472180c11b9e070c03c856087bb18142cb858b05a60d7c2c985290b9202dc017816f004e08d413a80e300520e0c06783fd07b2001408180530b2a02641fd8471075a0ec42b183dd225201e405585f70dae19ec20384050aa234242618cc68ac7001404c835f0b16164c294827500a639747248dd500f2148c0e185618ac62c421eec275019e0014081805307ba155c03c80ab0bee17ec36b86c90cf619ac8c345578a4638d21eec35f0b16164c29483698ba22c420ccc0cf07b20014081805304ea0da48aa90b3227a0fdc04c8def015617442fb85fb0bfa1b5c36486b50cf619ac34a918703310da6002827507060d7c06783d90206164c2c585291bba148c1d0913d07ee37bc1cf836887430014029915d0baa36121cfc0051bba148c1af858b0b2614a413a80cf07fa0f64029809907f637bc2e888b3015617dc2fd86d70d9219ec3358986840f165c2c582cd040d0bf61388e3485eb01fc842816f003603b4115c22b017d0a3606580cf1c1d08ae06c8188835b0d8c84785e4833f001401785c91bc63934052c07f0149056e002802f0b9237a40528e548183001401785c91bd6395c052d0c102dd02660cd819f1baa18146f7400d80a601ec2f08e32800b0034866800d000a033c06180cb014a028405180c1013201dc01780530b9245fc1878e0f1c16361c03e915d0d7a02fc6fd83f11c120f7433b86c90c1218943008df7058e42846dd400d800a03340658dff042206b40178099000a033406180cf02b603040068d9100fa41b473c853f10ce43a4113ce390b26162c2948e770383148c681400d813206b416e800c835b001406690d3000a030c065898c82bb164c2c5835f0a4614a44308d090ba206b20adc5c91cd639ec17a82dd0c7a2d34751853f1d360fdc2f4400d8b2e162c2e482cb150d001600288ff001a02642e4815b222a00341f6815d228239fc80d83eb0381087e83a831f02c345b454d415b801a05740028099005e165c2c583ed21020fac1f39005010242942ec81c10646386480d90e705a639e404ec3171535003600290cd02b60574002809900ee00bc02982fd043e45542fa80ab0bf21b64308862d0cea0e842ab81611cf639dc80d8e79051a14fc328839f001600341d8815f045205c411b823b1b22036c04e41618cd217d417e80770b920b745a68161001203a4113823b220a08ac31e853f0ac2439c74845578742057417e807700a6056c002821f22aa17d405585f90db219d42fb86d70bde02642ab8e7b07ba39e4041906d07de45ac6c8455787420bf403b805302b6001410f91550bea02ac2fd86c90cd617e436c86750c22026401785c905ba2d345a981610016159c2c1863d0aba155c1b5844b09bd160e2e4809905ba2d4c1f985d10aad159e2e48b53169a172c2ba886a87430bf403b805302b6001410f91550bea02ac2fb86d70c76026472685f5063e0c4c5db8bbd0aa60a0a10fc15d05fa026403b8053044602ac2fb85f90bf61b5c36c86c90bca184433a86250742087c2b38e7b1cee38e480d8e7921ae194429083291ffe39ca2b3c2fd00ee026416e81610002102e0298064843f0e840ae8005005e087c73d86672272393210fc3a102ba0014017821f1c8238d472283f12271087e17e8223043e0e840ad8005013244ac1c891910ac217441918dc91bf5087e04085c9043d0e8617e807700a6088c05585fb0d9218941af83a108160b748928e388817162c2c98529013217245a68b530aba2d2a1d0c58b0b260d7c294822305fa056c04c807700a617241d08e391c9a02042918d0320c234240de8553074b08cc11b905287430bf403b8053044602ac1d085831c690e8604c800502ba0e8417e807700a6088c05585fb0d92189401783a522720d7c89143a5813200140ae83a10b16164c1af852905fa01dc0298223015617e436c86750b9202dc1f983ef074a087e10f8234874b155c2918b548743162c2c9835f0a52172c72285750a460e9468242fd832e0634700421f837a2d720adc005219a05740028e6b00ee014c72f819704ea02ac2fd86c90c12056c73283f11cbe065c04c802f10de39c434091391c95056e0028e5f032e01dc0298275015617ec364866b0bf21b6433a815d1cd60264017815b22aa392c10f8681070a155c72d8e6e82b739ac59d83f302b505761f08005219a0ff400285cb0aea) (ReplayFast.packedGroup 6 0x181c2fb826500f6038c02980ab02520f641f2844b09be39fa003c00d000a03040039155033200cc0c885630c0a3762019d01b01060e44002802f00a6162c2e585c90b2a00cc82b8de922560334302816f00f200a41d783ad07b20fbc1fb83b101563a542ba85d908e217dc2b588650ba21b5c674867b097e1022019d01b010600bc029858b0b92165404c8069210a05bc1d5802901c603b41d783ad07b20fbc1fb83b108e200cc0ad80ab00f2370c41e8e5c82b7014c2fb85fb0dae1b2433d860902b6374c38a8ea282b70e0c33f403382e200140818e711b8a19f46d78e4b1cd617442ed803300f20e0c112914d137602546c74069800a00bc0298de11b6e42cc06683eb015617dc2fd85ff0dae1b2434b867b0cd61adc03485df064e0cbc6f2837f06c6112c22b84df1bdd026600280530c0a378485980cd07d602ac2fb85fb0bfe1b5c36486970bca19ec33586b700d2177c197862e80d300141f58de1019a172c1f783f71bda15d46f7856510c9001e060901b000a00bc0298007014202a404c83f709be177c2b1844b064e0cbc30284611bca37a43098037035a01a2003c00d1ca2030480d8391000a001c82b8de91c82033430285d4800f0034060901b010600bc2cb858b0b921654003860502de0b4c01483af07ba0fbc1fb8dd31d4611c42e8845715cd001e7288391000a014c6f08ddd21f20fac06682f902b6177c1978de506fe0ed486e800703ed056e00283eb072243e46ee901b0b16164c29483ef07ee17846f6839f10c50306002810302b645541fd86050ac2056c8aa83fb0b9201fc017816f01da038c00683ab0c0a09d4060805300c606f47488dcf1cae01e412980ab07b20fb41118e9e84a7014c85541bd82b645541fd85c900fe00bc0b780e3001a0eac302827500a601ec0de90468447137c22f8146837b0014081915500a617ec36486090a7e447a0adc0c1001a088c0ad86050ac60034060822302b60eac302858304460034060815b0ace0f9c82e807b0b9201fc017816f01c60eac3028053015617dc2fd86d70d92179430481bd04a645cc032425380f6014c05585fb0d9218942fb86d70c7608dc002810304fe15440fd41bd80a6049c6e2415b800a00bc1fd8de11bd637a46ee807b07ce056c0cd809921ce36da0adc0cd0102001408180530b9202ac2fd86c90c4a094c0fa8551037a0e92060c00d000a040c060915507f618141d5856107f6172403f802f02de03b413a835f0ce2014c131815b1cae36d403c8033015617dc36b85e500ce0e0c74e820709b5056e2e4807f005e05bc071860504ea0014081805300f6101c05585fb0d9218240ad913709bd056e13a805300f602ac2fb86d70bca001408185c900fe00bc0b780ed07e614fc0ad426387f6172403f802f02de038c302835f0ce20014081805304c601ec05585fb0d921824203853f00a61c5472e426380a6395c6e78e9f00f2115c88840c1801a088c2f486050ac6003411185e90b9201fc017816f01c6009c2c5860507560d7c2ca80c104c6088c00685e900fe18141d585c9005e05bc01380e301820d7c33880530be202ac2fd86c90c120a3400682230bd218142f883ab06be19c41cd45f18b2a162c1af84710b2614a403d8dcf1d3e43f422b88468737014c1cd40c18b9208d406045e986be19c40028deb1bba17a40c88dd88bd3148c03d80051bc2033402982528bc3020400280530b9208d40de906103ee026486e8383040d175683c8dcc8b07390c83c8dce8ac7066c0c88dba8757032c0668dfe851b3704887812884c7137c59884da8333098c2fa8e4a82b70a340298dad1cb200cc5a3400d800a040c01780530b9200346f1898900fe05bc8a4802902b601e4137853f1cf2406c1d78e7707b20fbc1fb828d1cf639fc1c1819d1b45056e0cf800d805e172c0ad800d22aa0bd40cc83fb07fa020c1d583af22ee3a22006c15b000a00bc2e4800d0ac6020c80d83af1bd200a40b74563801a056c01782f50ac5159e2e4807f005e05bc0718605000a040c029807b07ce14fc6e181270c161ad42fe80ab019637ea2b1c005005e17246f483fb00c202041188287017d0036111815b000a00bc02985c9001a137c22585630722020c1d7802b00520c9c8228ddd21f20fac1b5866f0d2e18a411a800500a644946ef456382b600bc00684df0896136c1af82230b1616542028605166110161af8671000a014c6ee8deb07f6148c195915306d6376c33781bf214d00362c5859306be14a4111815b000a00bc0298099001a0e4404183af00520c9c19790451bca37bc87c837f07d617441b288b30cd61b242fd80ab01860a348368d84801b056c017800d05ea162c2c9835f0a5200140178ded1bba37bc1fd80e10ba2148c04088b1017d003600280990446056c01782f5019e0d7c33880051bba37ac291800c85eb172417a43fb800a197a0adc21102b50da66e190ef1bf506660028103005e37b48ac913c82b700140ad8207013202dc081802f0b92088c0cc83690c0a05bc01380e3046a198429f83fb2036456474a43fb81820a341f88e9086d337b41f88de8840f02dc0028103005e17241f983f71bda3a6c0b7853f004e08d472c41998b16164c1af852902b600140178595033245646f68e451d46148c30285d11ba611c422b8ce08333001404c8223016e040c01785970b16)) (q (ReplayFast.packedGroup 6 0x83c002402f800a083c8aa80030b9200bc6b2406d841e35aa002c06d1bba015c6f5807b000a378c7288de1020617246ec8191062e034432f808107ce02ac2fb86d70c7641548b382370aa20e4c119406d80da38e40028e5f04ca015c03b8e01031a03448a080ab0bee1b5c30a863b01ba0c6414185690ad639ec073900281bb38040c680771cbe034471c805704ca450405585f70dae18ec1918e79000635ac73f84a50432388c0df831920c20a0c2a88bb681830fe4294406d800a39440cb80770b2e162c2e4832300da02d406e8e431cce382c02b831701a2030474f81a905a618745418aa905ba157c2a98e571b560a02036c005064639440cb807701ba390c7338e0b00ae0c5c068806d01823a7c09784db01ce186c35a85fd0c7e02ac2aa9166825f0f6409740c19c16065c03b85c907da17440558bbd165617dc0ab86d70c2a06c2036ce671c160c5c0018d7500b60c8c2e585c91cae01b416e807d01ae2c9c59580c1017e154c1f98575165104be02b80810b9208c411b905481cf13840dc40dd800a128c10f40cd8102172c2e490930461032600185c91aca356429f82dd216903062e48b2116563a7c26284c1163e0a74591406d9cae399c2e585c90cb900162e48005016a02c405e818b00da378c6f58ddd00f6015c138865f22a6457411883e71bb6361411b803b0182001c0628dd881830ec41db8ded0512107a036c06d00060032036c00300da086c6ba406d8b16165c165832109460582002c003000a086c6aa400580060014006c21b1ad5001603b85c9000a020411a801d046208dc8ae9153032e01b4054821b000600346ba40a981c243a2006c00307ce358402b800c80db17240028081046a00748a9915d046208dc03b8197043619c486d80031aea0034036809f81c2022e1f980be80db162c2c98529000635846b89001166e35fa006c0031ac235e46ae8d4f04e200ec1db80c9000f456c04540058b26162c2e480050cbe065c0ca81551cf238e47268dc721ce14fc2948e77044e148c0ac8b56800b00142cb858b000e0b4c32f800d013e01b473c8e391b8e14fc074805706be2bbc71e83f909be112c09780a78c161ad4313905880db165c2c582d3000a172416e806d1c86373c02b81c301d22a4454685d10aba3a7c0fe83f909be18a422586970c1a04ba036c5970b1601b204fc00d0b2e162c00382d30b2614a404f8e791c7239dc291853f1615027e2c585930a52003432f8597000e0b4c2e482dd013e43f4545409f801a197c2cb858b000e01b616982dd0b92433a006c65f0b2e162c00382d3000a000c6b28e4d1cae38d46e1805701d200341af806d07f2137c225812f0c161ad431382151c3606fc0fa406d9cba38148b7400d8b26162c72a85290aae128c5764007800e003432f406789d633c2019c0ab0bf61b243129124801b086c006402f85ba0bea006c0030b26162c2e48d611ad635d416e853f169a40048738529231635c2005c0031ab2034c6bc40079cae0f9c71a80570006359406e8ddf00ba00148598dfb000e002c05580c51b1a01f405f400b87ce38d402b85fb0d9219ac00590e709be3954225832b0aae0daa005c5fd0d6a1a542fc86d90c2237ec1f380031aca037471a8e4d1cba174425284cd035e13ac0af815d0016432a003cdfb1cae0f9c71a8057000a164c2c580070156034c72c866107e60fc42ab8e5d0a522d52003c3e71c6a015c0018d650bf61b2433580071cba0f6c1f9832b0aae396486a8364800f17f435a86950bf21b6430883e71c9a174425280e7099d0016002826d04d638e2002c2fd1c99000e2e4802f000e000c019830b061e0c441638005001a440403383f705e900160038033005e172418782c722aa000c00281030c8214fc8974033800e00cc47f40678b9201fc017816f01c642140b886050006019c877819d1c29019e6dd81931ba900ce00180a90142029c0038005005e165c2c585c900da0c3c16786051bba37640c98def21ce37a41fd84050a460e842258383040e137a001c00700060334060809f000e000c06680c1005e172418782c706160c448aa808300ce42140b7803302e2038c137836880cf00bc0018007019a03048ac85c9061e0b1c8aa901b000a014c6f490b31bbe36dc6f6866d070645ec02985f70bf61b5c36485e50c12431403340cd805e032c067917f07550306001800d00db406c0418007000a00bc02985970b1617241879159059e18146ee8de91bda0e0c03685e50dae188413984c68007000c8aa85c907f600bc0039135061d00ce2e4807f005e05bc071908502e2001c18782c706160c448aa805f00a60bd41b480b307b201e484680ab04a636ea001c0070b2e162c00180330133181416790488067032c0028dd88007001c01785970b161724001830f006618141674033800a09cc6ee40038006003647f80068007001c002802f00a6165c2c585c9061e0b3c3028deb1bba01ec00182950155000e2fb85fb0dae1b242f286250005001e002802f00a6172400680071bc6397c4c4807f0c0a05bc1d580270052038c0198e7920360ebc1d68e7707b20fbc1fb83b1033e08d46d48e7f00f206740ad80aa806700140038103006601a671c91550d8900ce0028007131200cc0c78e00806700340038e5f000a26246f185c900fe00bc0b780ed1b620eac84e85e50dae) (ReplayFast.packedGroup 6 0xde62b9841e86ef15c42e74375860202fa04fc1ab013d0dce2a285ce81d703ac09e41b3836602241b8d0fb0c2d0dae0fb907b03f50da60d380be86cf446c0d9436587f2049a1b1c35b0a920f4a199c56f0b9d0bf6015835884db16842e7420784da081a17dc0db0792026a17cc32d06b50bd619983310b3d0b461e685ce84af095c2e742c985921644168405780ae4182177c4bd10790bb613391668153018405442eb80ea45a2001c003200101ae029806a83eb015c0fa422980f208a216ec05906cd021e03a8086858701ec1ce41f980ae07e20fdc05703f504b602a812c811301d404442c18da21a2a15fc6d10d410af636d8632852b1b24325428d8dae1eaa141c6650cc50a06332865a84ff199431c427d8d361a6213ac69b0d2509b634d868c84d71a6c34242638d7e1ac2129c6bf0d5108d635f867284671afc35141fd8dbe07f2118c6df0d5508be34b864e844f1ad432642238d6a186a10fc6d90c3d081e363857e83fb1b0c2bf400f8bba003a032c0cb00a601920a9c05702a507de0748055213d07be2db903e838701840f7409b80fa026a0e0c5a7058106f604183a8835f020c1d641ad810208d20cfc081045d067604082328337172417641998b4a11120cbc06106e504f602e813c812f01f404b416f8b46147a0b4c5a50891059e2d2844282c31694223415f8b4e0afa0aec5a70585056e2e482ee82b31724175415780fe05a20aac07f02cd04be0308374825301841bb412780c20dc2003c391000d040e04087ac81cf169c80940e5866a403a071c05f1fd103760018d7e819b000c6be40c9800635e2063c0031ae902ae0018d70814f000c6b4409d8006358204cc0031aa501ce0018d5480d3000c6b540678a92173a032d15100c900f635f8636801b099c068831704f9002e0308378800f00142cb858b0132001400585c9061e001c838807b0316069c0d5915322ba08dc10d8003001a354a003c00b000e2bbc0038103000a1724005830f034e03740d5818b215212947248e5d04d6029c85040078436001a019c4c31361002e10d85c9000a162c2cb82cf034e0c2c005828520e1002e0018d6100ae35540028d59031a162c2cb82cf034e1af403d8d6504d6001c01e807d01b202fc1ec8067013e175c00580331ae1019e0018d610b26162c8008067015235c429481c080cf000c6bf8d591af213dc033403d800635646aa85cb030e353c01e817520021c1404f8d7907a60edc48f403d8006356408181871a9e05d44a3400d800635546ac90011aba353c074803b02ea0314043815f0bde1b5c307400780060552002c0030b2e162c2e585c9000a0544302800d063e0b3408180071aea39e47338313150601a48aa8e57044a00f4105825a80d3001c7058007001a399c721831f0b2e162c0028605059a373c73c831315521724541876d033601541338151020603440348e5720ba08dc2af90ba80d341641129016807b17244bb897505ee2612003c00502a2165c2c58605059a040c006831f000e380472f8069063205444c4818f00aa01ec08185c904ca2a6c5418397217608dc112905d1c99001e002800d013a01ec0a885970b1618141668103063e172c0b08397072a00f48aa820b0332096c05580c7000e37cc6fd8313047225da003c19b00aa06640a885970b1618141668103063e001c8a38072818f17246ff80e71c9501ce0cd805500e502ae03d86051b763714094831702ad00f6002800d013a086401e40738b92034418b905501562a0c2fd82250d9236b43048126807b0c8c30280dd0b2e162c169809d00f605440818e5102c20e5c1cc83950252066c01e80b1019237fc6fb8df300e6431c31486970bfe177405580c72306039409740c98336394430280dd000e451c0ac80d1062e02ac82a85f7046e1b5c870861502e206c2003c0c9019a001c18b90ff20a9001e6c78e1f1c9608f401d8006807b181406e8e51025201fc2e4816f01c603b40ad8df71be636940df803d03ea003c828862882b7172403f816f01da42140b8819b1ca2181406e815901a20c5c845415981ba38dc6d78e1f037e41f409341298c0a36ec6e28dbf0322034418b9055046e08e482e8dc2813b01ec0a881030c0a01fc00185970b1635ac6b48d5304ce01540cd832322063564094831720ba429411b82d320aa0e5c04e4157a2aa101c3ea412980f618140018d692206354c6ac805503360c5c0ab8d5101ca04a40d28d7f07ca42b2094c0030c0a354c02a807b210a05c40d886190c361b2435a86090bfa04a4055844b07b20f9426f8d7e82af000c6b28d690b96451c0768d4f04ba411411d8995034a127c6bf412781ca049a006c00502a2003415e820f001a45540018d7502ab14fc6b2412f807a003a017c029002a0d6a006c003001a001430285970b160b4c10d802e81cf0c54541822512ed037602a80571b8100be0a8810300fe000c2e48d611aea356402b827100f606441f3853f1aca41748a9915d046a08dc6ae8d4f004e031401d8007208a0e540d28af50ba235fa002c00522aa00bc32f406d92de271416a8994805f00140178003042635aa017c02f064600148aa85c900da399c7058e57062e0b745958b270aa615745948533164901b6002802f0646084c03640c981a203146c7406da2aa000c0648d68805f00bc002800300d900be01780031aea))) (q (q (ReplayFast.packedGroup 6 0x1b0e0df827103e91afe287802c8d7b0cb40e140f981f2410a35bc0cb08151ad61fb84da8d63011c04b46ad8a4607e20d9c0390365021e06280868d5701740308469017602e426d417d82fa031404441b382fa06ca354c59902c11a8e7688ed706f63b4a238c4bd017602e4030805d00b6007c00d85950b1602642ef904508e2115c001883886cf0d9c20546a19d260e2474041cd8b7e073234dc5470b9d029e02d80a70176017c02d801f0bbe001e00380c68d333bf41dc8eb48d2f3e4c1c18f948d2b0d9c12746918b321634236468989fe144a33fc5a30b9e15242a188128b8b153404a83d680d7074c28c40118cfe004429d806b0b8917b627f84590a261a7c34445c58bda1e0a035c06b0926126429c85350cfe1714239805f00ba0b3c14c8691104620ec43e8883084e1a52348c06b0932004433f853b0d211a5627f82068cff19fc0354693884e1162348c403106212c4444468d80ba016c0a245ed88061e3a035c06b0022018402d85ed1e063f7c1c1902d0ee101ae00885ed2042017403084690b6a16e429d877b00d60e343f887ed0ab21fca169c2f305a519ee030805d085a11b2035c06100ba016c7818ec508a23bea008c011204200442f685b50b7214ec035878c8bdb02ec05c855f09b901ae05d80af00c2017c2108fab0a463f72008c5c50b8202ec05c80af00c2017c02e805b003e004424c849309ba14ec2108f011fba19ec16482cf0a720a9c1ad830b1fae0c4401b837f05b217b4035467f893219fa345c5490aad1a1602f805d053e0b3a340c4b10eed19fe3f184b10fcd19f6258881a840f16cc10384588cf71dc43bd867b06c214d43c6467b8eee1dc4030801f002214e43c4835b068a3f4233cc5990b3a073a33bc1bf03f119d680881968ce7064418a908a839307240cf46718b4e3fda336c187031203b4821466b85aa291a334c6cd0d3e144a333c5c90b9d199621783588cc70d14330c5010a25197e0c381850086026a32ec2a5021a070232dc54b0b9d194603e80810a9607b412f464f8d0e116a1b1c08300fa0094009836307a1193643a861f095e1c32325c891095221d2323c4b1106908be3b180ff0e19003e117800e8c83126c810448f891e157a319c5450c6518f611986468c7312242b84633810601f420983d282f3140428a4175844a05ce040863302e605d40bc8f4682e718cc03e80811e0a05cc78b40318062102a31bc70d095e21d2319c07d010201fc7858f6f02fa3d0a30dc79b05ee1dba309c07d00fe184c30d462f9e9605e479c46138c263d240bc8f188c37186c7b845ed845e17b2316c15d042a0c92314c4af0df1189621083d28c431e0430f84af0dd9187e03e807f030d187603e807f0305186e7a2817d1e19184e0b981751e0d1846023809a839b04dc216816708d611b41fc84d88397072c0e6859e8c1f167c0e682f08c1b04540ae460b8086182606c824b0135181e2b983f1083d092612481c70339180636e86ca8bff140428b45fd8bc61b4a2fdc53f058517e607b90428bef14342de859e8beb0684078813c8be30fe4094430783460ba418345ef85d206722f4c2ff054e05622edc0950311175e20f84f68b6f0c9404f84fa898f13fc28a444789fe43ca222c49b09e90fee088815e877b04640af43a981da05521aec35d10c60ea425488848753131c4578863092a175a1aec35d07521c9a1dac4fb09ea0c9404f832086bb0ef426388af0b420d7444b854b0b9e11142ca816710590d763f784c7115e168403d80750b6e173c2a68547101a22b4454834306b90ea63f783bd088e225c2db83b500ea01e40b3859d0bb61a4401e83fb075209122dbc3bd0fde16542db8167068a20b21dac3b510590ef61de8445105a0d3c44b833f0b6f22a428083ab0a26133e15f86ae87f701d403c824503a240621dec3fb10190d7620083ab099e0ef21aac35500320d722b7c3c308350f161e2835c87cb036c04d43b5896e20341f283b50a9222a435788970a020afc2b1c3450a25157e2db9020898f131c2af882d0ac611cc0cc842d0fde11fc423455f8abe158e2b186cd0add158e22388970d5a158a1f2c86309560f922f0c2a105e117762e0853c8bb722cc03b807b084a10b443188470aab13142534447898e0fec40684470aaa0faa223c44710c60d3c2eb45d985ee0b822aac8b30a86155445644478b2a058422345d7895620b22eac2a10381160e150815e8aff16fc2384571885a06622b7c8b30acf16a42e14231846218c2263c4c710c515961a7816e8ac70eac45444c7895e12ac26345618b7e04dc166455f890a1fba263c4c71059155e2d385ce8aab154c454451f8b12173a267c2310cf113362df8137091a11aa263c1130e01129614883248947077c1c8449f8b46019a22fc11d02c1112628585090059111e41684458956218a221c11f038110260898198880f09e41214405807a195a1fdc4ad10c50fb613f824487d7168c2e743e5a07620b21eec2a102b10f6e145857485c70a6c17143b58a9222a444b83ab80f601e41d543af823e05721d6c3f3083202fa1d5c5010a810ea60e9875486e30ba46c041b180f60f9c146408783620dc404343a582ee442c2ef43a18a463cea1cfc54d07a90e7609e8461029d0e6e2c085ce87330fc40cb4397885a059a1c9c1bf049e41dc0fa4391853e40621b4c05d06d1) (ReplayFast.packedGroup 6 0x2346c2c5a51b0715143334d81898a333a6bfc33f02c135f66be84b30aba25426bec55d12390ed624b83b49af312d43844d75822e00b26b8c3ef1ad7125c2794b23867e03ec0b0491b9236248c2598956923712ec25a8c688f131e2425984b512352c7e58f8b850976242258fc4b3096a24023c4cc610976253a1edc3db18d612ec4ac43db896612d4492433b8676287c25d88d8867712cc25a88d285171e2451a408d8516023419d8c91166a12a464e433b851602340d7833b06722c7c046828b07b628d40d7802b033e2c8a1edc28b011a06bc19d833902ee0fbc51a854707b62e6416a8b1f99721abc569408d9ad6151458f808c9887323c2568c429ad702340d7833906761abc298828b1ad62b2c256855d188535ae64b8b97895a312a357c5a10b920a9c2dc859e86eb0d0c357408d972e35ac2a2808d166a0a2c3338581168e095e56584a9159902362a28375011a095a1bac54506e935ae5cb828b02ee06bc1f7802b1ad6067c2f48abd095a2b2a6b5c54707b524a66b584a9095e24a26b5cc8b096a249a6b4cb9109522e4a658c4ad17012e5e6588b969ac312b46244b97851635846b48b9f0aba14cc5cb4d6985aa359664a84a9194135861458d5d947615742998a329ab328b42568a1a9aab12ac686498183a626026a9c54504d935462138cca8a87151c33343bf8a860efa668c4b919a1353e25584b718a90a2e14585451a9e41940bb4d4f851615146144d3b8952251a682c4ab096233c2668c4ab09622502145cb1f051632c627b8bd987de2f62615c4ab096e317a4bac4ab12e91e36197878c85170a2c6588c2a996b12ac67f4cb1895612c43338581168e2ba2618c2ff1523080c5484975896e2872145c4b918560a2c4ba8177095612c41ba8940985730ac6188c73896212ac67a4c31896212ac16a8bb0985f12dc62e4c2b895612c45264c29895612dc2588c52983312ac2588cf6982712ac68a4c0585aa2f225f6c4ab14b12f86015819e97b3104c0bb4bd58686281a5e1c4b712452e2625b891e970f0a9c2f482ff0b7207241654b63896223b25aec2d511ed2d5e25a8a2e96ab121c5034b53854e2d3e2de82ce969b12c44ab4b4b896223625a3c5e905fe2cc259dc5bf026e11aa59bc2910ae92cd620984f69663072438a4b2b89763102594c4bb14352c9e25b891a964b12dc4804b2385aa2e642f48ad292170b544854b2185aa265a58fc5a10ccd2a7e15382ff03352a462de8714951724c425d8c48950f2e0425d890295070b5450d49bb95ae22a645489e0931b18f415c498983c6096a4c3c5ad175d25de16a8b8892eb0fbc2ba41bd87de06f24b7c2d5170d103e23c84851809095e2e4828b04b6097420782570bbe162401482f102b2068c0ab48ff88fe170a464c5a50ccd22ce2e185670b5a2b9a458c885160d22be05e830c8e6f130c662445f86a2117a357c6af057e19822a0c7370a821daa238c4710eb1219e05e8866915b121450c48a985aa2a5a44bc2d51779221616a8a9e90f70b545d94417886600b21f5c2d517a10dd61458375081e007c2ef43bf8b920faa1bac09501060a2c1ed840f077e105c1ba8163017d21be16a8b9090d70ff427b4867835a00ac2ef4813902628b2432c483090a307a431c483090a3062430c483090a306a423c2cd01e306840788156907b0b545cb482d85aa2f3240dc28503c60982409c4a9145d2036239902c8fdb1fb465b47ef860a0b323f6c559195d1fa62a9855d18551f562a9855d1a411eb62a9855d19611eae23e848717d91e6e21a859e899f140426786628f271314668478f886a04e42bf478d809a0d6a3c4c2d517310236041828b081e177c00f832f0f1202341bac5c90b9e0f5c2c4841706ea066a046c28b081e1724041808d017e173c180858903351e261748322881f103c2ba46dd8dba05322a0c2d50f25133e26785408f03154465a47718ace170c2d68a4a8d8f1b1c618476f88e640823b2c47718651d4616a8aa28cff0b545d2447588ea2f42303c2d51751155616a8d3a88eb0b5469f44718fae0b5445b43e39a520b545e1439d85aa2efa1b3c481090611d460342ef8d9e170a176c2ed09ce13b470942ed9c2213ac75242eb8902120c50b41cd81960d9a0d9c1a9073905f606281b281d3006c33f40c7891a0732055c0e10c0d029e2158554813b0494177409981a20bb201cc03902f901ce06182ea803b01dc03d8deb203637a403c8ddf22aa37742c9858b0ea1006e2e4801d035a006c05c90452166017402d809900e603a403080ab003e02ec2ef80c707c6029c02f809d04ca11c406e84df08960654881911281f3069407c4763895212cc3ff42318a8615142b48231100d1d7e02281f08eb714cc0cb4755802e067a1f6c3ab03a60fb2171c07700f20b8a3a8c5230a520d723a0c27706451cf60e982448e4f12543f483470fc90fb61f686b284631c9c03a80790e36074c408824504620eaa393c5470a9a205238ac2a705951c0638a87010ebd1c563ad85430ea20eac35782bf0a02151438a87408e031c043ad47158a260d0c39e47018aa61d9236fc59d059d1b76075814e83eb06fc0fa46db8356136a36cc04902451b5e25584b9096e245a317c62f1eed1b462d985ad0b623512364c6c7230a30ba363c5590aa630a2233c5bf08ce0b3a362cc73068630a2232c4652081)) (q (ReplayFast.packedGroup 6 0x269470f4e378a8a0f5a70fc4a11ac90e761ce8a5a9b9b0b545184dc79a36354e2588caa9a5f2cc45664c4f9c6e3f8a54dca9b05aa279260cc5c31ff605e24d2cc7309430efc25089a5183236fc64c4c19934a12841df8b87895633b24d2c4a1134a34146df8c9c934b40ac25089a5170e2ba42558dbf1599190e280842703fa1a7432185ff087e0ae24d9cc19194526962509029136634bc6e382f31b12287c6148d53095a269462781d31b99354e4d984a11b12154c29d8cf29a5f12846e789b3894240a428085c91aa638e47248dc705e6392c70f8d2f1c9a39444d985b1085613142e986e10d3e07cc15981789ca3074c2a98cd31b9b16c426285d30dc21a7c6e685fe9c9b154c5304d2f8b92354c4e68a651a5e342e0e981131a15392e5e485531789373619f8dcc9c9317246a98afd0aa62c0271ec2a7199138e625085c91aa6387c2558ca30aa6327a70fccf30aa633da6d5c9bd095626aa689cbb109562e4a685cdc9057e05e2664cacd192312ac5744c6981220622429c4ab10a51f563ea8c691a5d12866df84a109622e1c12b4c59896232ea28bd0f702f1128625484a10a2e12cc29d8c5a938707440e044a18a2e12846c445178b92354c28b89c30952112c62c8bfe938712a44e18517204a12c42a98c909387145c8128e0a8a2f17246a983bf0a2e270c2548cfc9387145c1df8e4909520efc2a98cfa8a2f17246a98d131b56387c2549029138629546858cc903a614045788dc705e613945ff86e11b9a1a7c19f85169c3f387c25485531381387e25483bf0aa640a42e48d5314a637140e981131b9a0cfc7114dab9c7212a47254d138b92354c71e8e411a2640a425884a91b56325c68781d302263734280833f1c3e145a725c553176d344e2548d129c9312a46804e478962095a722c4a9096226a2019c4c10065390e08984990331390625489c69c7b12a45de4e3989522ee2122c1d3048a38de71981788c1f17243078da49c6b074c03582451c6709fc3534bff89622ffa715c4b11c552fbe25884a917dd38be2548a549c5312c47144e2b89523232647c4a9191d38a62548a2c9c4733ec4e08d0b0a32387e15f8dc89c37074c26342f585ea0d6270cc54f0b9d136e235846d07f2136a2fec5fd0ad9385615083fa82ef0fdc0bb4e138866167a707c3ef02ed28be51784ab1499382e25484b1192d3496186819a980716bc6014c6b994612dc6354c8b896e319a634c5511a4930fe61f84b10966312261fcca1096e31a2614cc29187d204e4ba881286af005c0158356987f30fc25984a9187930fe61f84ad191538262d58ad09c0b142c0ed816e9bff328c2438bfa96ab2bfc2408ab893e7159c4f94a179bfe2e4a175c2eb142e298c2408a3885d738141758b549c0b28342428a2e9bff121c5b64dfb959a12145584dd5896212ac5d84bf1816a3752312c07d010602b405b86248f57016c02e814c86cf2fc41b387ab1bf52ffe2548c9297e32fc45ff8dfe98ff06142fa814897e331fc650847f17e12ffe23c848517fd380603f80231b4937fe60e847719a937ee643847b17f136fe08984991b7e06626fbc47d141137ce52b847d147937be1508ded823e057a6f5cdeb14b212fc5254deb8986130451e4de98952282a6f1ca1f09db12cc2548a1c82cb378c01681651b4913a625489c489cf139c7e684ed1f21139e27484e71f1937967c78fcb09d63f3a6f1c2ad055e00b26f0c4031fd5377625984a915812b762d68adc877f0efc6ee4d3ba04a332a62cd025199112862a98c58877f12841df8d3b095231642a984b318b5377e0898188894312846eecd3b1b11180e2de860289430efc6ee8ddf09411c5617f87149bbf37741df8d3b0aa612b46334ddd99e234ec6b54ddb885a122c0b34dd995fe0b5454e4dd58356108a6e9c55315e1373e57484ad158536d61538db49b9b126448f4dc984f218d48a1824696630bfc2f485bf1661347e6e28d1e9a77168c69d4dc7854e16e46da4dc5896212a46484d1f9a0a32721f4c5c11a4e34ac1f18afb05fe17a40e487150b7a156468f433987d20ce26e0c2ff064136fe2c7903c9b770cbc0d74d6b895a319269dc5490ccd266e4cd8a5298b312cc2548c5897b312d469d491f822605a246ec8dd097628921f4c4b50966247a19ccc650976254a046c08d06720fa424a8bd909e50fa604683391b0a14c46c48dbb1ad612b41f44dbb896612a46c3c55d18ad1cde260873698ab12cc2548c549ad715746314339811a0ce45ec8d6a86730ce46c38db79b6e12b42548c689b6f33d42598c5c8afb15f415c4db5966205626d8c5bd0a1e167a6d7ccff0952346a6bec04301b2025a6b8c4c5098233524abcd7119ea12bc4ab4d71895212d44a54a1f943e12b452643399b0e05dc0468d71011a35f46c381af06720cbc6d4833a9b1716642c78d8a9b5b12a45284dab94b212a45324da5833e0bc26d1ca4f0952296a46ccda311b212bc5264da3895212d446b4d7d811a36946c2817707de13dc6c281af065e0ce46d48d7c9b13368c25484b318bd35f66c28177035e00a405e8157153e14cc1ed8d891af936a608981609b4b361c0bb808d1ae2361c16a8da09b4731ac2568cf69b4336845c284ad1761368625484b3170536765b88d97890e14546c8cffb0b85363e48384a91211362e10285289b1312bc25a8ae89b0f) (ReplayFast.packedGroup 6 0x25ee196812e912f37bc04641258b620492046c8971b82023456984ab15dd023644b84a512f60a9c1508995011925ee44b84a5164125e64bc84ab12f52c8644b83fb011a37044cacb2109562652590c97913c22fbc56c499595e2154c57a474185e61d0244bc995112e0a9c1508c7d01192656046889705420a9c4544897811a225c4ca8bb7180a2c825dbc4ab177d2c862558bb6932b2e645908bfc912f304c2558995011a304c1fd8e4b05aa225a4cacc13132a023460983fb095627f45f78bbc9827304c04683fb19aa023416a8d5c99ab0fec5cf89f913222fbe2d48bee8ea31d4416a89ec8ea31d445004c7d89562a6a609c08d07f6304c5cb8b9b05aa30be2558a5497372fa45cbcb9b09562e5a609c08d07f6304c6178c0505aa154c5f64c2f97fa30ae2a98e4898272e5c2558add1731301625582d514a52ff616a8a3497d30b5451b4bd59c9a40625dfd03115dd2e5e5de8bb70aa62ee2590d03115a52b765cd8553173d105656e8186868f0d1c20a4add8b9e0f2c27b4a5b94ae12ac51c4a1f896e28d2437c4ab14a50236046886f1362116a437c08d136221ba4f4c9d903a629f2442c9e915ad21be4378d5510de22142558d150aba14cc683488590de12ac4428d1493d312ac579486f8392330465c89e9082621ba4f4c1c909f612440e4499589562652304c609176d26c624781c8811b02344d8845a938327a425589c094372f5450d49e9959612dc56049c1895a2af24d8c5c904da14ec2a744a1894212ac5cb44a19856325a046c4a1011926ae0b18bf0811b02344d2cd55197102360e485c912fa15142ab808d0b9215142ab8413135612ac04289ad134a28e24d5c085138a295c4d2c1d30aea09dc0bc898d9c66091a4bec71510de12ac442c5531a2121be2a98cbc8e2b304c660408d8a8a104c1e9808d07ee0e92250c1c9094217fe0b185fe8c13270471181d103a6070452945ff888a126c206c4df081a13ea250c1c90b9209b40c383cb0851117e05984de88b7116c2558d6088b730bc64a4429893613ea20ac34517d10fa6214842b190d0efe20a840d017d07260e483bf07d2116c1df81c909420fa468d845f14b60b545df8dc115ed117e6f681c907d20efc5c38c9888b70a9c57b43e983920efc1f484a919f50fa60e483e9077e12a462a8d8519fa154c68043e983920efc71542af910a27a20e4c1c9054e117c57d81c90b3a17fc157847308110abe1f482af08be0724153897d03a6301458043e98bfe117c0e482a108b62992157c4a108be07242ce85ff111a224415782ad07d236da2ffc45f1c7a072222fc1c908be0a9c28bc4a915dd117e22f90250a2d17a60e9898d0bfd145e0e482a71c8d117e22f81c9054e145c2f484a91362271c23e8c7c8bd312a47288bfc8a2f07241508517095229642a9886e8a2f117c0e482a7054213b62548a9a88bf12840e489a50b3a0abc15684a91b6e21d443883e988be00b41a48da88393287c27681c9135633c42508d2907d236146b541c9935640944d58b210a2e287c2768add0bd2072438a85bd0b1e0bfc66a811302c2062418e80470c1133566c287d495bb25f40e98add183211cc598c11318fd2c8650f84ed09420f8c4d590250a2e287c2768b210a2e287c59881d305aa3f9c602c5a918312cc628b8a1f09da301228bc9ab204a145a52fc5bb0b3e1afe28686be8a2f12842768cf5143e33544e58aff1a6235c42d881d30a2e174c2ae82f31c72348a4d5c4ed1356344c6e08afa935726ac68989a509da297c69d8d2f09562cc45744d3b894a154c7f74a5f94be2cc458049ab934a287c2768d3b0b5226ac2558bef137926ae2d48bef1355344e4d28a1f09da0b546894a5f994611e466b4a1f89da37cc50f8ded14bd287e6f984ed1caa367422dc55314c2361450f42d39b6200b2092c6871fe210ac262845b0ba604941694e559bda37ce1fd84ed145d36d651f847f1419367669d84ed1bda29926cbc34902c134ee4d984ed895213b25a3d02514891b8e09282c889db13b481286e309da2d1c5988aee968f1b8c2768b311a76382c2d483fb168e25ec5fec50103a6365c5574b47945a120c52988978ace1b3434f8663141521be2528a5489db1b8c69d83fb10de13b444b8bfd08e611f4089819915b6163c5a34bfd98fa17a40e487150b7a2ff44e08d0303a613fc81a8ffb0a2931f657785a917de25ea44bcd3b112e0fec69d886f09da271c6878ccd03a616b460c44ed94a629642a98a551b0a13b2437c6e31a760fec7058e2910de17a40e487150b7a371463e8bfd8b522fbc2ae89be97df074c60c486f95de25ec2d4850103a6365c5f746e38dc6409469d83fb10de38a2371c3fb09421b8c036489788fa121c5fe46e38dc6074c44b8d3b0b520b545db85011b3921be258886e98fb11f42418c7c912f1b8c44b8d3a8dc7395469d83fb1c0212842e48e591cb616943a58df314a628f427686e308be157452885f71b620592371c5a90b1e0bbc3718db509c9193e32786ca9cb70fec7144e5987f6296272acd3b07f62a6a69dc4a9134a128472a844b1a75395672a8e5909420fec52b89c51a1a332c0e984c30b62145c68685d30aba0bcc71c8d069cb3128468a4e5589422bca728c5ad15b539360ec81e50059392e16a8a589b6b0bcc6da4e4985aa28ea71cc5bd1b69387e2df9036934b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x218c5fa84871939180630085669857011c0258182982701f404183d4827304e4236819708d5301609c82ce8f37267c3cd44ed89da2f7a5fec131059d2fbe10582ce97d32ed42548bc081af035c04d460f8c1e3ee418c8f8e96e72dcc5c184b717212f8e25584b710012f7e6ec89e697b704cc1854a178306053c0a284910be927662d48a168fe727643f94bc78862410a5dfc30b0346061a5d7c1130c392ea6155904292fb35c44be8cf4867b10cc19e4b7f854e387a5bec5bf1c250afe36882be96f70a7c2fb4241844a0902238c47108f212145b74b73895632c259dc34d085e058245ec07f01020bc211fc8bd18d508ee0418b3a847308e47d68f35047a3e7a11cc23b047208fc797423b9e4208ec7ce4b7187e613725aac1a320852d1e00d8187031201fc59780ed2262012c0028b3b865e00b20d7c1af0a120cbc0b74b318606136a114c53f04512cbe0158027208641fc05e85df00092b7608f816115af16740af4aa782262a3e24b8168943316640b749d99bf6121c4ec445f8162117a50bc6d1177d285620983e4832f0fe40cb49dba08606121f4c3e91aa232524eccaab1562120c55c42218b7a08824ebc5bd133e167a206c40d154d27565ce84b1178d06ce0d981449367382c4d949cf81620c2a3cdc5bf0f3526d6085802c93630a8c152802c933f0aa44cf49ab80be0bd217dc04705f5269e0d4814c933f0aac016497d8986332a4b5c2f70ba64474170491f96c215745ad48bd896212cc62548b7800a173a43bc89310ee12fc42648658856131422c47f18fe221946ff48ad826e2cec2348433032d22a604a83d2910b04dc164480d82220572240c59d05950bae175848105aa1fce5aa8ad689031fcc5be8b9d09022f1a3f9ca17090a120c5b947f1987633042408d308edf1214597460f86260c547c24415993e334c23b8c1a881b0bdc54743c989562d421bbc1a5030d0886165822106150bd602e80b906160b2215fc5ab19c10a2e7248b9e82cb05946e0808d08e60bd414582bf156a121456942bf839211cc27a89ab09f60bd430f82bf090a1ddc1df42bf839211cc27a89ab09f6187c20983bf0fe6154c3f8428b811a11cc14582f513622212145c1c908e613d44d5840c82cb023423981c913420234239837705160f240b282bf082a267c16a8ba908fe2de215fc08d08e60ddc0b2828b054e37b481682be82cb0234239837705160f240b284150c1d19ee16a896a82cb0234239837702ca40b44ed855313b10f262d282a71c020f240e4460f8c1e19ec16a8a4708fe285233dc2d50aa622a2307c60f0aa62dec23f8baa8c1f2dfc23f8bae879310b42df860f0cf6247a0b2c1c9011a11cc1458377054e38043b7880d116e352c089819902d206240c2842f06a20f240b1816509f211942ae8d8b1a851dbe456876f05160ddc4068d0b117922b6046847306ee22b48168bde915b02341bb855311592036406808c915b11cc8168be28edf0a2c1bb8415854e37b2145c08d06ee1054145876f206222b424282d5142522b62428b788edf2e648188bfc85170ddc14585bf082a22b46aa876f011922b62df808d08e6408465c441586ee02344be89a7206217fc20a855305aa22b220ac4ab0829269e81889b4934b0d1461b428b811a0ddc81889cf134e269414584790c0e21ba4e7c08d06ee40c44be89b5095611e451e82d5174126d656e8c2b17d125f64be89a7811a11cc8168377811a11cc0e483771343104c27d499587a60e941d1900c86ef02344ca8376933f284c23f8b46932b11cc59848a9943211fc8128a4a86ef38541bb808d11521214304c4ab155d17fe24284ab181d153e2a7848508f226822a7c9a708fe267a207c40f17ea11fc641447196da11fc5c74415972212145b8437786ee2c5458e855316310dde0e4848f011a11cc59081c90b4217fc20a4125a03a0f72046c5c9011a169409285cf08e2153c4ca81c90b9213ec1bb832488e32fbc17ac5c9039216942e784fb09ea0f1c4d58167085a304a092c08d024a16744ca8408824b26540468125180a33ec2d281c91b06172431c842d0b7e047417a8166824b27540468995180a11c45ed8571033205a42c7833f19d21b34365869f0cc2144c03589b50c1213fc4eb89cf04060492674c5670b860b544c34bdb8226023248fc16317b5225e2d485ad19d119a62fa818488e326544ea8897011a247c23886691a4927ce52a84ad144d11c62e08e010cd211c453b8a5314f6159c365855914e216f40898571033205a4522842f06a204940ff81648cd31404089857102d21dc419f8668923f225c4f6899513aa225c04689f30d9a1a7c330833f123d2756046902513aa265467d4d25944a344e2568a5299f7072427a84fb1356335620884de97e315646a04bdb877e13ea4eacbf1011a153c46442bf93aa29e46a38bdb03a6044c0b48dc9067e0afc0354bf1811a30141538e0117e226540e48113033205a40c28189116e10bc1a883c902c6059427c84651b1614f2609c40d09e930160468995166340945984bf1932a2c844ca902d03921724136854f132a02345f88ddb078e13ea5f8c1c9011a172413689950a9e169420a84f502c610325f7c49703912efe2d78cde976f02c418648bd94fa154c54048b7918622f42a988b6882b07242e48d2517e21052590c591204126560e484970119) (ReplayFast.packedGroup 6 0x169c4fe89bb140624e43878a4a940717342ba49fd8b02162481b813704260512387c5a70e1e27bc4ee85a713fa280a387c5810b121c3a525ce0d063239a2193c0fb0b4e086c0a78145064e292c24881370962279a525c5a713c603ec10d814f0b0216242d085a5093a13dc52590949ac3234c25b88d49aaf168c2c285810b4214f4108852894970bcc25e81fb0b4e292a6a8c4bd149718045254d0b862a0c4c6fe4c7d9aae0c646b349d58b4a2752039d14b00e5313e25a8ca0948f24e44fc4a039d4215ac73649fd8922100c4f349e198fa26ea387c70f206d24e625589fc8e1f168c2d082030a7919be294853c8b0f291c2018a08887b011c1e9443b9c5a15cc70e43278b4a169c515813713c10bae1e180db07de107a16ed0730a250996387895883f707ec31f847301f6053a0fdc2eb1a1601bc21e8cd10b4a168c1ad843b064e168429e82190426086c2908587056e387470b8e2704ca0b74337906703f5161e2c485a71ad510ee685806f087a3344501843b08e616042d085a50b0e24e42368c86940711cc2c085871aa2121449c846c887b358468585a10b4a169c10c8213043610f462782b713f21214501443d8b0216242d085a50b4e389421e8939059e26ea627cd71056e313a6b8c5890b4216942d38e1f1ae210f44dd4d719cc20c647014d619a1616242d38d610432084c71282b71ad7313c70f89dc9ac316842d285a7087a2fe450382d516d935561c5838d1d0d342e23980fb029610ec49c4c4f8b42169c6a88a48927316842d285a7137604dc6a88c86912743ec044475b8b42169c68543ad8b46169c49c8a4085d71294175889308e60eb4627875b1aaa02fc6aec4d309e93556268841109e51d6e239875a927b00fc0a743ad85d611cc07d85a10b4e35441178a49109624f40c284f5075a13ea6a8c5a508e2169c6a882d5090a28aa3a4c2d50e9135462d285a708e20b545044a31835613d250dc5a30b4a169c50d8a309a17292449ec5a10b4a321c07f893c85d711cc07d81490b4a16841b381370b4e1294175475b8b02161c01280b70eb611b409b8620912711cc449841909f5224e252807108e603ec2d085a50b4e0d9c44982ea99a3168c2d282f8845f03ec2d085a50b4e18741178834989f16042c3805d00c211b21d6c1a5075924e607f8938920b16942d38b8f13f603fc48242fd844a313a00bc01705f91e6e1a7816680b31e6c016405580a6015402c8ebe832b06540c68eb896f710b406bc5bf026e11b201fc03f01ad2a5602283e4899b10b426649df8cc612146c848c38c7212240258166912704dc0a544818b1e1202398c3f10251153e2a787308c7f086c19241b7836e088c31f488d804a0d62444d11b0815220e05880bd083d03d607a813c858f0b1c18e44e780f201dc7854463831e118c835403b80760222064c04705f6026c06482d087eb139c6f2400b87ea0cd4005487d995a125c68e4877952a0b544ef4853826e053241dc04d03e120e64d8802d020e057a411c5a716f51f9e08c815c863f085c18f47c7868a12143d3cd910a311e0e10182c88e1f242425289550aa6254a37bc3030639108e0f3839085bf443416f419b833616240ad80810cce1534211408b81be016c0d5808a8d033e1c7c184571e9d19f602e805b0f05114e258805085eb017c02e82f484931a3433e845304921eaa264c4c30c010bd63d382f48493014412486f7022612d4387424989921a0408982488993130c23984c88cfb114c3d5884d08e6017c02e877b05920bcc22a860088a7114c42580510f56126433e46e789860042229c0510d1a114c00884b11066044c6bc44538f560144261845309321b9a3d3c2a7059d1326264874c8f07044c0a2474d80be017416446f780a21b9e258883689930bcc300445580a221dc26184c11071114e46184c31095092625a86e883e70144258874480a3014441d81f30b7e1e0a0f9c1f30b3a017c02e8d5483e7014441d806100ba11b4246882282a712f4300405180a2220c030805f0f0616f429480af80be01742cd858d059d01466a8888d00be01743c182c9015e1d3416a80510f8e0bfc3d340af8f063544446839103a2079c43e84ff0a2a08cc36987e708fe40d2028c78300be017416482f300a2354444685ad0536224c2ac88890a6e1f9c43e847f09fe40d430086cd08aa07ca028cd51111a017c02e805102a61d3416a87830f8e0b2417f82f311261e9c14d87ab08e602bc6a8888d0b5a018402f85c30c021b2c229852303fa220c27e8cd083271b3419f8d0a82a71eac6a8844b00ba016c05dc14502321272028c05d00b6051402f805d0f060b246a8888d00c23d4c02882d50e9a044408c86f680a3018402e805b1d7e032c3c180af08961b9c05d80b900a21f1c17f889309ba3db40c984c90372186430a90c922420a34127815304ca3d5c7af82491ec502be02e806100be3d6c02d8ebd017602bc3f3838306c23d7444185330841208e42988229aa314ec44485351aa11a162de86849aab0b3c3c146f7904612e437b4d51912615644414cd18b7a14a21cfc095073d24a666889288acb15242b24b2f8b922cba6a0c5b90c811a5606586949a77152c3334d2f896e2b4a685c69f0a3133ee0ef901899eb23cc25c8ad299c3074428c4cb1892e0662635c1df01cd312e47984af15dd2fd624b84f490c7)) (q (ReplayFast.packedGroup 6 0xa7452249f594f2126c2da48dd93da344c51287590eba237450084f7064223fe18183be91bb29ec27885b11a8229e447f86cb1fe223742628a5291bb29ec46e85d291ff29ec2d888ff1425237653d8a7705e60bdc4fa8a91227d22de2a6866689e334942788b348b6b16d481044f194d2104c5128a1f0b4a29a42098c8709e206ac70788b689e313c466a8a6889e329a4278842d081229a420988dc94d329a423984fa94d3328453c8b190d9a1a7c29b853314d2284c53884ff0a260d1451a8cc7892e13ea2b1c4ff0ac532866a089ec990f15146924b198ace29ea525ca4b1fb526262a58285131110f61aa843d06b5273672089cc8c7b145431e82b893df27bc55282d516312fc65f88d430aba351a5f8c55317e1320e6a28d4b0aa2352263ec50f03590ae614d82b8861b068c1864b2196424062639c03f0289158617f82a70ac126de4dc853b136d15f60e9869f0c8a15f428a4c4f867e23ea601c2f709c92fbe65e84b11a592f8e2c48e1e904703140618ece8bbf063c03243e787ee177a194c3e70651105e77883b71ddd07360c781cc81df03bc20b4317862e0b22234c4d109f20fc423441c1823206642ce842f086239340e042d3853e208c1694bd9889207b45014bb181da055a4e7c2d514c911ae2dd8203206e221409b8b7f0b3a11ac23689cf07f244b22c3c587147d2ea64be8d30833b00ac0ce4ba585d203e24c6c98d0a291fbe09982a70fdd2e3e1a88160822b0a7c08a81c096df153413045df865e177a5a6c4b718ad2c7666384c319dd298e1538ba8859b163c2ce82cc8cb7168c32d4a4b904a0e2477c4a49885a1e6a2b8c48d0ae1280e2a5816e93fb0cfc67049d5850a0c92334c6690289254e2c883fa89bb06ac26e41eb83d604840e0493f9af20142387c70f0972313a49cc02d1fda365a454cc731ac917ee2a688a88b1b166c2c682ca837b0f0c1f2801903790ca619485fa86e30dc418e48ab8052177a114c26f0451072e0e581ac817b02f4058842090bb069c09e4317841e0c72133c1ab09bd06de0c88267051900360068317032206da412c8251de60e0c7ea482586f60dfc77f447588ea29ba206c40d163904ee09d85bf08d5201609b849c8ff3093c83b8676878b011c2d185a507891f2e02581228f7f217412f47bd8b02162416747b1808e33420acc32f06b5055617881a302b103de07b81548e8f16c4601474386b60cbc1e9473f86162212394c74305aa1ef20c1c1830e8d187608f861c8e2f044430e47138e260b5438b470785aa1cfa381c2d50f951be637c882509661fe237cc4b1096e20120c1c2d50f7d05d603e807f03061c0c45581750e511bce2a4893882e701f403f81830e0e1ec40b946ef8dde12e425d84b50ff218cc41246ef8de612dc25886ef0c661be249cc34f1825206e2a5881a900324e440284a9100124e625684b310ad21760098023127120865f18821095a1fe237ec85d095e1bf249cc28903e1243e2a48624917b2204254885c916b0a9c45e45e1810201fc2f047b18e5a22d411287b0920b077c40648fd8a8e09b2354c34f0d52159247dc5ad109522265c984b51205212e6c886608e1f2d344984463896a12c449543ad875a2d2425a88fa875b12bc25488fc864f253425a8cf6845f363c25a84af176108ae08985da83f72f644a984af19e103fe2d18d3a81ab03ec2d085a50b4e0c9c15b822b05aa035407f81fb140608bc56a84a5137508be23785a514062aac3878acc83f716945c784a5190a32242a98c8281ff0354193822b05aa07ec07f84ab174103fe06a81fb01fe12ac56d40ff81aa0c9c15b822b01fe07ec117893f075a16a43e3890e845f0c8418182ff01aa0c9c15b822b01fe040407d818508c637c41178e2c88c716042c4820920b60b3a117c0d305aa086c6ad84b10eb507ee07d846f0b4a280c2588cc881ab03ec192832704560b540fd82b7045e24140c485a5171e03fc07e81010b462e942d08b6f068a03542318e031cc203447458219093a35b4270875b911206ea231c189008a168c2d285a706aa0d6c2ed802b0ebd03562d085a51c3a37c47188e2d1c4a035424e804719a213847138463070636f40a08d5a845f0c9423789fd0b4216942d389bb09622a72115c5a1045608bc1928bad08de2752117c22b064e0adc2d085a5045e321c5ce85a50b4211bc65084a517f232f4387c403042e38b2117c217064e0adc07f822b1c5a37c406982d9052a186425881ba845703ec19389390e1e29243ad818514960adc6f883151c42068c0fd8311045e1684501884b045616842d18cdb1c6216942e68c07093a0d1427b8e2507ee0c2c1aa88a90119292e10b870e949316842d28a03190d1d6e07d8a030eb51c3e49c8327056e292c52481fb0e1e03ec2d185a10b4a298c6438cdb0eb6301c0c48345008a2fbc63e83831a160c6470182f91c0d342e2d185a51cc20be47314bef8b0216240a08bee94c716042c49037026e082c0a24a499c3a0c646f84939862216842d285a715ca26ec23784b115fd0c9e2d085a7064e29242d385a108de24e2501c5810b1240dc09b820f028924e653185a50b42169c2588a388e1f39b418c8e10864f07ec193870f0b4e0c944fd8d0b0b4a1684501831912723842501c5a50b4e0c944fd8d0b0b4239b449cc49d1aa213da387c32703f603ec19285a10b4a) (ReplayFast.packedGroup 6 0x46008845680b3004402c474b802222323a2c011143d1cee008886e835300440d441c18022070238ec01117b103be00880ee8d7f004435f47198022297a169c01105a51c2600889388dff00444eb44498022112237dc011107108ee008823a8deb00444d843bf80220efa378c011133d1ba60088e4c876b00441da409f8022027a0eec01103b902fe00880be805b004401646e780223fb2357c2d513b91aae45b81648d1b0394294468583a205e22bfc43f0af9150644184f6890712c460e44558962306a229c1110bb5110e25584b11815105e179812a81d303a45ba4241848205e2200c54d012a097a1dec2d51421090612086a6868f12ec2578be48493036c20f415381b20a5a083cbf9068e3092074c2d5141d02e608380af80222f52030c34902cd0176008811b1369016e20b8eb080a3146c2e7401b86fe3e92008c01b205615fc22a80108037006c02882488037150400d805b00ba12ac25c86f480bb1bc4257881c80370ef402887ab08e602e436985e30d9a1abc057828505221a3407d854104ee006c03087450fc620c438e87770ada15f402e8401104e173c2a487f48173159c2e185ad1099018625b80af0522006c366869f0b8e02e4220857b084e144c3fd884100c2019a05cc6cd096e12ac057828501720d1439d857d0e3102e60578291003601842e788590a5e1524074880b0aa2203a030c0611aad0146355844300a20ef422984830eee1d3405c82f302a620da1dec6850779120e24384830fc51abe19280ae8d5712443d546858a820924221c48d0d5506ee08f8c83088506d6187832080bf15142ab405d80be01743de40a1837602840da467d86fe3e5a2bfc49b0f55150624b87aa889f152c81d42f5889e3da20f9c09516dd02ee2a5826c8173018402f805d071a15fa057c1f3017202bc3bb805b09721ba202dc05d00b604440a240af815e1eac05c8497091a02ea0f9c0af01721eac4d582f52062408c0f942f581ce1a14239903120460bd441584b90dfd0bd681a86cd0d3e07440f384c7104e12e437d41f38e1212e441940b98f5602bc2a0806101720bd4124875903e50bd624b874509561d2a05cc2f5015e0b5405c8497077b20cc2558870817302bc17a82d500c209243ac88a8815f02bc3cb87ab0926126c3bd86e700a102be05c805f00ba0b241c680af0d5e0c2a17ac76b05ea0ef43e885bd0ed502ee02e805b017605321dec7dd0aba1f5a0c9c44f1ecd007e1de815d190e323c817859d054a074423984970932123400f8e4d0cfa014449f8abf0b8629340c94abf8b5a1dea526c6cd0d3e35fc28c4193896a1bea00fc909077a16746cb8c67190e126424b891b12120ef42ce8d9718ce321c246902f003e16b455f84bb11d1007e0ae81e512120ef42ce8d9718ce007c643849708e607446478a4d0f12170c0c98456991f04648178620990f04641de8c838b3a0662639c20d0cdd319e08c902f204a30360c281890bea31ca526c2a3077913166f584c51499090613f8240979b17447e54bc39a5a218464f4b7d8962323a5bdccef0956326a5aecd2d095234425a3cc170952303222fc45f09f10ee679e8fd907723f4258cc07500f63c3a348cff317610ca60b683288b2b02d42f0830a80b316fc23686910b2a167402c456b9fb615ac7dd499b8b5a266a579c07900ea01ec79544579fda058202ccb7d00b1113e5798457089e3f12579cfc708a23f3a563c31506323d823e5c6d90f9605ba548c5b92079248625984bb04c915d620c8574832b0654763818f1d6d24260ef815c8fab1f5469342e79212248425a8c6681ef068c17380f6898b29942628a3e9517360468e4a25944a402253dca8b09722f0a53cc0e1084129de5f88c8294e301e403a8f2894d311342278f64915706941fb88ab20891ac61e986b1079d294e3cd85990ac9081e23d842b097e081a525c473029129162578c0a911b10b42b8848d0eb221bc19681668e1b004c446413b89a604ea309c6130e1928d60148019024528960cb869094432d744684a1f83ae07840164031818600c2484c4b309762552444c889097212c4484496f92de2882509cd231a5215746984a0190ee2b1a2aacbcd0aaa29aa4facb75141e0b5461249ed8b2216244f640f381e621724f6c5970b3a072a4cdc5a915cd140628082dc928312ec4a048ff8b5a16a466648c392fa3452437c1091ae920962e48b4682cb14440b2408d8a2202323aec4911ab91d662468b7a857f170415f44e780ea139a36fc42d11851a0e0d0905a857f16a415f45b781ca1af41e944f195362bca1c6c58f0dbd0e2e1c58825070a0e041be8ef0871713c41c6838b070e3bda1c6cfd1071a3bb2278ca4b1fa5136624a84f288d704642b84465916e0722198c28f064901c6038899a853b08140e74071853a29c403889f4853b13c453b855914f503d607a80eb033101c6038886f146906a62db832080e3125c14e8071029a06a44f688530dca0a72038c9ed08ca0cc409f8497053a12f427887590eba01c4235831709f623fc20f446b942629ec3ac875d14021a0c23f8a450b7e10b4236846b09b2059a341c60105e6183c10882c888cb125c341829c8663125c53d829d09e229dc3ac875d0c7205a40cc814f02920cc42188041035203d401684651b1644fa46ec113029d193e32785c28813125c204429d91ba))) (q (q (ReplayFast.packedGroup 6 0x1b3434f868511ea1a4640689fd15b91a1625a8afc8c5f04642398199101e24ea30dc15708d62b542558af08b2b11e4571415782ae069c169d04f0721069e14f85bd04060b2c16781a705a6039c18542d38b7a080c14f82cb0b2a40bc0ec829f0b7a080c16582cf034e417c81882d30d22369418543dd8f6e302423c8bfa82af1c644ac861b0c421834057802b005218bc1508e1507ba055c6d2462f8c36007c342899b0c5e170c36985e310d6170424e8929022231fa317c553081d186e537868513361bec2a987110f8e0c2408c81c1092e01fc03e861d0f5e186c31787048e23266c2e186cb1fe22a3457d8aa318062b8237dc47f090a1df47f2468593361bec388801f0f6e170c36686d30d3e178c342886b864a0c8413b830f0ada06ac4354685959624a4567868510191bee150902301ce0fec0e887b70b861b3434f86fb02f232b425c895c8f6f11fc2428c888e23266c56b8b09130a1c4456c89df162d1c4618481190382125c03f807d0c3a1c443db861b0c5d26162e186d30bc62c044c28de115512b5e23f84851fca21440e08c8895a712bc57a4acf98b234aa565ccad096234724acc71912b22c9456585a90aa61f1e67a8ad3160620340e887c695972b2c5928ad8959712ac57a495988d6095a4a1c5c10fe50c9e19384a9095e2562477c4a9096a250a473c8e7097212ac47548e7959612bc473484d82322b5c658477d8efa070456446e991de12bc575415d959e12c457b410d821a1ba40ae42a3854604345c786f48f0f211c3c38d05044a21323c3c787044a2cfc2548b4084af095c2588c90964f38ac64c47879b8a327237dccbb09722592057c6f5015d080637684b50f0d073e10081ce815f1bec01380ae964b046431c4b1d83560c3a566c4af15e102e605c858295870c84560c6dd034e0532306c1e50c19073e11681ce957f12bc61e49198952246255ecd6109722ca24aac955171224b24aac4b90976311249dc93b12aa12bc679493b88fa12d449d4ab5896a23d246dc5ad15c51cde39b88da834306840c0814493d7353c62084ad191924ae55e892a911b16ac55a4793963a13043c9482b90562234630492b965624aa1d4caa105aa27aa08dc1ab064103de07b81a30752057a02ec11b03ca076402e4abb979212c45cf4a41948226ea08dd01902ba046c37a405d8dea01740af4a5f957612d452f4a87950e12e45924a25944a2b3425a88e6957b12e45934a6f854229bc07343dd833e0c041ee4abb91ca12cc476481d903a2af425d88e6903b12e425b88e488c7118c40e8c98956b16b456f4ab1895a12cc6774aaf823e2cec0dd819903bb10c40ee4aab944e12ec46f4a9583ce2032549d025022630322b8c48d085a018439d8570951712ec2578ac094df40741864a6785aa238252fc4bb1585293647784b515ed292624b89a0929312e4255894885f70bec27d4a438922202a186c3dd061a407a520c4b117bd288651088e093c72a6416a89e2944b12e45b14a1f88fe1214640469b8b4e0fec088880d0b2e1a6a506ca0d159d284665484b11a3128362558aea941700fc0c448479c8a36aa024c0450092062221ac84716ae235209cc4350271277618b814493a710c44e949d793ae327c2598c4693af12c464549d383d2076c016450b864213d404f84fa8a131424285810c936b121c5e149b18dce26ae39d8cb0933f12bc25d8c56883304cc0a24411883210441b4430582660c141644121860604824c7c303064104e62df813886770b5419d467b8cf6263a49fc48d149124e62848a24924f32042558cc48a871694089849708ae05a427d854305f70bec0c443bd877a2dda02fc5c900bd244633c8010921b0b54521490b991a12bc49548e3802a026a46dca8b19d9223625b8c98824304cc164410d82420432438c86f0332059c1a4873a90df10bc373873b06a205a22ccc50f0b32143439d819890b3300423c8bf2909b12ac2588b488dbf12ec256892686b31b7c1ac8396908f12e45a54841854e0bfc4238a9e8cd719ac5d5410d821a00b241cc28f06390b4e2de82031066169c08a82d2906f12e4255894290670aac5fe482d905a29aa418c4b1195120ae25984b1188119fe33f8a40904f242c46d43eb87d629ba08ac1e50229207623184b9129d1f765e582d514cd1e3620981f30bf61e342e24719956e2aec2a98ab4886710cc38c4773940e12ac5054347868e1f74488476b82aa2ec234dc2a50d35070624b81c08d5f12241cb469b83121a6c1b98a95007e18260d984f689932ae426486090ed61abc3b983b4899318243b589d30ee62aec81283b5155a2ac47f284c88ed70ecc34c86090c3a047c3f3815f03be07643b540478bb6011a407c59d07f5202e30f81a9835213d23fdc1850d060522304c60915551fd60898189030a00fc3418144809b013437347e3851e02fa00fc119003d1f76256890c8faf046481746af91c612d4558469991c612bc5574287850e02fa1d9c6af1571016e02d869907660eec7594047833205a42178359008e06223e8c113092e062427d82fb02d11ef608f81bb02d2066402686648d5f1abc54947ab895230423cbcde914191dee5ef84a909e11dae152811f101a0794384876b0162026c0c44777843219a23b5d043204d15060d1854109ee0f2c0c3474d8346061222bc4090226125c27a80f90309) (ReplayFast.packedGroup 6 0x1034309810d0c56246a2fdc01f024917ae7e4853f1f650fee0928a7a87b712bc25a8c52816302c414b43398d3232aa173d1451a010aee49184af18b909664be8ba9118612fc67541cb86720b9c2a983da826b072c12c401f8c7e007a051c40309dd007e00f83fb0bd60aec15082a5003e028c0a2813513b517ae406801e8a171e1c1218846891326cc2a98d1e803f122400f80a30922214a244c3250c42007c05184910a150d6624486af065a0d6200fc01f1251175e2dd85c58d7e14a22cdc3f3083d0b6e4ad84af19fd079e0f382db06fe0e247e141e79f7e3b9c1c18fbc8147028c31681e6814704440514541835615020ddc61d023e1712026c3550e1a005c08f81bb009a0662175c0bd00520bac821818683cf028c08881e685b73ba41bd8eea8147007c05142958d6e17ea113c04b06b5079e36383208147129405141b986660e2a07bc40f19c61d9465c401b80361b22051c63f014603dc0dc90190b2e039c1c881e706421a2c10ac331061e441c0d585d683cf0e442e087508373079c07b80a282af17fc3db40f78b82055c29e40f387e229e2051c215014614bc53b40a3864a413c10a82850c1a0a3c04b8211043614f418882b105b6089c2f582950c320e4480c859b0b22039c3a884e1064203dc07981b90a52028c01882f90dfd1d4624e8ac28dff00d43be46c99dc63b7c1bd8ee08d8f057c07981448037006c1c483831f45006e00d8fa68d6f1b243634215842a24a2051c2db0c92089c84c85eb0d6e102c01880a31e2607d478a41b9832a0b6c324909b0dfe1d4406281b88efb00dc78f47519d5207dc75546ff9d7207dc76346df87e613d22e2c3490b891b1e3f48c388d5312e4255894a8d3312e44ad4215864a350424d8b21042a2b0a342ccaf0ab232ea00fc01f0fcd19464b184b9197117ee3638c348b2b21842ca8bf68bef324c257892e8acb17ec2fb85650aba12bc492462f989a12bc48a445f8c220f9422f461b9562315c2548c628bf712b425d894d0aba25122fbc99f1239175625984ad128115966c38c5e8a2f1b7c55f89128a1324cc2578c9688031ebc25d840089db23745c184af120111ae23588d709562352235c4b9095e28b2151c903095e2e42047c113011d080641b890a83bb25442578cee82bb17dc35f86fe828f16ac2d68ba6824b0494625805f83ba04940a38b1702ba04440c2805f162615640ab8b0a83bb04945628147038234ba0aec1250ea1051e092851715f504960a3812503ba057425c81570c5d05760a3815d024a2b540ab855115a1049629b812483bb051c54a8124828f051c0aec12502ba070410081dd0cf108060ae81250382125c2e08651144212ec50041c1a04a17ea092c15d04020704506815d04020a8c0e0812511cd0ece56c84b911f10496248811107660494229c1650ff50ece22989c08547057410081c111ce057410081c1141a080444682a28383125c592811902d20cfc0e086e90d321a1456d84af11d1080615785c1040227842e09025076508060ae85c113c616b42ea85c104020ece2848a2085470444406818503a217d45258c188403170424b90250226278c0b4861b076505762e0877d02ba095c0ee834f0de604245ef81e903b612d43738da91441045e47684af15d1042637986a90aca042408b844882bb1704276815d11f61fca0aec4ed040228940ae880d03a230642d588f10962055c57c420189da1df42358119111a18ac42c8a4d0402306415189c291f711ac7f244ed8b8213b2478c1571c1122360ab888c8efb37746e741dd8de604640ee46f58efa12dc2588c6484bf020403e825e8d0712e437a45d58baa26ea1cbc48d072d17564ef83b2828f17044f04125892204440c48185007e051c34185d5008a026c5db81248f7f151c040807d0f7e097246fc4b706862db246ec4bb095a241a46dc8db170212cc5c948db896212dc5c248d3964e38ac5c3486b99da12bc4a748598c3a046431582a307f5203e407848508fe28aa407ca0908f2281a3e3cb2d08fe2cf23dbcc8508fe2fda3d7c8d3095a235a3c8ca1f10b11dae46f84af14a91bd625589068ccb02b414b46518a921bcc1a7879b1c0a21ba284c4af153507761a785090c5607740b042f18ed60bc202fc5a700be151459a85cf061222ac00241c18c3e0702047c189011e176c20484970cca05a22fdc113092e31fa2e2c2a302bd07b649b84af198507ae0f6865103d60d341a986f5203108ee2e2823b0bf51df662284b3193919e654588e5095a23aa116c6e7045a19e2284c5650de61424354465d9232245a317c8f50aa223c20f5c65d0c5e280c2cd81ea866f04bc19b816685471674151475b892e202a05cc2a10171141e28389388d3740c434d471d892e2372388c61d155d007e0f3801e8e0b104c71b46fb806a1ada172c07716310b1617289ec81e70b14079462b885e365a081c5cb0206097a029c0530c5506de065875a81a303440db400d81a20032342c47f11f50ea61d48b0e8c5f194438e4401895e28720abc157080233ec2cb86708803055c25181df0fce241440e42d3835a10020abc52f0a66055a0d3c091009d055e0ab82d3034e055a30dc47f189d16562e089b482af055c30d88db0c5e16542e186cd0d3e2c1456a84b911ea20340e88179162516562ca8ad48c5f18bc3c881c08c5f236c3178b050b86)) (q (ReplayFast.packedGroup 6 0x4640e081a5022603fc00241a58a6e069222fc04d0232108c20787d1089f368416a8de2886725d416a8b72884704640268537084612842ac815485a720f451941af91b60b5440940058a96113c0d780050e9a0c2a07fc0ff0391069681281130812125c218816906a6062403e845f05a6409c0d281ff045906968218883034a13e2211cb9705aa27ca20dc6df09f50cee19d8b1e80e73f9c16a8072881f0464200c04d07bb13b416a840087b728640b34341891a0d021bcc3db0cb90d363038070828f16b42d5890d028d055e54382d51579052e09b8491029504661928285023211cc19281570a6e0d3411f85c10b2a218c2a987f0869b13ec20d84f4841f083c0a64341885a13343ac819705d70d340b34157838204640ab82eb0682263c1d742eb82ae0de4192415782320c9423981c105d6103c1ee829102ad0bae10d8852847f044c49e8dde82a3054423e8487181105461758c1e82330c9414281cb02a208fc08c411d823a062211fc1c90fe9054608c853708460c92095c8e30cd9046619282850a5e072c29b832504ee0704026828f047e187c1908dc1060602fc32f81510232134427b83f10f1e2d5208cc32105e6370429b82bf0b861b3436986530bc6128430084bd023213dc25b83fd0be615b40958a26847f275c37a8553047d108e5fa8cc7083703842cd41cb864a039c1bc84a503950de65fa8cc701c20fcc1bc440d829e20140a243fb8b5a214214ec2a905390ece5fa9127198d0ebe216848d0b7e04dc26d43a585fe06b21d1c1370922141a163c21d058e05121c5c49106e704dc0a443418baa0d02175c47f19ad070602685c10cf227041b9887703820baa1b9c67906e627041b8c989050a0dc481343738cf22a4c4e0436d96b215745b3431d91a212bc4f2426789ea099c18e4367985e28da1a3ca37096229821a0c62f08fe0d1a19ec4bd08b10cd62b38b1a80e736d42438df6806301cc018430d88e20b5440742eb89662f7a16fc5ad0c9d0b4e3738cb0857723bc43542a5906a12ac43a42a1892a40b214fc3bf07a50a4e63884b31a35041e63884bb12b502be057810684430aec25d84ad129501a665a8caa809b01a4251804c80d301a4211804c81cf1b5c28b406981ce14cc03441e78b861b3434f85191832131c36241158026079a034c04d0fae039c1108545009a40c408a829f054201a414985748543025c06c8574853f01348188928844301343eb804d206215944aa41e7804a0d6c60941578aa6055a0ecc5c106cd039e02687d7009a40c40734155988612ac5a640e7809a079c2c180e703b20a7c0aa41e7809a0a7c00f81e5040608820f2c1e5023e154c2ac8d03095e257a08fc5090972047a0f2c9490bed06760ce84b9095e26a20ddcacd11e9067646584ab119905566d281551761057e3518697071219f20aac19f02a9056628781ce823f12ac4a6410b81c20a5a05cc4af12b501a620983d702b21ac202fc9a70db901767c483191f6d0136034804d0d3602e402e804d00d2044424d87fa80bb01741d2806880bb017403481110eee203202ec0690b4e017c2e485e10542039c2c1805d03ca042c219405f809a017c034410d997a12ac688405f822212443fd404d80d238540348373009a007c034853b00be043408f81bb1151047e0268069003e017c29d82a4821b01a4026801f00be043429b853b0a6606741aa811f02be061414c815103ce34fc69a855d1a71079e0f3869105be1a720f3c91f16d1067602f8add187d043600f853b024a1032026c04d00d2067408681bb03bf079c08c419d80d22b7408683a50a7206745088af7096232b42a98ca6833b01a4026802b03be2b74169819d003e0c2417587871f5d0bae034810d052a2b74175411982321eb43f642eb868a1872169c069009a043400f82d303760baa169c01f00d2043456e82ea83bf077c16942eb8682079e24484b10fa90436026852f00d2007c02f83090a6a1324206810d066a0cb41b6839f15ba0d9c24e819d1b8e17ac7e083451971043600f8069009a017c29a840d09920c242d3810d03760cbc00285571fee0f1c0ce8bef03ce0d9c24e85eb1f96100c69441e7803200a401285d7041a2032086c5350a1a2b740f3833d0219079e29a801900520094175810d03ce084c2eb404d80d20134196830c809b007c18483a3000a01a42d3804d074a14e41c58355023e242470c43a5952a14f2026c5350a1a01342978355074a08341d743a592a614a21d1c32f07170c34034404d95ba14bc0268c73101901362c885bb2032127402643738e2e017219ac083066a0172152cadd1151013620d804d05490c3656e8c28854b132410c838a823332fc3c08cba80d301a405cc0e70bc202e40158c6b0542007c0cf830c80d301a467d85970ce201a40ef87e71039043624e836709aa09647e740af82320a946554069876614ec1d9810d003e0c2430685a707f618cc1b984130a8a02bc002812507460e94206913300d10fee086884d003e0fea1d9c10d109a17fc30e84b90c5a23d42a983b28c5b25944b0855912bd187630e8ad50aa61e0230ec685196d184e09285fa8bff14d400f8125021a21342fdc6a9192a12bc49842a38d060a8a1a0cad9152e0bdc542410d821a24a2152c341068a31c208cc343068a3122086c01f061204643f3815f03b2164415285fb207a) (ReplayFast.packedGroup 6 0x51c2e186cd0d3e081c0f984c717d107ce03981470b861b4c12986cd0d3e170420781f313fe27ec16b84ff06c219242928273213207d20f9c1d3133213fc0f9420785aa150c03981470b861b2c343820705aa150c039833f1b5210943cb825b095228fc1198a5c84b728f45288233898a1162103c5c30d9a1a7c3448dad14b9070600b804f038a01cc0278017038a07020f9c1d3056626644c98997040e01b20e2c113092e114a0e0c0170b4a013c0e081c50a321454263833f0aee36a42e186d30bc608cc0f9816917d108ce2ce8ff50c0604cc232830a838b005c02781d1028214442ee41c1809e08cc34f86d30d72170c2d6866b03822e8c2548ba083830b542c38feb12d905a616a8a5d12e237845394141822616f40a0820306a220cc38481c102ca41ba00bc04d002e05a20a9c57b02a505a65b9843305aa35620a9c2d503a60adc2208990802f01340a9804f0a2208341c8820d092e005c0b381690b3a10bc39d81c5038e12041c682f117b508360898a0b0e39054e3eb844e8283080c0898da902d23fd40a0818902a6087205fc469115a134c05f420b8e921f0a0f9c4c70779079e2cb85891fed06be266875907f2123436d88850416214a0aac9771445013e0278155035e151c0f0c49108ba214c1098e1e835f275428885c10a7a0554027813b8406124409b888516fe3fd409d830a82ab27540aa41a5a07206bc236415583ce07840aa8289041a069402681f3068d07862e0804f02aa079c14481a50a9a078412ac29f04b5078670f82a90b12165c2df883303c20954199823a853f22141628e1e84ab16fc026820d043220cc36c840c83cf013c09b81550a9a1704288853d040611745a741af86de02fa0d2c1550a9a013c1cb8759099a031c1a483510a4e119c29986250de105560d78155204a013a0aac04d0675013e4ea804f034a01342e0851104560c34066815505121e320aac5110b82013c0d2854d04560cd4026830d019a176c082831d012a14f42de82030d7e0554346829e819b08ac0f38095076208dc24e80cd1fee367c0188d7a83cf086c10c81f282ab0c140998bbf0591013e4ea81a5009a1444027808f061a100436685c70d3e013418681e702aa144c330857b00e20b5415b84411731079e28c815583ce0d141a18a8302a9079e0f382d511be2daa0f3ca05096e281a0aac34506862e02027c1af0b8205540268073040606942888113175e079c16582cf069a0874200903b0d9a093412a869f009e0cfc330807105aa0f8c2598b8a869b080c1658113008e05045a78a63204d0b3e2cb905f0c050b2e08981330e9a0b220f3c04d03a2075c0f08011067e146411986d30801055602685c10a2214f42a38289069a10d40f3820d04b6151c8aa85cf061a051c2e186cd0d3e10cc0aa8b730d120b5450d41e78a8e11741cd8511009a1efc14481e703a2087416782cb0282104427d445d8b2e147a0f3c30d028e079a21ac34d035f01340d7434d834a14442e0853d0512151c2a1834d041a07fc12d88c903590d3602680730226051c1a68c191096074419f821d1b5205a40a0838c869b01cc200834d0d9506964ea81a4880333a43b841a5834a0134151434d869a01c20d2c04d086a16f41018401045e125c030814d016a02dc45a830b024e1634294414d892e018410185bd106616942cc874508ba05342e482a7034a21bc2cf414d861604cc1018b4f029a01bc378445d8406180c24082a9135508be11782d511b110d62e085110a7a10045248435009a236221ac2d5045d0d363438ff105aa01cc0a385c116f22f741f1834d17a61394261836105e61b8c22e442386160b32151c46b05aa0a8a1a3c88905aa10d219ac07f004a304c615835a8377007c046c9d5022e06ec19a880b08e60c84198865f034602340da41bb822e0cd454981ba866b045c19a875b066a045c0899025030a17d40a48473133607241a3833f08461d3419043478b861b3434f884b0a3226040384335837611c408b81650376045c405849108e60c9413b8321036a1d340d580fb09ee0ff41a383350d9a117c1b343478bfa22ca122ce29145d06ee25281ba844b089412241bb822e0d1c0c48085128606ec19285670d9a0af40e482770a150d1e07d834683772c0425086cd0b8612c40dd44a18d3e2b3c2588179135e074c51d434792860d1c366856713650d1e22f8d1f1366154c1a3445f8afa25e2211c185178e05821cdc58b07350c760878c68837716a456c412b8cbe04ac8214117822e2b4c47c4117822e06ec42688e6837706ec54d831d095e299a0ddc11708be108c23989a1091206ec257855311e512266e98aee88bf239c24485670d963fc436985e30b52117c0dd4489884611c62a28413166d045e08b84b508e111e623c84a9095e233a23cc9bd096a2332238c4a911d5108e02684231516239222fccc717ea0ff425e856d0e82174a211c42305aa12ec46844238976108a00bc0171075108e40e89210dda0ed4470441f83fe387a1c8c39103960f721c8c3910cf10d661ac8758881f2ddc4fb8e1b0cf50ab602f84f4853b12441c58853027201bc09141cf81be107a0acc1d702b1069628781a4827300a409c41c18a1e0a72030c42f00c1069615681ce82331c443de404f82c2013c48840ed830e06240768b5481ff1f1c23c876e800b14bc207842308be)))) (q (q (q (ReplayFast.packedGroup 6 0x13fc344816105b905ee213833c82c31a9415a815d84d611020a0c0e50b6e0f5208ec027023a03fc098c1410262326a0a0c9b30ab22df2098c5591945047629a80f081ff2ffc64f40f1804e013e00b88a8804f009c24b808b004e125c02789a1002e009c0278d410a860882027c027009e03c42888d41029a14f2078c017004e013c6a08511011e0882027c027009e14440f980919a8214f2027c017004e350411081c50419011e0eb81ff045a03fa013c017004e2a444ab40458baa0de2013c0270456013a019c1130932011a013c113008a18ac0138ddf01221bc42528dbf0a22096c09880330a7901160138ddf01e201140b540f1804e044c0c28ddf007e06842528dbf0a220b1c14786111b520a7c5e340dd96a2295c1128d0c81032d4452b8ccb1a0e0a6c0e985b3088d009e0278027002e03c427489ca804f013c2d28465002e013c040802708620134089851101ba07fc2408b55030903763af811d0dcd009e02681d1204a1354089862b0b4a14440b08e43171e0cfc41d82590a32009c34e8ff101ee03744ec8a130ba6247c25482f717750376378815d0432037207bcd3109523452040c1650282020407f86e68103409407b853301e2013404082530dc2284c2548b511a2a2eec6018cca8283044c0378351034d03fe0ff848117b60e3207bc0f1028203ba078c4991c8621c40ff82cb0902059418540ef8a2214f2040ca8100e2157453a404f802e36fc6db401781e2013c00b8013009a03bc30f807f153e00842e0808102f6048c1c580f70a9e203c07f832503a609dc120417b8a22004c011804d03e2187c1c8808108e613d425e863302a204dc21686390d5e031c07d833f04061e0c70f82f3053205ec396872b0aa61cd20bdc17b20661b8434f82530cc201c20bdc7670bd222ea040c5110026008c02681f10c3e0e44319807f153e0084040812306c60e2c0b983fd064a09dc2b686bb0d9e159c1fd85c2810314440098023009a07c403e808117ea125c25e8151026e031c429878305e6086c30082390e69054605a83b281e303c400b804f009a1444009802303e202dc056808300fa009430f839106b60f44377842081e3005c02780ef016a01f46ef83af02a205ec078883e82f711f4314885682a301fc54f807d1bbe0c4402688d902a20c9a077c511009e005c0098023009a07c4077817b030605fc242817882ff060c38985110026008c0f8807d0102187c1c886330cca08e4248820b02f216b41a2820682f705ec09d80c682f701f424b804d0e26020430f83910c66199411c820b08fe05e638387ba81df005c02680e701de04ce258818281df005c5d7822e81cf1c0c3a7404994a2156452a403384062d3a00bc017003e005c024803308e6022e27a84fb07e604cc09b885301160c5a019c01700921444027803302f607642b386cd033a11ac34f857d03a601ac0bc843f01ce07b413b80ef02fe24b20f6c3230dee0bcc1df904b0c0107662888017006601240bd811e834b3fd40d2417b998e2fd40d7849707e604ce13384df024204cc1074049809200cc49440498a2206bc00b803300920c4407881ed04ca11fc52240f1896a12a423e89348093144402781af0066005c02488d90ace1b34188815105fe2a7c07882cd04a611e20a8c5670d9a194c34f8479075a074c129857d098e10942ce815104ca07740bd84170c0505462b386cb1fe212d4254893502a22512024c3270067005c027803300920c9440583210662370413b847305e60c0c336812b010a0efc27b84bd0c02052407789c7095626ba077c1d301dd05265f68a3a81df091c4c686350aee0bba024c033002e012423981d90b7e04dc1028853029201bc18b80ef1661012602485a90066013c122884703a6306468f4151840608ca024c9b30067013c00b83b5009211cc0194049847e21c4013825a806712941da81510b52044c2e090250a220124154816b04b6009c098801113ba0cfc179884b0c0200cc4e442a99bbe02443fa829f986214f2024c3b502a2159c36682bd1bbe044c812804902d6096c098843113ba094c17984c50c0105ae6ef87f501360bfc41c4049810a01bc0488049058e378c13b816a82a3044c8128d89063a096c0138011067e27340a8829f0952299466b81d30b5a1e9a14fc8ff14b2074c3d3425b82260c740c2870903fe04840e4904284a71a7c2be8b2300d5005e026801704a602fe09b8491027640e405f4253802e14440d7825b1baa35a2102c2a9083d06be0d781c1818e15c415482051c3d06be8128359035e0e4200bc04d002d054e169828b0ab22e6a00bc017009e0c340e081470b861b3434f85c7056e103c0a9829f13fd054e129834502a50ade18682d50ee60b540a385c30d961a1c366869f056e0d14255868914a10ade1698a2b0516219451641c1802e0adc523804f061a100436685c70d3e054c0e083450afe19ea0e0c1c1061a013c4c881d318322e620a9c1530a310ade16a85330ee60c3420086cd0d3e0b5415b866300e10ade16a8b9b05160ace2a98070853f158c4fc425b85aa0912129c2d31c362642119c4e509860bcc37182de840f170c366869f109601ac03841c18b52261a0a9c1530a25005e103801714920702103c0170b8214440e081f58a7a07ce24b887103fe0aa45a78133077e13ea0e0c22f0382150c039804f0a66) (ReplayFast.packedGroup 6 0x12cc2ac8be7038a3082038c045023a3074022811d0f550116022853701ee01cc038800f008a03dc68e853302aa333a022c071008a003c68c852f0fa901c607d853701f614bc0388045018e2ffa07dc07101ee03ec258819c82d32ecc16a8a4e81f7129403880f7008a003c0d7883080e301c429b80f7001e03ec254817c81f71294038c0f7008a01c42978203090e225c2e186cb1fe2003c69e8cd9046610ac67e407181ee011403880fb09622e6a07dc04501ee01c40d2816880e3011407b8169090e225c2e186cb0d0e1b3432284b302d62ffc07d807114fe1574539416b82d631d207dc549069e042470281d103d2004407d831f05720bfc1b68b5e82d7314463c886518b505a624388970b861b2c343800f1a7a34cc66c886519f903de007811d008a2d7429b8dae814704a47ef4045814603dc02280730a5e05ac07b804500e614bc0634073801e06bc4694045801e028c07b8045073a01cc20081a5034e14bc36985e30ad215640b48bc0834f273c55d41a5834a113a022c0a3034e14bc022816b936615645bd4045834e14bc07b80a3038e001402281e902d5071e2a4834f021238140f486e71b5207742a881fa834f03dc051800f199e069c4698c31001e07143fa8788838b080c2de8833001e096c15d41a7801e34740aac5ad08fe170c36586871a2e219467640f7814604740078d1b0a5e348c2ac8d308147028c25880f702aa06740d3828b0ab214bc16941a7927e409419d419d801e06bc0bf41598a920d3c702810903d21b9c6d4852f128e15444a24155833a03dc24384b3096215a420086d30bc614bc0d381550ab205646f08b8c834f054c0d2c549069e381408481e90dce36a4117419d81ee12a4007817c82ff37345ca417d90f6368a0b0c95b204a32aa07bc11d02ba058407b415d801e36ba0acc99d05aa25ca051c15d0a5e04740be80a302fe15440ac417f814612a468740a3890e12d425484030ace156436985e30ada09a40518b7d127e186a051c4870ace156c36a827d06ba1e4c4df885f0c02028c13d867282fb12a468a81618a5e12a42ac8d0680c3018452989d30f350576007815d0b7a080c4198e2b0576096c62a415d895234042ac8cf882b312a468441318ab2329208ec5b9001e14e481e88d28203003c23140ef8a8e150c04a8413063a1d0c382406b8556301200bc25d04c2071c1d2400f80d6003c00b80ee81af124409b86750846035a077cd410c9901ae00780ad016e01ac29d8421010601f401280130a2203bc1ad83d10df103be548806b801e005c3254027912200940108013004619d43ac8646801f003c2528026809f0134248880b0539009e00b8027009e003c03580ee81ff080c09085bd026e12440d240f1864a0c743f186bf077e030427b40dd93aa0cc4095406b840604846e08d4100d612ac2fd89d5009a19b44e2808501b901ae0268d41147227544d681d31b822d0c1928277048232e2007c017004e013c03580ff001e03c2036cd4100da12ac38a8d070ab20432007c533001e0a9c03585bd040620cc3f7804f1a82009c00b808102b212e422d83bf0202259c328855312d1040618e823a80d7005c013804f1a82003c22d81650bf5003e007806b009e009c00b80ff85123504288845b0f1a17ea035c06b01e3013c077cd4101dd01ae2998017009e35040358c371a8230ec2a98c3280d7005c0278d41009a01ac00b8027009e003c0788d41040604ec2de80ff19ce33ac2a98ce281ff12dc25c8345084e03fc2d88101023a2d942a98b60823b153414d850105ba194427e8095028214a2080cc7716720a6c28040ff88ee109c1a2896918f635242ed866301f6057435240f19a8202066608cbd0aa632e2007c04f1a82009c026801714b6005c013804f001e14cc0788d41017e15a404040fd8956341a040c081166630ec6038c2d13461d1c14d842703a6111a040c04d01022d1467589b719be0a6c4ec81d309fe111c21c863c81030d1421386d1010227444c584ff05360b72078cd41198232cc4d68b430b5e074c14d8447017e0fa2040c4ab0101003e0278d41009a005c007806b94fa2a0402682b2801f005c0278d41004e0134035806d01e202fc2708715001e15645ad400f93b203f4007855919bd03f62ac8c2c801f109c14d834508ee0b7425b85030a0a13fc00789d081e304746a58d4313d22d9427f85af053618f421c82dc80db33046598559197901ae00b804f1a82009c09d80ff00d62eb45a289b903a60bf4671406b802e009c02780ff1a8203c41e48017004e013c6a087150b6201b44d1806b186501b614d8017004e013c6a084270e2a16c4270804d068a11dc16e84b70956140c282800f00d901ae0e9829b0c85003e2d8842703a601ac34e86a50d4e3fc4886826b050609fc1718441020203f400782f704f2174c18d8247099605f2007c2d90fb6003a07fcd41021903c65ce8cbd135a2d0c0e982fd1971013e01380f10a76013a078c16101e2009c07f8131068a110a07fc0f102fe009c07f417f868a11520b0c53501e2009c00b8d65068a120a08ec9a5197903c6078902b01e2047429a804d02c212c40bf819d0343156460f419d833a156466b419d8d121a94135869d09fe109c23b85b30ab207f422082b514c905fe2558cee82c3009c078811d0a6a01342588cd31a42298420a84270b66)) (q (ReplayFast.packedGroup 6 0xb601284cd032e1d62007c017006600b46a0800f009214bc00b800f006600b46a08049008a0a94041807d061a051c0bc820b0306170c3698235096e1ca42a4836307aa0ff419f838f0eae0b543e94045802e350400780490de6187c00b83dd0c6d00b6019802d002e14ec0078537009100b6019802d0a5e005c0078535009100b60168017008a14e4023804f8266039a024c7530f9e0b54451402d802e00b40224033806614bc00b861f001e1bf2022c017001e22f2019c045009e005c03f8a9f006601144ea861f016a008400983b30a6e048c0b9804902ea1ea2024c559023d011e5f888c68067011400b861f0066072c319853c808b005c0228537005a243c6144045802e003c44c8017001e229c2ae889a8067005c05b80ad010601f401280210026008c00785b90c8214e48158a910a76220444c87eb0cea21141ad889f0842100c1b083d107722022016c6f31001005e0268045002e00b42a381e1006500b600b80450066012402380450066005c01680498a961244036402d806600b40b88017091e003c65a8160805b00cc0228017005a0124023c047002e00cc007882d02761f742ac83ea8093005c0198045009200b6297854b092208140164049802e00cc247800f05b500ce0228017006601ac0f18005009202541028072809300cc022801700d6078c00280490a5e0d041a3404983c60a1440d809300de012410e8205089203da037c9890b7e07fc42081ac80d7003c00b806f204a01ac415406f80de01ae00b82050ae200cc2e08045001e01c4045806b0739022e04a82850ac203b41914071802e08142b881008067011400b80330a5e14e41a08c3f040a078c038809500e7040c32d40718a7214bc1a0870e80db214c10d821904260952035c4b100e100ce00780330526005c007902d091620aa024c5bf00d500ce00b902b001e346c0e08d52802f005c29b8017006614ec0078047017e11d44fa847f0ace1b2c343816910ca14cc074404793aa0112019c0170a6e00cc00b853b008a003c0238c71096e12ec655854312b5011e29d800f01de0b6a019c0330a6e005a019c0170a76057200bc06d008e011400b852f0066078c002810913aa01245cd406d808a005c0f18033000a04244ea852f00920a2a023c04513aa005c297803303c60014084855900920b4a019c033002e14bc0368045006627546a080170a96078c24b806107b60d4c07d804708120882019c033002e14bc0ef40338066011400b81e3021200146db40338a72005e022803313aa35040398017001e01c406384b712dd01ce0198045002e35044ea808f001e03fc00781068067005c0078033105501c60bf8caa8067005c00780331a3212cc6374033802e0114548800f13aa01cc23a800f0aa612cc63640178066011400b85db020a153404a8141063a350429e85bd04061712019c045002e27546a08033001e01c4045882680e3003c19c4033808a005c4ea814d0122005e022800f00e2005c0668d190aaa00cc41840cd801e0114038801701ba27d403980bf08f60332074c7dd1a69037629a800f01ba34742ac8d1681bb0114038800f006614d4565800f096204c200bc0950a9a0a1400b8322817f19fc66d4073873a346a038c00f057501be0078788808b0114038806f017d01c6038853700e201bc0398045001e03a406e896f021a150c078410d801e01cc03780ff92de12ec41340dd80e601bc0078071008a14cc3ee84130cfe11fc20086cb0d0e03742a184f702f605fa06ec00f00de01c40398045104e2924045407180de01cc022807101ba03f42978153009312ac07f82d50092052207fcbbd177215645da40fd80b2083206ec07100de01cc02280dd072207a40ed815701f7125c4d886e705d50376038806f00e601141518061892e0182038c0dd00e103c625b817e81bb01cc03780dd001e05fc255816881bb1f440224071801e01cc037882700e212ec4b74071801e01cc037882700e2022e25c817e80e301cc2e081f5008901be022806f1486081407f874b053901be252806f008a370403883250662263c09587e30b46019c1df84f707ee084410d800680e30114037852f076a0792037c4a5001e01140388dc100de24ac4c780dc80df003c022807100de16f41018121106603c4100406f801e01cc02280710f22138415f85c30d963fc4343806f10160c844c782f3077e13dc49384bd20660a5443e86931a6d01be022800f00e2080202cc113069e2a3a016c3a302721d2c09b84910b461f2c0a5806f005a0164196808a81ef1524037802d0696022e10c816e80e701cc29b80730a5e022c0398539021a14e407b80fd196503de29c85590e29002e005873112f60f3a045c045054201cc24b8061041a0882039c07301ee003c0458caa818f12dc638408b801e32d2039c0450fa2003c063853b12b601cc007853b12b60114524808a818f003c063833901ef350402240c7801e0114150895b018e07cc04540c7808a0a8429e408b897631c2027c0c7009d01ce25c8caa80e3125c045404580e601c4022800f0a6e3052039c07300e201142978c170342306a039c071008a003c60a407180e214dc038804500e630e425884b517f612a4259815917d501ce29784a9168e1564607407180e201140078a0f05aa2dd4252800f008a01c450782d516ea309c61184b117e6) (ReplayFast.packedGroup 6 0x5dc70784d90199016e43380a4803b007459785c9035a0074302807b00f2370c72b809d1156397201dc07b00ea01e401d801d20ba363472b906d115613da01dc01f04da01b401d849b03120f2c27d403b893600ec136811900b6029c073803f0b42035c29881b909f6285400c839881cf01b40c440d789f6106c12440a78a360d52036c1110075016e3f284b70fc100ee01d848f0b42016c03680d7014e039c35588290956216a073c07500f2201c3fb871b0fc20d1471a40a7896e12b440f406d84da168403680a701af14dc24f852d06ba035c40a85511021035e25688690aa221b2053c0d70f9a210c05384ad10b5029e03b807b00ea01e4118889d080e18c442d868f014e229206bc5a100ee01ec03a80790e7a1aac318868f01ae1ff43ff80a71031035e25682a10efd01b606b87250d5601b206bc49f00db1c6c256872080b7126c1368d410852115c22284bd01ae039c17186550cae0b0401e877900f201d425b82310b6a0d74036805b0f82101c424406d80ea01e43dc840700d9039e03d80750f421e743d184b708ee1e7c1e083cb1e7d035e38f84ab0e41007e06b801f01bb126c06240cd8b4202ec7fb80cd0fca20bc41487f706ea0eaa066c07b00f212dc3f08807099e204201dc70104d9007e00f870b095e21ca00fc8b9003e1d84190803b11420eac359828105c61ecc17f87948077033401d8873095a205a066c8b90e5e033406e88a10a6e22fc2a988c481bb01d403c83ec81af037406b84a910e5037644780d781160312068c00f0f29033600f87608197003c3754091809a003c2e081bb0122170425480ac8193021c25680ac816b005c05a8a6c818b157c816863f1585013e4058064805b013c062802d018f05441da404f809e01143c8404f8192013c06380c988fe01c2063c00f159103160078fe4817f003c4058124804f014400781bb004d02de4bf81bb130501863798060816b003c458405980b229f2056c00f09e101c629b8070815314ec03840a1801e2aca04fc00f17bd02660f780648127003c4f34091801e06ec5ef408d801e2a22045c49900c900960128982811304942788a01072a2c52043c00f140101ce1808322804b0094583405986ce016455585c1010e01cc5358059001e0dc4549405980b229ac039c0730b82021a02cc0591c5e298202cc0590ed5021e00789ee810700ac00c81f080ff0264068863a80fb16842324073801e0232033c00f009a26ea032c00f04ad013e242804e80b711dc3494057801e290201dc54b0b4602547fb8ff903ce0e6c2c9882503c600ea02ac00f0ef501460078b0e8077168c0b785cb0b3d008600789ba803700840c94017801e0aba004c00f13c62b92003c00f160900060078285064206ac000880b00110006049861f00e6086c10882170002001c7cb8ed31efa3de406782730725001e10d8285064206ac007808b028a044c03f8291051e024c30f80731aae00040af807d0422001c10b817100760e0c7bd8f7f003600d429183b1002e032478e403b84360a1419081ab001e022c0a281130c3e1f8c1ec807f0522024c0398d570002057c03e8211000e085c0b88ed51d963b3475c801b065606fc35682730a460ec4033862306d6173c113816d21f63b1c1e6802b05863ab42f7853f104600ea000c21b0002187c039401b80a20d52000c32103560a14007861f0fc6000404184d1001307241874001864206ac30f87e307b201fc049807d02e20c440a280650012177c00090ee80130c4403e807f01260c8430f81ab0fc60f640a2806500123bdc77e807b042e3b7400d82111dc5006e0c781bf04e6148c02b836b018a02447644009862201f403f80930642187c0d587e307b20514032818f00aa05c406990630c32185485e91210036016c0048211010d0026096906b06c200240fc4087842e3b6202dcef51db606c413982091dc1006e188817100fa01fc04983210c3e06ac3f183d9028a01940c790630c2a034c02a801b1dea06c413982111dc1006e188817100fa01fc0498321001e187c0d587e307b20514032818f20c6186485e861501a6044c087805521060a1400d808700b6061a043c00120d5006e1488d5706f60a14147809b010e01ec14685cf079a0844139801a810f35cc1688eee80b705c4831861501a6060402d8eb3042206c41398eae80b7418c30b90fb01a6022404383b1076e016c11e83570bde3b92032c17100ca3b047618ebf00f6034c10b82111d763af40df82730d5a148c02b86230c4e065487d82230302028475483ff007501960b880cb01520e0c04f80350df601940db85e7031a0ffc87d8f4d0112060478440a99ed6085c1088f591eba1bec0df90770d59027e1c182171ead024e190861f013d02460c08eb480e70fe4039408b88c2020e075866880ff0a44038407d81060fdc039c11b0fc5000e836800280e3003c38c401182121bcc1a7831d0226076c008406f89260dca036c00f156d01ae0078308809f003c5564049801e2ae2023c1c920dd0116007803383760492011c2590376008c39b8cdc805b003c0924027801e0ea2012c1d3009a27c2011c73705cd008653482f4802f19dc06188930c45004e0548528801f0134019800f004e005c09d80b5004a00840098023116a035a013c017026e02d4013820316a61cfa013c017005a013c00b902b004d))) (q (q (ReplayFast.packedGroup 6 0x12741d8803109c200b41e2843d004e04f46e880630b4a169c706814500460732013c4e10b4e003c03185a50316383427b86950366008e0b88a348013085c11b80130046002410d80690386039435e87310032148400a8d4d1ab635b46b983e5076208446af8be10cee358c1948622802b004c03486bd004e004c3988521038600641f880e10b9a08442b980ab01e62f840a0809702e213840708025006e042c19087e306d2068c00a403781c206dc1888296804f00dc01a8e24802b37e46fa826f1b720dac6eb400984360054011802d046e01140208d771d260e1475082110011005610d8211008600262d280130b4212742398237004600b406c800f001235f404b80150c11002611b8023005a010402280130b4616142c085a10b4a169c27b84bd0002008405a80090a52109c1a285ed004d010e00985a10b4e003c56184fb00be0bb404f404181b2004c2e680e50f620f3c04d801900860d9400985a10b4a13dc24e814e805b011400985a30b4a17346cd802d1b260d540a083d31b2a0cbc1c1835b00823532016c0450712086c6a64023805a08dc0118069002600e65f081c28047012404280450026168c2d085a50b9a169c10d803907ae008c6bb8d6d070e0eec0578d7b010e0e44015c49d000213da011c045002616842d28d550d42067c015812f06ca049c29980b3052e13dc007849d00463a9201cc0850026168c2d285cd06aa0ec40a083d31ade389c19780c3049e089c2f38db321f600e47034049810a01142d185a50b9a0d7c02b837f070601a40248e8680af0d7c042805700d315cc6ab4057808a168c2d285cd043635dc1bd8d6d00930d541e9832f0eaa0d6a016c085005a015a019c021095602b2016c02d0b42168c2d28069005a168c2d2802f06aa08dc2e68049065e0f4c2b9803302ca061c3368b55064202c2024c5a10b4a004c00785a3044e0d6c020814f093a285c019c5a10b4a17ea016c00f002616944cd85a306aa09dc2e6802d024a00cc14880070b861b4c2f1856d07fa0f4c02483e709ed015e04280130b9a015c03c814100ea01c203cc5a30b421694057800f006627aa03ac057008a0dfc03a823d0436358a03ac21b1ab501c6713823d1ca5015e712823d1c9d00962d285a30b9a045441040238b46168401140138026009403840498b4a0192012c00f0c41004e01285330026042c23785a10b4a169c02b4013804a16842d285a70042085c108804900ea12c404f875d0922004c27940758b42169c2d28021004a16142c080c109620a1c3ae809e802716142c08012804b168c01285a10a7901c62d28065009712440d4402584360a4413b82110ae6011410b844b0b4616842d2807500a200946ad8e170876035429183891b4e389c712804b05f100962d0807100ea0a242d1802480ef357c2918d6e80eb0494038c21117c501262e6825f0cc90116054804900e20114050407389560082000c0010649017602e8313062a3e0a037c00f15bd01b60078a9680d716142d1866e801b003403f4053801a014a02dc8af09b9011e24c80c4807b126c045403b801e2bc200fc00f15e90076180816300e606140c3819b0c16056a006c00f003a003416a804d0e71007602d800d001e06ec3c5877f095612b425487790eea01843c2400d801e0034257877e801b032c068801f001a007400787690f3200ec023806b061201ec17b8f8b00ee01e42ec8657007a01b439184a90e4101b603a80790632090a035c7c909521f12023c00f0eda003c0538047097a01dc03d80790ed217644b586590af209d4253877e808f029c023800f0ed1011e036807900ee011c2d8896b00b7003c3b6404780f201b402d804700ea3cc40c0806b0f8201bc3b6406b80da01e402d82f700d63ed2036c03b00da0d7403e809d0132023426087a4813301f4036835d007601dc03c82e10cae098c0528099110e0eac295887e814b016c036835d00fa01d403c800f0a620c24792856f1f0213ac7d8409d80ee01d403c87df0e661ed41708657007a101c29888c080fb029c007876d05ee1da2036c05b008e01f403580bb00f23e040368fb109d622542ae888680fb01d403c80bb21463c9202dc05b008f00ec023807c80db0fbc036409980ee01d403c809880fb01dc03c807d1ee902663e48895011a1c8c44585d9080a101a03ec07d112a221c2a9855d111614c41ae407d80ee01e4273803b037a138c7b9406d8786036c20e403b80da01ec03a809d003a2efc79b803b1e82026403e409d813a01b4273801d214601b401d80a5112a12a443c409d803a0274185805b007601b403b80751e223c3405dc5d1014f003c3cc409d803a219a03ec5d1013a225425f8878807701b41bb801d00da1ad480585a100f601d46cc82e50bf203e42cf803b0132135a01dc07500f601e479583f918fa00ec1ae401d80fa0072052c07500f23cc42e88f24813b1f0442782f70f4500ee1d0803b1e4501b604a801d8ec6007201dc00f01c5007640184ad10a900362d0801f0076007447e8ff7001a035c00e806c801b168400e8ff70176003457983a714e201d403c81771b76383c7938f2d09e60dec39387e0801b0074006806d892a0332006c4f500ea01ec03682e5003a09b4128824d1e6608dc04e8f3709c205c403d8075001a3c6a04ec5a1174a0c1c17485b9026901b600e85a11fee) (ReplayFast.packedGroup 6 0xfc009800d000600e400280bd00ca00c401980f515c62dc436e801b062a0c4c10d8680802700fc00e400d8082003c1fe8039007e003427d8015002e004c2ac8afc8027005c00a83fd003e2b8c0128021098600ac01a8013062a007201ac043008a028a015cf990be23e6a009c0130be20fd2006c00f07fa00e401f84fb001a011c00bcaf9003e2c32006c03f07fa13ec01c800f005625ec7cc80d3001a005c7e2819104363be402f821704223f7c7d08fa907be00d41388052802f00fc01c800f07fa13ec4bd802b1f32003410d8ac0801b3eec18c8fbb07fa0f842b58017007613ac0068fdf008a3f12015c02b0051005600a801f1635011e0128028805b0044014402b8042005457e855915f100a60378ae30ab22b9a013c06f0ab21544672401180221872011c3c70045004e0098fc51f9600ac7e0401380263f0c0138fbe8027004c0148fbc800b00140164045800a016a000c6410001010e00288ae8083157c000403f8a76000201ec00517a500ee00287d8807314d4000401d800a2a9200bc0051789002e0028aa8801300145eb4007800a22bc26f40038002000c29a800f162200040058003002e126429a80330062003c57380251fb6008427d80148007000429d800f007214d4001800700ca00c424c80330ab22b8c00e8afc800f10a400040038002001c18a83130016003c0048b0d006215b4360827d085201bc57c8003004213ba01cc0010a76002c00785350072156456a8031093200cc57180251fb600846638afc807300042148001000a002c004803100de12640078af9000600847f0805b1f95002e000843708520192004c00f15a1001e000803d000216d4000855f000a002401c800f000e002c7ed80251541002e00285f102523f844578bcc80130004002803917ae14e45e88009000e00947ed897b00663f54005806c807300048158005000e003c27d800500422a7201bc03d000100ce018897b066d007601280211fb500662478000802f003c56c4009a0560002002c00500ca03740004005808e0002001c06f15f2130c5884001800a000400181eb0002005c0028061003a0322001c04d003200242548001003a001407e809e8003002400e80050002013400187d100a90006004801d0562000402a401d800a005c01880c6802f003c00c84a90039001600b8005064900be518802e806307bc8128008805f1b9427a402d976e22bc210402b86f60112014c3810089009e1be8044804b0d84022402188f6011200ac00f1601000e00180590a8e002400c84ad095200840498413012a265427b40038006154c00a401f88060112004c019095e003c0044003801e007a000c001000500860008a28803f000458a401d80022bfa00ac0011501002600088f6800b0004148801f0101000600780008007000c4ea8003056200140478020800b0ac40018005002a009a002c2b10039000e00182b1001200a424b80330012003c002802480530ac40148189029e059401f40298032202c0898072804f12dc04340038562003c001801d88ae00ca004c009179e00746d782db001e000e252880b064206d42a08002803b36bc00e8009179e228c025401d803202e46d78009179e0064255801d092e32aa008c47700890026188804d0169001e0078a98800b00243554001800214dc0038065000214bc0028b17162615645854005800a00042978007004e2bf40088ab4804f15442a98b10800f00040028061000a04940008549000e239c001c0090cce173c19080ed036a2c7482480190e9a13dc0a18002800f02fc4734005804e000400281db03d2188407d8001004e00140f18006804f01940008005004e14740114027824a172410a8320804700242e740079526297a000c0070002170400bc01f00cd001e08b8113000e024408b8497154e023c17d40078002013400b400183761ba4000875b003206ec2548af6800306ec58480230ace1b4c2f181bb094a0194192800104ee13dc1fe856d000d009600484a506420cc432f90491c31008e239804e803f12ac00cc00f0046007c29a853b0031008e0078023003e12942444023809a02b200ec4f509f600748934019807615645764015801222da009c3870089002600485a10b4a169c019400b868a0112004c3250422086c0118009002a004c2d085cd00a2006400580768013005400480130b0216842e68521042e084410d853300d6356c6af80e5037e19dc6b9862321d608a46b18023003205043d8824b00720f3a011c00f0012168c2d08125050a02da00cc0150b4616842d28355015e35b200ac0230026173401381410f62039400a839f0b4e0a1401283cf07e20a1c0e180290b4a006409180630b42106430940158046004c2e680e5004e05043d883cf0386168c2d380830029009e009802301ca168c2d085a50b9a169c1aa8217042202ac0158e85001e009c290853d166e0222015c5a30b4a0d5402280230156355400982170b420e240578ea10722003c0158124804f3a1c7128e3b019e1fe2011c069042e008c71382111c7e06fc2d3800f006a002402280130b4616942e68e930d42033c1aa802f08160ec42f285e70062426c84c821f1b2a1b0c0ea83c51cea36cc21e885d146a06046e581f71bcd008e10b8009008a004c2d185a10b4a17341c1838506fe01a47168e871d4200d41aa802f001e)) (q (ReplayFast.packedGroup 3 0x400380030ab2002a001c001000e00e400485530079000601f8001001a000c0028019005d0006020800d0006004406f80390e62004c02e860f000e00fc00a90070002163c00b8199027e006c00e8451004d007656383131e9d006e398805d004e11445638f50802f00fc01c8013005a183a00ac00d000600fc01c8731002601743078015005211442268ac71ea9005601f800d000613d405e80f500c9004e10d8011801a000c01f82ad017a1b72003c039007e004c00a801915c6005c00880070c1e086c1564007802a006427a81ab000d005e01f80150002162c2c78019001a000c5fa81670836017c01181ce802b) (ReplayFast.packedGroup 0 0x37001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h46 h55 h64 h76 h80 h84 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4524 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R Z5348 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2042,(R Z5674 u100 100),Z2042,Z2042⟩,⟨Z3390,(R Z6316 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4652,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1206,(R Z5417 u127 127),Z1206,Z1206⟩,⟨Z2253,Z5755,Z2253,Z2253⟩,⟨Z3696,Z6602,Z3696,Z3696⟩⟩,⟨⟨Z460,Z4980,Z460,Z460⟩,⟨Z1582,(R (R Z5493 u27 27) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2512 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4103,Z6875,Z4103,Z4103⟩⟩,⟨⟨Z683,(R (R Z5218 u27 27) u117 117),Z683,Z683⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u121 Z2949 121),Z6032,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4340 u27 27) u109 109),(R Z7425 u80 80),(R (R Z4340 u27 27) u109 109),(R (R Z4340 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4560 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5367,Z1025,Z1025⟩,⟨(R Z2081 u100 100),(R Z5693 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3498,Z6366,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z304 7),Z4687,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),(R Z5438 u27 27),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2299 46),Z5772,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3778,Z6674,Z3778,Z3778⟩⟩,⟨⟨Z486,Z5009,Z486,Z486⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5513 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2613,Z5844,Z2613,Z2613⟩,⟨(R Z4223 u109 109),Z6955,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5249 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R Z5617 u109 109),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6092,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4383,Z7548,Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5384,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),Z5711,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3550,Z6424,Z3550,Z3550⟩⟩,⟨⟨Z334,(R Z4727 u127 127),Z334,Z334⟩,⟨(R Z1339 u94 94),(R (R Z5456 u27 27) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2404,(R Z5788 u127 127),Z2404,Z2404⟩,⟨Z3831,Z6758,Z3831,Z3831⟩⟩,⟨⟨(R u76 Z581 76),(R Z5029 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1723,Z5544,Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5864 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4271,Z7024,Z4271,Z4271⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5288 u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1953,Z5633,Z1953,Z1953⟩,⟨Z3071,Z6184,Z3071,Z3071⟩,⟨Z4435,Z7772,Z4435,Z4435⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),Z5400,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z5732,Z2222,Z2222⟩,⟨Z3613,Z6502,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z370 71),(R Z4953 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5477 u27 27) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,(R Z5810 u127 127),Z2454,Z2454⟩,⟨Z3882,Z6811,Z3882,Z3882⟩⟩,⟨⟨Z625,(R Z5051 u117 117),Z625,Z625⟩,⟨Z1773,(R Z5582 u117 117),Z1773,Z1773⟩,⟨(R u55 Z2840 55),Z5980,(R u55 Z2840 55),(R u55 Z2840 55)⟩,⟨Z4307,Z7239,Z4307,Z4307⟩⟩,⟨⟨(R u84 Z902 84),(R Z5317 u27 27),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5651 u127 127),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3328,Z6252,Z3328,Z3328⟩,⟨(R Z4471 u100 100),Z7843,(R Z4471 u100 100),(R Z4471 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4532,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5354 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2054,(R (R Z5679 u100 100) u127 127),Z2054,Z2054⟩,⟨Z3425,(R Z6324 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z269,Z4662,Z269,Z269⟩,⟨(R u84 Z1221 84),(R Z5424 u27 27),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2269,(R Z5760 u127 127),Z2269,Z2269⟩,⟨Z3718,Z6612,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z470 76),Z4984,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5498 u27 27) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4114,Z6910,Z4114,Z4114⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5231 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u121 Z2953 121),Z6048,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4346 u27 27),(R Z7454 u80 80),(R Z4346 u27 27),(R Z4346 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3505,Z6376,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z315 7),(R Z4695 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5442 u27 27) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5776,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3789,Z6714,Z3789,Z3789⟩⟩,⟨⟨(R Z515 u12 12),Z5014,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z5518,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u119 119),(R Z5848 u117 117),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z4236,Z6975,Z4236,Z4236⟩⟩,⟨⟨(R u71 Z749 71),(R Z5269 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),(R Z5621 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3019 57),Z6116,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4404,Z7614,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4611,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5388,Z1103,Z1103⟩,⟨(R Z2188 u110 110),Z5715,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3581,Z6440,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z338 7),Z4924,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1388 u92 92),(R Z5464 u27 27),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2418,(R Z5793 u109 109),Z2418,Z2418⟩,⟨Z3854,Z6774,Z3854,Z3854⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5033 u109 109),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1743,(R Z5559 u109 109),Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4280,(R Z7073 u80 80),Z4280,Z4280⟩⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z5637 u127 127),Z1963,Z1963⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6204,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4443,Z7783,Z4443,Z4443⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4635 u109 109) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5404 u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2237,Z5736,Z2237,Z2237⟩,⟨Z3644,Z6514,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z398 1),(R Z4957 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R (R Z5481 u27 27) u109 109),Z1487,Z1487⟩,⟨Z2461,(R Z5815 u127 127),Z2461,Z2461⟩,⟨(R Z4062 u27 27),Z6849,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩,⟨⟨(R Z647 u109 109),(R Z5056 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1790,(R Z5586 u127 127),Z1790,Z1790⟩,⟨Z2878,Z5988,Z2878,Z2878⟩,⟨(R Z4315 u27 27),Z7262,(R Z4315 u27 27),(R Z4315 u27 27)⟩⟩,⟨⟨(R u84 Z906 84),(R Z5321 u27 27),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1995 7),(R Z5661 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z6268,Z3353,Z3353⟩,(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4539 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5358 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2064,(R (R Z5685 u100 100) u109 109),Z2064,Z2064⟩,⟨Z3443,(R Z6334 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z291,Z4668,Z291,Z291⟩,⟨(R u84 Z1226 84),(R (R Z5430 u27 27) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u76 Z2275 76),(R (R Z5764 u109 109) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3738,Z6632,Z3738,Z3738⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4994 u100 100) u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1606,(R (R Z5502 u27 27) u127 127),Z1606,Z1606⟩,⟨Z2560,(R Z5835 u109 109),Z2560,Z2560⟩,⟨(R Z4120 u127 127),Z6929,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),Z5237,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,(R Z5609 u109 109),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6068,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4360 u27 27),(R Z7458 u80 80),(R Z4360 u27 27),(R Z4360 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5376,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z5702 u100 100) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3527,Z6386,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z320 71),(R Z4706 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,(R (R Z5447 u27 27) u100 100),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5780,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3806,Z6723,Z3806,Z3806⟩⟩,⟨⟨(R u76 Z522 76),Z5019,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),(R (R Z5528 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z5852 u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4248,Z6979,Z4248,Z4248⟩⟩,⟨⟨(R Z779 u12 12),(R Z5277 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1924,(R Z5625 u109 109),Z1924,Z1924⟩,⟨(R u57 Z3030 57),Z6136,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4412,Z7655,Z4412,Z4412⟩⟩⟩,⟨⟨⟨Z88,(R Z4620 u127 127),Z88,Z88⟩,⟨Z1109,(R Z5392 u109 109),Z1109,Z1109⟩,⟨Z2198,Z5722,Z2198,Z2198⟩,⟨Z3589,Z6464,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z342 7),(R Z4937 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1392 u92 92),(R Z5468 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2432,Z5797,Z2432,Z2432⟩,⟨Z3861,(R Z6785 u80 80),Z3861,Z3861⟩⟩,⟨⟨Z599,Z5037,Z599,Z599⟩,⟨Z1756,(R Z5564 u109 109),Z1756,Z1756⟩,⟨(R u55 Z2826 55),Z5960,(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨Z4291,(R Z7193 u80 80),Z4291,Z4291⟩⟩,⟨⟨Z864,Z5305,Z864,Z864⟩,⟨(R Z1972 u110 110),(R Z5642 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u55 Z3231 55),Z6214,(R u55 Z3231 55),(R u55 Z3231 55)⟩,⟨Z4450,Z7798,Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4642 u109 109),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1146 7),(R Z5408 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨Z3651,Z6524,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z424 65),(R Z4961 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),(R (R Z5485 u27 27) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,(R (R Z5819 u109 109) u117 117),Z2485,Z2485⟩,⟨Z4082,Z6858,Z4082,Z4082⟩⟩,⟨⟨Z652,Z5203,Z652,Z652⟩,⟨(R Z1813 u100 100),(R (R Z5590 u100 100) u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2920,Z6004,Z2920,Z2920⟩,⟨(R (R Z4322 u27 27) u100 100),(R Z7298 u80 80),(R (R Z4322 u27 27) u100 100),(R (R Z4322 u27 27) u100 100)⟩⟩,⟨⟨Z915,(R Z5325 u27 27),Z915,Z915⟩,⟨(R u71 Z2010 71),(R Z5665 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3373,(R Z6294 u80 80),Z3373,Z3373⟩,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4551 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5362 u100 100) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2076,(R (R Z5689 u100 100) u117 117),Z2076,Z2076⟩,⟨Z3471,Z6352,Z3471,Z3471⟩⟩,⟨⟨Z295,Z4676,Z295,Z295⟩,⟨Z1235,(R Z5434 u27 27),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z5768,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3762,Z6644,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z482 76),Z5005,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1623 28),(R Z5506 u27 27),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5840,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R Z4206 u100 100),(R Z6937 u80 80),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R u7 Z720 7),Z5242,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,(R Z5613 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z6080,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4367 u27 27) u127 127),(R Z7470 u80 80),(R (R Z4367 u27 27) u127 127),(R (R Z4367 u27 27) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4590 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨(R u46 Z2143 46),(R (R Z5706 u100 100) u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3534,Z6416,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z327 71),(R Z4715 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5452 u27 27) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5784 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3827,(R Z6749 u80 80),Z3827,Z3827⟩⟩,⟨⟨Z535,Z5023,Z535,Z535⟩,⟨(R u65 Z1703 65),Z5540,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5858 u117 117),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4255 u27 27),Z7005,(R Z4255 u27 27),(R Z4255 u27 27)⟩⟩,⟨⟨(R Z783 u12 12),Z5283,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1931,(R Z5629 u109 109),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z6174 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4423 u100 100),Z7701,(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4626 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5396 u109 109) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R (R Z5728 u109 109) u117 117),Z2210,Z2210⟩,⟨Z3595,Z6476,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z363 71),Z4945,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28),(R (R Z5472 u27 27) u127 127),(R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28),(R u28 (R (R (R Z1419 u12 12) u20 20) u27 27) 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5804,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3868,Z6793,Z3868,Z3868⟩⟩,⟨⟨Z615,(R Z5041 u127 127),Z615,Z615⟩,⟨(R Z1761 u100 100),Z5578,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u55 Z2830 55),(R Z5972 u80 80),(R u55 Z2830 55),(R u55 Z2830 55)⟩,⟨(R Z4298 u117 117),Z7210,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨(R u84 Z892 84),Z5310,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1977,(R Z5647 u117 117),Z1977,Z1977⟩,⟨Z3320,(R Z6236 u80 80),Z3320,Z3320⟩,⟨Z4457,Z7818,Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4647 u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨Z2245,(R Z5751 u127 127),Z2245,Z2245⟩,⟨Z3671,Z6580,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4965 u27 27) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u27 27),(R Z5489 u27 27),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5823 u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z4096,Z6865,Z4096,Z4096⟩⟩,⟨⟨Z657,(R Z5212 u27 27),Z657,Z657⟩,⟨Z1817,(R (R Z5594 u100 100) u117 117),Z1817,Z1817⟩,⟨(R u57 Z2940 57),Z6012,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4331 u27 27),(R Z7404 u80 80),(R Z4331 u27 27),(R Z4331 u27 27)⟩⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5342,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u71 Z2021 71),(R Z5670 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,(R Z6302 u80 80),Z3384,Z3384⟩,Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),Z5350,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2047,(R Z5675 u100 100),Z2047,Z2047⟩,⟨Z3412,(R Z6318 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4654,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5418 u27 27),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2254,(R Z5757 u117 117),Z2254,Z2254⟩,⟨Z3708,Z6604,Z3708,Z3708⟩⟩,⟨⟨(R Z461 u12 12),Z4981,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1585,(R (R Z5495 u27 27) u117 117),Z1585,Z1585⟩,⟨(R u57 Z2515 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4104,Z6878,Z4104,Z4104⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5220 u27 27),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1825,(R Z5600 u109 109),Z1825,Z1825⟩,⟨(R u121 Z2950 121),Z6036,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4342 u27 27),(R Z7437 u80 80),(R Z4342 u27 27),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,Z5368,Z1027,Z1027⟩,⟨(R Z2082 u100 100),(R Z5695 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3500,Z6368,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z305 7),Z4688,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),(R (R Z5439 u27 27) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2304 46),(R Z5773 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3780,Z6680,Z3780,Z3780⟩⟩,⟨⟨Z491,Z5010,Z491,Z491⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5514,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u55 Z2632 55),Z5845,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z4227,Z6965,Z4227,Z4227⟩⟩,⟨⟨(R u71 Z745 71),(R Z5256 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,Z5618,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6108,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4387,Z7605,Z4387,Z4387⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5385,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2183 u110 110),Z5712,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3563,Z6428,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z335 7),(R Z4730 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5457 u27 27),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2407,(R Z5789 u109 109),Z2407,Z2407⟩,⟨Z3833,Z6759,Z3833,Z3833⟩⟩,⟨⟨(R u76 Z587 76),(R Z5030 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨(R u126 Z2809 126),Z5866,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4272,Z7056,Z4272,Z4272⟩⟩,⟨⟨(R u1 Z823 1),(R Z5289 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z5634 u117 117),Z1954,Z1954⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6188,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4436,Z7777,Z4436,Z4436⟩⟩⟩,⟨⟨⟨Z141,(R Z4631 u109 109),Z141,Z141⟩,⟨(R u7 Z1132 7),Z5401,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z5733,Z2224,Z2224⟩,⟨Z3619,Z6506,Z3619,Z3619⟩⟩,⟨⟨Z387,(R (R Z4954 u27 27) u100 100),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5478 u27 27),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),(R Z5812 u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3883,Z6813,Z3883,Z3883⟩⟩,⟨⟨Z628,(R Z5052 u117 117),Z628,Z628⟩,⟨Z1787,(R (R Z5583 u117 117) u127 127),Z1787,Z1787⟩,⟨(R u55 Z2842 55),Z5982,(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨Z4308,Z7241,Z4308,Z4308⟩⟩,⟨⟨(R u84 Z903 84),(R Z5318 u27 27),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1990 7),(R Z5652 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,Z6260,Z3335,Z3335⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R (R Z5355 u100 100) u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2055,(R (R Z5680 u100 100) u109 109),Z2055,Z2055⟩,⟨Z3427,(R Z6328 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z270,Z4663,Z270,Z270⟩,⟨Z1223,(R Z5426 u27 27),Z1223,Z1223⟩,⟨Z2271,(R Z5761 u109 109),Z2271,Z2271⟩,⟨Z3719,Z6614,Z3719,Z3719⟩⟩,⟨⟨Z472,Z4985,Z472,Z472⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5499 u27 27) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4115,Z6920,Z4115,Z4115⟩⟩,⟨⟨Z705,Z5233,Z705,Z705⟩,⟨Z1833,(R Z5604 u117 117),Z1833,Z1833⟩,⟨(R u121 Z2954 121),Z6052,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4347 u27 27),(R Z7455 u80 80),(R Z4347 u27 27),(R Z4347 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5373,Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z5699 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3517,Z6380,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z317 7),(R Z4696 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5444 u27 27) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5777,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3801,Z6715,Z3801,Z3801⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5015,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u1 Z1672 1),(R Z5520 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),(R (R Z5849 u117 117) u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4240 u117 117),Z6976,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u71 Z751 71),Z5270,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5622,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6120,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4405 u117 117),Z7624,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5389 u127 127),Z1105,Z1105⟩,⟨Z2189,(R Z5716 u127 127),Z2189,Z2189⟩,⟨Z3583,Z6452,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1389 u92 92),(R (R Z5465 u27 27) u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2420,(R Z5794 u109 109),Z2420,Z2420⟩,⟨Z3858,(R Z6779 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5034 u109 109),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1744,(R Z5561 u109 109),Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R Z5872 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4282 u109 109),Z7141,(R Z4282 u109 109),(R Z4282 u109 109)⟩⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z5638,Z1966,Z1966⟩,⟨(R u126 Z3197 126),Z6206,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4444,Z7787,Z4444,Z4444⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4636 u109 109) u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1141 7),Z5405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z5737 u127 127),Z2238,Z2238⟩,⟨Z3645,Z6516,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4958 u27 27) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u94 94),(R (R Z5482 u27 27) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2463,(R Z5816 u127 127),Z2463,Z2463⟩,⟨(R Z4063 u27 27),Z6851,(R Z4063 u27 27),(R Z4063 u27 27)⟩⟩,⟨⟨(R Z649 u109 109),(R Z5196 u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1791,(R Z5587 u100 100),Z1791,Z1791⟩,⟨(R u55 Z2888 55),Z5996,(R u55 Z2888 55),(R u55 Z2888 55)⟩,⟨(R Z4318 u27 27),Z7273,(R Z4318 u27 27),(R Z4318 u27 27)⟩⟩,⟨⟨Z907,(R Z5322 u27 27),Z907,Z907⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5662 u100 100) u127 127),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3355,Z6272,Z3355,Z3355⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5359 u100 100) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2070,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2070,Z2070⟩,⟨Z3445,(R Z6338 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z292,(R Z4670 u127 127),Z292,Z292⟩,⟨(R u84 Z1227 84),(R (R Z5431 u27 27) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u76 Z2278 76),(R Z5765 u109 109),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3739,Z6634,Z3739,Z3739⟩⟩,⟨⟨(R u76 Z479 76),Z5002,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1611 28),(R (R Z5503 u27 27) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5836 u109 109) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z4192,(R Z6932 u80 80),Z4192,Z4192⟩⟩,⟨⟨(R u7 Z714 7),Z5238,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨(R u121 Z2958 121),Z6070,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4362 u27 27),(R Z7461 u80 80),(R Z4362 u27 27),(R Z4362 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),Z5377,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2123 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3528,Z6392,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z322 71),(R Z4707 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1290 28),(R (R Z5448 u27 27) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5781,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3809,Z6725,Z3809,Z3809⟩⟩,⟨⟨(R u76 Z525 76),(R Z5020 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),(R Z5530 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5854,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z4251 u127 127),Z6986,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨(R Z780 u12 12),Z5278,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1925,(R Z5626 u109 109),Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z6142,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4415,Z7656,Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4622 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5393 u109 109) u117 117),Z1114,Z1114⟩,⟨Z2200,(R Z5725 u109 109),Z2200,Z2200⟩,⟨Z3591,Z6466,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R (R Z5469 u27 27) u117 117),Z1393,Z1393⟩,⟨Z2434,Z5799,Z2434,Z2434⟩,⟨Z3862,(R Z6786 u80 80),Z3862,Z3862⟩⟩,⟨⟨Z603,(R Z5038 u117 117),Z603,Z603⟩,⟨Z1758,(R (R Z5565 u109 109) u127 127),Z1758,Z1758⟩,⟨(R u55 Z2827 55),Z5964,(R u55 Z2827 55),(R u55 Z2827 55)⟩,⟨Z4292,(R Z7195 u80 80),Z4292,Z4292⟩⟩,⟨⟨Z882,(R Z5307 u117 117),Z882,Z882⟩,⟨(R Z1974 u110 110),(R Z5643 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6216,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4452,Z7799,Z4452,Z4452⟩⟩⟩,⟨⟨⟨Z194,(R Z4643 u109 109),Z194,Z194⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5409,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2242,(R Z5743 u117 117),Z2242,Z2242⟩,⟨Z3656,Z6572,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4962 u27 27) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5486 u27 27) u109 109),Z1553,Z1553⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5820 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z4084,Z6859,Z4084,Z4084⟩⟩,⟨⟨Z653,(R Z5207 u127 127),Z653,Z653⟩,⟨(R Z1814 u100 100),(R Z5591 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2923 116),Z6006,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4324 u27 27) u100 100),Z7338,(R (R Z4324 u27 27) u100 100),(R (R Z4324 u27 27) u100 100)⟩⟩,⟨⟨Z917,(R (R Z5326 u27 27) u127 127),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5666 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3375,(R Z6296 u80 80),Z3375,Z3375⟩,(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4554,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5363,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2077 u100 100),(R Z5690 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3472,Z6356,Z3472,Z3472⟩⟩,⟨⟨Z296,(R Z4680 u117 117),Z296,Z296⟩,⟨(R u57 Z1242 57),(R (R Z5435 u27 27) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z5769,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3763,Z6656,Z3763,Z3763⟩⟩,⟨⟨Z483,Z5006,Z483,Z483⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5507 u27 27) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z5841,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4211,(R Z6940 u80 80),Z4211,Z4211⟩⟩,⟨⟨(R u7 Z722 7),(R Z5243 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,Z5614,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6082,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4368 u27 27) u127 127),(R Z7483 u80 80),(R (R Z4368 u27 27) u127 127),(R (R Z4368 u27 27) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5381 u127 127),Z1079,Z1079⟩,⟨(R u46 Z2149 46),(R (R Z5707 u100 100) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3545,Z6418,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4720 u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R (R (R Z5453 u27 27) u100 100) u127 127),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3828,Z6750,Z3828,Z3828⟩⟩,⟨⟨Z538,Z5026,Z538,Z538⟩,⟨(R u65 Z1704 65),(R Z5541 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5860,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4266 u100 100),Z7016,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R Z784 u12 12),(R Z5284 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1937,(R Z5630 u109 109),Z1937,Z1937⟩,⟨(R u121 Z3058 121),(R Z6176 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4424 u100 100),Z7714,(R Z4424 u100 100),(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4627 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),Z5397,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R Z5729 u109 109),Z2212,Z2212⟩,⟨Z3596,Z6480,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z364 71),Z4946,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z5473 u27 27) u109 109),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5805,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3875,Z6799,Z3875,Z3875⟩⟩,⟨⟨Z618,Z5045,Z618,Z618⟩,⟨(R Z1762 u100 100),Z5579,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u55 Z2833 55),Z5974,(R u55 Z2833 55),(R u55 Z2833 55)⟩,⟨(R Z4299 u117 117),Z7220,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5312 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1981 7),(R Z5648 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,Z6240,Z3322,Z3322⟩,⟨Z4461,Z7823,Z4461,Z4461⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4648 u109 109) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1198,(R (R Z5414 u117 117) u127 127),Z1198,Z1198⟩,⟨Z2247,(R Z5752 u127 127),Z2247,Z2247⟩,⟨Z3689,Z6584,Z3689,Z3689⟩⟩,⟨⟨Z440,(R Z4971 u109 109),Z440,Z440⟩,⟨Z1577,(R (R Z5490 u27 27) u117 117),Z1577,Z1577⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z5824 u109 109) u117 117),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z4098,Z6866,Z4098,Z4098⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z5214 u27 27) u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1819,(R Z5595 u100 100),Z1819,Z1819⟩,⟨(R u57 Z2945 57),Z6014,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4334 u27 27),(R Z7406 u80 80),(R Z4334 u27 27),(R Z4334 u27 27)⟩⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5343,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z2024 u119 119),(R (R Z5671 u100 100) u127 127),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3385,(R Z6304 u80 80),Z3385,Z3385⟩,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5352 u100 100),Z958,Z958⟩,⟨Z2052,(R (R Z5676 u100 100) u117 117),Z2052,Z2052⟩,⟨Z3413,(R Z6320 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨(R u84 Z1219 84),(R Z5421 u27 27),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2256,Z5758,Z2256,Z2256⟩,⟨Z3713,Z6606,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z467 76),Z4982,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1591,(R Z5496 u27 27),Z1591,Z1591⟩,⟨(R u57 Z2516 57),(R Z5829 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z4108 u117 117),Z6889,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5221 u27 27) u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨(R u121 Z2951 121),Z6040,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4343 u27 27),(R Z7440 u80 80),(R Z4343 u27 27),(R Z4343 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5369 u117 117),Z1032,Z1032⟩,⟨Z2083,(R Z5696 u100 100),Z2083,Z2083⟩,⟨Z3501,Z6370,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z306 7),(R Z4691 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z5440 u27 27),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z5774,Z2310,Z2310⟩,⟨Z3782,Z6690,Z3782,Z3782⟩⟩,⟨⟨Z493,(R Z5011 u127 127),Z493,Z493⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5516,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R Z5846 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4231,Z6973,Z4231,Z4231⟩⟩,⟨⟨(R u71 Z746 71),Z5261,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5619,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6112 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4391 u109 109),Z7607,(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4600,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5386 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2185 u110 110),(R Z5713 u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3564,Z6432,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z336 7),(R Z4731 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R (R Z5460 u27 27) u117 117),Z1379,Z1379⟩,⟨Z2413,(R Z5790 u109 109),Z2413,Z2413⟩,⟨Z3835,Z6761,Z3835,Z3835⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5031 u109 109),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1726,Z5557,Z1726,Z1726⟩,⟨(R u126 Z2812 126),(R Z5868 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4274,Z7059,Z4274,Z4274⟩⟩,⟨⟨(R u65 Z840 65),(R Z5290 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z5635,Z1957,Z1957⟩,⟨(R u116 Z3105 116),Z6192,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4439 u109 109),Z7778,(R Z4439 u109 109),(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4632 u109 109),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1135 7),(R Z5402 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R Z5734 u117 117),Z2226,Z2226⟩,⟨Z3620,Z6508,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z389 1),(R Z4955 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R Z5479 u27 27),Z1484,Z1484⟩,⟨(R u46 Z2458 46),(R (R Z5813 u117 117) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3886,Z6823,Z3886,Z3886⟩⟩,⟨⟨Z631,(R (R Z5053 u117 117) u127 127),Z631,Z631⟩,⟨Z1788,Z5584,Z1788,Z1788⟩,⟨(R u55 Z2849 55),Z5984,(R u55 Z2849 55),(R u55 Z2849 55)⟩,⟨(R Z4311 u127 127),Z7258,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5319 u27 27) u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),(R (R Z5655 u100 100) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z6264,Z3351,Z3351⟩,(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4535,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5356 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2058,(R (R Z5682 u100 100) u109 109),Z2058,Z2058⟩,⟨Z3428,(R Z6330 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z289,Z4666,Z289,Z289⟩,⟨Z1224,(R (R Z5427 u27 27) u117 117),Z1224,Z1224⟩,⟨(R u76 Z2272 76),(R Z5762 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3722,Z6616,Z3722,Z3722⟩⟩,⟨⟨Z476,(R Z4991 u100 100),Z476,Z476⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5500 u27 27),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4116,Z6923,Z4116,Z4116⟩⟩,⟨⟨(R u7 Z707 7),(R Z5234 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z5607 u127 127),Z1836,Z1836⟩,⟨(R u121 Z2955 121),Z6056,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4350 u27 27),(R Z7456 u80 80),(R Z4350 u27 27),(R Z4350 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z5374 u109 109),Z1054,Z1054⟩,⟨(R u121 Z2112 121),(R Z5700 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3519,Z6382,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z318 71),Z4699,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z5445 u27 27) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5778 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3803,(R Z6716 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5017 u117 117),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u65 Z1689 65),(R Z5522 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z5850,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4244,Z6977,Z4244,Z4244⟩⟩,⟨⟨(R Z754 u80 80),Z5275,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5623,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6124,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4407 u117 117),Z7639,(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4618 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5390 u109 109),Z1106,Z1106⟩,⟨Z2194,(R Z5717 u109 109),Z2194,Z2194⟩,⟨Z3585,Z6460,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z340 7),(R Z4929 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u92 92),(R Z5466 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2425,(R (R Z5795 u109 109) u127 127),Z2425,Z2425⟩,⟨Z3859,(R Z6780 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5035 u109 109) u127 127),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1746,(R (R Z5562 u109 109) u117 117),Z1746,Z1746⟩,⟨(R u126 Z2818 126),Z5954,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4286,Z7181,Z4286,Z4286⟩⟩,⟨⟨(R u65 Z856 65),(R Z5297 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,Z5640,Z1969,Z1969⟩,⟨(R u126 Z3204 126),Z6208,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4447,Z7788,Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4639 u109 109),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z5406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,(R Z5739 u117 117),Z2239,Z2239⟩,⟨Z3647,Z6518,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z418 65),(R Z4959 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),(R (R Z5483 u27 27) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2472,(R Z5817 u109 109),Z2472,Z2472⟩,⟨(R Z4064 u27 27),Z6856,(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩,⟨⟨(R Z650 u109 109),Z5199,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1805,(R Z5588 u100 100),Z1805,Z1805⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5998,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4319 u27 27),Z7275,(R Z4319 u27 27),(R Z4319 u27 27)⟩⟩,⟨⟨Z908,(R (R Z5323 u27 27) u117 117),Z908,Z908⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5663 u100 100),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3357,Z6276,Z3357,Z3357⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),(R Z5360 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2071,(R Z5687 u100 100),Z2071,Z2071⟩,⟨Z3469,(R Z6340 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z293,(R Z4671 u127 127),Z293,Z293⟩,⟨Z1228,(R Z5432 u27 27),Z1228,Z1228⟩,⟨Z2280,(R Z5766 u109 109),Z2280,Z2280⟩,⟨Z3754,Z6636,Z3754,Z3754⟩⟩,⟨⟨(R u76 Z480 76),Z5003,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1612 28),(R (R Z5504 u27 27) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5837 u109 109) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z4201,(R Z6933 u80 80),Z4201,Z4201⟩⟩,⟨⟨(R u7 Z716 7),(R Z5239 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z6074,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4363 u27 27),(R Z7463 u80 80),(R Z4363 u27 27),(R Z4363 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4584,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5378 u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u121 Z2125 121),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3530,Z6404,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z324 71),(R Z4712 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1291 28),(R (R (R Z5450 u27 27) u100 100) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5782 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3823,Z6726,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z526 76),(R Z5021 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5855,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4252 u127 127),Z6988,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R Z781 u12 12),(R Z5281 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u46 Z1926 46),(R Z5627 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3046 121),Z6148,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4419 u127 127),Z7657,(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5394 u109 109),Z1118,Z1118⟩,⟨Z2202,(R Z5726 u109 109),Z2202,Z2202⟩,⟨Z3593,Z6468,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z344 7),Z4942,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1407 28),(R Z5470 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5800,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3863,(R Z6787 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z606,Z5039,Z606,Z606⟩,⟨(R Z1759 u100 100),(R Z5571 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u55 Z2828 55),Z5968,(R u55 Z2828 55),(R u55 Z2828 55)⟩,⟨Z4295,(R Z7199 u80 80),Z4295,Z4295⟩⟩,⟨⟨(R Z885 u20 20),(R Z5308 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1975 u110 110),Z5644,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3318,Z6224,Z3318,Z3318⟩,⟨(R Z4453 u117 117),Z7808,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5410,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2243,Z5744,Z2243,Z2243⟩,⟨Z3663,Z6574,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z428 65),(R Z4963 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1555,(R (R (R Z5487 u27 27) u109 109) u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5821 u109 109),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨(R Z4090 u109 109),Z6863,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩,⟨⟨Z654,(R Z5208 u27 27),Z654,Z654⟩,⟨(R Z1815 u100 100),(R Z5592 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2928 u119 119) u128 128),Z6008,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,⟨(R Z4327 u27 27),Z7340,(R Z4327 u27 27),(R Z4327 u27 27)⟩⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5336 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2016 71),(R (R Z5668 u100 100) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R Z6298 u80 80),Z3376,Z3376⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4558 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5365 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2078 u100 100),(R Z5691 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3473,Z6358,Z3473,Z3473⟩⟩,⟨⟨Z297,Z4683,Z297,Z297⟩,⟨(R u57 Z1254 57),(R Z5436 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2289 u100 100),(R Z5770 u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3775,Z6660,Z3775,Z3775⟩⟩,⟨⟨Z484,Z5007,Z484,Z484⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5508 u27 27) u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u116 Z2599 116),(R Z5842 u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4214,(R Z6941 u80 80),Z4214,Z4214⟩⟩,⟨⟨(R u7 Z723 7),(R Z5246 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,Z5615,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6084,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4375 u100 100),Z7508,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5382 u109 109),Z1082,Z1082⟩,⟨Z2151,(R Z5709 u109 109),Z2151,Z2151⟩,⟨Z3547,Z6420,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z331 71),Z4722,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5454 u27 27),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2401,Z5786,Z2401,Z2401⟩,⟨Z3829,Z6751,Z3829,Z3829⟩⟩,⟨⟨Z545,Z5027,Z545,Z545⟩,⟨Z1706,Z5542,Z1706,Z1706⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5861 u127 127),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨(R Z4267 u100 100),Z7017,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩,⟨⟨Z811,(R Z5285 u109 109),Z811,Z811⟩,⟨(R Z1947 u54 54),(R (R Z5631 u109 109) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3059 121),Z6178,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4428,Z7769,Z4428,Z4428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z5398,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2214,(R Z5730 u109 109),Z2214,Z2214⟩,⟨Z3609,Z6484,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z366 71),(R Z4948 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z5474 u27 27),Z1461,Z1461⟩,⟨(R Z2452 u127 127),(R Z5806 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3880,Z6801,Z3880,Z3880⟩⟩,⟨⟨Z620,(R Z5046 u127 127),Z620,Z620⟩,⟨(R Z1764 u100 100),(R Z5580 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u55 Z2836 55),Z5976,(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨(R Z4300 u117 117),Z7222,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨Z899,(R (R Z5315 u27 27) u100 100),Z899,Z899⟩,⟨(R u7 Z1984 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,Z6244,Z3325,Z3325⟩,⟨(R Z4466 u127 127),Z7824,(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),Z5415,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,(R Z5753 u109 109),Z2248,Z2248⟩,⟨Z3690,Z6588,Z3690,Z3690⟩⟩,⟨⟨Z450,Z4972,Z450,Z450⟩,⟨(R Z1578 u27 27),(R Z5491 u27 27),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2507,(R Z5825 u109 109),Z2507,Z2507⟩,⟨Z4100,Z6869,Z4100,Z4100⟩⟩,⟨⟨Z663,(R Z5215 u27 27),Z663,Z663⟩,⟨Z1820,(R Z5596 u100 100),Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6016,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4336 u27 27),(R Z7416 u80 80),(R Z4336 u27 27),(R Z4336 u27 27)⟩⟩,⟨⟨(R Z943 u27 27),(R Z5344 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2030,(R (R Z5672 u100 100) u109 109),Z2030,Z2030⟩,⟨Z3386,(R Z6306 u80 80),Z3386,Z3386⟩,Z4519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4531,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u87 87),(R Z5353 u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2053,(R Z5678 u100 100),Z2053,Z2053⟩,⟨Z3422,(R Z6322 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z268,(R Z4659 u117 117),Z268,Z268⟩,⟨(R u84 Z1220 84),(R (R Z5423 u27 27) u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2259,Z5759,Z2259,Z2259⟩,⟨Z3716,Z6610,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z469 76),(R Z4983 u109 109),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1600 u87 87),(R Z5497 u27 27),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2535 121),(R Z5830 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4112,Z6892,Z4112,Z4112⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5222,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1829,Z5602,Z1829,Z1829⟩,⟨(R u121 Z2952 121),(R Z6044 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4344 u27 27),(R Z7441 u80 80),(R Z4344 u27 27),(R Z4344 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R (R Z5697 u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3503,Z6374,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z314 7),(R Z4692 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),(R Z5441 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2321 u61 61),(R Z5775 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3783,Z6692,Z3783,Z3783⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5013 u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1659,(R Z5517 u117 117),Z1659,Z1659⟩,⟨(R u116 Z2649 116),(R Z5847 u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4235,Z6974,Z4235,Z4235⟩⟩,⟨⟨(R u71 Z748 71),Z5268,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u109 109),Z5620,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6114,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4394,Z7613,Z4394,Z4394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5387,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2187 u110 110),Z5714,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3568,Z6436,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z337 7),(R Z4732 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5462 u27 27),Z1384,Z1384⟩,⟨Z2415,(R Z5791 u109 109),Z2415,Z2415⟩,⟨Z3840,(R Z6764 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5032 u109 109) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1729,(R Z5558 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R Z5869 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4276,(R Z7070 u80 80),Z4276,Z4276⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5291 u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨(R (R Z3120 u92 92) u128 128),Z6200,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,⟨Z4442,Z7779,Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4634 u109 109) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z5403,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,Z5735,Z2233,Z2233⟩,⟨Z3642,Z6512,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z392 1),(R Z4956 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R (R Z5480 u27 27) u127 127),Z1485,Z1485⟩,⟨Z2459,Z5814,Z2459,Z2459⟩,⟨Z3947,Z6848,Z3947,Z3947⟩⟩,⟨⟨Z646,Z5054,Z646,Z646⟩,⟨Z1789,(R Z5585 u127 127),Z1789,Z1789⟩,⟨(R u55 Z2850 55),Z5986,(R u55 Z2850 55),(R u55 Z2850 55)⟩,⟨(R Z4312 u127 127),Z7261,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5320 u27 27),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5657 u100 100),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3352,Z6266,Z3352,Z3352⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4538 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5357 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2059,(R (R Z5684 u100 100) u109 109),Z2059,Z2059⟩,⟨Z3441,(R Z6332 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z290,Z4667,Z290,Z290⟩,⟨(R u84 Z1225 84),(R Z5429 u27 27),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2274,(R Z5763 u109 109),Z2274,Z2274⟩,⟨Z3733,Z6620,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z477 76),(R Z4993 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5501 u27 27),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4118 u127 127),Z6926,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5235 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),Z5608,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2956 121),Z6060,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4358 u27 27),(R Z7457 u80 80),(R Z4358 u27 27),(R Z4358 u27 27)⟩⟩⟩,⟨⟨⟨Z35,(R Z4575 u117 117),Z35,Z35⟩,⟨(R (R Z1072 u87 87) u117 117),Z5375,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5701 u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3521,Z6384,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5446 u27 27) u100 100) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5779 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3805,Z6718,Z3805,Z3805⟩⟩,⟨⟨(R Z519 u27 27),Z5018,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5523 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5851 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4247,Z6978,Z4247,Z4247⟩⟩,⟨⟨Z774,(R Z5276 u127 127),Z774,Z774⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5624 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6128,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4408 u117 117),Z7652,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨Z87,(R Z4619 u127 127),Z87,Z87⟩,⟨Z1108,(R Z5391 u109 109),Z1108,Z1108⟩,⟨Z2196,Z5718,Z2196,Z2196⟩,⟨Z3586,Z6462,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z341 7),Z4930,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u92 92),(R Z5467 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2427,Z5796,Z2427,Z2427⟩,⟨Z3860,(R Z6781 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5036,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1755,(R Z5563 u109 109),Z1755,Z1755⟩,⟨(R Z2821 u117 117),Z5956,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4288,(R Z7191 u80 80),Z4288,Z4288⟩⟩,⟨⟨Z859,(R Z5303 u117 117),Z859,Z859⟩,⟨(R Z1971 u110 110),Z5641,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6212,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨Z4448,Z7791,Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4640 u109 109),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5407 u127 127),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2240,Z5740,Z2240,Z2240⟩,⟨Z3649,Z6520,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z422 65),(R Z4960 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u94 94),(R (R (R Z5484 u27 27) u109 109) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u64 64),(R Z5818 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z4080,Z6857,Z4080,Z4080⟩⟩,⟨⟨(R Z651 u109 109),(R Z5200 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1808,(R Z5589 u100 100),Z1808,Z1808⟩,⟨(R u116 Z2916 116),Z6002,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4320 u27 27),(R Z7295 u80 80),(R Z4320 u27 27),(R Z4320 u27 27)⟩⟩,⟨⟨Z910,(R Z5324 u27 27),Z910,Z910⟩,⟨(R u71 Z2007 71),(R (R Z5664 u100 100) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,Z6284,Z3372,Z3372⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5361 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2072,(R Z5688 u100 100),Z2072,Z2072⟩,⟨Z3470,Z6350,Z3470,Z3470⟩⟩,⟨⟨Z294,Z4675,Z294,Z294⟩,⟨(R Z1232 u87 87),(R Z5433 u27 27),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2281 76),(R (R Z5767 u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3756,Z6640,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z481 76),(R Z5004 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1614,(R (R (R Z5505 u27 27) u117 117) u127 127),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z5838,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4204,(R Z6934 u80 80),Z4204,Z4204⟩⟩,⟨⟨(R u7 Z719 7),Z5240,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z6076,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4366 u27 27) u127 127),(R Z7469 u80 80),(R (R Z4366 u27 27) u127 127),(R (R Z4366 u27 27) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4586 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5379,Z1076,Z1076⟩,⟨Z2136,(R Z5705 u100 100),Z2136,Z2136⟩,⟨Z3531,Z6408,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z326 71),(R Z4714 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1302 28),(R (R Z5451 u27 27) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5783 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3824,Z6748,Z3824,Z3824⟩⟩,⟨⟨(R u76 Z529 76),Z5022,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),(R Z5538 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5856 u127 127),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z4254 u27 27),Z7003,(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩,⟨⟨Z782,Z5282,Z782,Z782⟩,⟨Z1928,(R (R Z5628 u109 109) u117 117),Z1928,Z1928⟩,⟨(R u121 Z3047 121),Z6172,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4420 u127 127),Z7698,(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4624 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5395 u109 109),Z1121,Z1121⟩,⟨Z2207,(R Z5727 u109 109),Z2207,Z2207⟩,⟨Z3594,Z6472,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z361 71),(R Z4944 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28),(R Z5471 u27 27),(R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28),(R u28 (R (R (R Z1415 u12 12) u20 20) u27 27) 28)⟩,⟨(R Z2449 u109 109),(R Z5801 u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3866,(R Z6788 u80 80),Z3866,Z3866⟩⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨(R Z1760 u100 100),(R Z5577 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u55 Z2829 55),(R Z5970 u80 80),(R u55 Z2829 55),(R u55 Z2829 55)⟩,⟨Z4296,Z7208,Z4296,Z4296⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5309 u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1976 u110 110),(R Z5646 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3319,(R Z6234 u80 80),Z3319,Z3319⟩,⟨(R Z4454 u117 117),Z7809,(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4646 u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5412 u117 117),Z1182,Z1182⟩,⟨Z2244,(R Z5748 u117 117),Z2244,Z2244⟩,⟨Z3665,Z6576,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z430 65),(R Z4964 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5488 u27 27),Z1557,Z1557⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z5822 u109 109) u127 127),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z4094,Z6864,Z4094,Z4094⟩⟩,⟨⟨(R u46 Z656 46),(R Z5209 u27 27),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1816 u100 100),(R Z5593 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2939 57),Z6010,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4330 u27 27),Z7366,(R Z4330 u27 27),(R Z4330 u27 27)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5340 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5669 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,(R Z6300 u80 80),Z3382,Z3382⟩,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4559 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨(R Z2079 u100 100),(R (R Z5692 u100 100) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3489,Z6360,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z303 7),Z4684,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1265 121),(R Z5437 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2297 46),Z5771,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3776,Z6664,Z3776,Z3776⟩⟩,⟨⟨Z485,(R Z5008 u117 117),Z485,Z485⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5512,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2611,(R Z5843 u117 117),Z2611,Z2611⟩,⟨Z4215,Z6951,Z4215,Z4215⟩⟩,⟨⟨(R u7 Z725 7),(R Z5248 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1895,(R Z5616 u127 127),Z1895,Z1895⟩,⟨(R u121 Z2964 121),Z6086,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4379,Z7518,Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z5383,Z1088,Z1088⟩,⟨(R u46 Z2154 46),Z5710,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3548,Z6422,Z3548,Z3548⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4723,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5455 u27 27),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2402,(R Z5787 u127 127),Z2402,Z2402⟩,⟨Z3830,Z6757,Z3830,Z3830⟩⟩,⟨⟨(R u76 Z574 76),(R Z5028 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1712,(R Z5543 u109 109),Z1712,Z1712⟩,⟨(R u55 Z2735 55),(R Z5862 u127 127),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨(R Z4268 u100 100),Z7023,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5287 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z5632,Z1951,Z1951⟩,⟨(R u121 Z3060 121),Z6180,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4432,Z7771,Z4432,Z4432⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4629 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5399 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,(R (R Z5731 u109 109) u127 127),Z2220,Z2220⟩,⟨Z3610,Z6500,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z367 71),Z4949,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5476 u27 27),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5809,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3881,Z6810,Z3881,Z3881⟩⟩,⟨⟨Z621,(R Z5047 u117 117),Z621,Z621⟩,⟨Z1765,(R Z5581 u117 117),Z1765,Z1765⟩,⟨(R u55 Z2839 55),Z5978,(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨Z4303,Z7231,Z4303,Z4303⟩⟩,⟨⟨(R u84 Z901 84),(R Z5316 u27 27),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1986 7),Z5650,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,Z6248,Z3326,Z3326⟩,⟨(R Z4467 u127 127),Z7827,(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4651,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5416 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z5754,Z2250,Z2250⟩,⟨Z3691,Z6592,Z3691,Z3691⟩⟩,⟨⟨Z459,(R Z4975 u117 117),Z459,Z459⟩,⟨Z1580,(R Z5492 u27 27),Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R Z5826 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4102,Z6874,Z4102,Z4102⟩⟩,⟨⟨(R u46 Z670 46),(R Z5216 u27 27),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1822,(R (R Z5597 u100 100) u127 127),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6020,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4339 u27 27) u109 109),(R Z7418 u80 80),(R (R Z4339 u27 27) u109 109),(R (R Z4339 u27 27) u109 109)⟩⟩,⟨⟨(R u84 Z945 84),Z5347,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2041,(R Z5673 u100 100),Z2041,Z2041⟩,⟨Z3388,(R Z6308 u80 80),Z3388,Z3388⟩,(R Z4523 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)
