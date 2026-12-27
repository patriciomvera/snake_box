import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s42031 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244315) (lf 7453205258689818394636) (lf 90117)) (node (lf 88521223381137) (lf 1008923970718318603) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 131952938975276) (lf 14295802051) (lf 14295802051)) (node (lf 123160269340878) (lf 123152416637018) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1269899) (lf 3195211) (lf 792721498568917014) (lf 1269899)) (node (lf 2751782949) (lf 10201579544) (lf 2751782949) (lf 2751782949)) (node (lf 927853687049044106) (lf 100062672142390) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 127008828350631) (lf 1130500272888872972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 3449251) (lf 7674728324857902694426) (lf 1812127763)) (node (lf 516143) (lf 10469851164) (lf 516143) (lf 516143)) (node (lf 8855446076609906966672) (lf 125351439925306) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1153054011597390000) (lf 1130517866685792292) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 119307817394313) (lf 11543085067) (lf 7674737340853250474026) (lf 119307817394313)) (node (lf 8120623157) (lf 15301640232) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769369) (lf 954875277229064268) (lf 66526963769369) (lf 66526963769369)) (node (lf 761917) (lf 6272586614173472079880) (lf 761917) (lf 761917)))) (node (node (node (lf 1204359) (lf 3162407) (lf 8191120057635816423436) (lf 1204359)) (node (lf 3422904355) (lf 1026943867054456843) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 8855464070661142249516) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 1080989262411546724) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 855777391849848854) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 963853891597418520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 8486421108292781178934) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930565173291) (lf 1130512368053829652) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 99516071190675) (lf 702645113813434392) (lf 7305703374689027883040) (lf 99516071190675)) (node (lf 132503030833297) (lf 954848890023739420) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 131955086458956) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 711654513434574986) (lf 1026919680415924276) (lf 8191264192615101841456) (lf 711654513434574986)) (node (lf 94905178124558541550665754) (lf 1117009263874179112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762026649) (lf 9150593979034708475980) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523800639) (lf 6494019600652427411464) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 8191327223218675843084) (lf 2483134469)) (node (lf 55528894341157) (lf 963853888912687128) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 116560312827956) (lf 14564253893) (lf 14564253893)) (node (lf 9445746397715736690848) (lf 137999850315814) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1302663) (lf 3408225) (lf 972885277557686294) (lf 1302663)) (node (lf 90673421238059478307602444) (lf 954848888546983964) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 663631) (lf 9150593966940080570422) (lf 663631) (lf 663631)) (node (lf 7315693613) (lf 138003205521430) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230218758660702340) (lf 83569997447179) (lf 7453232293481722200100) (lf 7822230218758660702340)) (node (lf 3557187621) (lf 1035913684658733084) (lf 3557187621) (lf 3557187621)) (node (lf 52232775721031) (lf 14362165334) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 1130512371275055172) (lf 2007253) (lf 2007253))) (node (node (lf 103914654638235) (lf 14228217940) (lf 8191291226307494019142) (lf 103914654638235)) (node (lf 1432179320012849198) (lf 126450951569448) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 104576584816600607743361050) (lf 1008922871206723668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3244351) (lf 7453250299084138692628) (lf 1368199)) (node (lf 56628003282983) (lf 810731502924365848) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712265) (lf 9150539922645040398388) (lf 1712265) (lf 1712265)) (node (lf 13134604253569890156580) (lf 1130511267736879112) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5436088337) (lf 3539307) (lf 6493992588950267789338) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 819740901202378780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 16643981370) (lf 62127843418129) (lf 62127843418129)) (node (lf 7181492303) (lf 1130496975696117792) (lf 7181492303) (lf 7181492303))) (node (node (lf 1677910025) (lf 112159514787880) (lf 8191147093527231856678) (lf 1677910025)) (node (lf 3691307031) (lf 918834384642424872) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 15033417824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 6272523563778688778248) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (node (lf 5570650179) (lf 7527091331768779194412) (lf 5570650179) (lf 5570650179)) (node (lf 14832804045) (lf 117654858448982) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 891789696731103244) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 7010501415318493364236) (lf 155659)) (node (lf 725166411895472272) (lf 1080981567373705302) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182403) (lf 918828889097732140) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 126450951569498) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 42334217805837) (lf 3342667) (lf 999887084514967574) (lf 42334217805837)) (node (lf 2751782921) (lf 9150503878454858579992) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 117659958689846) (lf 1679437) (lf 1679437)) (node (lf 1892581) (lf 1130514566540247052) (lf 1892581) (lf 1892581))) (node (node (lf 12013756563) (lf 3375485) (lf 7674755346455666966554) (lf 12013756563)) (node (lf 11745452199) (lf 7822338307344378200092) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 126452293746746) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1103486373450989606) (lf 974931) (lf 974931))) (node (node (lf 118757524668552) (lf 1008900880973791243) (lf 8191264189316566958122) (lf 118757524668552)) (node (lf 3557105689) (lf 16643981352) (lf 3557105689) (lf 3557105689)) (node (lf 136903762043093) (lf 9150539935839179931724) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056413) (lf 7969714090555602108424) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1335435) (lf 3309863) (lf 7969786150348663422988) (lf 1335435)) (node (lf 12013838499) (lf 126452897923174) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558850871362) (lf 1080958476085968940) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 123710025179297) (lf 126452293779558) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385035) (lf 3359063) (lf 891809487940616214) (lf 385035)) (node (lf 94569476931722) (lf 83571340165144) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 8265096208204882935862) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 137999044263958) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136283283) (lf 819738704125280280) (lf 7674701306558673305632) (lf 117110136283283)) (node (lf 131953275027600) (lf 85769021243420) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726248130400518164) (lf 14227816532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 1130507971886301232) (lf 2056403) (lf 2056403))) (node (node (lf 86871821664394) (lf 1008906381418037302) (lf 7969876249829001691198) (lf 86871821664394)) (node (lf 4094124077) (lf 1117010363385823272) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9150611993433217990732) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 7305703361494888349704) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630814725) (lf 3260721) (lf 936830091722407956) (lf 4630814725)) (node (lf 125906229436579) (lf 1080947480969150488) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712327) (lf 125356405981236) (lf 1712327) (lf 1712327)) (node (lf 7181475939) (lf 138002266234954) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695903) (lf 3539297) (lf 936859778536783894) (lf 1695903)) (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1035927976967716918) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1130494776270176282) (lf 16175177901) (lf 16175177901))) (node (node (lf 1252047977019793426) (lf 810733704162213916) (lf 7010555471708161441828) (lf 1252047977019793426)) (node (lf 3557072917) (lf 918828887084204072) (lf 3557072917) (lf 3557072917)) (node (lf 52232641470487) (lf 15033172058) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 1130517868967493702) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 1138778) (lf 8191327257303536304202) (lf 88521223348365)) (node (lf 105015575691422) (lf 131948912394280) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869909) (lf 8412724220483030745172) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188963496839159812) (lf 3547567) (lf 7969849205141493235732) (lf 1188963496839159812)) (node (lf 10847144907794660253730) (lf 954846689523875864) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 50032947060803) (lf 98963160776756) (lf 50032947060803) (lf 50032947060803)) (node (lf 9003074083391570215076) (lf 1130522262853320712) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 3309935) (lf 7231889373497756303386) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 85767947239452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298487312) (lf 112157300195386) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523669551) (lf 1130512368859136032) (lf 8523669551) (lf 8523669551))) (node (node (lf 2214797333) (lf 123154362794024) (lf 7969849215037097885734) (lf 2214797333)) (node (lf 65425170161703) (lf 475176) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101254) (lf 136354743648356) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1693419988264583256) (lf 666607513118081032) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 999903581619609754) (lf 1032203) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14161584323) (lf 11543199788) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1008923971389489238) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6051225687487578062860) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 7453232280287582666764) (lf 548883)) (node (lf 1008894837821472912) (lf 126452897726554) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369674949) (lf 963864884297777196) (lf 15369674949) (lf 15369674949)) (node (lf 53332690051153) (lf 136347495776346) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 81000834017453136398098442) (lf 3178833) (lf 855775192826560534) (lf 81000834017453136398098442)) (node (lf 3288670217) (lf 8486457120597125791768) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 126456051843126) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081637) (lf 1130488178797658132) (lf 16712081637) (lf 16712081637))) (node (node (lf 29139004497941) (lf 3473789) (lf 8191327230915257237530) (lf 29139004497941)) (node (lf 1450033) (lf 918820093004709916) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 131949851967546) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1130514568285077542) (lf 811059) (lf 811059))) (node (node (lf 32437539397651) (lf 98965375107124) (lf 7231979457584931782704) (lf 32437539397651)) (node (lf 34638710399019) (lf 112157300195368) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509721) (lf 9150548943038434689100) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105533) (lf 7453223270889304653832) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1597603) (lf 3244331) (lf 7453376395475658784780) (lf 1597603)) (node (lf 15235080355) (lf 136347495776267) (lf 15235080355) (lf 15235080355)) (node (lf 14430036163) (lf 1116987274044571692) (lf 14430036163) (lf 14430036163)) (node (lf 123709890896033) (lf 131949851967594) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187979) (lf 3359067) (lf 891817184522125334) (lf 1187979)) (node (lf 33538393350187) (lf 8855473066865280729112) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707800064226900869260) (lf 963870384271835190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194667) (lf 137999849668630) (lf 7584194667) (lf 7584194667))) (node (node (lf 117108257235077) (lf 10200743947) (lf 7674737335355692335136) (lf 117108257235077)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 14227947604) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 1130522265537675312) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 9328869434) (lf 7674737355146901635140) (lf 51129505521691)) (node (lf 4094009373) (lf 7114276904) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 1080976068272013388) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 7969849198544423469064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 7453178241490100633620) (lf 13221568645)) (node (lf 125906229436549) (lf 7822194189957278826520) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630345) (lf 136351522422836) (lf 1630345) (lf 1630345)) (node (lf 15369789603) (lf 137997836271624) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 3457381) (lf 999917870841004054) (lf 1140957193)) (node (lf 130303739125901) (lf 8264952078723155656732) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 14227767354) (lf 14027448519) (lf 14027448519)) (node (lf 7584178279) (lf 1130511268944838682) (lf 7584178279) (lf 7584178279))) (node (node (lf 1253401) (lf 954848891969896476) (lf 7969786163542802956324) (lf 1253401)) (node (lf 1098981675319574692) (lf 94565113888808) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65427317907479) (lf 16107044954) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800663) (lf 1130522267282505802) (lf 8523800663) (lf 8523800663))) (node (node (lf 6936696433977169445004) (lf 15301959780) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015575691422) (lf 136347898544168) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321741) (lf 1008922873220038740) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 7969660049559096819724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10268844169) (lf 3293509) (lf 7969930269934786052116) (lf 10268844169)) (node (lf 127005875298467) (lf 117657945423896) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 8855464075059188760628) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798663) (lf 666609718919331852) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026940553) (lf 3391859) (lf 7969759136447480545306) (lf 14026940553)) (node (lf 3288719399) (lf 85770363158556) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 116556688949306) (lf 15101206733) (lf 15101206733)) (node (lf 13503584173789402480686) (lf 1130525562998865952) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 5972893717) (lf 126452897726504) (lf 7010555475006696325162) (lf 5972893717)) (node (lf 104465887019174) (lf 7114014760) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526426882133) (lf 136354877866086) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 693629111150755848) (lf 1040507) (lf 1040507))) (node (node (lf 53328528777233) (lf 112159514902604) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 112161729380396) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701911) (lf 8855473100950141190230) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 7305604284502109274124) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 7305676342096147333132) (lf 1138821)) (node (lf 2885984291) (lf 131948912263179) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 94565114265644) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332555800657) (lf 1080987063388291168) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 6346382602072256233604) (lf 3293521) (lf 936839987327189014) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 963853889181499416) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 12214845494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549855972) (lf 1130496974890811412) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 7453250305681208459296) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 954848888949997596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369477) (lf 123158993305676) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056437) (lf 1130500274902138922) (lf 2056437) (lf 2056437))) (node (node (lf 10404224881745549475850) (lf 954862086109429812) (lf 7969876242132420296752) (lf 10404224881745549475850)) (node (lf 34638576115739) (lf 963886874261880872) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 1117004865827717196) (lf 15101272277) (lf 15101272277)) (node (lf 1941693) (lf 7010510420318724866056) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 7969903243938975268876) (lf 1409359877)) (node (lf 1351717) (lf 702645111867277336) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 12080070708) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397716005191888) (lf 137998105485324) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1695889) (lf 3490139) (lf 999903577189629974) (lf 1695889)) (node (lf 26941055082509) (lf 1080947481909264408) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 100062672404534) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 138001460477974) (lf 7584194661) (lf 7584194661))) (node (node (lf 117110136283269) (lf 954846689523597323) (lf 7969930276531855818784) (lf 117110136283269)) (node (lf 12282388643) (lf 1008892086894460956) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 14362034262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 1130514569895690302) (lf 958549) (lf 958549))) (node (node (lf 85837127663780156267462668) (lf 13690830859) (lf 8191327254005001420868) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 123152416636968) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 8412679184486756958292) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 666609712141336588) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7453223277486374420500) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8855211858086892765208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564237449) (lf 7896161325630509187124) (lf 14564237449) (lf 14564237449)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069))) (node (node (lf 2214731785) (lf 3391851) (lf 7453205266386399789082) (lf 2214731785)) (node (lf 103915728511117) (lf 7527091322972686172188) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 15301640250) (lf 14966972615) (lf 14966972615)) (node (lf 8523751527) (lf 1130522264061280282) (lf 8523751527) (lf 8523751527))) (node (node (lf 48929945346069) (lf 1105960) (lf 6494019617145101828134) (lf 48929945346069)) (node (lf 1098981675319459988) (lf 98962086723624) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610110881991) (lf 126458870415456) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 1138794) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 810742498040643628) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 116556689129556) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 738667307118805004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3260743) (lf 936833390257324054) (lf 221195)) (node (lf 1035927981061849222) (lf 126454038577176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 12214288438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007367) (lf 1130491476795719692) (lf 15504007367) (lf 15504007367))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7969786158045244817434) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 10469720092) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 7114276922) (lf 123709085556881) (lf 123709085556881)) (node (lf 7583965233) (lf 1130500274499485732) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972893705) (lf 131948911853579) (lf 7969786166841337839658) (lf 5972893705)) (node (lf 135252682399910) (lf 14227767336) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526426882073) (lf 1032298) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007677) (lf 936823494652641288) (lf 1007677) (lf 1007677))) (node (node (lf 1297089471455625232) (lf 116557561413716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 123156845821996) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913288357932668993614) (lf 9150666042126304673878) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3293463) (lf 8191048000041778364428) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 7674566187574735667212) (lf 155653)) (node (lf 123705863938201) (lf 1035945571099918422) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543875) (lf 136350985551916) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926440472734) (lf 1117015860944044122) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1400971) (lf 3244363) (lf 891800691847462934) (lf 1400971)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263389532298) (lf 100064014319670) (lf 113263389532298) (lf 113263389532298)) (node (lf 1108012517094375590) (lf 1130507969470382092) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 3506553) (lf 7453376403172240179226) (lf 10403094675)) (node (lf 11879702699) (lf 131951865233436) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1117018059967332410) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 1130525563267301412) (lf 974965) (lf 974965))) (node (node (lf 87971199090824) (lf 11543863340) (lf 7969885246033140170794) (lf 87971199090824)) (node (lf 3691323417) (lf 15435874344) (lf 3691323417) (lf 3691323417)) (node (lf 12691900407449987481624) (lf 8265096220299510841420) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 14020074998952721350716) (lf 7453178234893030866952) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1335431) (lf 3211559) (lf 7010555458514021908492) (lf 1335431)) (node (lf 6644129827) (lf 123152416636939) (lf 6644129827) (lf 6644129827)) (node (lf 56630687883331) (lf 9150611975841031946284) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944727638820388896) (lf 1117018059967381604) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 139275) (lf 3473749) (lf 936842186350477334) (lf 139275)) (node (lf 783720904639398026) (lf 1008889885857890328) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 918834386655871030) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 1130514567077117972) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117108257235091) (lf 702645114081869848) (lf 7969786161343779700768) (lf 117108257235091)) (node (lf 97318457409680) (lf 8855392004271011168284) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400632900) (lf 136353133035596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 1130517867088445482) (lf 2023635) (lf 2023635))) (node (node (lf 711654513434574986) (lf 12214919222) (lf 7969930285327948841008) (lf 711654513434574986)) (node (lf 94905178115550791936065562) (lf 116556688949288) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 1008918475173527628) (lf 16711950553) (lf 16711950553)) (node (lf 69826975096895) (lf 7453250292487068925960) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 720657306387398676) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 1008889885857480728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630405) (lf 117659824472116) (lf 1630405) (lf 1630405)) (node (lf 9445746396616225063072) (lf 138000118751274) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1433735) (lf 3440993) (lf 909835981346619414) (lf 1433735)) (node (lf 97318390292645) (lf 85767947091996) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1008906380545622070) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 138003608223766) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957683957892) (lf 83572212711448) (lf 7010528450110397169700) (lf 7822230220957683957892)) (node (lf 3557187605) (lf 85770363551772) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 131955757547606) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 1130514570298343492) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 14362402902) (lf 8191327255104513048646) (lf 86322065875085)) (node (lf 1432213954964701230) (lf 1080990361923141672) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 104576584825607806998102042) (lf 1080980466318393428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3277119) (lf 7969759133148945661972) (lf 1630343)) (node (lf 56628540153895) (lf 9150395792063801491480) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777801) (lf 8265105214304626065460) (lf 1777801) (lf 1777801)) (node (lf 107598678076771388835266596) (lf 1130512367248523272) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3162479) (lf 7453223280784909303834) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 10469457948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716473473078771788) (lf 1032250) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8523702351) (lf 1130500274231050272) (lf 8523702351) (lf 8523702351))) (node (node (lf 48929945346057) (lf 116557292929064) (lf 7231979452087373643814) (lf 48929945346057)) (node (lf 7986405399) (lf 100061598367784) (lf 7986405399) (lf 7986405399)) (node (lf 999917878962176198) (lf 126459138850916) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16577650871) (lf 6493884492663606050824) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095707) (lf 16643981323) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 8412535047308448284716) (lf 6644392003) (lf 6644392003)) (node (lf 14832803997) (lf 1117010363385856086) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 909804095509020684) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3490077) (lf 7453223273088327909388) (lf 286731)) (node (lf 8264866511433774596240) (lf 117656804900950) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14295867589) (lf 8855355984270085161004) (lf 14295867589) (lf 14295867589)) (node (lf 122609909481630) (lf 1080990361923141722) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 80999653353768227677749252) (lf 3375437) (lf 765702099425329174) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 918817895323631640) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 12214550582) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081639) (lf 1130517865075179532) (lf 16712081639) (lf 16712081639))) (node (node (lf 14161240211) (lf 3391869) (lf 7969903251635556663322) (lf 14161240211)) (node (lf 12819226795) (lf 918820091930968092) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 131948912394298) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 1130507971215212582) (lf 1007715) (lf 1007715))) (node (node (lf 118757994471560) (lf 1026915279751708683) (lf 7969930282029413957674) (lf 118757994471560)) (node (lf 8120606761) (lf 1032232) (lf 8120606761) (lf 8120606761)) (node (lf 119311441764505) (lf 954875279644983372) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056381) (lf 6125057697579801018376) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1597579) (lf 3326247) (lf 7453340366678639755276) (lf 1597579)) (node (lf 15235063971) (lf 126452293746699) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387742274) (lf 1116987273641803820) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 123710025113761) (lf 9150666050922397696102) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647179) (lf 3408215) (lf 936845484885409814) (lf 647179)) (node (lf 95668988559498) (lf 9150593950447406153752) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886822541) (lf 8412670160794827784246) (lf 130305886822541) (lf 130305886822541)) (node (lf 58830516477995) (lf 137999446966294) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 99516339658901) (lf 819738698689216523) (lf 7969849211738563002400) (lf 99516339658901)) (node (lf 131953275011216) (lf 1116978477548650524) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307530389) (lf 123159530176596) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 1130512369932877872) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 1105978) (lf 7674737351848366751806) (lf 1286173)) (node (lf 4094124061) (lf 117656200593448) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240088) (lf 1035940071595622476) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018081) (lf 7453277314084833198088) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 972858889278242836) (lf 9463472261)) (node (lf 99517413499013) (lf 1116976278524985368) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382921) (lf 126455917625396) (lf 14027382921) (lf 14027382921)) (node (lf 7181492323) (lf 138003608412254) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695919) (lf 3375461) (lf 972888576092618774) (lf 1695919)) (node (lf 95119232770189) (lf 9150359765465805717532) (lf 95119232770189) (lf 95119232770189)) (node (lf 647239) (lf 1035927978309894198) (lf 647239) (lf 647239)) (node (lf 15906676941) (lf 1130496975293464602) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044238889312274) (lf 819740903416971292) (lf 7231916400593078714404) (lf 10256777044238889312274)) (node (lf 93091568025196665124454420) (lf 94564040146984) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 15301640282) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1130522267014070342) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 15033491552) (lf 8191327260602071187536) (lf 103914654638221)) (node (lf 12819284142) (lf 136347495776296) (lf 12819284142) (lf 12819284142)) (node (lf 6241869901) (lf 8486511196778003169364) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188972292932182020) (lf 3178821) (lf 7969876226739257507860) (lf 1188972292932182020)) (node (lf 10847144912193109426215) (lf 83569997725720) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 58829040083011) (lf 8412724202890844700724) (lf 58829040083011) (lf 58829040083011)) (node (lf 1892455) (lf 1130525561388253192) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3342703) (lf 7305676349792728727578) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 85769020981276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078771728) (lf 1117004865827602490) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13503521123394619293742) (lf 1130514567882424352) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 48930482233365) (lf 125353386082344) (lf 8191210143922015158310) (lf 48930482233365)) (node (lf 65425170161687) (lf 6040272936) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951430) (lf 15301853284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018073) (lf 5682263782215928414216) (lf 17249018073) (lf 17249018073))) (node (node (lf 1318945) (lf 1138814) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 94564040261676) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 8855446079352376918102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6125012663782550487052) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 7969741114352389636108) (lf 548899)) (node (lf 1008894837687255184) (lf 126453166162010) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14295801989) (lf 9150548925446248644652) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 8456585306) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293082253) (lf 3211601) (lf 882796790993436694) (lf 95118293082253)) (node (lf 1400875) (lf 954846691000483864) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 12214681654) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974501) (lf 1130491477332590612) (lf 1974501) (lf 1974501))) (node (node (lf 46731190542357) (lf 3506557) (lf 6493992592248802672672) (lf 46731190542357)) (node (lf 62125695672361) (lf 8855355975473992138780) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 1130517866820010022) (lf 679987) (lf 679987))) (node (node (lf 50029725442067) (lf 12080701492) (lf 7305766433879904206896) (lf 50029725442067)) (node (lf 34638710399003) (lf 1080976068271767592) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 1008918473160212556) (lf 16711885015) (lf 16711885015)) (node (lf 2007277) (lf 7969732104954111623176) (lf 2007277) (lf 2007277)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7674737324360576057356) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 9329164394) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 819754092120686644) (lf 15503777987) (lf 15503777987)) (node (lf 123709622460577) (lf 136347898544234) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187975) (lf 3391835) (lf 909831583300042774) (lf 1187975)) (node (lf 26941055131661) (lf 9150620972045170425880) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1008906378532306998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742821) (lf 138000118136854) (lf 7315742821) (lf 7315742821))) (node (node (lf 117110136316053) (lf 10201686040) (lf 7969885240535582031904) (lf 117110136316053)) (node (lf 12282405043) (lf 1008892085552283676) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 131955623329876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056518695862450) (lf 1130525564072607792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944730714125) (lf 9329000506) (lf 7969903274725300846660) (lf 15944730714125)) (node (lf 12685058221) (lf 136347495645224) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 1117004865827848268) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 7969687075554907602964) (lf 10000375941)) (node (lf 1026919682631049378) (lf 7895981166252251250712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712325) (lf 12080627764) (lf 1712325) (lf 1712325)) (node (lf 15504007363) (lf 1130488177992351752) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 3506533) (lf 6051252716781923729434) (lf 2214731789)) (node (lf 103915728511141) (lf 8855247889082935050268) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 14362001466) (lf 14966989007) (lf 14966989007)) (node (lf 8523751531) (lf 1130512368456482842) (lf 8523751531) (lf 8523751531))) (node (node (lf 18143619768341) (lf 94560953106443) (lf 8191147092427720228900) (lf 18143619768341)) (node (lf 1098981675319574676) (lf 1080958476085461032) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151174) (lf 16643981402) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 1130525565817438282) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117288054694580748428) (lf 15436144742) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015575691422) (lf 98967589650476) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321693) (lf 1035944469642133588) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 8191020978444014092300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 684626317392527492) (lf 3162439) (lf 8191327227616722354196) (lf 684626317392527492)) (node (lf 127005875364007) (lf 10201284632) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 1080962874132480052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798631) (lf 1130484879725854732) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879587985) (lf 3424627) (lf 8191120065332397817882) (lf 11879587985)) (node (lf 4228259887) (lf 112160655638556) (lf 4228259887) (lf 4228259887)) (node (lf 16174948557) (lf 117656200593466) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1130494776941264932) (lf 1974385) (lf 1974385))) (node (node (lf 2214797321) (lf 126450682626059) (lf 7305703380186586021930) (lf 2214797321)) (node (lf 1107989974220161190) (lf 136347495383080) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 15436071014) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007723) (lf 720650709317632008) (lf 1007723) (lf 1007723))) (node (node (lf 1297054836503805968) (lf 1008918473160097803) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15235375299) (lf 116559775957036) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451415) (lf 9150621006130030886998) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 7453178237092054122508) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 7453250294686092181516) (lf 1204357)) (node (lf 2886000675) (lf 131950724382810) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1116987273641672748) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332555800609) (lf 123153758896224) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7526974222789667537028) (lf 3342673) (lf 972868784883023894) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 8265105198911463276568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 918834385582129206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 1130500273425743892) (lf 7315742795) (lf 7315742795))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 7674611234566125731872) (lf 83418980732527781374738436)) (node (lf 11216124826914795126800) (lf 8265096193911231774748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972369429) (lf 125358016593996) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251))) (node (node (lf 10404368996933625331722) (lf 963869285632622644) (lf 7674737344151785357360) (lf 10404368996933625331722)) (node (lf 34638576050203) (lf 1008922871206674472) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 112158642487372) (lf 123709622493337) (lf 123709622493337)) (node (lf 1810621) (lf 7453232278088559411208) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 8191264172823892541452) (lf 2483101701)) (node (lf 29140078370853) (lf 9150287705672744402968) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 954862082686664756) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 16845283350) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1302667) (lf 3539291) (lf 891820483057057814) (lf 1302667)) (node (lf 90673421238059478307651620) (lf 1116976278928293912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 1116992771199811638) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 138001997414422) (lf 7584194637) (lf 7584194637))) (node (node (lf 6641530511650192507012) (lf 954846693215076376) (lf 8191291205416773091360) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 9150611967044938924060) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 123159664394326) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958517) (lf 1130517868430622782) (lf 958517) (lf 958517))) (node (node (lf 85837127663781805736230924) (lf 13691347020) (lf 7674755370644922777670) (lf 85837127663781805736230924)) (node (lf 69823216705591) (lf 123153758814248) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961290) (lf 8486466160781729382484) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7010510426915794632724) (lf 13221666949)) (node (lf 1026919682631049348) (lf 774702707247513624) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613961) (lf 954862083089530932) (lf 1613961) (lf 1613961)) (node (lf 59930162520101) (lf 1130496974085505032) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 3288473609) (lf 3441003) (lf 7674566195271317061658) (lf 3288473609)) (node (lf 130304007577741) (lf 819740900128636956) (lf 130304007577741) (lf 130304007577741)) (node (lf 999913480378728646) (lf 15435874362) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523751503) (lf 1130525562596212762) (lf 8523751503) (lf 8523751503))) (node (node (lf 18143619768329) (lf 327691) (lf 7010555472807673069606) (lf 18143619768329)) (node (lf 1499191) (lf 1008905279020367912) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 15033253984) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 5682227753418909384712) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615890572) (lf 16107233392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 8855247897879028072492) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 9150666041026793046100) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 765688905285681164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 352267) (lf 3293511) (lf 972862187813158934) (lf 352267)) (node (lf 1035927981531652230) (lf 10201415704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 918834384642457654) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007335) (lf 1130493675819008012) (lf 15504007335) (lf 15504007335))) (node (node (lf 1204243) (lf 3375481) (lf 7969849208440028119066) (lf 1204243)) (node (lf 385067) (lf 123155772080156) (lf 385067) (lf 385067)) (node (lf 132505178579089) (lf 131948912263226) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177905) (lf 1130507971080994852) (lf 16175177905) (lf 16175177905))) (node (node (lf 88520954912905) (lf 9060728872) (lf 7969849217236121141290) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 14362001448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 136355548954736) (lf 66526963769429) (lf 66526963769429)) (node (lf 958525) (lf 972852292208476168) (lf 958525) (lf 958525))) (node (node (lf 88521357631641) (lf 116555346771979) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940561512599404548) (lf 125355869110316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12913288357382577635406) (lf 1080981566769725526) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326231) (lf 6051252709085342334988) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 7969714092754625363980) (lf 286725)) (node (lf 123705863938193) (lf 1035945568885194763) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 11543756844) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340830) (lf 123153758814298) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1663115) (lf 3260747) (lf 936836688792256534) (lf 1663115)) (node (lf 3288670247) (lf 8265060162915189489688) (lf 3288670247) (lf 3288670247)) (node (lf 112163810721930) (lf 112162400469046) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175128805) (lf 1130511268005314572) (lf 16175128805) (lf 16175128805))) (node (node (lf 12013707411) (lf 3187075) (lf 7674737332057157451802) (lf 12013707411)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 126450951569466) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 1130496976098770982) (lf 1007735) (lf 1007735))) (node (node (lf 972865490711117960) (lf 954857684640038923) (lf 7674755355251759988778) (lf 972865490711117960)) (node (lf 8120623145) (lf 868392) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509781) (lf 954875278302806092) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105595) (lf 7969687068957837836296) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3227943) (lf 7305703363693911605260) (lf 1597575)) (node (lf 11208532131) (lf 125351439925259) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1026915281496997932) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025212065) (lf 9150666049822886068324) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385041) (lf 3490133) (lf 855780690384781334) (lf 385041)) (node (lf 783720904639398026) (lf 83569997987864) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 918834387998048310) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181459531) (lf 1130517865612050452) (lf 7181459531) (lf 7181459531))) (node (node (lf 99516339626131) (lf 83565568262155) (lf 8191147090228696973344) (lf 99516339626131)) (node (lf 131953275027628) (lf 9150539909450900865052) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726248130400632852) (lf 13691240524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 1130522265135022122) (lf 2023603) (lf 2023603))) (node (node (lf 86871888846986) (lf 12214255627) (lf 8191291214212866113584) (lf 86871888846986)) (node (lf 1548349) (lf 1008923970718318632) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 1026932872340865100) (lf 15101272217) (lf 15101272217)) (node (lf 8523604031) (lf 7969759126551875895304) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 747678904554274836) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1035911484024356888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277897) (lf 12080332852) (lf 13356277897) (lf 13356277897)) (node (lf 1859683) (lf 138000521404464) (lf 1859683) (lf 1859683))) (node (node (lf 1695879) (lf 3490145) (lf 936857579513495574) (lf 1695879)) (node (lf 103915728511147) (lf 1008892084880736284) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1026920777712959542) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 1130491477735243802) (lf 16175177957) (lf 16175177957))) (node (node (lf 7822230220957885309060) (lf 774704900767711243) (lf 7453250307880231714852) (lf 7822230220957885309060)) (node (lf 4094074917) (lf 1080949680932519964) (lf 4094074917) (lf 4094074917)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1130525565414785092) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 14362001419) (lf 7969930299621600002122) (lf 103914386186389)) (node (lf 1432213954964668462) (lf 1117019159478976552) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1810525) (lf 1117009263874228308) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3309887) (lf 7010555462912068419604) (lf 1122313)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882010476680) (lf 963869283418030132) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13134604257418382180388) (lf 1130514566271811592) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9731940489) (lf 3211631) (lf 7010510430214329516058) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 918820090991296540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292496) (lf 112156226453562) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523702319) (lf 1130507970812559392) (lf 8523702319) (lf 8523702319))) (node (node (lf 5972893719) (lf 116557561364520) (lf 7305766428382346068006) (lf 5972893719)) (node (lf 34638307680279) (lf 1008906378532012072) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621101266) (lf 15301689444) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2039929) (lf 7453115184498247565320) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 16644137080) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 819749697295401004) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 117656200626262) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 936825693675896844) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 7969732107153134878732) (lf 548875)) (node (lf 1008894837821505688) (lf 117656200593419) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369609413) (lf 9150539918246993887276) (lf 15369609413) (lf 15369609413)) (node (lf 1843297) (lf 126452293746778) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3457357) (lf 792723697592205334) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 7896161310237346398232) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140427) (lf 123157516910646) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974503) (lf 1130525561656688652) (lf 1974503) (lf 1974503))) (node (node (lf 945853788618653843) (lf 3416479) (lf 7969930273233320935450) (lf 945853788618653843)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 136347495776314) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 1130511269750145062) (lf 1007699) (lf 1007699))) (node (node (lf 972865490711117960) (lf 94565113888779) (lf 8191291210914331230250) (lf 972865490711117960)) (node (lf 8120606745) (lf 954875276826345512) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 963882477557563468) (lf 15101272279) (lf 15101272279)) (node (lf 2105581) (lf 6272631650169745866760) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335443) (lf 3162411) (lf 7969849200743446724620) (lf 1335443)) (node (lf 11476983971) (lf 131948912394251) (lf 11476983971) (lf 11476983971)) (node (lf 1468229559387799623) (lf 9150666019036560490540) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 141302345490593) (lf 1117019159881777254) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 647215) (lf 3490135) (lf 972874282441244694) (lf 647215)) (node (lf 1417261) (lf 1008889887871205400) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8855392018564662329398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288167125515646877738) (lf 137999715434518) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117108525703317) (lf 83572212318232) (lf 7453367399271520305184) (lf 117108525703317)) (node (lf 1466419) (lf 85770363420700) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 125358553464916) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 1130514568956166192) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 475147) (lf 7969885257028256448574) (lf 18143888236565)) (node (lf 4094074925) (lf 123151745499176) (lf 4094074925) (lf 4094074925)) (node (lf 52233044189259) (lf 9150621000632472748108) (lf 52233044189259) (lf 52233044189259)) (node (lf 17248952545) (lf 7969786148149640167432) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 6051225691885624573972) (lf 10000343173)) (node (lf 125906229502117) (lf 83571339755544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777863) (lf 12080463924) (lf 1777863) (lf 1777863)) (node (lf 15504023779) (lf 1130480481410842632) (lf 15504023779) (lf 15504023779))) (node (node (lf 7600842271574581133446) (lf 3391845) (lf 972891874627551254) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 98966515908636) (lf 130303739125925) (lf 130303739125925)) (node (lf 778319) (lf 1080963974583681078) (lf 778319) (lf 778319)) (node (lf 15906676909) (lf 1130500273828397082) (lf 15906676909) (lf 15906676909))) (node (node (lf 1252047979033067543) (lf 10469212171) (lf 7453277329477995986980) (lf 1252047979033067543)) (node (lf 99517816152213) (lf 1008900880973791272) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 15435874394) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 1130525565549002822) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 15033171979) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819284126) (lf 8456585256) (lf 12819284126) (lf 12819284126)) (node (lf 6241869853) (lf 8855446078252865290324) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469110281) (lf 3195205) (lf 7674755343157132083220) (lf 1188972293469110281)) (node (lf 10847144912193109418018) (lf 112160387203096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979623499) (lf 1008905279691817012) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913024071) (lf 666609718516678668) (lf 6913024071) (lf 6913024071))) (node (node (lf 10805715081) (lf 3482023) (lf 7453250302382673575962) (lf 10805715081)) (node (lf 1433647) (lf 1080949679992553500) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 112158642372666) (lf 14027448525) (lf 14027448525)) (node (lf 13503584177088205799470) (lf 1130517866417356832) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 1677893641) (lf 125351036780555) (lf 8191246172719034187814) (lf 1677893641)) (node (lf 105015642841255) (lf 123151745237032) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 15435907174) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 5903624711100845686792) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 18143888220177) (lf 954875276826345483) (lf 18143888220177) (lf 18143888220177)) (node (lf 13624729795) (lf 1116987273641410604) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 9150593984532266614870) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 6272586616372495335436) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9518817198302440800260) (lf 3277089) (lf 7010528436916257636364) (lf 9518817198302440800260)) (node (lf 1335331) (lf 7114276875) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 963864886713696300) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018337) (lf 131949851967578) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835717) (lf 3244369) (lf 891803990382395414) (lf 112711552835717)) (node (lf 32438747504683) (lf 9150539907251877609496) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 131953610063926) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040037) (lf 1130493676355878932) (lf 2040037) (lf 2040037))) (node (node (lf 46732801155093) (lf 3539325) (lf 7453223284083444187168) (lf 46732801155093)) (node (lf 62125695639569) (lf 9150503880653881835548) (lf 62125695639569) (lf 62125695639569)) (node (lf 963886882651390098) (lf 117661435084876) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 111830139851395718072385586) (lf 1130522264866586662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738724379) (lf 12080021515) (lf 7674701315354766327856) (lf 50031738724379)) (node (lf 33539064422427) (lf 1117004865827602472) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 1035940071327088716) (lf 14564384921) (lf 14564384921)) (node (lf 2007229) (lf 6272640657369000624136) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1089541) (lf 3309867) (lf 7969885229540465754124) (lf 1089541)) (node (lf 15235113123) (lf 702645108646051864) (lf 15235113123) (lf 15235113123)) (node (lf 14430101703) (lf 100067638165556) (lf 14430101703) (lf 14430101703)) (node (lf 141302345441441) (lf 1117024657439916144) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1302673) (lf 3440987) (lf 936853181466918934) (lf 1302673)) (node (lf 59926672416811) (lf 1080947480969691160) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 1026920777310224438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 138000520839190) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 918817896196046872) (lf 7674755349754201849888) (lf 99516339626117)) (node (lf 12148170915) (lf 8855446047466539712540) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 136353669906516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991349) (lf 1130511271360757822) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 9060728890) (lf 7969930296323065118788) (lf 18143888187405)) (node (lf 12685058205) (lf 8456454184) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 963886874530332756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 7969930263337716285448) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 6051252713483388846100) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8264916047727113371672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027366537) (lf 8412634130898297126964) (lf 14027366537) (lf 14027366537)) (node (lf 15504007331) (lf 1130491476527284232) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 3408231) (lf 6493974574551758274586) (lf 3288473613)) (node (lf 97318390243469) (lf 9150395794262824747036) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 737338) (lf 13893198023) (lf 13893198023)) (node (lf 7584178255) (lf 1130514567479771162) (lf 7584178255) (lf 7584178255))) (node (node (lf 13745439023113) (lf 94567328481320) (lf 7969849213937586257956) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 94566456066088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151126) (lf 1032282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1130522267685158992) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414157133615939732) (lf 15435874315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 810742496966901804) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 9150621005030519259220) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 693631310174011404) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3211591) (lf 792718200033984534) (lf 1138699)) (node (lf 819750800901554310) (lf 123155503644696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1116991671688314932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 137998104707084) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027071633) (lf 3473779) (lf 7305703371390492999706) (lf 14027071633)) (node (lf 401455) (lf 116558702215196) (lf 401455) (lf 401455)) (node (lf 14027432081) (lf 125351037190202) (lf 14027432081) (lf 14027432081)) (node (lf 7584194641) (lf 1130496975964553252) (lf 7584194641) (lf 7584194641))) (node (node (lf 48930482233353) (lf 9329000488) (lf 7453277332776530870314) (lf 48930482233353)) (node (lf 135252682399922) (lf 8456192040) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526963769431) (lf 16107044970) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 747672307484508168) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 1080976070084001868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 117659287601196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451407) (lf 1035945570495938646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 7674611223571009454092) (lf 1335429)) (node (lf 3422871587) (lf 9060728922) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 8412724198492798189612) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332287299617) (lf 9150666047623862812768) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 999890383049900054) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 8486466127796380549144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 1130507970007253012) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840616371656237060) (lf 3441023) (lf 7969759139746015428640) (lf 83418980840616371656237060)) (node (lf 11216124826914795094032) (lf 8412670146501176623132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 46734814781461) (lf 126457528238156) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219))) (node (node (lf 10404369013426366930954) (lf 98965375369268) (lf 7969885249331675054128) (lf 10404369013426366930954)) (node (lf 32439015923739) (lf 116555346772008) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 8486511192379956658252) (lf 16711885013) (lf 16711885013)) (node (lf 9445858999802391134396) (lf 7969741112153366380552) (lf 9445858999802391134396) (lf 9445858999802391134396)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7969930265536739541004) (lf 4630585349)) (node (lf 55528357437477) (lf 10200875032) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 98962086772788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005191840) (lf 137999447662624) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1433739) (lf 3277151) (lf 909834881834975254) (lf 1433739)) (node (lf 90673421238059478307651596) (lf 10469310492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 100064014581814) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 138002265882646) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822122132367603810436) (lf 1008889888743620632) (lf 8191327234213792120864) (lf 7822122132367603810436)) (node (lf 1482805) (lf 1035913683316555804) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 125358687682646) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 1130522266477199422) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397525) (lf 14228185172) (lf 8191264204709729747014) (lf 88521223397525)) (node (lf 69823216705583) (lf 125351439925288) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961242) (lf 8855401042256591503444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 5903624713299868942348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 7453232284685629177876) (lf 13221798021)) (node (lf 1368103) (lf 810731499703140376) (lf 1368103) (lf 1368103)) (node (lf 1777873) (lf 8265096207105371308084) (lf 1777873) (lf 1777873)) (node (lf 13134604257418382426180) (lf 1130500272620437512) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 5435957257) (lf 3457387) (lf 7969714100451206758426) (lf 5435957257)) (node (lf 103915460010125) (lf 8412535038512355262492) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 868410) (lf 1712209) (lf 1712209)) (node (lf 8523751471) (lf 1130493677161185312) (lf 8523751471) (lf 8523751471))) (node (node (lf 2214797335) (lf 1138728) (lf 7453277330577507614758) (lf 2214797335)) (node (lf 4228309031) (lf 100059450884136) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 131956428636256) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130743) (lf 5903588682303826657288) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829787) (lf 16107044875) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 810742499382820908) (lf 5570617411) (lf 5570617411)) (node (lf 15101305037) (lf 1117009264277127252) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 792710503452557324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 614411) (lf 3342663) (lf 747685501624123414) (lf 614411)) (node (lf 8486322024707295297670) (lf 131951596797976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263389532354) (lf 100061598400566) (lf 113263389532354) (lf 113263389532354)) (node (lf 16577781927) (lf 1130494775330652172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3408249) (lf 7305793443383040573466) (lf 1543675923)) (node (lf 4228243495) (lf 125354795368476) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 8456454202) (lf 16175079633) (lf 16175079633)) (node (lf 17248952497) (lf 1130512369127571492) (lf 17248952497) (lf 17248952497))) (node (node (lf 119307817394325) (lf 810742500255236140) (lf 7305793452179133595690) (lf 119307817394325)) (node (lf 3691421737) (lf 737320) (lf 3691421737) (lf 3691421737)) (node (lf 53332287332377) (lf 16107159664) (lf 53332287332377) (lf 53332287332377)) (node (lf 893021) (lf 999873890375352328) (lf 893021) (lf 893021))) (node (node (lf 123705863954589) (lf 1080980466318344203) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 126455380754476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162959) (lf 1117010363788755030) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 6272613637970259607564) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 6272631652368769122316) (lf 548869)) (node (lf 123705863905425) (lf 117654858416139) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 8412634126500250615852) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269275294) (lf 1117018059967332442) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1155085) (lf 3293515) (lf 972865486348091414) (lf 1155085)) (node (lf 26940786663433) (lf 918817893981454360) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263322349706) (lf 116560447045686) (lf 113263322349706) (lf 113263322349706)) (node (lf 16711999717) (lf 1130512367516958732) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161191059) (lf 3219847) (lf 7969885237237047148570) (lf 14161191059)) (node (lf 12819243183) (lf 10470015004) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1080990361923141690) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1130500274633703462) (lf 974947) (lf 974947))) (node (node (lf 118757994471572) (lf 94564040146955) (lf 7969903260431649685546) (lf 118757994471572)) (node (lf 8120623129) (lf 16107044904) (lf 8120623129) (lf 8120623129)) (node (lf 14564384981) (lf 8855392030659290234956) (lf 14564384981) (lf 14564384981)) (node (lf 2056429) (lf 7674566185375712411656) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204363) (lf 3260711) (lf 7453277316283856453644) (lf 1204363)) (node (lf 11476967587) (lf 1080989262411497483) (lf 11476967587) (lf 11476967587)) (node (lf 1468220762757849154) (lf 8855473077860397006892) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 123710025179345) (lf 1117019159479009382) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647185) (lf 3539285) (lf 882802288551657494) (lf 647185)) (node (lf 95669055742090) (lf 1116976278525394968) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 954863182601158710) (lf 114912724033677) (lf 114912724033677)) (node (lf 7181459499) (lf 1130525562193559572) (lf 7181459499) (lf 7181459499))) (node (node (lf 117108525670547) (lf 810731504870522904) (lf 7305766425083811184672) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 954848891365916700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 117661971955796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 85772310036618) (lf 963870384875814966) (lf 8191327243009885143088) (lf 85772310036618)) (node (lf 4094124085) (lf 1080981565829988392) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930329) (lf 8855464088253328293964) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902398014) (lf 7010555456314998652936) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 792714901499068436) (lf 4630683653)) (node (lf 99517413499043) (lf 83569997578264) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335815) (lf 123157382692916) (lf 14564335815) (lf 14564335815)) (node (lf 6913040483) (lf 138001460928574) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433759) (lf 3514795) (lf 972886377069330454) (lf 1433759)) (node (lf 97318390292621) (lf 1116978477548240924) (lf 97318390292621) (lf 97318390292621)) (node (lf 647243) (lf 9150611981338590085174) (lf 647243) (lf 647243)) (node (lf 16175177933) (lf 1130493676758532122) (lf 16175177933) (lf 16175177933))) (node (node (lf 1252030384833749010) (lf 810733703893778460) (lf 7969759141945038684196) (lf 1252030384833749010)) (node (lf 4094074901) (lf 11543085096) (lf 4094074901) (lf 4094074901)) (node (lf 52232641470535) (lf 14362329174) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523817079) (lf 1130514570432561222) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572230797) (lf 737291) (lf 8191291228506517274698) (lf 121506572230797)) (node (lf 11732696719070832541742) (lf 126452293746728) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510321755) (lf 116556688998484) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098951421956) (lf 3350935) (lf 7969786154746709934100) (lf 9740061028098951421956)) (node (lf 10846928735012546469922) (lf 10201022488) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663051) (lf 1008905279020679220) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1130517864806744072) (lf 15369543845) (lf 15369543845))) (node (node (lf 10805715085) (lf 3285391) (lf 7453232287984164061210) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 954848888547131420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540220432) (lf 1035940071326974010) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523669583) (lf 1130511269347491872) (lf 8523669583) (lf 8523669583))) (node (node (lf 18143619751945) (lf 117656804573224) (lf 7453340380972290916390) (lf 18143619751945)) (node (lf 34638307581975) (lf 100064014286888) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 131956697071716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147481) (lf 7969624018563054534664) (lf 8121147481) (lf 8121147481))) (node (node (lf 14966841503) (lf 1106046) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 819749698637578284) (lf 13624713411) (lf 13624713411)) (node (lf 1008927826794610844) (lf 8412724221582542372950) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326223) (lf 972854491231731724) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 7231871351402665394188) (lf 286739)) (node (lf 1008894837821505680) (lf 123151745499147) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758931077) (lf 954857687458938924) (lf 13758931077) (lf 13758931077)) (node (lf 53332690051161) (lf 131948912394330) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 792724797103849494) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 8265096191712208519192) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162635) (lf 125356540198966) (lf 59928820162635) (lf 59928820162635)) (node (lf 2040039) (lf 137998641578004) (lf 2040039) (lf 2040039))) (node (node (lf 1220629) (lf 3441021) (lf 8191291202118238208026) (lf 1220629)) (node (lf 855780697969082534) (lf 8412634117704157593628) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916691) (lf 8456585274) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 1130512369261789222) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1080958476085461003) (lf 8191327239711350259754) (lf 1269787)) (node (lf 8120508441) (lf 1026932871938015272) (lf 8120508441) (lf 8120508441)) (node (lf 136904298930391) (lf 8855401037858544992332) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105565) (lf 6493992579054663139336) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597587) (lf 3195179) (lf 7453367388276404027404) (lf 1597587)) (node (lf 12013854883) (lf 131950724382826) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511682) (lf 1080958477025542188) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 123709890961569) (lf 1117024657037197418) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1216014783430656010) (lf 3342681) (lf 999895880608120854) (lf 1216014783430656010)) (node (lf 26941055131685) (lf 1026904285038542872) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 954863185017077814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 134701314785302) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 10201653272) (lf 7674728328156437577760) (lf 99516071190661)) (node (lf 3959857203) (lf 8412724189696705167388) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237781) (lf 126458065109076) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 1130517867491098672) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1138746) (lf 7969903271426765963326) (lf 18143888236557)) (node (lf 4094074909) (lf 126450683035688) (lf 4094074909) (lf 4094074909)) (node (lf 52233044189211) (lf 1035940072937799756) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303889133792) (lf 8191147077034557440008) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 6272586620770541846548) (lf 11074084997)) (node (lf 125905692565637) (lf 94568200896536) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 131953475846196) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 1130484879457419272) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 3424613) (lf 999913472794427414) (lf 1187857)) (node (lf 103915460059277) (lf 810733700873879580) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 13690830906) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 1130507970409906202) (lf 15906480301) (lf 15906480301))) (node (node (lf 1252047979033059346) (lf 10470121500) (lf 7674638258362913259556) (lf 1252047979033059346)) (node (lf 103915996881045) (lf 1035922479140667432) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 868442) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 1130517869235929162) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914386137229) (lf 15301640203) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819218590) (lf 131949851967528) (lf 12819218590) (lf 12819218590)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10268778629) (lf 3227973) (lf 7969903248337021779988) (lf 10268778629)) (node (lf 100617059360931) (lf 116558433779736) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979639883) (lf 1026919678201331764) (lf 58829979639883) (lf 58829979639883)) (node (lf 6913024039) (lf 1103463281961631756) (lf 6913024039) (lf 6913024039))) (node (node (lf 11879456905) (lf 3359091) (lf 7674611231267590848538) (lf 11879456905)) (node (lf 3288719403) (lf 1116978477548388380) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1117009263874179130) (lf 15101206735) (lf 15101206735)) (node (lf 13503584177087937364014) (lf 1130522264463933472) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 48929945329673) (lf 125353654517800) (lf 8191327237512327004198) (lf 48929945329673)) (node (lf 135802505322663) (lf 126450682773544) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 131956831289446) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 7969660047360073564168) (lf 2056315) (lf 2056315))) (node (node (lf 53328528777241) (lf 954875280517398604) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 94566456180780) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 1035945569153761366) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326229) (lf 7010456379322219577356) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3293473) (lf 7231889365801174908940) (lf 1106053)) (node (lf 2617548835) (lf 9329000538) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1035922479141044268) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 136347898544218) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552966797) (lf 3260753) (lf 909818389160312854) (lf 112711552966797)) (node (lf 58827026571307) (lf 954846692342661144) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388872717) (lf 136351656640566) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040049) (lf 1130494775867523092) (lf 2040049) (lf 2040049))) (node (node (lf 46732801187861) (lf 3359103) (lf 7453232291282698944544) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 918820094346887196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 13690945612) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 1130525563401519142) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707987) (lf 12080734260) (lf 7969849220534656024624) (lf 50031738707987)) (node (lf 34638576115755) (lf 112158642372648) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043033) (lf 1080976068271882316) (lf 136903762043033) (lf 136903762043033)) (node (lf 1941725) (lf 6494001586253917896712) (lf 1941725) (lf 1941725)))) (node (node (node (lf 872488965) (lf 3326251) (lf 7674755338759085572108) (lf 872488965)) (node (lf 8338730055520019054755) (lf 85772107743256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 819754094268170292) (lf 15503843527) (lf 15503843527)) (node (lf 141302345375905) (lf 137997837049864) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1433745) (lf 3473755) (lf 972881979022753814) (lf 1433745)) (node (lf 24741897609229) (lf 83571340296216) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1035927976699183158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 134702925594646) (lf 7315742765) (lf 7315742765))) (node (node (lf 117110136348821) (lf 954846692946640920) (lf 7969903254934091546656) (lf 117110136348821)) (node (lf 12148170899) (lf 9150593952646429409308) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 14228111444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958565) (lf 1130512370872401982) (lf 958565) (lf 958565))) (node (node (lf 85837127663781805736280084) (lf 9329164346) (lf 8191291225207982391364) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 1026943867054456872) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 8265105231896812109908) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8191327221019652587528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7969714097152671875092) (lf 13221601413)) (node (lf 1026919682161262724) (lf 774702705905336344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1777861) (lf 8855355988668131672116) (lf 1777861) (lf 1777861)) (node (lf 1035953273856082082) (lf 1130493675550572552) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 5435957261) (lf 3359083) (lf 7305631313796454940698) (lf 5435957261)) (node (lf 130304007577765) (lf 100066027552796) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 15033172026) (lf 14966972619) (lf 14966972619)) (node (lf 7584178223) (lf 1130517866014703642) (lf 7584178223) (lf 7584178223))) (node (node (lf 1677910037) (lf 98965375057960) (lf 7969930278730879074340) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 12080021544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 125359358771296) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1130525566220091472) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939724) (lf 868363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 8264952087519248678956) (lf 4765294659) (lf 4765294659)) (node (lf 6241820701) (lf 1117009263874359380) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 720652908340887564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3227975) (lf 855768595756695574) (lf 106507)) (node (lf 1035923583015338118) (lf 125354526933016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 98964503085108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400238163494748198) (lf 1130488178260787212) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14027202705) (lf 3539315) (lf 7674638252865355120666) (lf 14027202705)) (node (lf 3154468903) (lf 117658213859356) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 126450683035706) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194609) (lf 792723702625468452) (lf 7584194609) (lf 7584194609))) (node (node (lf 5972959257) (lf 131950455947304) (lf 7674638261661448142890) (lf 5972959257)) (node (lf 135252212596902) (lf 13690830888) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287348761) (lf 16643981418) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 792708304429301768) (lf 1007675) (lf 1007675))) (node (node (lf 1297089471455658000) (lf 116554273030155) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1613893) (lf 11543461932) (lf 1613893) (lf 1613893)) (node (lf 12913288357932669026382) (lf 117656200757334) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277079) (lf 7969687071156861091852) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7969759128750899150860) (lf 1597573)) (node (lf 6644097059) (lf 9329164378) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 1026915280154820652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 1117015861346893920) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 792726996127137814) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 9150548914451132366872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 8412634131997808754742) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930565173323) (lf 1130511268542185492) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 86321931657363) (lf 3506559) (lf 7231916398394055458848) (lf 86321931657363)) (node (lf 132503030849709) (lf 8486457122796149047324) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 13691076684) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 1130512369530224682) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426299748362) (lf 1008905281906409524) (lf 8191246178216592326704) (lf 10404369013426299748362)) (node (lf 94905178124558541550665770) (lf 1080980466318344232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 1008918473831350348) (lf 14564368537) (lf 14564368537)) (node (lf 8523800671) (lf 8191102041038283653128) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1409392645) (lf 3506477) (lf 8191291194421656813580) (lf 1409392645)) (node (lf 55528894308389) (lf 954846689523728408) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027382981) (lf 112162266251316) (lf 14027382981) (lf 14027382981)) (node (lf 9445746397716005126304) (lf 137999716098084) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695883) (lf 3318163) (lf 936856480001851414) (lf 1695883)) (node (lf 90673421238057828838834188) (lf 918820090991149084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 8412724203990356328502) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 138002668584982) (lf 7315693645) (lf 7315693645))) (node (node (lf 7822230220957885309074) (lf 1026904287253135384) (lf 6494001601647080685604) (lf 7822230220957885309074)) (node (lf 4094074931) (lf 8855473069064303984668) (lf 4094074931) (lf 4094074931)) (node (lf 48934106587207) (lf 126458199326806) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397517) (lf 14227767307) (lf 7969930297422576746566) (lf 88521223397517)) (node (lf 69823216672815) (lf 1080989262411497512) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357895706) (lf 9150548947436481200212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3522875) (lf 7969741118750436147220) (lf 1122439)) (node (lf 30239321546787) (lf 98966247473176) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335753) (lf 8855392017465150701620) (lf 14564335753) (lf 14564335753)) (node (lf 13134604257418382426148) (lf 1130507969201946632) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 3288604689) (lf 3506539) (lf 6272631660065350516762) (lf 3288604689)) (node (lf 130303739076749) (lf 8486322014807327686684) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 16107044922) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523702375) (lf 1130494776672829472) (lf 8523702375) (lf 8523702375))) (node (node (lf 48930482233367) (lf 112159246352424) (lf 7969786164642314584102) (lf 48930482233367)) (node (lf 4228309015) (lf 12214255656) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 136354475212896) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 6051162634893771505672) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819112095) (lf 16107266160) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 100067101294636) (lf 6644359235) (lf 6644359235)) (node (lf 15101304989) (lf 1035945568885227606) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 882782497342144524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155211) (lf 3162443) (lf 765699900402040854) (lf 1155211)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (node (lf 927853687049044106) (lf 1035927976698921014) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15503777959) (lf 1130496974353940492) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 3424633) (lf 7453367395972985421850) (lf 1812111379)) (node (lf 385063) (lf 126454307012636) (lf 385063) (lf 385063)) (node (lf 15101206673) (lf 123153758814266) (lf 15101206673) (lf 15101206673)) (node (lf 16174948529) (lf 1130514568150859812) (lf 16174948529) (lf 16174948529))) (node (node (lf 119307280490633) (lf 94567328596012) (lf 7453367404769078444074) (lf 119307280490633)) (node (lf 3691421721) (lf 15033172008) (lf 3691421721) (lf 3691421721)) (node (lf 66526426865689) (lf 16644030584) (lf 66526426865689) (lf 66526426865689)) (node (lf 892989) (lf 5903651732698609958920) (lf 892989) (lf 892989))) (node (node (lf 123705863954585) (lf 1080980468130512980) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 11543593004) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 1035951066443415642) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7231844329804901122060) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p42031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43f080af01b2038472e84611e5d4b162a78de0a5830bd44168e67257f02bc37c92ad8fca309618d884b8f7e212a5eec2911ca12f6e003842897b31aa475e4b6f80f201ec765482d81c6036c733411f861a047c1e7429780fe072492d4295920a1fc208fc2970f161e1c186807f257a0b8c03087890e561ca43938719016a079c0f181df16de01ec17d92ad105a09dc1a892bf009601cc04e809902a206ac0ea811f00660ffc219866907ea127c34692c117b20abc14a8ee301c23cba5eccc25047e2f745ec86d317b50a561578ee31d6a3ccc2668294984b307c61286d318414b061458ecca55b3be47568ec71dba3c0c06f84cd251a0574944528d80fe06ac0d6809900a63a52416c30d00fe4af45b782fb00f6077c0f181e7016a1e2c3c382e3105a3b8c7668eb51e6613349438e5d0096027404c81ab02ba4a240708f2f093e3cb435485b717614a1e01d80d902b6497603380af249349743e2482d861a01fc95e8b6f0432077c0f181e701921e2c3c382e3055e20b403f80df01c6306477692751dd520b617d807b2492210c3d887dd105a0a7460286e3015d492617d831696df077c0f181e71e323b2c7598f271dc20bd403c8101099a037c05787e10f721fd495683ca852f1e2c3c3830d00fe4af4171801d005a00c49428b6f251e02d406481e703be027404c8487091206ac924802d250a01ec17d928d250e0a2c7668f331e5a040426685b70d5211dc14b819a98330bec03d84c70d52306414e882f0f6a1f7c05780df1d8a16dc77852879df23b1c76e8f031dfe040406f9286a57f0a2c1478e5ca51b3ad41458eaca4934afc7594b6f8f161e1c186807f257a0b8c1e58271169e4a345b78eb32586492496052c3816a0f3a960c07f0062121c0169285061a4af400e8061013203340d581e703be4afa946c01d00fe1e1c3c28bc1179a1b645e4870101d64a325b7c29916ea1b7c5b74b4f96a22d5436f8b4ea57f3b8478c8ecb1e4e3c8406f82f500f20404943c4cd0b6e4a1a95ec22d05554aee335842ea573078c1e752b786160f3a95ac1df25670ddc1e952b185e202bc3f087b9079620941ad8266a55f0d6c1e552ad86b605740a3527ba4f62082955c1bf25154aa63448256a54f241441052a580be01ca951c7fd25431e2c3c382e705d6020c185929ca49f02d4927529f85d64a7611382aaa53724144395299897a02bc3ee87e10f621ee4448887709ca17ac2135297920e1f7a943c19b0ffe22163da87df015d200e0ef87fd860e0f3a14bc80311ce221214ac10100f64a1c0578295052e343c0cc8cf90ffa17bc3d8880f03e94a1e0809286a52b01ec17780df252949c693887e4a52b07cc949c0af25234974407528f861a0f3a946c4f301394a2e04081a4a4b31cac38f806106ee4962944c101015e4a1e3ee87df0fc21ec43da87b9101e1ffc3fa81f5033617ac0a4528583c64932941c7f72503239c413527f828e019c93ec7f124f724143e2527983e6046440889070fd50f361e683caa4ef2464477425b8106096a93ac49f090548260429208a4e71fe410d927184ce49be3df8828a4db032c1e7526ba43e15aa934c30d06ed236648688d8a4cf20a405787bf0fc9096e18582a684a7094c00e825aa4cb086c1335263862e4986057925f9086497648287dca4b7014c04c52598182030c1e95257816a02dc1e9525580c20c34929c22504e94946030830d044a09da927c0b7079d493604081a8a497136430543cd8e561c7c1bb43cb879a031c1e5524981920f3a923c7410816178429945898e8216243b65245845e08c439952438b3a1db23e1c7c3120549062e981ef0c4148fe0ca81b6a47b1d1c906484f921a213a91dc3b5025648e63a1833306a548de0f383cf0196182291ac05504a948ce3a987a68403080409681d4a4631d04285858b0bc604b429a520d8ee21e9a428c783241a2142917c73d0ed923ce479871490132024450c901114148b61a9805904a948ae45c88c710b922c648c88b0a45303cc19148a9923222a2913c90110a14896016802f0cad0a8e18582a2a4470c2415248ff8c3e230e47f89011185488602f80ef00e511fe1f6847ea43f021426a83ed090d487618c8821120a210a90dc8792433239c3fb521783c2181a90ac0bf018a00ca909c6b924231cdc332920f8f06233c906c901121d08a6114822b0e65482e0428e6b2413135c24352078eb61802902c1070a29480e2ee84b2a403134c8ffc1e10c0547f62ee84b6842702cc060820e841b084c05a820ca3f70ca48fcc0c7041d47de48288908ad30484123803288ff021426a847e8ac715a439185628c6f1e143c486428c6318dc318879ca3eb39942db8e6a8c0b10fc2b1449d810a0f9c24e46018c0a032430051f383c218ac2698606893b1274267847ea3e309441248032a3df17941db879ca3db172c3ba846d0d6a47ae2dd8783116247a648c8908a3cf23f4466c90d119947963c1883d11da24428f1c7290e361b3c8f0c5dd0f39477e398872303c60dd22fac7750bea131c2e151dd8b8e16f28edc4ef09fe03328ecc8fb1bd7246448b41a38216068a6decdbd1b9a15c46f54dbd8aea15ec6de51d796060eac66f51d5876230028e9c50d0a1e00ca36bc6d50dae02ba8e8c5c70eea17ac28485baa39f473c1c28c890aea32328e7cb7b0aea2dfa8e6c7350ed1) (ReplayFast.packedGroup 6 0x494e9298eab02ea3942929c16302be3952777cec11dde056c7344de98a8618546f44df7816a030496b4c778b1a18f2632d37d18c91f0e3e188a498eb0c149294c698f161e2406380b503ba31d41914c65992631dc1e58ecf13b22e143c587190e560e0c6328a7b18d20d4a63ac2d503b531b633f827a98d3048409581a698cb2e1438c871f0ede1e141c2838306fa29846348c750eda165c2d38c6518da14242f987a723ba246c459c90d116531de5c28c77070a38ca63bca331c262e143c587190e561c7c3c2838306fa1db455b8c770b2e169c1a98df70c02386c090812b0bd6069c76d53938fca02ba456c8ad118e247a44fc90d113d4e462438f38a71f0aac78d537da6fa33729c6d26504ce4bc4765537da6fa324a9c5c7850f0e13dc38047a78ea217c43d35389898e3ce29c2c08127094e1e0f183d2a70b0aa4153802d018e49329c1c21505514e0608181a8a6ff00f4035537d877635e29bdc1dd25554dde0409376a6f3020401b80391d063a749bbc1030386069a9bac33107760e8214bc0e7052d2d560ad81551d264aac7394b4f9232245c91e47eb8fd6241c3e34ab995722d545a88b4f0da61a345a953739d961aa476a4ab98622047c393871f0f0a1e1c14282911cb211843808f1308a21be43418ab8a6e30a1476451f5a3ea394a9b7c10126814d0e26484c526854db61468ef2a6d70394987536982064a1292dc0b50176496a9b3d36726d239cc0d68e76a6d306d40d78e90a6cf3a4c76281b31cf14b2696486e78fc6209c05786e704d94d3e14e9297815e4a5c417532fa69e4cbc73f536581ca01ca9b1c6270acd4d8626584c7098212e499b930508963d3a9afcf21243e3c7a958c21b25614d76041830b05560854958535b89064cdc244803701194d66932826b0cea3c7a9abc8f910494d567598e991cb64d4e0aa8146a6a3036c06a8e4ca69f0ae41598ef4a69b204c9a5c8f90f914cb6143932ca6931aa4788534782b607ca9a2c4c709964d0e788921f1e1d4d0605792bd029d4cfe29e854f0c163c5a99ec0e3015d215e48c8856a6770f9c25b533986c2332299bc085243e120c743849f1e914cd606f80db1ca94cce6b692cd0db235e2998c5431bc14cbe1578e7aa65b00e403352b58e561c7c95a532b9e2219d47a34845908a023a994c9070fa54c9e688829924c3498418c53259e2649d473e53239d923b5433a921f1da547a638a878323d223ba990c7dd015d4c7698e87a6a63f1cd491e931d8f0647a448b531b8cbe49de38a92771195495e36c86d11c251ee602a80988f6b0ab403e87df0fc21ed43dc87ff11022094135826906b6003c009925707a6066c23980bd03561224044809f1cfd4c66483882e97bb2f74412531788923c4a98ac6d31c1948767888e6525de036c90e5313835e02bc04693118fba24143e8530f80fe012c04c530d9a121b4c6824b3f9c16341c0ca8b3ea6171e2c3c4804b009a0762984cf23260f1be496647b1806e1efc03582690f8a004c3d88873085149d62679274a60b131c2658f4697b721f43e0c0af0f821f9a3dfc82110521ec43df87c510f62f6a981c7b926031f84057482d905a0bd45b78f1f1cb6132c97fc0af0fba1f843d887b90f8a21dc5edcbdb00d54bf61eb92fb815e4be621487e125ef23e443b52f5905222fc43d52f389ae182a978c21505554bbe10d8268a5db0f6c21452eb88923caa93ac07f24e94ba61ed854f085d4b9e33a8428a5cb00b415552e386160aaa96fd2ab1dc530be26384cb184f3cb490f8f2a9573309c6178c2895632ac455c86df156930be36f8c2e9833058492e431ba43e3d3208fc11f2542096c1868c191cfe4b6418d52d18fea051a961c0fb02024a14765431b9e32035403b82f5061a3b841e781e703c63acc793831b1d95306608f92a1061a01843c5878900f60bec96192df07960f3c1ad80b503ce078c0eb92e305664b9426680d50566306475592d11d514b967788edb25a306bc5644c1985f601ec05787e10f721fd496881471832040476d52d182a2055c0ae8e9325ae4b4260cc147029a003c080854f18323b4c90f8ed4a5c739e473a8e8d1cee037c0ae84cd25c3040496552df861a4b6296ec0db0522058405787dd0fc21ec43dc87c50fea4b6e0338003028d4afe07184c1257d4ab695680aea5834b042608e66908b1f4c4838844a587047c1868e8125864b660ef83cea5af013403952d5810a133c06652c385f601ec1868ee3079e034c0f381e31d6a3ccc766831b82ba13340d79288823f047c18692c3251e079c0f181df07960d6c18d52d3a57a02ba968cec51caa040406d816125974b2c05752cf91f21fd2966cd7d1aea1b7c6b7431b8636089403082770d1a4b1e5c28b8b0da62e1a95ec7f517bb23e43f0431b80fe4af45b7822500aa018413b92c70cfe2f74039846102a21a34344846304aa095c0c382ad0ad204ac1ea809b09121ca438f856b06363aa476c8ed71da6151437c8d4286370bd418d8eab1d7e3b0c75d80df0df24a646a8431b8202051c3f887f50f621ee442188910fc20c6c7788eef1dda133430980e309c90c6e17a80df063602bc37c84cd1ead2f76394871f0ad62f741488e551ca6398c72d8e6b0996153c0ae8cd31a72065494a52cb8fc64b2690c8146a58f2dbc7718ecd1e323ad479982fb0202057426681470fea)) (q (ReplayFast.packedGroup 6 0x238c0ee80c71d220a1c1418ee31df24f7c47387f7102a4f9a748c25f03ba079406480bb27d20bf46618e9102b63a4c7789377020639e40d38077035649fc41488bf276d49fe06380bb24ca099c9788ee099874b6c45f882904ce003c002927e96cf097c0ee81e5018e02ec66193e905fa500c5b38ef102b64b6c45f882924ca099c9788f26a5b71f343fc92daa807330c9f482fd04be077406380d901a239e49bb82c71d263b840aa80fd24ca4a0c0a34b6799864fa412f81e30e561c7c12e837b0f4a2d9aa00cbdd04d54fa612f81e30e561c7c12e837b03ba079405d93791dca3cfc06c815b00ce1f143e487cb120a23e447387f110264fd40a3814d197a03ec2f893e8a7f33bac90f8ee8a7eb20543fb80bb02b6051c0a680fb0bd64fa60d381ab03e9330e0ee828327f2097c0f1872b0e3e09741bd81e518f232649f483bd27ea4fec66187a51e054ffe3d283c4998707740f287890f0a4f2c79393ff0dfe3c8c31f87a50c2e330a9ffd3cb016a031c19382d51cfe13343d2807727fb02bc1e287e311ce218a9fdcee127963b729fcc0b5018e036406880dd1dba39e477682d527ef1bfc19353f585fa097c0c788e303ba07949ef88e70fee205443183c527ce1e9477853e78176056c9f353e984be063c47181dd03c602ec7728efb01b2056c9e58f1b27be239c3fb881527cf051c0f980fb27cd097e0c788e303c6097c1b393e9050e0a0c79493f51df54a46057929103f14fd69e58f1b019202d406380bb0f121e1c19493af0dfe1aa479c933b89064cec243425f831e238c0ee81e31d563ae406c82fd04be4f8414393a3135a0eec4f453a383c63ae40f28ec327d6498c15693851d660a649d18ce284bf079476193eb03c63ae417e81dd1d5603640c788e30192031c05d93ef015e1f7448287d118d239d401b825f1d223a3c08181a7035602340458489055a120c9c28ebd27e71aa4759425f98d239d401b81e51d864fac0f18eb905fa077475580d9018e4fbc05787df120e1ecc3ee89050f8a1f440c788e3016a02ec033825f08d6069c0d5808b27e30ab4191446b83ba3aac06480bb005e03ec0818487002a3a3c75e846b036a0232634c1e51d864fac0f18eb905fa077475580d9018e4fbc05787dd120a1f149bb8e8f0072059c03382831d5a31a43dc53ef80f601dc75993ed858e39d29f5c4c509923af490f8ebaa7d307740f180c701760d9c9bc8ee501b2056c03387c50f8e241448387dd0fe21f4c9f180a905e20bdc7948f1b270a0b1c15582ad1d0600b404593e78356069a9f1c1e303ba3b940ad80d903ca3cfc9f18e9d01fa05242a78f37243e3ce403e93e5898a02ba9f1c1e303ba3b9406c81e51e7e032405d937702063a0c0d38077035602bc26284bf09924d6c79c53e19e520d9c75a4c6998d23ab29efc2f7043601ec3f1882727bb02bc370826ca53b0c1c9c34ef99df23c64041929ca797089c9e553db90ee109a437c8f910dd4f661818f0490fb219c43e42c780fe0b1c15353d7a62202ba8fbc0af23ee13929eac0af09d647de8fb87dca7a703640688edf26f639f29e8c0fd1d614f3e78c839b1e514f3604193a6a797020c16182a89d2305547485253a69a07ca777d2531ddd4f261cd8198a78f03449e34e95806e00e474a8e730f723a6a9e3c08b00d24d2c3ea53c58202051a9e1c39b05354f062e385090bd616f29dfc06118e94ef60f187fca5af4b5c05741a581021e2c3c48305064602d407481a5249a040c0ed53bb860a0c8a9dcc30305554ede3f287d9015e12fc26284c926b63baa9dac91b10b3243442c53a581b207cc0a39371a59e204a5aac78b010206943c4924d0206076c0438b551d1e3a460b38eaa91c7238c632872b0e3e0dd41bb81e3251d37a637c8d7491c7238c6328b851d9a1cac38f9371023e0dd2471d3a51d223194395871f11c6017c02680ef00e605fc6f4837491c7238c7294e1b91f22ade43b842891c74edc4718c6506b6200c1838ec5079e4ed406c81e71d523b6c0ad80690f8a24143f8887f029a051c2a7800900223b4c90f8ed5098a11e42f985eb156e169470d53b798ca1cac38f837491c7238c6f4ced90f121c7c3c2872910060c1c76283cf03ce3aa476d85650c7a37a2471ced918ca1cac38f8ecf276e238c1b953ad906a22fc3ec48e3860a4ed49d688e302f201a29dbced90f121e1407b80f31dae3b14321861d1ab5238e3e488f9112a1f1448288e3060a01849d28e910f161e1c19483230de61bfc76b830109821bb427586eb0f4a183430e866b1db63b1413b81e1044a08b410781c905d14eb606780dd275a0ca29dac037007639dc9d9cec7275f03a416a8322a75b1bfc76b53a5a74a043c6328b850f161e249d6838b275e4ecc0ea8d771602168408b8d308f7301fc07482d50f714ece395871f0302394c1ba82912763200c76653af8e321c7c3c2876d1aed4eb6087872b0f161c641a98c4ca75716942ca8600a74b043c3c587190e564eac1a993a4a7572e141c48a7aa753017c3c5878903b24c2c9b253a7845a0c241554a399472044408a8b2094732a4c08b8a38a74b29840b681711ca6118c76c47bd906a005445f87bca74707949d0c7a51d854e7e1828274a73b1e0c47e890d12154e6e38f87290ad54e660579249a49201a29cbc01b0096076c0d35395a52607da96bc8e70fc5) (q (ReplayFast.packedGroup 6 0x20ce03c836705fa02d4063806503c247dc77793c50fee239c413883324fe0a1c1418ee327f60c8ca0ac21b07365036156829aa3ef07840808079016a031c8fb8ee9281a3bb431386010a7a053c3fb88e7104e49fc1438ee3281f1bfc194540d83c202d406380dd097a02bc9a087dd0fc214f448288f90c022244412860d24fe13ac14386f306523b8a8fbc1e100f2487c2ac8eeb0c0211bc236860d0c4e3bb406e91f6a8173b6c0f08ec4a4d71b9c76f81e11e2e031c95a8f0b0e561c7c1bd825f1d92032405d926b1e0a0aac01884871e2216dc9efcc8b1aaa0eec66a526b8dce3b7c0f08f17018e4ad4785825f1d921c7c394839b19c633542db85f31e2249ac66946e7879a1b9a99dc2ad24b51f5e141803b00cd1b9e0ad80d904be4cec3eb93430dce3b3c7948101278a4e943f881ab035e241474187c500d21ee401d8efa8dcf4cec3eb934302b6036417e86e727be097c06380bb054e2dbc05a88e31d9a3b2c193821b0dfe3b5c26086a9015e4c8c3f0935704d91b9e3eb815b2676036417e8cc305064d0c0f5825f0f161e24a058ecd1d8e0b540eb86e6a817056c9efc101274a06ac37347d7a67607ac12f81e902b603640638ec91e1604049e287d7274a1fd473e81ab035a23e474b886124b64f7c782940985f24fd61cd83c0a6770d8499d53df855a0b1c1658f071de60bcc146803b062e019c9eed34b108d1f5e12f8ec900f2056c06c80c7017606bc0f993d3102a0e6c4738f050fae0a9c156803701154f4e0808079102206629c7c0c70176085410d938e902320043ff88f9120e1fd4408814927a307d49d9c53d0c1a180299dc35f1e154b6e01d828f00cd3a4601b93d08dcf097c06480b5018e02ec3c487871d224d0c3738ecd11c64b6c76393cb06521bfc99d9372a5b7056c06c828325b51b9e9a18e9102b6036403c93c50fe21fdc48288e70f8a1f8c3738e81276600dc1418066a687056c06c828705e2330a373c15b278a1fdc47387f1120a1f44748934301b202d40638323055a4f4c17f86e6a7a701e406380bb042a00141558e7f27a306bc04546e78fc601e4057882704da1b843738e131a1e06545a1534382b64f143fb88e7106601e406c80b5018e086c17b8323055a4f7c14e4e9182b6036405a80c71d2201e49e287f711ce1f8c413883326860a1c14193b3058e0c8c9d782ad1dea086c17b93dd05394ece0638ef905ee30bc057534382b6036496dc2ff19853a460ad80d904be031c7488cc305e20bdc76682c71d953a4612f80c7050e0a0c9d98ecc84bf032406380bb03ca077412f8e9126864b6c78b8edf28123c149c282ab055a00b401881a7090e06ac788807d02b6501c9e981f3274a20549e888e71d2e1f5c9bb808b1cf94b6e74881dd03ca4f34a0593e7099a4b6a9f3c7890e3e1e14394807b00ee01f47708e7f1e424d7c90f92750a9e15ac31f8f230c2e280296dd3cd03ba078c96d8f1b1dc2036418080af1d2207749e68ee101b24d0c9f352db9d2205849fa93431d22078c96d800326f2051c17c92d2a5b74fd49a18e9101764b6c0d380fb028e1fdc47387e328214fd6068940ea5b70774032940d25b6078ca0694130356502c9a18e91031e238c0ee80af0fba1f843f193f5120a23e447393c7101e1fd443182b3053205347718f2903ea17c41e3541385f20bbc794540d8356502ca06940f27ea504617d80aea7eb4d0c74881dd03c61cac38f87dd0fc21f8c48288f911ce203c3fa8147029a03f4a0893f503ea17c41ba8cbca82339e49bb8e92a81f063c47181dd01b203747768e7924ea1aa4775540d835607749e382ad0349502e9e693431d2207740f281e31e7e3bc479380d900f60be4a0580af27cf1f743f0890511f2203c3fa93e6a81707942638f53243e132c7a653439d2207940f1934306be3cfa9f1c6a91ea54d0e748825f03ba078c06480c701764f8c9e98f0b1dbe056c9a1940728123c149c282ab055a00b40188227034e121c77981ab1e2201f4a0589070fa6022c73e82c71e0e0bcc1469262a81720440f9540984be501c9a18e9103ba3b7c0ad81e31e164f4c03d82f92731501e01b80391cfa4ddc74b53ef807a01a29f1c4cd279a3a440f193ef10e621dc43c890511f2239c3e887e10fee501c78d82fb27c5501e1af8e90a80b0d7c79c53ef86b63a440f193ef06be4aeaa01c0c901763bfc90f84871dfa0f542a78426a577032406380c101763ce490f84871e6e00c41ea854f257609f29f7d3cd1d22063c47181e30d524fa61af8f1a9d23097c0c788e303ba07940f18eb11d563ae476193cd01b24fac759807b05f202bc3f088f910ee3a441ad8bd90192031c06080bb243e121c75d803107aa09f43358428a76f19ac13b4e9183ca3b0c9f581e31d72097c75893cd1d660be40ee8eab01b201ec05787e311ce218c9ff4c698c2e13aa5b3c0b5018e1e94377846b8de60ca212fc18f11c607740f281e3018e02ec395871f04ba0dec12f8b671d563ae476180d905fa4fac74893ef18d202bc73a87dd0fbe1f8401b8905120e23e43e887b3104a4e8c1418ead27963acc10d846b034e06ac04582990f4a320a9d1c0c70176499413392f11d653a460f18b671d720bf40ee8eab01b2097c395871f04ba0dec0c788e31d6a0a1c4d293a296cf07740328b671d224b6e06c93351dc53a465b3825f031e) (ReplayFast.packedGroup 6 0x4f345b7876f023e4fb42a892811d9e391c78d8f3f06d63ae405781010fbe4ad448386a90b6e1ffc4178881033e066c23b8e1308f20e741ca85d90f3e004c1f183e1056a0a722a8c1b1279a047c9f686db04be2dbc1b580af258e1f847628ee111f20e6c6718cdd10ee1aa42a8436b898e0daa963c1e10db606c408f93cd27da097c5b780af0fc6239c43192c70f4a502c7938ec307360d7c1e052c784be06c49e68b6f023e4fb405787e311ce218c1e192c71d660e6c75452c784be06c49e68b6f023e4fb405787e311ce218c1af83c48aa30dac06480bb0f4a1b7c96381e11dd6487c24385511dd14b1e06480bb1ea6487c2438f4d0aa30f54214436ba7f21334963436586d60d948f445498f4a04042db86a50d36067c0cd85f70bf60e642e985510a9247a2963c4cb03c20c6a95dd21f1ea50ad615a91e8a56b4ad405787e111f221dc79c92bb243e0d6c79b854f268148b60d893cd1e36097c5b780c9017600ec10c8015053a0f5435493908db748b40d8811f27f64b1c9e693ed0db54b4647c92d08db7097c0d893cd16de1b6c14892628db71b5436d8d78a58f0c4c96353fb836248b408f93cd04be4fec6be8d5119be35d414c8ecb1e36065c0ca83bb1d664e960ad93a4a7f706c49e6922d023e4fb412f8b6f255a35f43718d74a45b097c0d893cd16de031c060878b0f0a1e1c37993fb023e1c049f6922d055a0b8c173822524ea09dc33f930525594a360ad93c4a45b05cc379825f03624f345b7941d245a4a34a0f82b317fe4ab43718c04a83f1e2c3c481eb04be021c0eb81b1279a3b2c78d8eb3035e04049e993a507762c1aa0ec03b051a5074033528d83624f3412f80b5245a507c7568efb1d8e39ec9468ef507364f4aa0fc1b1018e0304395871f044a0dd413a522d818e03049168f02a83b1f2447c88470639506e93a8f38a82f0e6c5f453fb899a1bcc12f81b1279a2dbc08f93ed0522497a916c78b0e321cac11282770d0a48b412953eda8260bcc78d53eb96de3b2c9d1c21b1041497e057925f06394ad626284c91e7249fe90f8f36a4e70bfc1808f0a86370c6c7a9526b8f4a16dc6aa5267815e38ee3ee89050f8a01aa419cf1b1e421e942db8e0c8fb301e47868e7d007a06bc04646d78f4a0e6c1e146338d5233e20d8c6d70c66097c06380bb1d523ac476180790fb24fac0d88eb3055600c41138ead05060bfc419882101b603449f68eb490670324060871f0e5219ac33a8ebb087a11342b24821a4ce09a20d8c6331d620bdc36b8ec327d61f6412f8ea900f238ec063876f10423af42db86a91c2633e43cf87a5072a0e7475c92b51d56036405787df120e1ffc4178881053a11dc23c86c300220f841f191e90362066a410c7d9019202ec90f84871d760f5433a842910f622fc414828904d11b5e319825f0e561c7c0f3837b1d723aa475886d7050e0a0c75a8ead27963acc1cd882104c6320c36f8c80904318cc75886d7050e3ad412f8ea903ce3ae41418ead27963acc1cd87d900f20bf40f08eab01b249ac41088331a1149ae393871f054234144178683120e487c3ef8ebd1d23131c05748338c663ac436b82871d6a097c75481e71d720a0c75693cb1d6601e417e81e11d56036406480bb0d521b8c75e80af243e121c3f08ebb07aa386a410c7270e3e1a0c354921f1d791b5e3198eb10fb2097c754807903ce3ae417e81e11d560364395871f06f61b5c13488211d6a19d475d921f1d7a131c05787dd0fbe241448387d1105e3a44759839b0d520a82410c7d904be3aa403c8eb926fa1b84a0b47d9818e02ec10a821b05563aca36bc63303ce3ae412f8ea91d62078475580d9106601e417e872b0e3e0dec4148821117e24143f288430fb24f8418e86d726f91f6631981e11d56036412f8ea900f23ac40f38eb905fa20a445f87e5015e209447c886110621f647488eb304360e6c1e186e305413a4612f8ea900f2078475580d9018e02ec15382c7055a3a4473a483380f20bf406480c701764e8c4148825117e23e43f28861015e0f041cd8eb3055600c424386e7898e3af2319c72b0e3e1b9c935863307720d9c1bd828924fe4fec9fe80d110660d9c17e80c728363ccc7468161058e4f149398f26a8370d9c3d28c98a7fb0d9c14482fd02c2330a9fcc4c709964fe29fdc6e724d618cc1b3872b0e3e0ee41bd828924fe036c9fd93fd10670d9c144927f27be20cc64953fd80f20bf49fe8f2707362d729fec0c9018e02ec15582a700620ab42439263098e3d4a9fdc2fd06ce0a2406d927f00f21e9426693fca71b0ab4153527f85fa097c06380bb28164e3441288f910c24ffa319d26b0512097c93f8ecf0dce3b94935872b0e3e0dec06392810c664feaa0cc6a91e35505e17f80db015e1f743f0890511f2210c412831d04d21bcc368866b266549fe06386e725024fec935825f256a3b14144927ea50307840f38ee48c670d8431948f1921a23c438a4633a71e040403c82ff04ce20a445f87e50ff24f140a781630a9e3cf479b921f1e7213142db80af197a03742f88f3b0c6632ca93fd26b0dce031c95a83cb06b60bfc08092811dd6131403c806524fe20a445f87e50ff202bc9e2814f01ba3bbc2a78eed088e3ba2940c0c9018e02ec90f84871dd200c42a782ab029e3b843fb82f7250249929fdcf3f256a3bc28fbc1612789)))) (q (q (ReplayFast.packedGroup 6 0x78436d8f1b256a3ae42b5854f1e721aa42db8de08323064407f84cb04be06c49e68b6f28965134057944908421c7c394856b0dc9513612f81b1279a2dbc3ee87df120a241c3e287ff0336000c0808eab02e601a2a25c19101fe132c12f81b1279a2dbc0cb8e85015e50f4a24c1e728870bec78d543d83624f3406480bb05f63b847598f270a9e16dca2a8f210fee121c47383d510f2109a742c0ff0fba1f8448288f9101e1fd474281e725024f4675c815b27a25152742c7e111f21fd407f825f03d23a14a12943982b64abe95793c4a84b132c0d880c9018e030405d8ec30b6e4cec75e52b584be06c49e68b6f099603fc78d82fb015e032406380c101764cea0c8c0ff0842097c0d893cd16de1c7c3948195032250940f581df03c21b6c75c856b1e36153c17d8de10d524ad2a12c29703ce10840d893cd0e3e1ca42b5941d0dcb0bec7598f270a9e37843728de4a83b0ad40d881ab01fe132c12f93cd16de02bc3ee87e1120a23e43e287f51d0a06bc74994550a9e3a343dc8f03245b0a3c9434e939cea05cc3dc92db1d593a1636d8eab0a9e507214bc1ab01fe132c15a825f03624f345b78f1b1dca0bec0d681af015e3a7474187df0f72496c4838efb055a1ecc417922c81ff132c15a825f03624f345b780c107720c0405787df0fc21f8c48388f911ce1ffc4178877117a508c74981e127423a14a1281992892003c07f810105363a3c1569441052e3ab415b8e74a84b07840d893cd019202ec1cd94251d663c9c790854f090e0f5421353a196de50e467e819f02024e82a1cc39b1d663c9c3d2854f0bf53a160d5825f03624f345b784cb060202bca118e9303c2510c3f188e710c61f8447c88770fbe241c41787ff056a03040ca94491d0a50f4a259439289a0ab414d940304323ab2a26c0c9016a02ec3c487870132027c00f8057090e12b2a1cc7290e3e10842b594390aa239d2a25c3010f7231d4a1c835b0f4a0f1aa1ec7290e3e10842b58087036650e42a88e8e9d0b030406380b50362097c9e68b6f056a132c18080af28463a4c0f09449287a510c3f088f910ee1f7c483882f0772032405d87890f0e5104a29944d28b2513ca0182ad24b63a14a2584b2a807097c0d893cd16de0a6c14f82191e061aa4a0154538182031c0d882b507724f34a2080b50f161e1c043945185d20c8aa24c7290e3e10842b58eb30aa23c9aa20c72b0e3e509e1ba8c74a847132c0d880c9018e030405d94312677508c2434e9384be06c49e68b6f09960c0405787dd120a203c7498e9f1d26097c0d893cd16de132c18080af0fbe241c41787ff07364cec0cc4e9fa84e3b8274ac48909053a4e12f81b1279a2dbc2658301015e1f7c483882f0ffe0ad405a80c7018202ec0d58e931d2a4d9ca20839b287a067c00780ff05363a7c15680570131510677081ad1d313a56749825f03624f345b784cb060202bc3ef8907105e1ffc74a839b033e4cee00794409d2b06aca21825f03624f345b784cb060202bc3ee890511221f1415a80b501763c8c77081af1cfe1ee4029809b1dea122401d84e503de01a2749c1ab04be06c49e68b6f09960c0405787df120e20bc15a8311032a5124a298e93000a00ec74a8ef51cf64cec14d4e9384be06c49e68b6f09960c0405787dd120a1f14a2894571d563a4ca2fc15500d1515e0d694571d1d5146a2194510c1a06c49e6825f16de0c0426580af0fbe241c4178195056a5124a2981ab0fba241444880b501765134a2c94571dda39e404d945b89121392a2bc25f03624f345b784cb060202bc3ee89050f8a056c034545183624f3412f8b6f0602132c05787df120e20bc0ca82b50fc223e4a249453032606ac3fa94510c0214f4a2b945b1d563a4ca2ec1550291516e0d694551d1d515e12f81b1279a2dbca2c94551cf23b84a2b8edca8b33acc73a8ead28af496ca06c219281951560ad8148a8a706bc7708edd04320adc14d545184be0ee40f4544f819202d405d848301363a242db8e8ca89b06c49e6830109960ad412f8b6f016a031c060805b00a639fca1e8e84a8970f9c2435449836202d406380c1044a09dca23c68d065151162a691e8a8830a6c1569440a8870ad405a80c7281d510615a943f816a031c191543d815e1f8447c88770fbe241c41783d7085219ac13b821528774fc414d54399d863a9c746810103660662a1bc223044250d636191e8a8671ca42f4871f084215ac67e8cf30b6e153c75e543183624f3412f942fa6e6238aa16c6a908f150ae1cc9429872647a2a13c1b1279a4d1c7594b2d8f4a16dc596542583c23acc793854f0f4a16dc2fd54238fc223e443b83d500624edc21453d382b64f4aa10c895113623e443388770fce10a405783d507b60be42438f20a83f185c9ea541d82c2052236dd2811e7e077c77842b583620ad436d811f1e511b6e15a8c2f03624f3415a8f1905f2097c766839b1c8a2dbc3b780af0fbe241c3ff882f11021b6c795921f1e5a11c43548d0f19f20a8414f84750f4216c42dc800f04460884361819927f70ec48f4447185f20e6c0088013033e11c415046db84be06c49e68b6f056a3c6417c80af0fc223e43fa825f056a3b340d893cd1e320e6c36d8ee31d6a056c080939186be051a963c7a507851b6e210871f0e52078475a856b1e6615462a787a519e50ad636d825f0362) (q (ReplayFast.packedGroup 6 0x153c3d28de4832f1ca415a81e10e3e10842b581df01fe037406880db03624f343de880110220e6c7738e9f0b6e065c7994ee78aa23b7674692751ead3a7e7a987a52865065e0d893cd01fe034406e82b503c21ef40ef88110736200408080a504be2dbc06383db0b6e3a343548197275e3c0a408cf3f1e763a0c2db941a90030dac73a92751d7d1ef67938e7f1e4616dc93a8f20856b03fc06e80d101b206c49e680651dc239e477692751dd61aa43de8ee9056a0ee436d8eab0b6e0584552844703150ad607f80d901a239e406e8eed24ea3bac0d893cd1dc21aa477282b507360f6467c8ee708d2129c67447bd81fe03640688e7901ba3bb493a8eeb03624f3477086a90e3e1ca421083db056a0ee40f386db1d5615ac2db92c4856b03fc06c80d11cf2037477692751dd606c49e68ee10d52036c77180a504be2dbc060872b0e3e3b941cd8eab0202065ca138edc832f00ec10c87bd054103fe12f80ff032e3b4c90f9430832f03fc12f81b1279a2dbc0cb82b503be07849409411015e1f7c3f1890711ce1ffc4178881117a20040cd8e9f25692006400921f0ede20447498101033e0eac1cd839d1c8e3cfc79c86a9285a11dc709801307c20f8c2ec879f286a0a72408c76f1c863c6c9af8eb31e4e04043d2819f1c260eac2a448019d763c7c79b81010f730e6c0cf42b5832e097c0d893cd16de1ee40f39281056a204490f88011d3e1ffc48387df245a02ba74fc19b033a04041cd8eb8900306c407f81e72502097c9e68b6f281a3a7c05742b58f72079c0cb80ff0192200415a8e85243e48b69c4839b19fa1b8c67c4e859dd24c1426081af266d0ad640081b101fe1ee40f39281032e0ad412f93cd16de02bc3ee87df120a241c3e287ff105e2204742921f1d2604040cf839b1dca3ce40ad922c9d273ae475e847128593a1679b839b251120060d880ff0f72079c94093cd281a3a123dcc19704be06c49e68b6f1d264a0417d8ee11d664b0c0ad87b90336200447c87f5255d1ee60d893cd1d264a0417d8ee11d66056c15a81ab035e39fc3dc8ef500760a3c03387c5120a1fc49574e93836203fca08819704be4f345b780af0fbe241c3ff88811d26066c00881011d763acc90f942d1d793a4e9e9921f056a4f4412f81b1279a2dbc05787df120e22043ee89050f8a065c7498eab1dd60584916d41d28593a4e90f81ab04be06c49e68b6f015e1f7c48388810fba24143e28197056a06bc749815b283a50b474487b9245a3bfaa0ec00700d14f4e0d580ff056a097c0d893cd16de3ba475d81af1d0e1ee49168efca7a306ac12f81b1279a2dbc7708eb3035e39fc3dc922d1de94f262238f24a4b71e949f147e78f4a35520f4c7e7015d065e07f825f03624f345b7819703be07843729281052e50441cd80af0fbe1f8c48388e70ffe20bc440886303d2487c1b5925b0202066292dc39b0f924b1c7a947c98b9a0e6c3b786a90b6e16e42388d0f053e0a8423a8e4b0f420ec4a1b436b9d8616dc75e41e9a79a0a5c1cd8f4d1d761e941af83c6832f03fc0d881e903ce1f2494081972792204490f938907361b9c9e9836a9023079c07f825f03624f345b78ee91d76496c080815b10214f269e6940ca5030bec9e683011e35065e3e481e903ce03fc12f81b1279a2dbc05787df120e1ffc417925b243e3a7c0cb8199001e04045ec82a0832f07a43e48e9f0fc223e43fa87dd120a203c0f3819707364f447724e9f8fba241440781b1279a3a7a92dcebb1e3e3cdc08093c88f934a041b581b1279a03fca0680ad032a06ac15a825f16de03240d681af0982131c99b8ebd1d463a240ad87b924b63bfc156803b04320a6c41888f90f9201a23dbc8f90f6d5036263935ea50307a40f381b1279a4a04a01c30128854a060f481e7032a06ac07f82b504be06c49e68b6f016a02ec05787dd0fbe1f84482890711f2203c3ff882f11021fd47429289243e500c9408eeb08e21aa423a829f09120224156809f1cf1500e0c9819503560ad412f81b1279a2dbc0d681af2806056ca2a853d0c0218340fc54039d1e39d43dc9458a51306ac77481ad035e3a8474387b924b6503477e4e8584be06c49e68b6f015e1f8447c87f51dc23acc0ad93e9278907a607f825f03624f345b78297282207a417d80af0fc223e43fa8e851d8650e47784e859d0a06c49e680ff052e097c17d941116de16dca01921f1dd64a2475e540381fe097c0d893cd16de3ba475d928982b64a22742c25f03624f345b780ff28220a5c17d80af0fbe241c41781ab032a500c7428f4ca80706540d5825f03624f345b782b501fe504414b82fb015e1f8447c87f510ee1f7c483882f0b6e507490f8eeb1d7a06b40d78ea31d121ee492d82ad280550762db8193032a03243c487851dd23aec7a39455035e4cdc2f585f309ba18fc67f5411899a3d3426392ba9d0b3bc490f81ad035e3d4c7538e8d0d52496c156829e8dcb3cdc79f921f0b6e3ce214bd35f0b6e3c9a07fc25f03624f345b784cb01fe3b2ca11941083231aa479c40ff8dca064407f8cf919fa1b7c3698cf70d1a33ea07fc6e5032203fc14b8e8503ce4a049e98eb89d0b1b94265825f03624f345b78e85015e0beca1e92b582023aca742c2970dca3a140809424852f1b942658193052e079ca1e941c8dcb03fc21081b1279a1c7c39481eb03be) (ReplayFast.packedGroup 6 0xe4c048935b1cfa38e47408675050e0da25a0c7890f0a1e1c25b8701012e2d040ca8d0f1a121b4468846d7878602145a180cb090e0f54241848905da0a5c0d886d701a21ef25a1c3c3010a133403c8e29168601849e68297060202bc9e884cf26754f469e68301010a16bc2da85b71e46506c05c93d0a8374f3479184cd00f20c0405787dd120a22443d287850f0e506c998870128663c62998c3290d1a4cc2a0dd3cd1e46133403c8301015e1f9445f88e90fc223e443b87dd120a22443d28e430ede1e143c38399072619cc335866d0ce21c5447a88ed11ba4cc43808f190df238c427386b50d594cc6030808504ee00c4242848906521bcc27346738de219cc3774e29810a03fc06780db01a203743de82ab004603342678f2f058e3a2a5a1c3b924e61c7c1e1921f0e4e1a0c04284cd00f21e143c380af0fba24143e887a50dae0a9c15582ad0062089c2438485099e12245a181951a1e34243688d110e020b1c6368b45806e023a5a1c489055a02bc3ee89050fa21c7c39386830f0a1e1c0488c6d058e025c3808b41968a2d0c3688b4098db39f47438e7b136f19d414192fe8daf1e942668079077249cc05787e5117e23a43f088f910ee1c7c1e1921f0e4e1a0c2d785b50ede0a5c7218f050cea38a468486ef07320e4c339c6b10cdf10a421683df28890f0e2db84cd00f219cc3378f2107863ce418683072586508a1e1c5b70cde3c8433982ed099a01e41cd87a50dae0c1479680db015e1f8c473886307851b5e2db87a50cde3c841cd8f1106ba0ee4395871f06e6320a337c67305da02f42db84cd00f20c2c9d383031e723c4479687a501b602bc3f188e710c619bc1ae83c68cdf133403c867305da16dc1818f2d01b602f49d38f11050e0c2c79c87a50cde39242d785b50ede0e641c9836908924caa1b4c0af0fca22fc47487e111f22094410826b0dde087c1b486f723d119ce33785b7099a01e407f86731e420bec36b89b71e720f4c1ad92c3015e1f843f188f911ce1fd4412886318da506a961c0d901b64cc477549b79e420e6c3d289b7136a033407b92c28daf16dc3398f2105f619bc266807901721b5c05780d901b603447758f2d1d12200c79c839b0f4a1bfc1938b7505aa0a3c77f46d78b6e19cc79082fb01fe1f8447c87f5104a1b5c79c83d306b650947888c6da86e047a36bc7e311ce218c36b46738b6e133403c819701b6034479682c71d1119be2db85af0b6a133403c8f4f01ba31b417680af0fc6239c431866f1e4219cc79c830d060e508e7888f2d25630a1c95846738b6e3d3c3c2878707361e94a118305286919be26680791e9e037417680af0fca22fc47480bd1c921dbc3c2878706164e9c1818f391e221c0479687a50df20a1c3768d110dde49841cc83930ce619bc35b91e898db16dc7a780dd099a01e407f8c6d032e3c8417d80af0fc21f8c47c88e70fea2094431941b00c250c479c83d3023e0d6ca1bc80306d64a3477554319e9e1e143c3839b0f4a26dc066943101e650d63808f2d28671be468854319e9e1e243c2863f1dd6509e30b8cfea8370bec07f8f110dae3ce41e9835b28491b5e17d86d6832f020c9d382ab1e22089c17f819698db16dc7a780dd099a01e407f80c509b61084a0d8f2105f602bc3f087e311f2239c3fa886318da1b941e9835b23ee0daaa12c28924c931b617d839b0f4a0f1c1ad8c6d28470e6c17d87a5078e16dca0ec35d1e21506e05f85b7099a01e407f93a705563c4410a822705fe3bfc05782830fc223e4412826706b60f4c1b583671e714bb625d92ec83234e9c1558f17044e0bf40c88f02a82f132497d541181b6034474053d38b6e01e43de8f1926be3c14068803709920a1c93353d18906121c24483d503614f2603c80dd097e4ede05787dd120a224427353af850e2082998c8031e594b161e78f1a856b021424380250569097e04182ab0046097a961cf2d1e421e2c3c380eb256b3a2417392af8566505a15ac085056a120a12fc78b0f0e020c15382ab019a089c12f5299897e037427585eb085949c610a8013043610a49db8f109dcf1bcc18e4e3b804a0332400c3cf1e7113ee10d828924e202ba15ac4fb0199097e07582ea836301e406e9298832f3bfc0c8c0af050600ec71d40ff84be03fc06880dd032239dc76b92752861064607f80dd01a2032415a81df03c2065c99b88010362064479f86339ea60e6c31941918362200407f80d101ba03240cb9337056a077c7738cf919fa1e940c84ee78362032407f80dd032e20040689337056a07840ef871f0e520e6c75c8f390d523b9c2b293311e793b9e15a81df01fe03740cb81b107363cec2238f36836306c407f80dd032e200415a81e103be4f3478d8f1f1d663c9c79187a51dce37942a193c89dcf06c407f80dd032e4f3415a81e11e463c7c38f8729088e1592400c0ff01a203740648197266e0ad40f081df03624f3438f87290dca0a5c400839b1dce3d4c3d292af0aca3d442a18cf2a55f065c06480ff01a2037499b8ee71e9e111c7a34ee7832e0ad40f081b1279a0a5c0ef86e51d3f0e6c3548cdc832f0ad40f081df01fe037406881b1279a1c7c39484210ad6065c9169289073633e467e86a90f4a3a7c7738ec2a5131ca438f84210ad63cfc75c8f3b1d06153c93a81911bc148b6394871f084215ac78d8eb31e4e))) (q (ReplayFast.packedGroup 6 0x3412163c303058d08760d88f53098e01e407f821d1e7e087c79382fb09f63c5c186811f07a6200c1ad8ef102e64b841b544fb8362087c79382fb00f211a49588f3288d301e407f830707a60d6c27d421f81fe4ada10ec1b1098e01e418080af0fbe241c3ff882f110208749e68f270d520e6c3e482a1001e066210ec1b1098e01e418080af0fbe241c4178f17043a3c9c354839b04360a8210ec1b11e2e131c03c8301015e16c42dc8e4b08d23ccc14385af0df21bdc7ab821d08923d3210ec4c700f20c0405787e111f2209443b87270e3e1dbc21083db0cea1a0c410842f04d64c3410e821f0eae50a22d7c30124bd11a604187df120e1ecc3ee89050fa206c403c8303058e0a9c1558e8d055a085401b83c3968a022c23482b5832600520d8c0ff078606c415a8cff0b5e036406880dd10220c3427c811e8b5f06c41e182b519fe0bec04284cd00f202bc3ee87e10fca241447c88bf0fa2224443b88e90b5e047c79486e506d23cec4da88108fb30acc3ec436986d21be433986ec8b5f133403c81b107860ad467f82fb015e1f8447c87f510ee1f74482889101fe0c1459f85af156e3cec1e984f906b605cc9e28ebe956f03fc59f921f0f121e149818d0f273619ce04285b50da23c322dac085156d16be07f8305167e01e417d85af0b6a0e741ca8d09060a487c07f8b3d015e1f7448288910fc223e443b83051c76021433986710cda3764786c4eb09ce17ac244842707aa12126ecc7190e3e1dbc3c286d10dea47a439a87391c66490c6ec4e3b81fe2cfc9818d09879e3cea67fc0790736342418293d119fd3426030808501fe33fc06780db01ba033426787a51e5e342406e80ff010a018406780cd099e19ac13b8b75044a0a3c7804d09819e511c6844cff85f2133405787e311ce218c9634b4189ea033255bc429085a0f542f5945b090926d615984cf0fb33a545a246f1807601aa339c0af0fc223e443b87dd120a2244042842925320f5437984870cdf02e419442b583620f0c15a866f0ce6036c06880dd10220c1c67f4673878606c415a866f010a032c24383e707aa0bb490f84cd00f202bc3ee87e1120a23e43e288770ce60c1c71d94170cea3c1c786803d052201aa339c6e525ce3c2a337c0850196120c24482ed0e3e487c39386830526133403c83b907360c3c33780af01a2037499b87a51a1219d4992466f85da1c7c39386830fc6239c43187a5078e342468786d11a224f245ba82630dfe3c4a15ac3c301fe26d415a80d901b6034406e881119fe13e659f88031dd90ad60d889b505f61c7c1e1921f0e4e1a0c04284cd00f203fc05787dd0fc2241447c87d1112220943398e3b056a13e45a09275093a133c2418487091200941ea80cd156e03d433a87d91dbd13e6266807905f602bc3f288bf11d21f8447c882510ee1f7448288910b5e16d43b784f90cea4bbc94c8d090de20a1c358839d072a391433744f98f0a1e1c26e870105f601e478386f91c620a4499342b5904a21dc04280ff0bde0da45a084cf056a120c243802507aa033455b84f91c331b7c36c8e189c773cdc78792b11e5519ce2668079036226d417d80af0fc223e441288770fba2414448871f0786487c393868301fe1e243c28b3f1c764c0c3398d091a1e1b44997939b9e6e200c774863f284d4cbe33a8c691e16200c76f467380f20bec05785af0b6a0e741ca867319e54c0e90f80ff06d22cf271dcb411e9119ce07f8673167933ce07f83cf1e1519ce3f288bf11d21f8447c882510ee0bec07f876f043619d4339826d1c8e31b61ad83d2967f021459f4b4185f603fc7898f3b043619d41e9835b04d92cf61e78f36936b1c7c1e1921f0e4e1a0c0d8807901fe0e6c17c87a51a12343c3688d11056a26d406e8b3c936b1e94687871f243e1c9c3418d090da234443c2878701fe0ad438084cd015e1f743f1890511ce224443189b5078d0ad626782b4936b1e94687871f243e1c9c3418d090da234444da808501fe1e243c38b410906121c06682b516870f9c07484b696831e9438f921f0e4e1a0c68484cd099e2d0c33a8b411e252d0e1ae8f0e9683343c36884eb0bd64e6c6794b3f899e03dc71d848686d302142f985ef084e13941ea8489090906c607f836903624f349478f1a83630da4266807903622cfc176830b06061b947858f290cea036c14392fe967f06c41e180ff1c522cfc1e79272967f02141558031090a122424384cf044e0a9c156871f243e1c9c34184cd00f21e143c380af0fba24143e88891168a31b425182c7012e1c045a085ef0dae2cfc2748b3d9e2619d47a446d78da61b649868195167906c61b483c3243e133403c8f051e360bfc0d88e2926061b5a0d8cf0505fe0da478d82970786021406583070906121c24483d503624f4a36bc82505fe03fc1e9835b05124d621b4c3c3010a133403c878b0f0e2d0c06582ed0906121c2448031003e0f541f38369279a0c1414b8f1d1e3206c401e80db0f7a02bc04387dd05ce24143e8886b011e0fec997865904a90da61e180851686032c243803105da1b5c18182a906d24f4606d80dd19ff504493a8f2e86d30ab438f83c3243e1c9c3418085090e0f9c24185af0b6a133439487a51682137493a83691a1e34243688d1109ee33fc2f5856b19e50da603c80af0fba24143e88085090612243b781950732) (q (ReplayFast.packedGroup 6 0x21426b8483243e063c3c587890e4e1c7c34184c1266e3d2404391f309ee3a140eb8aed0dae2bc271cc4cb032706c407f8ab709ae181c306860b0a7a021424383e707aa120c244921f0de20be403c80af0fba1f8448288f90fa2224443b87f5084e3d0401e819319fe344479584e5266e0acc0474d11810a121c1f3802509061e1c1828b3f019a03a48fe4193956e02140d884d7090e0f9c90f80ff0c0e120c24483d50c1614f437882f900f202bc3ee890511221f8447c8877084e3d0401e87df120e1ecc3e8860d043600540c984e526b52ade0d880ff156e12e430586070a7a18346888e391e8e156475e8f510202058c0a487f1120a203c2608f4f23e607e47754e398de22adc1cd846f19b934462109304956f1bc417c81b100f203fc05787df0fc2241c47c87ff105e22043fa8ab704423d1c26c8ebd0c16040429e85590292058c7a8421d80f2087255bc6f105f201e405787e111f221dc3ef8907110220bc3ff839b036217a407f876f0442392455b860b0a7a109c41787ff00f2004400983dd03320a8414d85cd07621a748f54ab78de20be403c80af0fbe241c3ff882f110208847248d1100c21f8447c88770fba2414448839b036217a406584d31e9e49c4150829b055a088c7968ab705621be421484e707ba47b2111c0b901960c8a110c39b05f201e43b785b90b6211c43548475054226cc14f8d0f09121b0c00782190446088415687a1033206ac1d8808923d238e471f80550141344621086f105f201e405787df120e220441787ff1a223c44995821b05122082688c71f08421c9c341839b05f201e43b785b90b6211c435484750542341414f86c3001e086c11182210ce2066472093fa9a1318342754845884e4ecc27246f1836201e43788085243e135c2418487091200c41f38d111e064e9c15582a906060ab42658f0f1e563d042608287007a4cdc4228d089e07021426b80ff0c0e120c233935f097a13c47914d1181fe135c305853d010a121c1ea8031243e0ee478193a7055649cc18180af0fc223e443b84271a223c3a781c4d7010a121c1ea846726be2d1443b88f91dbb1f8418080ae8de306c407f86f109964c1426084c7281a018c7a78083274e1b9c8f9934506ce3bac9a18f2d06062042378c301036201e407f80af0fba1f8448288f9112221dc3fa86f1279a3c842358f1f09b23acc30581010a7a15640a481631e4911ae9e683db168a134c2358f231e321be45b8c4eb2766109a5a2c0ff168911ae18283db279a02e42698f23084e14f4300860d08d613aa378c30103621f2415a8b7103620c0403c80af0fc223e43fa86f119ff03fc78784d91d62182c080853d0ab205240b18f148de3020c18080af0fc223e43fa87dd120a210c1dc80ff19fe032c305853d1a22156471d82870de239ee15482ad062d1bc63f088f9104a1f7448287c5042a089c13383670de23ab271dd3e11e623ad4714c1630299344604187e111f220943ee890510860c0479582871a120ab4154821504ce0d9c75d4d0986020c5a67fc08301fe1e2c3c487850f0e0a9c15582ad0046089c1758cff09b2182c30380cd04be1564073864299ff1f74482884306023cac143831696e30c0403c80af0fc223e4412842107863c449958f2d050e09ac1b38ebc878701e405787e111f221dc07f83db07863c1c59e80cb168b182c29e8426967b020c3ee89050f8a0aac1138ef300760a3403543c387b6020c05787e111f221dc07f867525da10bc29e860b0196134c1558f2f042a4eba15ac08300f202bc0d880ff06064f2c16382a705560ab40118215056a20441e18f4690231e243c284d90c16181c066855901ee03cc32143c38fbe241c3d987dd120a1f4403c8efd1d0e00ec1e142b580f202bc3ef89070f661f7448287d1102200ec4da8f111cfa0f6c15a49b58cea0a0c41048118fbe241c3d987dd120a1f4403c8eff1cf60f6c01b82b5856a022a3e4c30100f202bc3f088f910ee03fc7908f050fb23c7c26c87c91d651f6607f83db0cea10bc976853d1e46134c30547c98c1604041b3853d26811d5e1b38cc288d30bcc17e8f06843b04041b39340836306c410e921f1e9a1d5c3ec83c71e7e0bec265807901fe02bc3f088f90fea11a478b830d023e0f4c401835b1de24a34761446985f6132c03c821b08d219d43e48820878f1f6403c839b078d1f6606880dd1db90f1e17d921f1e9a132c04280af0fba1f8448288f90fa2209440883c71e6626d455b8f5724ea133c3ec8e8c956f1e143c384dd0df21c0468886df1a1526d605787e111f221dc3ef8907105e4bfc214828d00260f5c781829b1e8a0894333805d055a09521e3d21f1e9a132c17d80af0fba24143f088f910ee209440880610fc6239c43187df120e20bc44880ff060a2cfc7ab89b5085219ac13b827b042a0d6c15086df078d26d6182808507aa121c05c933090230bec7a68f17043619d413683671d851d5e0d8821d243e3d34265808500f23c9c9d38f1705fe19d4408821f0eae3cfa408c1b11e4e087406d8e2906063cca3abc085274e3c5c90f8f4d0eae4bfc3e4c2871e651d5e0428303032108760d88f53043a033c06c80db01a203747788f331d1a3d5c4018f3f058e3c9c354839b0eae0c1437f8b71064e0a3c16a8f028eaf03747ab84490def3c5c393871f1e9a16be34184fb8cea) (ReplayFast.packedGroup 6 0xa840c98f371e52487c9f6938917b9023667687d9054206c407f808d0c0e182c0c9818f00ca1e2c3c48b451a16189c07b8eef031638e403f892d03ae06544914d0b8f121e147a485590c8533b61e68cec9a0f0404a2a4d058e3e1ca42b34ce981fe33a2676c2a103263cdc676921f27111f660c987d90982341408f8f2905ea2f72682c08d036203fc305860705421f6426093cd09ba14f403c87890f0a0c1468283d310060d6c32185591e3e3aec17d936e9a0b1f64260928117b933ce2c685668fb306c407f808d0c0e1834305853d098233b467487d919e61be4260807927a9340644884ea99e701e47838eb502020d849a04ceda4e62f72674c72b0e3e0c1c9594bdd854206c407f808d0c1614f40c9807917873cdc2ac8eb91e7a04040b18769815e4af40a442a1836203fc046860b0a7a181c0c980790ed20a845ee811f09963ca45e18a3305ea05d405787dd0fc2241447c87c510ee31b60348007084d2f763b4808d036201e4265847d0fb22f6a5e3c4f109052f0e79d86271e7928ce79d91f31dc90a863b481b101fe0234303860d032601e425e82a1279a047c78d8f2905f61be49ea47c18f82226a3b4c421036203fc04686070c1601e438f87290ed23444519930517860bec0578bc726c63d3a5e3c3db0a7a1f8447c93da97874f34303860b0e3e1ca49b18f22978316343214a338ed20c1407f81b1011a181c68893cd0c1614f40c98079097a28cc79c8f2107a60bec1ad936f1d7928ce04681b101fe182c29e86070c1a1da425e807907b6109c4398877120a23e444887e109d61394248846d015e4f3417d86dd1cfe28cc0748e388ed302340d8807901fe132c150876917b611f227cc30709f12d168f988031e7511f6265842101fe182c29e847d122f0f541ed8801265610b2400c085090d1da617682fb05fe49cc7828f13010603dc338d259019911f62658b44854302340d880ff0c1614f4303860d032619c423e84cb00f20a8223ec4cb08421f743f0890511f2224443b84e5084e10b424483d508fa4caa338c193011a132c0d880ff0c1614f403c83db084e21dc47c87e1054302bc17682ff19e502360c981b10e4e1c7c3c2878709a613640468f370dae0a847958701023e1be47878683050e0ad65e18bc90dbe2f3a150c0ff0196064c0d884d9011a3cdc1e9835b097201e44018ee902e60a849e68f1f0ce23aea150c1b109b202340c98f37019603fc1e9835b09ae12e403c8f0f05fe0a2415a80af17ba4d62046c1930362136426987270e3e1e143c3808d1e760a847978701023e3c4c3418675050e2f045e186d3178d0a8607f80cb032606c4269808d1e760f4c1ad84b900f2200c776817305424f347918ebf0ce30bec97042a1811a06c426984d7097201e478982ff0cea0a2415a882104363c8a046c1930362135c26984b90bd201e43b787850f0e023417d82a10e0231b408f8f391c8e3ca42d886a90df2342c7188395015e1f743f0890511f2224443b84e725da123c338931c8cdb1f8447c88770fba241444883db25da109c33a853d1e0e180437c8d088543064c0d8808d05f6135c25c80cb00f203fc1508f3907a60d6c75e816125c10a863368c6d032606c404682fb097202e406580c50bd201e41ed86a91a1e200468286710db2342c34986971a0209dc6868737042a48f41509321122e20c4482891911f2224447d887709d61da42ba8426900319ac976868d10ea0c9c48382ad105e0a7a336c1b109ae032c0c980ff100212e403c81b1011a0bec05787e111f221dc3ee890511220e541ce85b90b620f6c97684270cda19c429e86010c1a13ac36c8dd898db064c0d8808d05f6135c25c80cb00f203fc05787e111f221dc4128cf3043619d4976826d18da3ce2046c193011a33a49e6811f1e3533a60d884d3011a135c26c84b9019602fc0c784a3054e0ab41e1482da61a341a1e1c7d900f20f0c7968f11050e1be493047d985ea0bfc78344a380ca3c6478282870cea20b2046c0cb032603fc04693cd258902360c981b109ae136426984b9019601e407f87270e3e1a0c046880119ce128c1638f0505fe2f6c3ec4ce78f121e1c0438491096633a467686df19cd02360c981b10972032c03c80ff032a3a1404684a3058e4b12251c1b109ae12e473f84a31cf93a160d884d709723c8478884a385fe0ad2046c03707b6124404687d50fa623e44838877112621120c9c1b101fe1cac38f83b90326033c06c80db01a203745768ab707362fbc03f84a30dae38e499b8e8523e63bac76f837b1c7e3aaa742c3b90e561c7c7a78ebf1e260dec71fc36715e31aa464046d789a613647a444a38362064c06c80d101ba2fbc03f80db15da2adc1cd80cf01fe019421086d70c0e38e4578927509063bb4251862908c938e6030830501991b5e0d884d70dad2fbe74591f31cf12bc621087270e3e1a0c2d791f31dd63b7c35484fa8b5f3d3c35485ae95db3b8c8f98f2e956f1bc48f98ee1058e39e2378ce8b058e3c8a36bc19301ba034406d80d9014e06c42698f4f1e5e3bb474583db058e3c8c110890710ea109c29e86010c523d542a28ebe84431ffc4178881044116be21087270e3e16bc7894193836203fc3c587870de20a4c1cd8ab7243e135c30381931c721b5c6888f2b09824cdc66e808705661b8c1738bee8daf06c426b80ff0c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x64404680ff0e561c7c0c98197099611c490f837b0dce4d141b38cbd0dc632e2238c4b901fe181c9828f49010a2f1a0cbc4b9099a132c26392bb1a19064e0c880790326065c93980af0fc223e443b87f508fa33fc0c98191032e01e407f9273015e1f74482880f0c0e1834305853d00ca087475f91f30c4e3aac77781f8832f0234393871f09a6136436b8f130d0619d46a641938322023407f8193032e3c5c78987a501ee33f450e8a1f019a0e6c9ec419780f206440c99273015e1f8c47388bd0fbe241c44087dd120a1f140468471243e065c1cd8cf924b633f20cbd21f0842018c03c80ff124621cc9af8303032d248e7ab8f2701ee1f62439c063011a03fc3d285fb143e17dc43980cd06063c8c306853d011a01e440d84730912111c2808f250d2e15d470b4873831e1e2c3c480f701d203cc3788eed03ae06bc596481b80c60f54003843d00d201ac347838f1c2d11c604680ff0e4e1c7c3418d0d0cea28447048cf71c1a0e6c3d286d31e4e342c70541938322023403c80bf019649cc05787dd120a1f443e2881b032611c42688f571e261e9467e839b1e461bc49e582ab054e00dc780801d005a085415682830fae090c0458151067a04440d5813b1d49064e03c80af0fc6239c45e808d0e4e1c7c210868303263c5c78988458bf6150422e8f14832701e405787e111f2209406580bf011a19d467b8e0d07360eec3d28f2725e209b20c8c4c103263c2c0c8808d00f203fc422860b0c0e14f4306927317861c9c38f8421041619d434188731c1a382448286d31a012116046807909b2135c79b8f390cea0f6c9768bdd10ea0a864838880832713040c884dd011a01e407f87890f0a064c30586070a7a49cc05787df0fc2241c47c87ff105e220443b87f504160a8467f8063243e156410e8e930c861f2407987d981060c0c06642a181fe182c29e8079015e1f8447c887704161f7c4838881105e1ffc3ee890511221f14303860d1e1e139424482a11e8e108e04284828543023403c82a1092250b474382c71e3d064e0c8808d00f2136426b9273015e1f743ef87e1120a241c47c8891110221dc0c98f0f1e220f6c3ec8844832701e405787df120e220441787ff0fba24143e2871f0e4e136434184d7011a064c7a38423054211ca0c9c08d03260e6c48bc67519ed064e03c80af0fc223e443b87c90cea4f2c97f92ed05063bfa0c8c08d00f2064c48b81911e6e487c79c9273015e1f7c4838881125a2f7248bc4bf09760c6a0c8c1910326023403c80ff24e602bc3f188e7117a343403189171e2e1e9467e8a1f0bee0e6c30b8f051dbe0c0c07980cc922f01e405787df120e1ffc3ee89050f8a023403c8923168a0e6c0cf8003122d2d1690f80630fc6239c45e87df120e2204046807901fe2d143d285f70c26343c181819717de11cc26f8e149a1f4d7c79284730882122c78e4d0d8e4e1c7c7a686830f4a383467e8e13143a1b441cd8e151e3e342e1818bee99db02bc3ee89050f8a01ac002882097df020c1538321864203320c8c193011a01e43b780bf019612e40c88f3f1c8e3cdc90f8f3924e602bc3ee87df120a241c3e887ff105e22045ee80070022004c1f083e3033e066c1d58bef1e360e743548e13053a11dc3cf86c3091a47a25f7c2c7054e3a0c1568491011d2f76a1684731e3612441638e82925b487c79c83d908863cd20c8c4b90326023403c9273015e1f7c3f1890711ce1ffc45e8471243e06444964b459ea63c9c23982c709223a32496c4b900f21dbc7208f171e221e9467e8e13072615247584191a43e1f7c4838881011a248c0c887a505122ed20c8c4b9019602fc046807903223d4ca168f268bf71e942fd49238fba24143e28007122f0a240354471811a3d3478787a519fa0e6c78f93cb1dfa0a0c5da442385fa02e405f80790912122c2488f411d0e0b1c02b8f1f282a0272150c079000e11c40358f1f05064f2c77e4193811a01e4393871f084212f40c992730d060a8479f8f0b0cea02bc7068e090fba1f84369890511f2224443b84eb0be2082a150c19324e612f40468079031e03fc05787df0fc21f8c48388f911ce1ffc43b88bd04160a840798423010a121c01280cd06064e82211c7e111f221dc3ef890711021c7c21087270d0612f40468079084610a4995867508e61f66a1684910ce33c141638e7c88470f6c2118f5308f31e9470642a1897a10843f088f910ee082c3ef890711021ffc3ee890511221f1438f87270d06023415080850906121c24483d509ce495c21442a189ba1e143c4863f097a10840468079054210a4995867508f23c5c76f86d118d10a860468079000e00441ed842300d2066c77581ef1bfd082e2108917084d064e25e8421011a01e4393871f03263cfc78592730d0619d40578e0d1c121f743f086d3120a23e4448887709d617c421641b19d060b1c78d4193897a108426e807924e6136c057819300f202bc3f188e7117a1f7c48387ff019602fc046818f274206449e582ab0a9e3ab410a89b51d61064e3f088f910ee1f7c48387ff0fba241444887c5017202fc25e808d00f203fc213842d07aa001c008848500d2066c24481510356139430681ef0cea082c76f408d81fe06c40c9808d019e036406d80d101ba28cc5768bef060e200c03f8eed09a619c2046c0ff19da4a3c0468ced279a) (q (ReplayFast.packedGroup 6 0xc0405787e5117e23a43f188e7117a1f7c48388810fba24143e2808d0bf61e9429e85f70dde137c40d84729427064404193a71e0e0a4c180808d00f2032c26c82ab1df23ccc10a82830f4a20844dbce130da238521cac191072a248e08f83cc90e74c54704439590e64f34a01808d032213743c287870e02245c1ca8079015e1f743ef8905120e224444089231e361be42468a1b09ce3a5479c492390e64f34a018079015e1f7c483882f0ffe1f7448288910f8a02340c884dd0f0a1e1c3808917072a03fc4db839b124526de37c8e1509d61e9430686071e4d21ce0c88395011a01e493980af08421c7c393868309ba1e143c3870101fe1f8447c8877041614f430586a70cdb1be433646a788421c7c39386831e523c1c79983dd8f4a19d470643c380f20644a0980af0fbe241c3ff8293011a4f3c0cf81011d690e7679c86a91c1d0e56046819107864f3408f84dd0f0a1e1c3808917280601e43b780af0fba1f7c3f08905120e23e43e288910ffe20bc43b887312460e6c1ce83951c8e1be470a8e0f09d6139c353869d0dbe1744214842d0ea20f748f44923811a01e40cf8cfb0006003c03583130535245e9e78cf919fa1b4c67d487389ba1e143c387011e363c6437c8e151c1e1e9436f8f2725da135c790482d9e66153c75a466d9c2a383c36f8e0a87870f340c883c707860a4c03c80af08421c7c393868309ba1e143c38701011a248c48b88731e2e3c2c26b839b0cda4cac416491788421c7c39386831e0e4f3c48b492383220f1c04684a310e62844785487380f20a1c33a8cec8947284479443c7879a49ca1e1c191019602fc0c784dd09460a9c15582ad0062108403c80af0fba241444883c710e60f0c26d4873890a12243dcc6f909cd128e21084a2878f3c1c4db8ef88323023407f819100c20c141e384b90982133426383e101ee033450f86e3142d0f867ab8f4f1a22181a1e3c191060a03fc1e783c707c2064418293cd00c2023403c80ff0a9a4a0405787e111f21fd43cf87b914221b5a3cfcf3b01ee2cfc49180cc8daf3c6c79187a501ee287c066454d8dae11ac23b85479422184223bcf3b09a23cda235cf2309a23c7a1e3c191060a21cc1f08191060a4f34046807901fe0f1ca0180af0fbe241c440854d08d601e40c893cd280611da1e3c3e103224f3403c8547280602bc1e38f3b09a63cfa1e3c7df120e22041f08191279a023403c8a13078e134c26b848d1e9d151e1f08191060a4f34046807901fe500c05787df120e22042a3854d9e363cec59f848d1e71151e03c8477815e023450887e311ce22f43ef890711020f840c88305279a023403c80ff0ede3c8c72187a50bf62cfc67e8e130bee15342a38f2107320e4c352869b07b611cc2e891e887c7182c679860687c311dc1f18191060a0184046807901fe1e7c94080af0fc223e43fa83e10f723cfc79b921f1022248e4918f388f730c149e68061011a03fc308860b0c0e3444319839b19f226c435488111e8d18ce29e8f1f0ab23acc792810102c60522308cf4d1e4e487c31943e180f206443cf9281015e1f7c4838881279a02343b786111c8e3c6c79b921f07c23ce23cfc3e303224f34046807901fe1e7ca0180af0fbe241c440846b1e363cfc24686071a223ce2235c7e111f221dc3ef890711021ffc0c893cd011a01e407f83c70c16181c29e8d11084e11ac00887b8878f023403c8f27078e12347a9479f87c6064418293cd00c2023403c9403015e1f7c48388810c223c6c2468f39010a4cea308c3e303220c14030808d01fe184407980cd0f4a287a308c7e311ce22f40c893cd011a1e9467e85f70736185c77043e383220c1407f83cf07c5123e9b881f8891b0f6ca164477832203fc18283ce87c718440c893cd2806023403c876f015e1f7c4838881143a391c78d8f37243e136479c8f3f07c31aa45ee8cf91c2611dc1f083e3073a0e543cf848d091e47a250ec191279a500c03c80af0fc6239c45e87df120e1ffc308808d0a9228741cd8cf919fa1aa436f8cf70cfe3d3426b8f46943b3c9c26c8f1e8a934f3403c876f0f4a33f4709839b07264d7c72185491d6518460c893cd2806023403c80af0c221f7c4838881143a3cfc26b8f3907b62f7250ec191279a500c03c80af0fbe241c41787ff0c2202e4182808d14260e6c0cf800f2875284e9e68f2709ae11ae3f088f910ee1f744828891279a11ac7904611811a01e405787e111f221dc30885e908421c7c394856b1d72153c6f0842d0dbe3792308c079015e137421085e909b602e4046861114230e6c3d28cfc8c231f8c47388bd08ce13740c88305011a1e942fd85f70a8e1844a0d492d860e21ce07f83ce832303fc3fe8190832f5004057419385ee49920c8c08d01fe06440c98f3b01ee065c25c938910e649fa0cbc19103263cec03c80ff032e3cfc51984d30c1649cc29e80af0fc223e475c87f51a0d065e0c881931e7603dc7238f0b011a01e407f876f032e49cc05787df120e1ffc417888110e63cdc031921f1e72248c06683031e36086c354942d19f2384c14e847700220f841f1839d072a1e7c361819b0bb247a2491c0832832285a439cf0b0e4e1c7c21086750d0628445098e0919ee383406686d30606382c78d831f0532305a0cbc19103263cec7858079099e134479c8f3724e60f6c33a92fa8327) (ReplayFast.packedGroup 6 0x136c2b5848509121844251922d00f602bc3ee89051122139c27286d11c1a17c46ef461188421c7c393868306023c9c78b8ec31d4e01ec33a821b0bef0d9c0aa92c91995128e18080dd011a238c25185b500f602bc3ee87e1120a23e444888770ce516d633a8f048947108438f87270d060c0406e854d00f6128a2a6cf051d661e941b38cca88f3037425c80b901960234471830108f24f345b79373015e1f744828891266111e604683010842037425c88e30e4e1c7c3418ec90cea16d49b984d71db6153423c45b5811a4f2c1638ec71cee0a0c3d8454d811a3b2433a84210e3e1c9c341830101ba137425c84db1db61e9451584a3815e1f743f0890511f2224443b85b488ef153ca2e44738e561c7c1ba827c88e30bf478243d381024a2c0d4802102060f4c066443f811a03fc06c80d101ba3bb474592ab1dad0f862a7945d1d490f4e07480f303b50f0e94d87c4873b023407f8ecf1e36087e040821e872b023407f8ed3043e3c7a12fc08d01fe3b54790821fa5ca06a20c8c07d17b64bb2046c0ff011a064406d80dd043e097ca088f2f24ea4b0c08f83c31e0e11cc795425f843e064406e80d101b2029c067808d00f203fc183880309f20f4c7768eeb1cf20d6c03f82c724b2033477084d11dd2123444188f90fea47dc755421f8322037406d80d9011a097c10f8aed09463cca10fc08d0322097c10f80dd01fe0e5418280610f3e11dc06880d914664a2210fc0ff011a064406d80d101ba087c1ca8305167e097c067839b19f226c471c84d314224f8a1cac25f01fe02340c880db01a2037410f86111d0649d479c86a91a9d097e0c880db04be037406c8aed011a03fc068821f282201fc78c93a70d4e4baa12fc0ff011a064406880dd01b22adc0d8861100c24f341828f270dae48b42a6421f8e4e1c7c7978f3b0de20e6c5088cf919fa3d5c35486df1e9e33dc90f84d707c21a0a0c8c08d01fe064410f84b9015a0e5408f8c2f073a132c9a2825f281a0a1c2fb4395811a10fc2a4821f099a0e549c48f3f243e132c2384611811a0f1e395871f078d10fe10f8395011a1cac38f84cd0996131ca068083274e0c6c238921f06f64f7c79c43c786e64f7a1cec21f099a0e547ab84cb098e11c490f8f4e843f0644046839d087e047c1e3821f052217de03287270e3e2dac5da8bb10dbe0a6435486d3175e487490f8682843f064421f811f078e0e741ca808d00f203fc393871f043e17dc12f8f05050e2ed45d886df0da62ebc341842126be02bc3da92608bef03fc936843e843f087c791447d8a7a182a21fc079073a064421f93cd27da02bc3ee8905108602349f682911a9e3554369831c887f0e541ce808d00f249cc05787dd0fbe1f84482890711f2210c3ff882f1102209423e85f70c223cec79b921f1e7250b41ec843f1e6918460468395052615349398079073633e40cf800f05360acc99b9349011a0e6c67e82870cda4bba2fbc47d072a01e493980af0fba24143e2839d0c2217dc79d461188fa0e5430893171e1d184603c9273015e1f744828843073a023414386110c662ed4336c6d90639184623e808d26be119c3e487e70c2118ce04180af0fba24144218821042a39ea23ec07924e602bc3f088f9104a0e74210847d0c660e6c78582870cea4bba319c71f0e4e1a0c0468cf919fa1b7c67b447d8e3e1c9c210868324e60e74046807908fa3c2c78d8287010619d470488211c1a085436982a985520ab4930447d811a06441ca866d00f249cc05787e311ce22f43f088f910ee0e743198f05103611f44228f169037032c59e463380f249cc05787dd120a210c1ce82871dce1c7c39384210d060234319466d8e3e1c9c21086830f0a1e1c78987010c6719d44398e0a8bef3cdc7858287087e4dfc79a4549873633521cec3950322023407f8f2f073a047c78383c31e56309c239c4d104be3c6435482891761097e185825e8787047c783878b0e4e1c7c3c384210cea1a0c7048cf7175e0a0c1e182930d520a647968c1724ea0b9a1e1cf1906163be21cec39503223cbc97581911e5201e418080af0fc223e443b8395011a0e7479786a709a611f21ced3cd07863c621cac4c10322248c26e81910f0a1e1c3808395011a01e407f84730a9217dc9e69403073a02bc3f088f90fea1be42fd8cfb0c220e6c319860a8bef49cc23984dd03221e143c38701072a023403c85f71e160e7437c866d050e020c335926110420ab49c145f7a4e601e405787e111f21fd43ee8905108611cc26e81910f0a1e1c3808395011a1be42fd831d050e33fc78b454988e613740c887850f0e1c041ca808d0bee4f34a018549073b3cdc78d86f9243e0e722a4c079015e1f8c47388bd0fbe241c3ff93cd09ba06443c287870e020e54046881b09b21524308481b9e3e1be41cd8cfa8bef023426e81910f0a1e1c38084730bee487c93980cb017e01e440d8f0b1e721be41438e0f24c21aa415682a71e35206e04684dd03221e143c387010bee136406580bf10360a9c15689b70bf63c5a4dbc079122f0a1c931481b89ba06443c287870e020e5404686110bf71be43d28e148bef1c9c38f86830cd911ce26e81910f0a1e1c3808395011a01e47948f2b122e487c1808083274e3cb40578f070fc223e43fa8a130bee3ccc3d289b708e517de07f860b0a7a156471d447380f2))) (q (ReplayFast.packedGroup 6 0x49cc105819701a2131c9c282ad00fa020407f81a9020603ec94581ab0bee02bc3ee87e1120a23e43e887c50fea0aa421f94071d623a5c04581551cfa019c165936c887f01f43cf42a99d6a3a6c3198f06832f02342358ecd1daa3b2403e84c7050e036c041808d11c602bc3f088f9104a3aa41b3819704ce1b4410a82a884bf082c12f93cd08d617dc235808101fe06a4081830108424c1423b843f0ce63c8221fc08101fe06a407d830108420234471871f0e5201f49f980af0fc223e43fa843f0c16181c29e85670c522d540a4443f860201f405787dd120a1f1404688e3010203fc0d4810309a61aa421f447788d6020407f81a9020603ec2109305011a238c241807d015e1f8447c87f527e61aa474c84771e4d120e7908ebd1d463d4c03d81550a9e1da223ccf2d0d523c6212fc20b24e61a9c04080ff0352040c07d802d0e3e17dc210872904be0f8c939820b0d4e02042fb80ff035200b407d810304be108498286f1015e1f8447c87f50a9a082c93986a70de2020407f81a901f61cac38f837b0bee1084982847909064e143cfc2ad122d1bc6394871f084215ac393868300fa3af47a9932b0a9e2812241cf2d27c23ad4416807d268111e635380810bee03fc0d4802d01f6040c12f8421260a120c23c8f2d00f6086c99593ae84bf032c155825e8d4f1084982808d1daa3b2433a807d011a3b3414380db06ba065a2d9cebb0d4e3a822d6c5b30b5a47a236bcf111d7a3a8c14386a786ce055466146118c52159a2fbc0ff01b2036c96f941089070f6c261807d08d2020407f81a9020603ec05787dd0fbe1f84482890711f21f143d987f5104a0e54241854d9d623a5c99f945c8907020407f81a9020603ec10d801500723a6c747828706ce49921cac08101fe06a40818f191d323acc1ca8f0488e7504c9f68f18887f10fc74c8eb307a700e4a2f439582aa4cb2105c08d11c603fc1058ecf1d7202040d49379005e040c74e8155072a01ec17d86a91e72121c25c84cf087e4e621cac20b073a0c0c78d420b81fe1e243c3839504164f3418283d308e611ac26e80850906121c5a18e3884170e5404680ff04161534042921f090e3b4c01781a88a9b082c9398395011a238c07f872b0e3e1534040928b03520f4c1bd81ab01f6040c18185f70c1614f430886a91e223d1c75e8ea30ab20d9c01c81551ea2052c3f889050fd2046c29084431e8518460688f208bef0c0c04080ff0352040c07d808d11c603449af831b1e223af4751821b0f4a0d9c0aa8c83028e0a643fb8be711ce0c7c4138ccd0da209b2068c08101fe06a408180fb011a238c03e84c70d523c1474c8eb302aa0d9c0a387f711ce1f8c05780d901a23b849558e7e8a9b023447180ff1da63b2476a846b00c601f4263808327960b1c1818bef10223b1c73b8edb042e0a0c06887a510421b445e7420b872a03fc105860b0c0e108438f872919e5082e38f872708421a0c9398395011a03fc1058467010a121c01783d5249a3b6c99184cb0f4a10a4515887711f21f8405780d1087e49d473b420b8e3e1c9c2108683072a023447180ff0e561ca410585f707a60dec2b5830308f21aa49958f531d7a1e942a645f78e3e1c9c2108683011a03fc76b8ec91db611ac07b87a50cea020c1818a290199082e2109305011a49cc1ca88e301fe1cac38f80dd0bee02040d483d306f603ec081830308f2184403d80af0fc223e443b820b0a9e2f622fbc0dd08424c140468ec91daa19d40c843d38f161e241e9446b811a50ba1cac39508d6032c06293cd08e602fc07f81a9005a1cac38f85f688e7023447180ff1dae2cfc9b9446b811a0e5435380cb017e238c07f927308e61b5c0d4802d01f6040c155846b0d521bc490f8b3f1e911bc612f843f09a23d1a36bced709a23b4a353c0cb017e023447180ff09a6135c76b8f4f03521aa401682ab1e4511ce38f872708421a0c1ca80cb01fe1ca42398b3f1e263d5c33a87a51d7e15ac2a6c54f1be911ce0469273019602fc47180ff0e561c7c23981a906f600b407d81030556097c06c80d108f21aa477592ab1d1111e638f872708421a0c79385b50a9911ce25c80cb017e02344718ec91daa4dcc03e93cb058e0aac7638e77042a03444da43958972032c06280bf01fe037423c83950dae4f3418086a7035200b407d810308e61bc4233921f26be3aec750807b02aa02bc9cf87e106b64b42378c4dd086e136a36bc47924e61b5a1cac0cb018a02fc04688e301fe204426b83950d523d1a36bc0dd0972032c05f80ff0d4e06a401680fb02060aac12f8467243e4d7c7878ebb1d4201ec1b381552595097e25c808d11c6097c03d80af0fc223e43fa86a91e223af43198ea284bf12e406580bf00ca097c7828eb300fa0d9c05792bd26a91a9e06e84b9019602fc04688e31da6487c9b98ed527960b1c153807d1d8e39dc15680af00761244988808e8ce73af4751807b007205549cc44798e561c7c23c84a3018a02fc07f866d835200b42fbc375273d128e06580bf01fe06a401682ab020603ec395871f06f6128c26b8301011a238c2fb85b50cea4d22319c36726a517de210871f0e4e1a0c06e84b9019602fc0c88f1104be3af4751821b00f617da251c72b0e3e0dec21087270d06032c05f80ff035200b41558301020603ec01780dd09ba12e404688e30e52) (q (ReplayFast.packedGroup 6 0x1a0c3c48787063603fc16384b30b5a0d7c31940ff81fe3c9a1b4c06506d2394c22883e301060c0c155802300ca0da472980ef019a3b2476a8ecf058e1e2439587270e3e1e1c3418ed30cea0dec75483670bee332c25987a509a63b6a1b4c06506d2397c22883e305260da40d893cb1df6010478593891e7201e4939808306060aac10a8f3707b619d475c8101002a1ecc48387df10ea02bc97480d701a628cc79f436980f20f8c04183030556008c15382ad058e4f2c1b4855108a2019427d8e648aa303dc26880cc89f7131c2a84369a4e60f8c04183030556008c16387890e561c9c38f8787260a1a0c1bd83690bd216d425984fb1c923c4475e932b1e9e3a241b38cb7199231fc65080d70726087428491ec89f71e1c3c482c709661c7c39386830c6613ec353c7870f1212cc1b38ebf1cea3aec2488ce70cea0eec6d74633858e0a4c2fb86730ce218cc78945f78bee32da339c6751e923a1c319c49119461b7c65245f7999211b4650436987c6020c18182ab00464f2c16382a7055a01e42fb80ef06d203322fdc39907261e848f445f7a60a0194732855107ba16d607b84d301990f7638f87270d06019472c8e6323ea0f7473545b38f6e1f522d6c7870f1212cc1b58ebf1cea12446728d9b0776326a2a8c0651cb2399c72b8e4d05fa010424880d709074f5c04743e3a85e120c1f185510b590f860328e5f08421b941f045ad80ca114472f45518e561c7c1bd808d073615447888ebd043604041b38c8319021e9436f8f5304da136430588290a7a22fc3fc814e8aa31cac38f837b09d215361ae84fa8a8f151c2db836b06ce3c5a274c39b15e10f8e241872b0e3e0dec393868307c63ce47858f371d7219d4354933887c71c7c3938683090650bc395837b07360f8c7888ebd26560d9c63f43e3890650bc395871f06f60c6c1f184d309d10f8e38f872907c513a61cd84870a9a13a463e454d8e3e1c9c34184f909f70d7c75844f986ce3aec9f984fa89d31e243c38c8108da31ec251c45b0959121e0328e591c7e394218dc39b0e561c7c1bd93df0b6e0c6a241d42f0e561c7c1bd808d00ca396c78d8f211e0a3acc1b384c708e2108414b84d90c1614f410e844b09b2182c2ac860700ca396c3c487850f0e3c8c32180d71cfe120c22284ac8907012c03f80ef0136080c0e493a8852f3c9c14b84778f4a32f2238ce430e4e1c7c3b78f1f0d0616d463f8cb719963324235c399072616e42d887a1072f1a9434d91e887231e8c1c883970b5910fe22c84ac87c3112c1e9cf3f1dca1e243c2863f1e76185c700439d89fa190a1cac88504410da623084da86371aa437b420b9e9e038477541558b6e0f1a07fc7270e3e3c7c34185b51065034607084611e45023604682f905ee3c2a046c4711e350196068806502aa023407f928e82ab034407f80d901ba055427c85f6811b019404280ff011a06a4017848701960c6a046c0650416487c068808d0e4e1c7c7648ed31d9a0a1c1788683099619d49f5897326b9082e67480d080cb034407f928f01a21cac38f806502aa17dc1bb929c82ab036c06c80d1011a4ec4762406581a203fc395871f00ca0bb4959406581a203fc1058081035200b4971836902aa0234471806508f2132c26393450dc21b54371935f050e2dd414c921c86d3034418d830b06d201ec03e8f2086d30234471815501a2082c18d830b08f202bc3ee89050f8a0e5435492b11e210c6e07f83cf01a1082e0aa808d1d9a3b5476484c7050e023476a807d01a24d742354155925a034604680ff041603447678f29010206a42fb802d005e03ec08181551e72487c24384851e6e032c25c84cf09ae12241ce82ab280601ec1f080ae82ab023406888e302aa3c2c154d3cd2831055610580d11e52023475c8ecf010203fc0d481031d3a05542fb932d0f8a24143f887dd05e201f407d80af029212e4262853d0c163cfa068c20b01a20aa49e68473243e0214233808d01fe1c7c3c287870e520da46138ed326be036c0d4807b005e121c24284b9099e135c24480af1e921c0418d856b0fba1be42fd87a5120a37ec44885eb09d10da690f808501fe1c7c3948369251606a42fb802f01f6040c24384850972133c26b84890ad60f4c1f080af00f601dc7598f271cfe4aac9f343e18fba1f8448288f911221fd43dc8ebf07c23d5a1e9c1ab011a238c7998eb5105a3a6c78c87a50aa200e40aa807b05324f1c60a80971d010da604680ff1d9a3aa45b780db099602bc3ee87e10fca241447c88bf112221dc474836910020f54213853d0a9e182c76d4369811a132c76680db0f0a1e1c26784d71dae1c0476d83690bf50aa6105846901a2487c0428467011a03fc1548c271da63c3c06d81a9050e040c2d942a98416034490f808501fe1cac38f8729055206a41bd802f090e128c26784d71d7e3c4c7ab856b06ce1e942a78cb0855311a4233808d1d9a3b2499184cb01b60a1c12fcced0f7e065e005826881a303449e6846b010203fc0d48103041617dc04688e30602097c03281971e8e3af47518f210072055403d9249015e12e426084cd0dc63d3c7a991f30c1615640c28a80832f03449e6846b010203fc0d48103041617dc180807d1d22023447193cd27e61f7448287c50d520f4c74c40d18416097c9398197010203fc0d481030bee034436b8c2681a3) (ReplayFast.packedGroup 6 0x338a1b4d37d255a498c369827f19320d9c756430f8e561c7c1bd8f071c8a4f8414dd3df0b6216e43b783c726f906c6395871f06f611a423c81b11dbe3b84755836709d106c69ef85b10b721dbc06f937d08de4fcc35486a50d36390c7828367043a31e464c8751285506663c280ff08d201e40328789033239947888f2d1dd6037c0d8808305363d4c187808706d2181c305858d0c860dac40a88e70fc64d84057436989720e62187cf2d1dd6037c03c878b0f123a240eb819f035e032c5838b010c0e1b8c3069394853701947328eeb00f213343d280af1aaa338c3ee8195120a203c0fb86170c2a3d3c22f8f5083630194732805f0f0a1e1c1878f210b5a0e6c03f80e519ba338c2d980cd0da6134c3808cde833303fc0cc81b105360da41cb8e3d1dbe1cac38f876f06f63aac9ef937d06ce16e42d883c78d4a1a6c63c85fb19310e5e041846900f201943c4878501be0e5c72c9345078e181c305858d0c864a4c1b543c78e4e1c7c3c2878709a613643808f130d064c1a1cbc0df010601e43c48785098e02bc3ee8905101e0e5c1cc86070c160dac5e043998106032c26982a7055a0b2c95f926304fe3c021cbc07901be131c03283970c1614f410e8e50872f020c03280cb09a60a9c15692c086d71834072804b03ee06ac278809a86d311a43c5878903ae067c06586070c16183429e83691dbe4fe473c80d5043a3aaa1b4c07901be0da473e81af0a8d0da603c8547035e131c1b5429b81fe0da414d8477078e01e406f8469098e02bc3f088f910ee055422885b10b72392c26387270e3e1dbc3418f4d07b619d42178cdb1ae635b43a8839907260e5a1b4c06523ea1f9c735429b82aa3bc20d8c78508d201e403287891cba3c1c61781551e6606c4303860b0b1a190c2258d048363134c26c8f2f1e560da41ed867525f1067e041878b0f0e4a7c15341998f0a03fc23480790e4e1c7c3c3830f08f20664238805f036201fc07280cd0972134c26c87010d064c241cd84f907c61f7c48387ff105e0a6c0078221033d0a6e072804b00fe1e243c3829b055a0f720d8c19901fe11a40d884d30c0e18342a444f98b5e3d22238c065072b3a7c72d419981fe19c423884f9094611a40cc83951e2d11e623c93cf19b911c623884768ce33c1423882968c67038c25f80ae8b67335467187890f0a3d4c2f985ef19a631dc66b45ad9e423cb43c58787256915263c587890f0e0b9c0eb85490b5a16cc1cd8cd50f121e1c66e846d199e17de22a84b48b6701949578e4c8b5b0e6c7718e81035e2b8a2a4c0791e3239fc77081af01aa151e0fb8b0115f2205423792d689f71f8c057447181fe11a403c84f909f60e6c2a383c70b6e3bc406f8cdd08de02bc3f188e710c611c22a3c1551e6513ee04384dd0f7a0f1a27cc78b0f121e1c17381d709f20e6c27d8cd50b6e4abc74644fb9dc63a0479981af0b6e2ba227cce7f1dc23c9c0d785b715f1128e0328e5b23ea1522243c38519c111de0aa8f1688e30d749fa43e389764cf21eec4a301390dae10e8e74833b181c5e0860a8333039403c82970736086c1ee87df120e1ffc417829b055a4c3c0d5819d033204041b543dd86d23cbc7768f5701be4f921b4c4bb015e038c0708ee2852f1e143c4863f1dc23c9c79185b70c2e35220d8c72b0e3e0dec0d840ff80ca1cac38f872906d202ec06380ff1d9e3b547298ec900fa0bf4a1793cb058e0a9c2638ec71cee0ab402082970906035c0698ed7281617a43d2845f06f63aa476c856506ce150c658429780ca394c24984911da2115476b40ff852e019472f845101fd0a5e07f8065052e11447324297a4e603fc1b4878b0f121cac38f837b052e07841f193cb058e075c1ee844b00f2019472c8e511caa395c7268367098e01040d780d315c24c4c2368ada87bb0da406380bb07c60a9c15682c727960f7407f43e38e561c7c1bd80ff08a20f8a14bc72b0e3e0dec07f842106d2031c05d829727960b1c15382ad07ba112c0328e591ca247d4735836708ed0f7603c845109f50a5e14b839b0a8e2bc214bcf051d660d9c14b43958b6e284218dc5a50c8506c63c587890f0e12cc0eb8395073606c41ee83671e263b7c18d8e7c87bb3aac75f831b1ce90e567918ee11e0a39fc7598491035e0d9c56c431b835e124457241b1990231f42368c7a81ff01e41b4930524e603fc79c8f0b1e6e4e3c1ed86751d72040418d86a91e3606c49e58efb008200543d989070fbe21d405792e901a61b6a18dceb90e561c7c1bd8f0b1e6e19d43938683267103fe38f87270d061cac18d80ff06d21c7c393868300f2031c05d878b0f121cac1bd839503c20f7414993cb058e0a9c15581d7055a085423884871e1e3ac476f86711de60f6c08081af0082034c00a85b30115121e032836708c23942238c06508e2118472c447188c201947318e4d1caa19d40d78ade87bb11841f1439581fe11841ee40ff8e3e1c9c341872b01fe0c6e788932b06f63af41b38c9081ff0da4939871f0e4e1a0c98280790e560dec07f81e10636021c1638471090e19c47898edf07361aa4070839519f1121e1b384f907363aca238c4e908e10f8e0328e5b0736121a18dc71f0e4e1a0c3c587890f0e12cc0eb831b1e2639f476f849119ce06bc56c83bb162d0c6e3c3878909661a9c33985f681ff1cac38f837b0e4e)))) (q (q (ReplayFast.packedGroup 6 0x3c2c75c872b0e3e0dec040878b0f121c643c2872900e605541638303055600b492681a703ca076c79f817f1e7a1db431e856506c2473c30a8cc082ab063c395871f06f6506463240ff82aa4f7a068c0450e561c7c1bd80d1041649cc077805f031e31940398151033e4e141638303055a0ca423086f30f121e1c25984510d1a03fc110419f808a1cac38f837b01a2067c393872b046e017c077820b00e60204393872908a2118c22d818707ea040c019419f81a203bc0cf86ff052d082e026820a852f0344077818f18ca1e243c3819f0d1a114422d84ad03320886a0e932b1921067e0408329033e031c9c0420b81021e2c3c4939683334f7c9f9846d033232120cfc78b0f120ca419580c705aa066e0ed928a83330d9c3548f0482ab11b40aa835f190903fe03e80fe830311b464240ff83324f7c237846d02aa02bc07f87dd00062414241889109ce3a2a0aaceb106ba321207fc0af0fba1f8448288f911221fd4273814706ce3c4a068c18f18ca02040328e591cca395472882fd00fa0d9c26386a91cb64e149e582c706060aac1568e571c9a00b406980410906493423681e5197a1e94735404581fe4f34a17804501fe03440aa8f29279a3c6c79c878b0e561c7c3c383750d52060477d82e3055e0a2c5a841819e52018411282790d1a067c0cd415580ca397c07680610e561c7c182811986ea511c13d4045808a0e6c395871f06ea3a7c75e940518f10116068806501fe4f3472d80ed00c21e2c38c872b0e3e1e14022804b00e63acc1ba818102f64fa43b68353192e2d7c1c58c34808b03fc9e680451e3203443c28f210f121e1c73f926b1e4e47cc3808f2309661be42488d20808b034407f93cd16de01843c5872b0e3e1e1c0799403008a04640aa820b055a0ba4025807302a20dd49cf8215278620c447c87f51d3e3af4a0293c4841703cc9dd411987360c149e68b6f00c2019473284c709461aa40f091f319f226cc1108811120e398c3ef88e507b60e640328e6701ae393435489b3098e03cc18280610f121c64394832306520ab4379829f0dd620d433588bf04ee221c00e803108ea1224245809b1cc2072434984570a6a107a022c0d101e603fc9e6806100ca1e2c38c872b0e3e396c0aa8ef50416012c0398eb302a205ec08093e9278a0d441ba8e990fe201141a48905186630dc3f481950231082e07f80d1279a055407983050f161e1ca28415580c25102068c155033e055479c80ff279a3c6c06886a91e521e143c38701033737a479d415581fe4f340aa8f210736338c66e86d30dbe066c66f415581fe0a6c2308154833b089412a415581fe03443c2829b279a0dac1cd820b052e01843c4872b0e3e067403981552756136432186010c0e10e4063837504f506763c48785016a02e40ce4155a79a1e1414b80610f121c7c39480732756190c0aa436b8f0a1e1c380876f1e32390c79186f91afa35d46a8846b19bd0a5e74f829684171e243c3804d00964c2c0289367096a2ba4575846d15c905562b3860081a303fc03280d11cbe0dac0688f3901fe4f3478d86a900ca397c77287890f0a1e1c79d846308b63cf432184ad1e6a18742458d9e81a303fc03280d11cca0dac06880651cca03fc9e68f2128060c145b783691e9e082c26080af02aa03bc18287df120e20bc1cb415580c20e52068c0ff0536055474f93cd01a23b820aac0ff05360dac0aa4397a7e24f0a1b5c6ff06d1055607f93cd16de055414d940306d60da41cb845107334c14057439781de0c1403087df120e20bc19182ad27860e5610a868d04ed0e4e21c856686d74f34a018f23098e0dac2288f1e86d70f6c05787dd0fc2241447c889110ee0da43798b7086d303bc1b2c30506510a6e03293cd072906660cc8eed01ae39e20ccc0e101a63a2a0aac0ff279a2dbc0aa8f391e363b9479f84c50b6e500c35483d307c2137479b848d1102241c3ef80af01a64a220aac0ff279a05547a98f2107361e94671415581fe4f349358e9f1e4d03fe0aa80ff03323b34767872b0e3e1e143c387011dae1be41bd81b083371a3466d419980ca1184729415581fe019403c81551cbe3ce47858f2905e206640f593890336078451980e30df20f8c3ee87e1120a23e444887f50536054475c830f86c24f120cdcf291e163cfc2db819b033f01942308e5e83370a1479f80651cbe03b417880791e7618cc3ef87e1120e23e43ff87f5104a3ae408083610336099c0a381ab271e0544104419982aa3c2c07f8f2905e2019472f80791dca037c9c480af0fba24144218285063a1be42308f3a82ab01e407f806508d206640aa81e123e6067c7328f2d1e9e130407186f9015e1f743f0890511f222443fa829b02a23af4a0e93c4853703b46848210833f03fc3c28787033205548f987010e561c7c187837303621be40cf8f128363337c6be83bb1929067e9be86d306ba32620aac72b0e3e05547a987a506e6507464c41558e561c7c0aa8f171c960dcc1ae829a833303fc23480790e561c7c0cc80bb018e067c7888f2d1dd6037c1bd8ebd26fa0d9c63c8c9907361b8c3698f21271a4ab20cfc199018e02ec07f872b0e3e0dec0d882a7033e0b2c1b28edf1c7a3aac1b3829a86cb0ab4395871f06f64f7c2d885b908d201e43b7830f01be4df423786a50d360da47208eb105364ab436983650726) (q (ReplayFast.packedGroup 6 0x1a9c30f437988c6461a0e9c1c903a50dc61b8872506f11f7e97a84288fbb4d2c03547d3899a2d9a241c07709051f463b8931c8f93034c9894191898606422b4c12f0ad11ef603d93c28f77037427247b7897e31a23dac5e927cd087617e821c8f67131497447b18ee24c7a3d3c0f323f5154603185508f4712f421447a18eee4dd23cfc06523e91e0e3b892328d5b1dcc35645c38eea170a2dfc7750b7d16ee3ba85ba8cc31cdc33046638e6e198a047c077011d0a7603d829c811701dc045447580fa11d2048c07701210d2e39d834a8a531ce429445278e72149a292c7390a490e7e3bb839e8b831dd42e045bd8eea16f23b7c77523b90e8e3bb83a287431ddc1d045238e72148a3b6d1d51605199639b86648cbb1cdc32e465f8e6e197a38cc90111e51c5648088ce8a73243429c46f7921a201a378c8f9103d1b9e47c87ec8dcb241499046e1920a21fa36dc86910bd1b5e43488548dab21a442046ab90d22032353c8c711891a9646388b88ce7231c4524671918e223a336c8c7101519a647688dc8c6723b444645fb91da2342251c919094517de48c88d68b73219c47545b390ce22ba2d8c867113516be45f88e88b5b239c45e458991ce20522a6c90710d91526483881c8a8f24543c1453b92261e0a29cc90b0f0514de48487828a6b24443c14533921e1e0a27cc8f70e2913a647a8714894723bc38a40158f76005214fc0d9053d08062f18200891b039402592a4890b01849cf44818eea4f0223cc7710f4d11de3ad858888e7020c91142a381060a8a050c07f0141027603f809c86ab1d0c1aa43578e860d5a13ac06104e911c6042848088df0214242427d80c209f213cc06104f109de030827684f7018413d42ab81060aaa152c08305490a9e04182a688d71d0429a409b80fe026a04cc07f0131027e03f809e88d31cfc334444b8e8214ea21fc7410a6d10f63a0853287c71d0429c43538e860d4a1acc74306b10d463a18350834702040d141a1810206820d3c081034d03fe23380fe87c3019473543dd80ca39a21e9c0651ccd0f360328e64878f0194731439980ca39721cbc0651cb50e560328e588723019472a436b80ca3942163c0651c990aa60ba81f4853f494c033429b91da20f20e9c0e7041107460e9879b03a10a5e1d986cf05c5088617980df062d082e36784ac83e7018c21e41a983c2182a0cfd2cf10c1066e45f886483030a140c0419986c2330a0c0c2891f5505561ae835f212d03fe1e6803e815f019472883611cb102362f88c1080e7219c4444045809e488201fc0650f161c64395871f0f0e01140c7808d06ea319401f8e651d7a501402f8c7900e64f34790829917be0b9c1719377009608941a992a904f101ce395871f06ea023401f8ebd1e5a03fc788403f808a063c395871f06ea319401f82a9007e3c2c01f808d1e520a14022818f1d720d840328e5f00e60774955872b0e3e0dd463281f316c611b45b0403f808a023403981dd25564a2c0de818f0e561c7c1ba8c6527be11bc2368155279a11cc01f80af03e60d7c0c0403fa79a01f475a8e8f1cea3acc01f80d50566120a0aac045031e1cac38f837518ca023403980af03ba4aac3c487870a9a06a40c04073808a0234039819b0e561c7c1ba80811d723b94794815d01fe3c2c9e681551e36069c0d584c7252903fe1b0828516bd01ce022808d0336067c105805f031e1cac38f837518ca1e2c04087890f0e03fc0c093cd02aa49340d380c7016a09d4039822502a20b8c04e81db02fe0d7c0cc4155820605540d2c463030d067e022820b00be1e243c381a5016a01cc0f99377033d07ce3c48787035317dc25941a5808a02043c487870352040c0aa819f830e117c21f419b8e561c7c1ba808100ca397c72e8e5105e60d7c0cd8b5f274e0a1472c40af80fa077494581bd03564aac0328e5d26a2393472782f3007e067c04587d3120e1f7c1f180af1cce13148f98e6a833f019415682b3270a396a0ccc07d011a4f3423980450dce06620cdc07d00ca397499a8e511caa066c72780fd02a6067c0f28e6b098a02bc3ee87e1120a23e440787f503f2051c0a4835b0bd64f7a0cfc0651ca201f494581ab03e6204c40a88f911ce1fd43f18149015e14f425c84c50c1639aa0cdc0651cb6397471b878b0ede1e1c9bb81031c9a0b9c92682b317fe2fdc0f28c0517d21a8c35583911cd506667558eb501be02bc3ee8905101e07e40f98ec10c2a06ac76181e525150556105805f0f161e240399365016a066a08cc0fd02a6051a046c08d00c20114040872b0e3e04640ee866c82330234182806100ca1cac38f81551cbe03bc08c4155811a0c149e68061008a063c040878b0e561c7c3c38375034a319463a939f04f60ba40aa801d005a19ac9bb80e926ca49340d38187065203240f2809708be113c2ca86f303323af4a028f531e8e153c6444199831e31949ef807d08de06041af80811d7e3aac7618ebb01c250846344155811a4f340aa40d1810207942da408d808a020406881dd035200b49dc804501a2063c395871f06f63194046819928323ce20ccc08103ba06a407d801b004203cc955818f18ca055403981510a9a11843c48787096606647908ebd1e9e3a2403d81470982035c969418183024f7a0aac0651cca1aa472d40d1808a034479c80651cbe082c077805f1dca) (ReplayFast.packedGroup 6 0x45824bdc06300c2282c8b68d1112f61b644bb4a0b80c219d48b78545213928266cf8e0d0eb2018c2b180610d2e383c144916f22da42742a28a039406282c36c8a089c1f1d6434b897b12ee1b644b84e0d818a03043034e0b82ca3dca6fdcde11bf605a4704c15d1ed137ee6f0805f1bd33dcc0ab8f6c9bc305cc0b68161208528a61369283029d24be2d4892e928f0edc5144921928e24826cfc5a908ba030405982111b3e24ba6efc6cd049a248c1a84dd980c20ccc1bb4d9f80be367c7bc815d1f0d367e0b9816121093446031805f050a0a247d44c6d8f9621e4636419982c20662687c21704d30bfc1344d0d89ca1f763ee8894804b007c012802b0062474c21f4d0b8cfe2dba684c22d059211ca683c3e708e1341692282749a0304040a743f387e61cca4ccc2f704d925462c6863915e2476a49bc3b703ae21fc493c103249924864908937022e249a4a3c999128e04544a84999822604444cc4cff80c209dc01480cc99fb23f4466865c99f7142c67cc7630e6533de2ce924699e7192432e4ced8bbe18fa674c74723991dee2e7877a99cf1e643cb81d703aa014c04e4ce5866e04a41ab4ccd876e1b3c04b82e69997100c20a8032999301fc04186cd049a0ba2661c5a1245d33061fb843e997b175c0898c16997313c49014cb7847a199260ac6b5182932c62d4922e994b32947f2848b1fbd32962488493217d328e85c836122d532862c989169907168c917458f8b1e245a640c4f10c8531fe339852298fb11b48e84c7b8bca12ca63bc59f08d5214e2fd885298eb1d7c1c94c698bb616144804c65a0aa06bc7df4c37856e0abc8114c33a0120acc8a449a1934208ec120896e9343255c11e89a0985f192432f4c278a0e149260bc5050ae6149260ac649053211b4356482d80fe009c00c8081105a0742608c07f010602047f490df056643825f7c597122d2f9e29a85fb0cb908d63bb83a904692f7683481b320592f6e87d912b035e40b25ecc7c30a49247638c891c91cb23942994bcf9232148a5e3c735239a23f45e1c8cd0a721c2c32f4bc1836640125dac309045a09da5d8d27d028d2ebe1828b6e96eb015c04e439f8a1610f42218566846b1adc14c853710ae0e7a119c233046a1cca5b8c8b3118218825b7c22504ed2dae49683b701352d9e314860896c7131c1ed8675085d2d8633a842c96ab04bc1ac4b5181e62d3e0f080cc968b00bc55b91d302792d0e076804f25492cfe5a788fa911f177c2c2850b111d198e3248662967b12442458fc890e721cc2134b2d9fa2058c7dc4af180c6158a576c0f501ce3f3a41bc5b9106d2bae354847495d3141c8f647f5808e1fd2572c0830616033208dc521023601a23f5c0fd02023eea08dc7eb02352b86084924c95bf01740194ab78ca61d84399431d8df20c72519d2d302990cae19983b506a50c9619580b7064928ae8ec920c9453179404b81da943f1b646274a1d86be426a50dc6470cbd284e282856f0a491dee2828a128ef31dfc3bd8779142f191c98d491f8d4e247a509c56f08f21494450891c942304ac1a94a058bb61e724dbc5db0879051608181a0827f051400d813e936b1c8c91749738f521e72496c0eb0139248e3978468923319cc29d49178eb648ba48ac6330935244e2f785c70c412446359889a921f227c466865d0e1e148a2e1c5f30b852436126835692171d8c2b54909866623ba483c50b087d2416208844a873b1eb41ce49018a1611aa47cc33306a923de2fb883891eb166421e48f3882e11a2477c76306e923b6336853a91d71d8c2ca856491d31d8c2c5856491cf17bc2df48e591421492471c4df0d76126246ec3f70cb9235e328864f0065188e2fb8536864315ec2928523021e0fdc0ed84b703d61374311431f863e0c82446c5c91119234610281fd0199233e096846a918f045c0dc48c58daa0afa45fc5990c71201642b8804917b14dc1978857074522e69ce91cc915f0cbc1d1486580fa01dc432489b80fa01ec44d48a5826e0d62432c4df09310556432815506c2459a44dc6490d59223e09b846a911b141c2e0488986164e1a0cbc87b25ee49bc0cb9300910f01fc07380cc910b015c04d47b3884620041f391fc878710a41e1806a8783153c3d9921b029d0356179939303360f02047c0d50926010c047488181aa124c021848290ff177c0ed4877807a10a4439c3c300d121b68008497225921a633a903090cf012c04d486582aa42ca431c6cf096919062d2863b8c821e3c31d48618212068242fc367028d215608181dd037a0682428c253076a094c12a833506a5211606b8043092e023a421c843097e13248dd4843a38e12f48de48418cae1cca41ec5e30f3920d609e8833876a0d42417c5dd095920b60a085e303ad16ee38c88b50b75117e22f81868faf085c3eb927b04cd20a61998350904b03dca07481f89b207ca40ec8510695206e3e785b109d51bc61ae81928b6b0c1c0f385b4848b086414e86f1048920562c3850b248d204630e84e4901b0f5c213480b802610a2403c61d03e90b7e16f82dd0f391ffe11482548fef153c0a747f58a42046a3f8c53d0cd607ca172c3d708510b86172879905c11fb635c85388fd3015407382dd0fcf072c04c47e581d6129c04e43eb87d60fa439947e380ce49f49e246f18de220c20bdc0ed02f6013495247e18a76))) (q (ReplayFast.packedGroup 6 0x262c44d898711be1a942e0888d0a060f8c4c2409f8912027402980550096027c0d587730e76028c000807900fa01dc03d829f231243b48a28fa320c206fc41d911902ce019c3e5858903ea185c470429f8912027400e8473054a0c0c244809f013a012c02a805312a606ac03c807d21c645347c89059228206fc143829f22290b6e1a287970f261e343c386af0146000405580a900fa01dc03d82ad0d9a1b2416f82db05a2289c8c4914522ea226c11f88df063219c4423884d09324d2c2d8806b09d63e8c3098378907f26544328345091220fc05c8422907f0d14244883912da027241dc23f0476262a41cc6c913b90afe1a287970d5e01f403b807b145a263436283ad144a090415f8839107e22c4338849b09320fdc1fc84dd13f623dc511883b087a142c5034a1580f201ec457496d803e11ba47bc7970f1a22fa462c0b701720a9401884708c4721944ca86af00f201f403b807b0bd23a9c3118a2d131a1b145128241057e20e445885bf142920ee2cf859d11ed188e4ca88650bd23a9c39d86af00ee01ec3b98eb51076188c11c8547118a3a8a311c07b00fa451403b901b0e760d14311848914620284029896c946301f403d807921da01dc80d81c312db0d24830483b932a219439d85e91d4e188c41d82a7816e0a9a41dc9950e7621942f48ea70c4611cc75a8eab0d8a20ec37d825300ee01f48058e370d8a409c13f8ebc92a728c44c0483b88e61b141a284890d5e01e403e809f013a0074025805500a60a94181883b21ce438c75d8ebc907706ac03e807700f606fc75c8ebb12da254c41d8ebd92da09044a94ebb9d763e44143914c9d7709fc1418faa9d73450482e915d222e3e6c146829e9d6b26541a284891d63135c2114ead8cea1a0c4ea4eab8e7617a475386230ee61abc4c78ea98a6a25e603b807b05360afc11d89788c471dcc35786cd0d92289c311889a9d4f0eb44c68ea38d5e01e403e8ea3131e1b144c5889b11be1a942df89869d471abc03c807d0d9a1b24513889b11be1a942df8a18931b28b4364898c89bf137c30f4865932a21944eb4a318482273a503c07d140e474450a49458e761ddc1d3853492830ebc1d6894491ef28c41c6894090cb1abc1a288f710ca1b344c04865868a1abc03e807700f63a8c35688df0ce21a94432849b0932137475389cf139a0fe43cb878d0c7216644df4ea780f201f42f485bf138d3a8e32489ce9d431cec31148f78ee61cec1d6807d00ee01ec8f282bd0df2238629a863309310d161a286cb13710d161a289ce91b7226c12083ad118a238241dc2bf11ee226a1a2c83b068a1b3c4dc483b8e761abc03b807b04820eb415f86d51d461abc03d807704820eb415f8ea110750d1639d86af131a1dcc44d864911b619a438a83449d4b08fc32f43458a6a0d1432f4ea38e16151a750c7150cbd3a762c3843c9d3716542b14e99847a1b0450d4e97860a09ea707c30501d2383a3f3c0e70fcd3a5611282789d271ae432e4e91a4fa01a2747c73106ed0a7e0b38039053d3a361eb842a9d0b079c303499984362662741c3a714bd3a0602c81429cfb33441d58af49cf70eac57b4b0b8b922c2a331c3f90cc5385670a8e7b0d761ae46d24e7b9c2a388435f8db09c2b1ac435a86b31b4d2c2e2eb85d516152f765ee90fa978338545e090dc9cf337847bd81571edd39de2ed846a9ceb1d543a587511c5939ae6f081651cd305c47b44e6781ee03cc31d4e6581de0ca26d6cdd507f236b2731c55d2495398610b82fd04cd219e07288669cbf0b0c3338e5d844e095272dc0d70982120a72cc5cd247d395e39983eb1cab19540194e538b9e15ec5e34473845a11ca728c10b2499393e26b86069bbf0ecc6ef4cb78bbe0edc3d68cb69c9b0c1413b4e4b80ae0262724cf6f02c2412a723c5730aee15e46e74e458d7e1972134c67504d1390e2f083e29c8306fc04d4e3f8b92141c2914e3d8c4e180a71dc0df0ed138de03b807d202138c628a87329c2b06d40d68ff69c27153c0a441cb83961e72707c2d906450dee3b1837a9c1b1cb41f14dfb86ce4d0a3e1c7c32399376639887250ad5367e17b92ee8faf0a0c3eb439f8ec60e7a688c011085d32de364879c879b010424140ff81fe0f32613c5c9184d282e43c92f724324c04004814892f71924359865e92ef1cb4390856692e30bd43e4c0790f9125ae17e875692d31784480495f8d9e025c25b492f925e3db47ac81af1ed524be4978f5d03663dfa497c1b5035a3d6a2a5c54b125e152c06080b30042005c0a8821112be25a4688859d028125a64d1838312b1259e2e786208787004c00283c292c71b0465b495f80be37ea2a5c54b1c1a2bc22a5ce0d141625ec031806100be3edc868916f23860a2426e806300be25a44b3854b08ca1a5c34a868f07ee25dc4b5897109be1ae4323895f0cba102c46989630ce6173c2914a0b92f61374031805f141625a4706856312ce15bc4b184650d2e102c4bb84df12bd34463ae8dd89417030c059806100be38346888f9f0522282a688c0c30166017c14482851f5e1a5c1944a0b8d2e0ca48b0487787ae21da504c063134f142c2b3497b9b3e030c060806300c2017c706856312f63edc7be8f9f1f660d842a289a714070f3c1b8497b9b3e018c7068563018602cc0308a09245e1ea43478329140625ec4b882890522) (q (ReplayFast.packedGroup 6 0x3dce2e885c7193538167028c9706fe29fa75dcebb09693a762858e9c9edb0eb46024c0998121ad435b86b118153dae2f1812d1ed3167c2254f5d8d6a1adc5f84f579abe0e046464db19966172c64e4c298be24902604cc091b621b0c6144e2187ce11ba604c6bb0d7a302260fce210d7a1ae460f4e219c421b046144f5380a60262594c5d30b8e2ca27a8c3ad17f92d36120823f16993d3e1208c029b471d8432a873298cf17cc2f78dec95a3368c56885cd18cd368e2e385d3159d366e6d185c70ba2366a702c381071a29926d1cda30b9638127a6c38b071a28f27a3cf471a32172c6a44f478b8e174468b4f45a3ce47325a5c24116953d0e57c85c715f522e639a88b89e8317342e98d489e733ce46af4daf8e8e1d246d74f3f871a29da79ec75f0e653c763598f1c9e770e1c61a4f398ba62c1279bcf371a32176457d4f378ba2174c5794ca7994e171c65448ff91fe33a279ac38b16f131fe63f88d29e6714146f14f31848208fc5a34f019e022b32788c3af1e213c3e2eb8f0e9e5f0eb412092109e5b1b045ff4f2b8d7e0fe45e74f298b92173c6a44f2587f2243a6c9c5c90baa173c6c94ea398a63a8c6bf4f1f87162d1a78ec6b717f53c6e1c58b809e0f17747834f1989fa190278bc5350a6617ec913834b0e22197a78ac50509453b5676a88d29e271d841bb491f8be2247a5e7c739179d38ee07e8e3a9e230eb45644f0f8b9e2bea636cc6d06953c363b185649e170e245274f0789ee18e2782c6971ad1028602a80a087e70fc41f94de78ae215ec6f34b1b8d662c6a781c3f91c893c061d88bd29dff14cc38a8e449dfb0eb45f94efb8e2a198a77cc6d7069536966d286c10d7e30226d2cc1f0d86369258dc6b70d6a301a586cd2b0ba62bd2584cb0d1df22c242e88b1a9df3174c2ec8d82961b17542e785d716193bd602a809a9ddf2c2c7774ef3964a17646c44eef9a26176457a4ea19a6a3a846204eeb847e2e224fec9fd15993b9e35a8ee58d66346a771c38b16fd26164c28c4c9dc31ad43598da89dbf03ac04d4b0f8d6a1acc5874ed58ce614a2768c38119313b3e61a838516ad3b361c58b769d97133c2384ec989fa18e248cc9190a513b1e47e857123993b163b986490d663b0e907865e857f0afc4d64ebf8f4a27a275ec45d0c953aee40084cf096d230e31088c323993ae601788009d6b27841c089a29d5b0e9c66f4eab805a00bc15580cb1001332606380c919913aa61d38ce09d4f00bc00f81409d4b0e2c5be4ea387162e2a750c381190d397e1c08c8a9cb31cf43d5879c9c6f1444019496d89ba192a190c5e511fa240c44f86a7064125064a0896c9b6b49dc3304d0d8a4e33ee33988d299930aac0188800986730cc6284c738a2600ca637c5910ac131b6389852498670ebc5824b6b81ee0ca25b3cd750db235b25b0c3af16052a362f785f11b6928c62898732944b115c31c4a238a26242a510c0e3276d28661c28b8492e71cf44b94a15803e095a31fc7ad0c7d1c5e38b879c915f0e9c4574967818e084248fc479123e259a509c5710a4a19cc4818ce8942313c4503c5a30c7127f61c08ad6849f106c127846893f71cd439c8c60931f0774104498d881a11a24c5c7710a7223f467449898d72151a4c3c38b157926166bb838b170925e647e91cc92db30e44afc3ab1599254e2ba8a8c917b0e9c3bb88bc92830e9c1d78ae2926f24dc63786b118e124de35c86b318e523de06e8d0c91eb177c49b48e781ba31b20ccc2890331238661b8c32863b038c18e42a981b20aa21cfc58b073d064606e819091b71ae475246638d66198a462c3ab1cb1226e3a08cfa90cb132c5b0484d83c22d9a41fc0f727ed170e28485c29077171c47347bd85f21ef23dbc0e10f6d20e62ed88f48f27017472f46c583ca393a338c1e50341192e2f2895e8c470ed4508458f8b9e284a1bcc0eb16d50196032920a868b01e403e8ed5243e3b4c03d8ecb279a3b24393871f1d590b6e0d3802f2516032440081e3007d0afe1d38a14854f079472842a58766332212cc7ab0b1d068e0f281a282cf129416888c505b6027204fc865132a1cec357807d00ee188c15f8773013e096481d82a502ce01dc03d807d20360d1435780a3000202ac05482ad0d9a0b341648a272016409c44d823f0632237c423884d0ce24d2c2d8849900d613ac7b2861308c640e2152c09f04b201dc03e86c50d922654152825320150a9636286c912a509664ca88650c460afc3b9873b0d5e20e40b386c5132a21943118839013e0d1424487970f1a01dc03d82a7054a0964267837900ee01ec80e80791fda40841a48fc3037a3ff431f8617131209045104259813e01ec03b8995068a12244328839054a1b142388031003e0962152c42301960a94018846e854f2654432883912820a9a12cc25912a6401a1bcc253200d0b6e00e801f054a032c23842a7932a219431182bf0d5e1dcc03e807b0d1a2754750864b0d590a7e33a825e813f26544328623057e1dcc39d86af107e0b6c04f8167931e0eb4754409f813e03ac3cb878d01ce18fc15f82db0d5e01f403b807b0d8a0a9c8c491852232185c4c488db1441027e15f82db068a12243cb86af00f201f45ba809d00a6027c4c783ad12f222dc50c85c1111a140c1f189fc813f0d14244809d00a62dd43cb86af00f201f4362809f075a) (ReplayFast.packedGroup 6 0x264c4e189bd0ec60312515ca2b0a97272c4f0854b0eb6485a515c9931456272c3b28eb5242f270c2f889e69d6b1d8c75a4a2b80c2264c1c089a306e228ac4f351658996085c3ef48cf8bc6233a26fc5d109bd12060ca848098ef178c63b509d865e0e9c1d04af186be4592494c35f06ba4272062c0c500be0e041c689290b16062c90b8af09dff191c35f8efea5af1cbc3908376a5a70cb42514bd997b24732870ce0d08d13c4612b82551e1f0ecc91c4a118bba284218ec2f50639210e2f4884290c7025c4314dc1876a3702640c5dd19013c062f190e0961b3c3c5864cf39e223c02127c6cf049d2d163598cf291e71b2c47948e78eba47d23e9c031168912c618087d2895f12c43cb84ae8fbf19d43ef826890e7056c473921928aa0044001887297871cdc5e152d18b9614ca964c74b0af24732963c3b30f39445647e819522294b162cd8e76a58713f438048098b9a141c08985251012231259fcb3f19d14b062f78782a57b01fc04284b4a4e349949384e058ec638128bacf0d0e6223ba7abc7230e4a0432072c0e5013927c62e485d513e13cee7ab8c469c0b45d47028f3aa5771cbc3908374a56b079c1e75007a5b2060a416c5e31f0e04b44164967816e259a633c1dd24992a6e6338a9b1c0539d63b190069beb39d46fa525b9e9a496a939c12d0406166c31e81d1054e11aa821c25124e50e1e8218b5f070e28f2821c38f20853b367668c3ea56708948b0514d86662ada55cc29905750b1e1cc8ab9058d451e204850d07c528c63af8a30a28b402c8a682b3228940a604292b2a01b40348bc9029056e4542806d00d055e0ae480f500da01a0acc8a34e49a49e0c1c1914ab984b62ae4159839682db39240b681571ef54ace1f380329087131442152b186160aaa957c6a905394aae018802d249a4a1406492a9900200fa94fc3f108e14a763988352a0bb1cfc67c873f24e241728fbc0b523ed27ee39d89faa4e70ed49395299a2c223bc8eec30d04ed3d367a68a5f071e2d5a67cc33319f13cce8ee8f331b8938ee03e84c71c7549ce8f8926b24e54a4e3b092650e654a3e67182991af14a26621928187162dea93fcf35188149ee8cb9155055e45ea939c12506a549c63b18a30a4db0494019526b866a0cdc0194a2b8e8e33a41dc8a2aa4cb0ce493240c180c2030c06047e580ae1f92932c33b0065498e67083bb192d2a6e2f88de2951b2a3454d526199ca0d5c19a8032a46b23d4623522da46a48b292fc7630a260cec39941278bc6474c019812708d531ee04b8c7a9b8304ac1ac4aa98e620dca551ca811afe0e3462948bd8e7622f254dcdb70be6370254cca99154617cc54d4aa1955217ac550525b98a22e241c48a7ea4b3325c5c4838314fd495e66883bb190d494e6a985ef1abd492e1bf8b56a493177c72c5243820a041c399524187122a02431c5e510c548fe64283bb199d3b8e10881d094070e144d148f59dc6357a060c0c11405024e46880cd012623d27c8c5ff0ad537d63a48df49d9f39e47c88c509cf339e47675235a46a15c491a857f14e13c7e78f8bd2a40734c42b88d4088f7480c3d9847b241148d6693857914dd48ce28385c91f6d48b669a8d450ae629fa910c5df081613c4923844b0a1a48843c684b7095a0724904863aa443177c321863903924824257429385264882911c17b08c9488623386aca43b080c321520f8e4a48ba905ca81071e2e2a84dc507213547ee2d2839c9f6f3edc29b4c818f56168c64051f78172182a8fac7ab0b4e48ba641c7ab1905479e8f385c90b9636228f3cdc50baa366218dc4f10635477628385091b7d47662f1846aa3ab089c91a4db98aea36e2659c5c9196531de0968c76a3a3171c6a94e558ebe1ccc329c6531ca9368e6d18032a38f0e3c53a51bd880a0f8a456c8ad0aa9462638985bca2db043c8b651858b62206279dcf3b14bd45d67028c50a2df15b48b6c3f7089545ae3598c2ea2cf161c4804f1587ee3daa768ced118a5232e78a88caa2c31d8c1bb466387f23b5433151418a222ada896c6c10d6630aa72fce5f1889369639b87731b4930be8e691e7185d445e2bf85711535439e466889f185e439c2924cfb99f6198a88ac8b30b792d2e11f8b4a9b8f173c2e38dc6a1bf179486f50e7821e08e41ab50e384720d4260fcc1f0d621adc3598c209edb3db4629408d8bde0232870c12d0b4211aa54cc5ef0be22a6286fc6c712e542e63b9920f19e5370e2e785c71b8542ce2058f6a9683135c30144ed89da2d0277dc52719f633ca6d2cefb0a652c6e58d8da49d8b1cdc7624e3f87f238fc67d8664a137141469c45658aca159c26c8606922b245445b498d8d96263284bc6b10d6e300282ec51123e141661c78a6ca0870e14532502386262de280ec57f14e940261898b7ca00f14443994ffd899e108a7dbc8b10b79360e6c1805703b13ece2cb8a729f5f10342564d9389ae11c26c0cd931b013eae283876e9b0707540ec80e7013936066c185d10b8e36026c1cd830b9637025e7c709179d3ea620384688ac3487c2b04f9f9cf23e4664b837d171139e61c5838116bd39ae7358e788403178c096820116ea0762416c0b1017608444164f87810201fc0ec437f9f0e0dfc1c48b5e9f0f29941be8a3c9eff325464986d119213df63a6874b191138463ba87731c213de63ba87731a9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c7e084cb08b63f24406887924320f220a5c2f50996116433a836104d6209c415921910fa34440a542179cda132c22d8fc9101a21e443d921924de085c0a883c91f820bfc33a836104da003c0a543c9829a0d6c1af8fc703be0f2210bc45b01da01149528fbf003a085c182944704ed085e2108fc10502085a738c0ed254a116c7e48e6d0996007c2318fd108c220347e792f70df2038c44a84e709d6122483686131b263f4a736cfb90a8a211e2318fd0906f037403542b185621e8a3abc2fb053a20dc37546ed89ae4d72356c15d278917de03d93a288b30a1c7ac83df80260c762308fce80270a1400988470639004e33a84cb25ee4d5c214801304d10f6e7dc8b2d0ead0ac61ed8fcd07ae3f24003800d05ea1be407184bd03d24edc2d885b9091213ac15886eb0dda19ac33a8fc107be4c4c7e943df81c61be427582f50c261e947e88fc708b20c347ac8b6f24ce0a347df42b18ba20f6c1eb83df001a038c25e8e6d1ce21ad424d888b0c6617dc29a86ad05624ab2110c6751d1907de0fb82208c2318442b5539586a248e49c7c05902794e365368c3f071a348a9bbcd3719c635544048b068ab74ddc2ad8bd2a71335a49c3cd570af634b22add377075230e22abc55b0aae1cca2afcbdf17d20eec602455d8aba157c9225383a10a184c8444e0b9c163e240b090869c1705e47055381a4c635fa9a3d26324ae15ec64683bb19ad19de3238676a11b34dc6b0857b1afd3f7606c93469fb33f6415b82af1fb93f667ec82b321194dfe69a8b05022e31429becbf317f215ec6015379a4ca23ba9bbc3ad074e2fa2741ce8314cd41b69bb906d09263f3a9bbc49709163f323eec0dd0fba4c229bac68d26c94dce39f8743044a095a9b8c54502994dbe0298142a6db122c98486a926cf224c1508474a613122c9845365976a2ebc1745287899a4a1a651c7691416004421349299252328a99bc1ff0c7538267048a3c8f93010c3e452818b9e174c5604e0996fe07bc55e4de996ae3cc45c04de19bc238246f44f3d8a163cf28f7c5df040647ea4bfc13723dd25f64bf8991075225f28f7c3b50bc63e1a869c0bb0162083a826c5050ae214924d9c6cb2099260e28381130a49253e4e4894f130626cc4d7829913b126ce4dd808500fe020c040808920363fb4236819513652f065e09336a0ab16641ce504d8bc2105c95e4ffb88223a724d8c7750eee26c27cac40b257925fe1d383ad12fd27e600c802904ad27c6499838d132d27be4f889f90b9627ba7c6c07f01061e343c882e89ec71b3c8f74c6598ca41327b0cffb21a606cc82a4f5f817a02ec1e74f099e123d847af82af1ec53d8615982b71f1d3d163548f949e87142c2c285669e83215c84e4f099ec23e3415c8fa092e71b244b94e0d8bc2105c70688f29d6f1dcc35a85d90a7138067a28b44966f2c942e78b36963b174c2e78b1c96673d047a14b2996522ccc2e68e009d5f0ec42e9853898d70fe45a24c1d8b2a061a5ebd3dd06392ede9408d4496b72d6c78483611d6d2d6e1af835d1d5d10d621a8566969b2d6c635823d17ad08ee5a68c1d04762eda93bd2770cb92216253888497cf191c5f3536383fe17fc31e50b98d6642e24a8c5fd12a12b56592811515a94d8627f82070c852a8654c8aa1155920f63a083b7107934163418d0506da1cca1e4c30d07914d7e11e897a9a0b0c34682535d87e220029add24300652ae61d48ab8921f243c4bc5359866a0d42938d271006535b65fe8d6d0532336a9aac50b115b1d8c2b347518a0a1d4423c85f10ade22b29a9c59b08954bbe3cb879b05cd03962f192ee8097012c072535180aa24b29a4d2a907ce00fa474c50b11d14d1663485db0b0a4d0e02d843c9be7178c1f1482f89ee20ba6eac74306a61e2c3994ab39be62acc2b98dd495531c8c554533f9ae6336c1dd8c90853f132c14f533d81c207a299dc5e1089503d631c80f50c794ce639c85d70a714cde7e89053035e415a10bcfc91f823f2c265821707ae1f7a996c4cb0fbd212601d932c83ef07dc2c488489ef705740b981771ef54cd699a817502b642b299acf7702be3eb2998c10102910c5e9ee83169ee33dc47c2815b20f54cbe1799290a65b0a34033532b87b6130c2144f7182ea057c7b853278b3239da992c331074138260b481eb1bc23822991c07b00f23fb2990c4c1099640ca98fc48f028d2bc61b08af0a63b1eac321480781c2201a98dc22d061209d298bd217009e02dc952531589aa0fb40f94821801a004c410531387ce364a988c4cd0982187a32dc6a10cb54c3e6428381187d4c363af84390d054c2e0998358a61312ec2735305a4d600cc0908352a607176c27e87ad117d284e2828a12a5670ccc9599298a5f31ae45e3c737178e1c1c3828ec2a5eb04cc2cf843ea41b04dc195491d923a48328a6c74322994bc62f084b6a5df474c21e52eb8f3611aa974c3ab0a7115869048560a5cf0174814522ba45616f2972cb8b25c7314c1be8c98839b388c35f8db2839707340e547b98d8e1b3c192404981c61ee200ac3d90092005296fd24504f12556041807f05c2255290bc22504e93ad6264880c945712f42a2880c9397020c18480cc823700e408d49c381d6133c24f809b003e11c24dec0db00d5264e3e580688cb7196c122454b90f248640a440c59456272c2a585750af6) (ReplayFast.packedGroup 6 0x3ef41b382611eb2056c9468447a4321f2c1ed431da7de3f22130c21d1f961bbc0118fc103323f3c00784bf1fa6079c7e38fb906ce07847de81e50fd6037430e815f263d003e0cc8fcf01ba008c7e08261063a3ef42238f59091e003c7e381e303ce3ee43f58fd302ba25ac7e8854305fe1da24b5c4471eb208749d1400f83323f3c06e8261088e3d6418e8fbd1f72008c7e081991f9e037424782fd26024d5c10e8fcb06ce09b4007844f2596217e0af8fd0891f06647e780dd043a3f2c0118fc100f202a47dd81e303ca3ee47e38fd3273e150c3774447863a3ef40cc8fcf01ba008c7e0844700f200040048fbb03c63ee47e3815b1d22217a187c06d0f8a0a54187444783323f3c06e821d1f96008c7e093bb05fe4c049a583dba7de123a18ec1991f9e03740118fc10296077c7ac8fb927fa3f1a06ec0dd01c238a2130c21d1f960984132c4511eb109861ed80231f820bf413282611f8e4e6c9e4831c87b708747e5844707b6123e2218fc887b72cb40118fc1007a4fbc1ed87c504c60a543728009028e3ee2223c21d089a3f2a10ec21d1f71097e144825e843b06647e784bd00463f042238fd1043a3ef4070848f0a9e3f4c0f381e51f8e3eec3f582fd06ce01e4965815b2731123e0cc8fcf043a3ef425e80e110e63d642238846843b06647e784bd00463f040a581dd03c2077c7ac8fbb1fa63f1c06e854f0439111e0cc8fcf097a008c7e08545088e3ef40a581dd03be3d647dd8fc701ba0872223c1991f9e038430e815f091e057c0118fc126e228cc9dc4199833211847ac419983323f1c0f38fd327363ee40f187eb03be3ef406c845308923f247e5803d1d22384a0cccfb92776008c7e0836705fa25ac2238fbd01b206624b5c0231f821fe4937828900463f041b380c712d639840c980db1f7e3f0c7e293c3858620fa9cdc1df24bb4e6c7de43db965a008c7e0925d00f23eec0f183da846708cc15543db87b63f1a9dcc3671f8d4ec606f80db1c533ef40a58f589467078c0f38fb90fd6384c7e945f981b62122223c1dd1f724f147dd431d83be078c7de93b91f71008e18e8fb90bf2008c22345f99f72052c7de8a330bf20d6c9d88fb8896319fc13b44479f720c747ac93bb096203642238fd1278638a49e4d2190f9601b2943c4bf24cd12c67de81df1f8e07847e981dd1f76031c9e4827704ea19ac1ad93c5099a0c043fc92870b5e036c25853c99f7a077c7e381dd1f760c741168fc307362da2223cf5902b6036418e844700464f24000800300764b2c7df82f505f63f149e58fc2a793056c18e802301b24f24033800917614f269dd831d01b2008c3f1925d1f760c040f18fc6a7873d6418e80c71fa22cb42a185451fa63f2c0f281e11f763ef406c8d0b00461f8c01d8fbe8bf302d40638275003a4a940a581a4863b3ee49e1831d1eb205842fc53c78ff621f421653c3816a031c13a801d2786054495293bb1eb14f0e2fc84511f9617e498d8fc300f6132c17d814b1f7a118c2308fd11f9e15140708ca2863b4f0c335814b1f7a19fc7e5831d1467057c423431d88b63f241ad814b1f7a0c7426583d701c228cc2148fc710f2078c0f392190fd61fdc7e953c3816a031c13b827b003a0d6c95281512763118c22d845108c23f447e48fcb1f9e4dc490d8a2a8bf3031c7ac85f916de4ea22fccfb90cfe3f2c26593c30bf23f4c0f381e127614f0e7ac80c704ea08949d453b1a7623ef22fccfcb0a9e19ac1ad85f8a783486c0a645f9829a1fec43e845e8b5b150475a85f90b5a21e29ddc1611f71111e26584c1088e3f2a258c4b11f89117e2a7842c80470d6c05a80c704ea4c6c13d82251f863efc03d82fb2776117c0118f58a7770d7c7e353b19eb24ec49d44a338602132c519854f1fa607947dd87eb00f24b2a519ca0b146601ec0068fc3085e19ac5da53b19eb2036406382252762342c5b78fcb0cd6132c43b8fc900ba199c78853b9a51a3eea9d9c2c3064d4ec60f58fc703060d7c5325287820201e41af92ca88bf077c0f38fbd250e3f4a011c01d02964a940118fcb089e061a011c01d254a08b47e182fb061a19ac2658023085a3ee40a8814b1f7a282c070845f1f9d008e7dc80230a9e079c7e943d19f72153c7e98271061a079c1e840239f7215147e8854f1fa600a401180cd09a6135c7e78fcd03224e629d7c5b10ff54eae5d793a9851e3efa9d3c35f1f714e8e2278fca829711440a58fca888f111c7e753a18a8a05940a646ef889e3f422dcc3091f8601ec1828fc505da032c06380e309821be40f485b90dde1e943058fd2a73f0d9c514930126824d5c007826c945300240058a2880270c340098fc0a5b70bb418283071f823f1c10d83671a0309b49418d0094431be451042f781de3d6407b8fcf019e02dc17b8fc125b64e7c13b52db81e63ef40778f5902b601ec06792db0f8a0bec372539f9ce639bc25d84bd097e3f347e58fd30aba4c5217bc2f703314e6e0ad8fb8a733118c7ac539786b634047dc535d897e507a956c0851f9a11847e7845107923f2a738c05f01de0332356c35b0d5a3ee2736c1ab0341344603d82f926012b7e2248fce904f11247e5481187d62b7a1e4c45b167a3f2407084bb08c63f44408826b912a4bdc5158fb8842f3f1414680e305ea1be45da8319055e3f0a0a5ce6d1f72085c7e28e7102a2)) (q (ReplayFast.packedGroup 6 0xf7e0a58f5904fa0c147e293b11f720c247e1807b016e04247e982fd01f6003c3b4815110be2cb213ec0d51f76042c017801b0042009c0168e731cde09d413b867b2525099626b91fe821b0084013800f019e037406684d31f9d042601682651f820424186810d06b609d2086c2651f8204241868fb9014e3f2c2a782fd01f604349a0807b0fd50436016810c821309947e0802d1f8e4e9c08493b11f8a0c14086c10d0cd609da084cfc7014e3f2c07d8fb9274e1fdc3fd887d259e09947e0854f01aa3eec08482fd005a4d04688800d1f8610bc184866b04fa23bc3d28a0c84cb09941ef8fc5014e3f2c33a84fb1f72153c17e80fb021a28a49a044fb814e3f2c7dc80fb06060c1c7e18fc706ce282c3fb44cf82ba1da21efd3b11f72029c7e5854f05fa19d41e0c459032f065c410842e831f47dc06640d581aa3f047dc80a71f960bf433a84cb0782133c7e293b107be063c7ac83670ab23f1a267c3c10196029c7e580d51f8219d47dc800f06060c1c7e18fc704364b6c1b386ef0a7a15140c78fd31fa203742da43c1814e3f2c06a8fc10cea3ee41e0836102190f067dc80d51f820d840c7c0a71f96132c17e807903d221f49c9926f01aa3f0433a826c821b029c7e58fb901f60084013800f019e03740668fcf09a6133c7e983c11f990356016810d01aa4ec47268fc481ab063c7dc84fb06120c341828fc31f8e3f141af80d489f70434449418f814e132c7e5410d831e029c7e58021004e00b400785f7061a189c27d8fc504ea0d6c19d810d0a261ab425c84c9019a47dc7e946ad9f7201e417e80fb25964b740ae8e2889f700b424280791f720bf42fb830d0c4e029c7e587f11f9e12f427d921901f6003c1ad93970d5a4b2c3fb85451f7a05447e98fd101e6217e31482108fe317dc18688248c4f19ac0538fcb1f7203ec0108027005a003c06780dd276203347e78fc509a6133c2428fd31f9a0d6c1e045f7831e3d5c01685f72762189a2fbc18f1eae00b42fb86279f8a121419d83748bef3f1c9d380a71f96132c06a87ea8b6b18243138fce81ab01e41cd80d487b713447e7426586c23ee2053c0a71f7209941ed4559860e0c2c7e28fc327620a1c2fb42658cfe0992227c2891f81111e7dc8021004e003c223426584ca2b7a223c5b501ee3f1c71c83671f810996017844f03e609947e9855908a23d6459680dd0a7a3ee407d84470291099606e84bf04ca00bc22781f30a7a3ee417e80fb277605244c98768889f029c1ad8fb9005a032c13e83db86c23f02053cfb905fa03ec05384b909b213542688fd31f9a3f3c03e80dd2682150c130c44d1fa1029e22792190f9611447ac80a71f8209847e2885f063b4ec41ed4261801e1fc41828550814f11447ac844f24321f2c3fc926f05fa00141308fc5014e1fc2130c44d08862cb418e4005850e09840028266889f3ee407d8147089e3d6442fc44d1659113e0a5844f10be3ef23f8cfb905fa03ec0178a01060a0c0c7e08fc300f61fc44de930094174a0c4cc4a019f720bf407d8021004e003c0668e71019e03cc7ac8fbd02b6051c9658993a43200044c947f1a59e4d5c0a787f1133126f606e8ade92d711447e548f785123d62405c4d71f9909b6405826c912700b413b42fd85fa0bec3f5d3cd1f850bf67e082fd1f8e0bb43ddc00f079d05d630980dd02f24fbc3e785b102ea184c25f80dd27de1f3c2d887bb091211fa2abc7eb1ce639bc2ae8fd3045e08c42ab8fd10c2608b47e184431f92487c418c4c109ba3f3483681750d520f649b347eb806207cc98a84b909b23f347e987eb1f8208b47e186a9089a11442218fd11eb23f2459e861307b24d9c3dd47eb89b23f4c25c844d08a2110c7e88f591f922cf430983d9007a1eec47b889305060a847df8475044e1ede3548fc28ddf0bfc2a786751a01154626084cb098e3f3c7e58fcd010a154236ec0dd02b61bbc37887c526960a540a380090db91bc606e80688ddf03740008003028e4b3c36ec4c11db9064e06e828906ba064c9ab8d10891f3f0c7e387c5254e0a24378426b86064f0a130c2871379097e30b8fcb097a097c2318fd10b5a09ac36c87b684bf185c0f585e91f960f5c25e84dd08524bdc44a87b708c63f4431d85410b5a1b741308563140105ce7e48fcb07ae12f404280dd001e135c0b9805f01de39c471c87d9060e3f047e18fc70cea386c6884173810a135c12f8fbd1f963f240078f5902e619ac33a8fc1175e38e417bcfbf176a3f0c17b8fb882e712f406e817310ed097e7e584bd01ba003c0a580f31eb238e47e0867505fe097a0bac0dd09ba3f3483684bb09c9036606c817500d10c9e06e84cb05f601ec37287c5091e0c9c33a8fc1175e3efc01d93ab00d50c9e03d82fb099603740f4887d064d123e06e81e910fa19ac193c45f1f71098606e845b25fa3f220c8c305064e135c1308fcd091e3f0c17d8190891f135c7e692ed10fa1f3c06e82c31f7e00ec2474215976a09dc7e18215053b0bec957426181ba003c33582611eb219d47e08305175e2ed467f8277064e3efc7e184d7042a0ab401d8fcd05f61aa414e88312696123e147806a84c3003c0a58fbd255a0f247e684d71c7219d47e0421d9416109a0ccc5451945008e9378998801f06647e780dd043a3f2c0118fc1001e12fc7e981e703ca07847dc8fc71f76) (q (ReplayFast.packedGroup 6 0xf441b4109806a209a06ec0351f96130456f403581a2001c7e082f102963d6414393b1053d001e06e80d102ea3f3c37c84c106123f0c03d830d1f8e0bb405e80612762052c7ac810d1f7e08940c880071f9600d47e981090cd610e42dc403582963d6400992870dca00d44488172800f052c7ac80070cd6063c5eb8836831f3a54112806102963d640098035007a00cc7e48403033a3c3c12b40078df2063c003419182963d6414880d082eb0374068814b1eb20a441848fc300f60bb49d8814b1eb211242298fcb1f92132c01e9266821b00ec14682af062e01aa06ec06101a2052c7ac800f01ba3f3c96a8fcd02ea3f2c148810c82eb037456f410d898601f406893b102963d6417a92ff24ce19ac01d810c81bb03440a58f5901ba3f2c0ba866b05ea1be40c78291000f4ec40a58f59106e00d4003803d00761e8c7e48fbf10f6199c112884b04aa0ab418c418f8f8a4a6c158417581a20c440a58f5916de3efc01d828d106e1f34425821681bb03449d8814b1eb219fc68581091f7e3f4c01d828d097e1be410a826081a33f1406e81751f9e03447e083050cfe063a068c14b1eb20a240ba8fcf1f8a037403180d102963d6400781911f7e09a47e18d9f10464c6410d826b1f9a021406683071f8e13040c9426b83223efc1348fc31f8a03446cf88232632086c0ba8fcf01ba018c0a58f59001e12ec0c98fc7060e033435489748437086c7e280dd019613547e693f1053909a60ba8fcf1f8a0374031814b1eb2003c3ec82e50f2613543798fc91f9a00f43ee419182ea3f3c7e280d103221f149538d0e8323052c7ac803b106d05d67e2844901bb037437f817506ca3f020bacfcb01ba114c7e483d704d2132c3ef916504363efc1358fc281bb05d47e580d102963d640078fcf01ba12f40c88fcd25da4bdc44a82fd1f86020c71c8fc105ee1bcc2738b3d05fe0b4c3c982831f7d0bf60c88fcd1f963f3c0ba800f05fa3f04182944719fd0bf6068814b1eb24bb443d926f0512367a17bc30306510b9618193b2832305d400780851c723f047e78fcb02960b947ac41759f96034406581750f2e1e6c111882506523f3c379819126ea3f020c8c2ad0972052c7ac82ff05a60a0c7df82c31f860c9c10d819085cb0bfc14482d382963d6406e829e858b4c6c9df82e884d3052c47b41759f9605d4111814b1eb209a416b93a884d30ab406884b90196052c7ac8e731cde20941948fcf0de61bf43ce82c505a63f0c7df8219064e06463ab8fd30d52202a0bac4b91f96052c7ac80d102ea3f3c06e87bf0786032c7398e6f04d23f040c88fcd09ae3f4c1938fc31a12088c162879d0dfa0ca20c8c4b91f9603440a58f5902ea3f3c06e83c30f7e09a47e08e731cde119c97684db25ee21f40c888950f9e1bcc37e86fb106e139c3ce803500762cf47df866705a606720bac0cb104903460688fc10cea05d47e542158c26206c41b4175889211342218fcf1f9205d400780630fb23f0c0a58f59007a3f3c06e8fd101a23f0410a8085019a0c1c596848f00d108567e784c101ba052c7ac800f1f9a41b441883d90d52183430e84751f7a220c108934b02a24fba0bac4d91fa6110c7e4844d1fa2052c0ba8f5881a30c14068866b176a3f0c00782fb00f60c1467f82e51f96052c7ac84b901ba0c9c7e984d71f9a088c156929704290b96182818f07b509f6922827684db0144952417380660f941f681731f91097e17a930082e74c247e6414b92d605cc7e282f51f7211847e7814b1f7a0374423815f897a057c2a2825f001a328a12fc15f04d905ce22d8fc908c23f3c0a58fbd08a23f2c12f83c91fa605cc7e6426d8a8a0872110c4bd05c9063e2ab84b08213003c26c818f060a042467f418f889a13647398e6f1f8a063c0f9853d0aba3ee4596831d0f8a0a5413c835b0299063e06e83d507ca0fb47e48fcd09762ed47e186f926d904365b78fbe82132ebc17b406d850e4ec49a58b2d00d9035630a85ac814f0c147dc8161014e3f2c13b866b001e154443b80dd01a320947e740a7860a12c2011d24d1f75004e01780a71f9603547dd80130972132426184bd1fa63f347e7847109e21b12009c1091fa6004c086818f01aa3eec0538fcb1f720bf407d801b0042009c00780231f8a03447e782211f7a21cc7ac8e7101de135c9528fcd02a201f43b442218442004c0848fd30042008c7e2818f04fa3f0417e80a71f9619d4013814b16a203cc7ac84d704460ca443282831f9a1bcc43d8fbf0b5e0b0c3db86ea8443004c0848fd3014e3f2c13e8fc10cea04340c782fd032d008e0538fcb04fa3f0433a81091fa6004c086818f05fa0f02009c18f04fa3f040538fcb1f720bf40118675273e3f1c183830b1f8a3f0c22c80131b3e3f3c415887d16c608847e6849d1f91008e065818f04fa3f040848fd3014e3f2c7dc80fb01ba4ec47e78fc5088e0c0c0a78fc30ff219d4011418f82123f4c0538fcb1f72003c29e85451fa2063c06e810d1f9e032c71e418f9f7209f47e083610a7a0f7c13e8fc1014e3f2c17e8675031e4c0497b935704d9063e0848fd30042009c007807d1f9a135c0c743df82123f4c00780cb0c1509f60848fd304fa0c247e1807b05fa0c147e293b11f72032c07d800f07be3ef423e84ce87bf09f47dc80cb02123f4c0538fcb07be14f42a2884d1fa1) (ReplayFast.packedGroup 6 0x1bf67168e350da238ca378c75f0acd1bbe3598f2c8dd74c1409792388dbb2bf435c8b0285830ec404485d923ca0b02366c65505551b162f0843c8d5b01ec9a742b985723f647ed46678c0a18e232bc0f3042118a619783a70695189e1ba8377061a09f22fbd20f06a116e6199905c8b6b18342acc55926f916be28c91e88abb1ddc19888f08ab31a3c2a8c55117f9155e11c8dc08aa31b646024531a47220a4097819c89f315bc48f44d58e76173c2be811509aa13e227dcd3517de29ba27cc73b0b9e045440e44d58e262392269c575185d13463a58bd8899f13fc32144c382d61fd2113c2270cae489400e813a893b191c3aa84f8891f48f448d8859116646241d0447d95920ea4571447587620eac5f644598e722462227d06920ce412c7b790571bf6417a002c4c70009113665290bc888f0ed492442b9810e3f6484582b9213d11068a4828f1f4d10be00e802d02790f7e09a81250ca50f6e3bb92e887a311fc7658464823b148408e43c987f23bea1e1c1071c6d0f062fe863b09a2158a1c9c333229a368a1b3c7a908ed0d9646b824d01b90c9e1d588ed11890c760298ede863344d42499002862f039c04dc0530135043612687970f3604344918356861f1d0c93592a90e650c0e2ca839285ff171c2f78b710b790bf654d8e1e85ef15ec45c42f1805a006c12a42d38d8e1eb48f042c38f5a2812158c3b324d60d5a157c4191c850a8e199812f06a90a7e38487050bae2392134c59104ca09c4139829d04d2144421d8566853b0ccc477859110520f3c141c7910f364d8a134c26904d70164027818884d300cc0908f1084cf1e64414426586664582130c3b31219097e2eb811311c9089e017801f0275086e10d8b190222316a10dc113022a2b3a0c8ce47032215fc2c08db6842f28e45304215810a135c5a741919c8e06446f6419389e247f20c8ce470afa36fa0b9c17315562a542b78a9e831f07945a0417583ca49320b9c173222e2a3a0b9c57b12a505b65418a850af62a220b2c7230e620dd2068c06101a1056e7bd8e0a829f0fdc700414b8b162402086c409083a14c4930410987660cdc092890c81f31d0c96340f788164cea06ec6cd08d102ce2b880a78a0a0fe42ea852280db092c09c835680d72cdc2eb85d31b9d019e3ba8739246500f63678c7a80471cbc3908372802705b40b281791cd1003e06f825e800f299454083bb14cd00161ec8aea800700141ad80231f82000c17d931b1f85001600180670006001417d8fc2800b00f47e380231f8200147dc814b1eb201ac7de815b000e033c009800f045a49347dd87e300763efc16182a2807b0c0400140238026003c0118fb9000e00140a58f5900d63ef40ad80cf061d00160a58f59089e000c00283011f8d001600180ad02963d64002803d275101ae001800701e6019e17a8fc48007001c001806709822bb2033c0030296019c00380f90996209a033c003000e03dc2608fce807b001c05b822504ee1d8405980b102963d640098e731cde0db440882911f92029c7e240059f72001c06780b702963d6413a827b24aa3efc1468fc501ee03cc33f8fcf1f7a3f2c1e888728007000c00380b70f75000e7dc8007019e052c7ac8fc7000a3f140798fbd02b600f47e083670fae000c7df403d800a3f1401e8fc702963d649df8fbf0076001c7dc80f31f7a056c07b8fcf019e4c6c7e18d1126961bc2002c03d02963d64002828d050e01b47df82251f81001600380cf02963d647dc8fc700ce4c049ab86e50f8a01ac7e08367000901ae01e814b1eb201ac01d8fbf044a001c05b827480d73ee40a58f59000e033c60c8067807a3f1c7dc80070166052c7ac801300f601f400080091f863f340358fbf044e4b9c7e4806d00ce1f1414a8161272101b600380b702963d6414382751f81019e00380cf02963d64086806715da4972035cfc702963d647dc816102963d640048fb9000e033c1af8172807b3ee47e38007019e02cc0a58f5900260d6c01e8fc100da01ec03e80091f863f3411680dd1f924b9c7df806b1f9e2bb407b8fbd1f8a056c0b9406b802601ec7e1822d00fa3f3400380b325ce3efc004800106b63ee4067814b1eb213740848fc501f205cc596806b0f8a0a540a7853d08823f2c3fb8fd30c520992035c14b1eb20a3400380cf00d505ce0a3927d109104267dc800702963d640798fbd02b6060c147892481bb01b4004800106b63ee400380cf02963d6406e8fc501e63ef40ad8bb100d1037603680791f7600241ad8fb9000e052c7ac8013001e03745768fbd1cda4e9206ec35b1f72052c7ac80dd052a05840a340dd82963d643e28291021901b61ad8007019e1b94980880f259e01b47dc800702963d64009800f15da3ef49468fbb1cda3f72036cfb902963d641ad806d25ba3f12068c225102101b6003814b1eb23ee41ad80f30dba3ef2001c06d0dca4b2c3e2800300d101b60038fb9019e052c7ac807b00123f0c0a3879324323f243e593ee807b09741b840358aea15ec693400782123f3c06e80351f96018c06880071f820bc40a58f59050e4ec4007806d1f8605cc7e4803d021a499c3e2807d00164a9c7e6826709aa2b941ae8fc682e700d42218fca80db037406880071f820bc49d8807b2602052c7ac80d1000e3f0414381091f9e4d2c0868fc9006a3f2c220806c821b)))) (q (q (ReplayFast.packedGroup 6 0x65424785bd077622ec61a86ab0f6d04560ca85cd091d030e57c8b0115d22bca01bc3b30f222fbc4fd80150ada17fc030879b0c86081c2fe85e90f320e9401b8887019a085425989c9138226ec28391ed13b100de00a856d0bfe1e6c3c886430bfa081c0d9818900c21d8c16c82cf0c21005600a859102a60454030803680c711fc94f856680c31d8c03080630186159c1e7873106f500de00a81530f221e6c2c880370c72190c2fe8207022a086c0d9876303120a0c16782dd8ace0b660b2830d10550b3e218806f01d90a0e3b183cf02ca1144308421b8b2228e410bc443121d03b605e926501d906ce06083b7076606cc40183cf256e0c348b0833b26de3a0417041b3876e0ecc3ca878b25760dc492f890502864dbc7408019108e0b820b0c6f921f1055e63c89bd1871054e2c88282806f00542c880371325045600a859101eb1e4448b80f4806f18ac2fe85ff006e00542c883b707661e4448b81870316017c02680f10286009c0178105019a03b407ac3b31d9d03b63b1926926f100de00a859114721e443e5862b08aa062a00ac015076616343c8803681d7142c4b586790de100de51c844308ee38147a14015876e00542ff928b076604fc2e0858d0a7a1e6c3c880370796493c1e792b7060e0d6c10482ed0c862f044e180eb01ea054c0ca81ad04362a9488e86a9226d03ae82b90532096419c83780790202037c2639340806f0edc00a85ff251617f41d9813f0b8216343cd8791055a03ac32181eb0412033c07680e701e62f7401b80f5022a04444e54115988a297c4048c4081eb131408a8a5c806f419c8388f6f00060bcc01b80f520de396c24484971a0e41aa07ac491090503ae1db928b076604fc29e91f3178201fc4e182cf05b203ac07a80cd05da055c829906920de3a7c831415782a606b48959137223a0e6c35484c514d5054e86e907b221643e40a98e3a81eb04fc02f80611242113a00ac3b3076e04fc0b085c10b1a14f43cd8791055a263c31c863d01ea077c0ab84bb00f206cc85b8bdd02024cc44e182cf05ba221490c91af22f645548d48219002906ce2c68161131e1e443cd8639076e18f407a81df055a0ecc2e08157097604fc3d29073036641044e182cf2392463c3548216897744443d290fa82af04fc25d907b02ae414a25dc79b0f22158c31c813f09760654622891703d912ee26284bb19a913160888113187512ee83985b720de13c423f41618b1a0edc3cd879102c218e431e81eb150213149bb41618c0a17042c683b707661e6c3c885ff251605843218ce30976215c5404a398a1626da42bc1111aaa0654829813f0a1626dc22a8f708977338c2c68161076e17fc94585c121ba06546aa4161876e17fc2e0858d041203b40b08ce2890712ec24141618bfe4a2c6aa8a81032a3e140b0907a8c0b0ecc62945c18b1a0edc1d98791099103d607a82090c79132648b8a04898b142c30289b6892b227c61343cd87723d020f6ca050ee227ec1d28a391aa634d451a8ce114fe17240ca850709922024472889d114e07b445888570d561b5c2e085bd213a224431484c5077a12541e64a39940a1dc44fd83a5071a29cc5378a670b92065428381170a4a239444e88a71162215c35586d70b8217d484e88c5112218a41de84950082034c241498f876e1e6c3c880f5131e18f251aca3515aa044c0888c60946b2a5451d811714c528ce61c87a1186928a659385d31ba128463c88ca0941b2e0c5c586df1709282e35c8c5694132e3c35c8b92940b2b3451b838d1609260e50086b9130528065c38c4f071229f24f8c04f0305272e08b8a6e822b272c57381151469272e08b811114d126f61c08ce08f0717a43d093b50f0503160628a08903b20746ad49938892158a4c5c38b16d1260e6248a7707122e0238ec7250e3a1cac398823292e70eec3c141319536385a091c123026200ca3e5c5db0f951f3635f87cc8f6f0ebc3db44c98b92260a181c75f0605117e264845e82bf03840af496b8e823cf24a9c6b7157119de3a4867680931304024482d92fe20b2491c599244122462eb88908fbf167c3ef491f85964752036c3b300d924662f091bc858f4a84163482f8d8e20ba487c58b26a924362a08eb4920b01844e5485f8eca217a480c7ab14210c5e0e4831691ef01dc99148ed8a164d12442c0eb11091f4e01587d291c71afc6d248cf8e6a262a463c5df24e5224e35f8e3e8cc717543314891875e231a439c74319f121964f889e490bf1d1c6fa48538ec63e4218dc5dd063521362e888e29097397c6a9484981ce3902423c30516a120f613c827706b60bb496548378bba190c3c684ac86030c049ff483183c62b92415c7231d1d209e2ee86cb09e23eba412c7ad1e0d208e230845b0c952086186827a903b29ec0f78b00903717441fc857b121d202e099814a8ff3173c5e782f68fef178c096859f12091fd6364883c8fe30fdc722470b917247343858cfc8fd74cf443e82208fc70edc4b947df8262104c21f423784e208da3eec73911c90636096818c8faf166c46747cf8b9a06547db47cd8baa3c9212fc73904bd1f2e2cd850b0cce26da3dfc5910ac50b0e3a082c28f770d3c09f465f919a227c32f877d182d1ede08b85d7036d1e8e321845503091e4e32f88530c511da63ab8e2b0dbe38ba3abc6d30db2389a37fced11afd) (q (ReplayFast.packedGroup 6 0xe2427d40618f2201842b689170afa145c16e8017002a0edc1d98ce1160a29fc0ca811103da3eac45d86ab0f6e07ac01b4111802e338416e83b7160a065428b83b326fe05a484e801524c64232030c2dd002e00541db83b3055a07c40308ce1032a2c12030c2ad07660edc00a801705ba07c43cd87910222065403041118a2e2b8c0888bef041a04fc53381ef0b26415a0f8cb330f22328428385170e760e946708b0526fe05a46138067213a22bc44e88a705f222c435586d70b7a22343db86290bda1a8c0f882190d590b7650882dc85ff1dd43bb8c3c85e71cdc85c42dd8766005c62840c5802e0ecc34780c518a1091642c88b307421c4c3b741eda4a635fa0b4c85b10ba228433686a5184e1edc30a8faa80cf141c0ca877700ce239430a8326818b005c3478ce1018a354c0ca80151abe0edc79c8d7f03da05a46bb41ed99c21ddc39d83a5117a14ec352883b0d5235da0dbc8151a4505a635986b11ad21a146bd414387122dfa082cb7d07123ecc48b40c58f220ecc1db8017160a2b34030cbef146e0e2455e4021892a23f200bc1b7002a0edc01080170eca0ecc3cd87950f160e940828ecf0b0e031440a8e9d0802104c1c68b330eee1d9439a8061140a219479f8a73271a065493286bf11de0f3429b40618b0e031474e8061121e434c222818a820b050c00b838b16f2091400b838b076e00840b4876507660ab42bd814b114e1aac16e81eb020a00dc767410583da2a8a01bc595030e00dc0168513020a0c0c94c42dd876e231455e42459d4a005a0dbc017071606dc5be42138d6a11620dbc79b002e3fec1c58015076e2ccc0a1802102d20e941568213032a06da109c3b7157906de1c581b710b622840a58b78836f0e2c32c832f0eee1cd41d088af05f22de4283857b0296239445388a10d5622d444686d703721a8c31480410489050e00a83b30eca48d2010c98b002f0b741d9801502d2005c61c8c47188a16040f788c50d5623244898c52802f0ecc52f801507660edc00b8997036d005e00b802100be084c0c1818b0b16050a0dbc3b318720b7400a83b3076e2b440b4879b0f2a1e2c1d28595188e31140ca82f300c231040a5889d114e22c43558fab036e17a40f588eb0a2600da179c2dd076631140ca8015188e1ddc1db8ad10eca05a439a83a5186a1d3419882f31d42141c2bd814b11ca227445884a3111a1a7c62642f38eca0ecc16e8c45032a1ddc00a83b715a21cd43cd83a5102a3fec61f8c490d7e151c36d8a330dfd052e2bd8c2680c3142c0a58e9d0fbe1004030812324ca08c48b042dd87660edc5664169802a0edc1d9830705e60b740b48acc85bb1d9491a857b24fd05a616e816903d60ecc183810f183a297a16ec2f30766005418382dd188e311462081950a0e0bfc62942438a92090a183c3b7060e045c4c343079e6a0bce3cd810f22cd0b761db879b076604460878ae31872045c0888cd10296299a08ac5ef02290b3e2ff8f0c85070dc4113c3cf042f0c1c38041578872243a075c76305b900de0c3818b009a050a00ac0150ada0edc1d987950f1600dc4768c69147209640758217135626bc0308156842f03ac1d287910f161e543cd83b3076e00542b68037044e0a0c07580150ada00dc51c8c6911da0edc1d987950f16497c10b813a85070ecc73c422784b228e463488ed0a162c146a989e51afe27840ca80610cce325c931878280c3497c44d813b00c2499210ac5cd1aa503d62e68a7281d703ac01b80150ada1e6c1d983b704b231a47fd822701ea243c76740f5888628e2075c037002a15b4397878b01d501861f2890e806f005401b856d00c1030e64c8385171501863c8879b132618e201bc015076e0ecc3c882ad0bd200dc0308a731a5215fc6508d5280c301846208a6f04b20e3469a40619ef215b43c884c90f220e9403080c314ce15fc6508ce08187141c2e48739032a16f445a88bb244e228435586db04b2030c3a3857f091e019c52f83bd065e045c44888af06961c6429380430716196a061ca3514fe05dc4624061950215fc12c8d7e806f17a41db83a5006e01845838ce31aaa34dc0ca84f109fa34946be86bb00cd018600a856d0bfe03d4030879117de00dc2f483b7074a030c4e48d5315f234a42eb84f109fa476c68b8d510d761b643d88d4d077209cc1b840c3876e030c2e685c915e9030e10a83b30bd20edc061850718822bd40ca82830b7e0b3c45e86a91a610b3e34d8d3085070ecc620879117de08544fd8f79074a22ec35286db0a7622bc34e8d30818708541d9879117de27ec7bc85e9076e0e940618d3518822bd43a3832f032a1f3c2de88b511761c6436d88af0d4234c2061c21507661e445f789fb006e3de42f483b7074a0ab406184fd1af62c0c62781950f9e0cbc08b848f0b7a13c41de88b51176348491386ab0db647b435f834b112222bc020838b0489030e7bc85e909e2030c35d86b11a3d030e27883b7074a1f3c061421587661e445f789fb006e17a41d28cd519a2141c2788ccf23da337207ac0150ada03d20d9c5d7032a141c1414037802a15b41d98791006e06cc48b86fe83671e4401b80150ada1e6c32181eb076e0ecc0d9825904290a0e9159324842b0e946708b0518a2354c69a8c97032a1edc40287a0836707ac2f483b707660e943b2884b1d42055c4fe85c90a0e) (ReplayFast.packedGroup 6 0x43240c79209040600bc338416d89122124211816c891f07e40218e95009e08947888693260d07e6112804304ee0bb474a835b23ba2ed4726809108a211840a8817b092a07e4842908120fe12f4071848e83f307e485590a3216a132c06f807b265d07e607084bd03f24294850848f891e01ec3e041f981c207e440b880f1032066c37285b1078a275436c84ea892b431484190a901c2123c8c281f881ab01ec9ae40438122118c228846108b6013c112805f0cd61a3c344819d04ae0ecc06a8f1102f604cc02185e91d3619040338495219a3b0486390c1097e181411090cb25ee122c44a84e501c2421a24ac2fd011f34ec2b88d2a80cf17a403386152705019e32d90cc80870354112804f0d12095c048867d06660dd4788813302f6043c91d8273033a0ecc33d868f0d1a118c228846108b64dcc11c805f0086023c03f82d50dd619e408f849707ea2c34281806715f61b7424a8af716022c140a5c74b09a5019e586814b1ab612546ba8d4f19ba34c439b86b90756019a0a5cb0d092a3b144bd8e7d0756234c6708cd519ae19cc0a54495a71234f46b484d11a59023e112804f26e6116c048846108a201c4231867d0d1a1a3c344867b033a095c06a82731e2205ec02183b3055a017c2c4878705ae1b3c302816d137605b419983750266048433581510dd619e41ea9285092a079c06684b90b5a42ac840808f215916b60b682f50c260e342d6408f8c3a023a309c2f50df2421485f90790f923f92302c0850c09162606a8225009e1a2412b819d07661184048845b00be162425784b7010a1e24302c4970dd51626112804f26e6116c048846108a2118c33e868d0d1219ec0ce825701aa09cc788817b008603540488225009e1a2412b923b1e2204cc33e833306ea09cc0ce83b30d1e1a349b98e650f5e047c2f3879c80870ccc1ba923b00e2190431b81e70e66068c73283b3055a010c041807f25de0b9c3c68642808718dc306923b0cd6054402f86eb019a0f5424b84b9106e219c0b6808f210a42ac85f90791fca010c4b8408f811e035c0708fd6811f18142728895112e4bdc2c484290a9242ec7f0808f218516b685690c1219622047f340d5809e1a240ce82ad044a095c34780910d1a118c228846108b6017c9df827524aa02f406380cb05da19e434d862d02f60354264866c81ab17a4320866701aa184c2d6865b8c2e421a316c05f009e089422d80910d12095c13a80bd0d360bb406580c7033a4c6c92a93bf0cf61144316865b0989035684290cd218a42fc26687a501a9196e156807108c61184027805f0e6249ac1fa81870cb61a7234fd0ad0f4a1be46be46138c264d1c69b8d470ae2387a34ec20f10c218342d6869f216916b625f869d2152429485685ad214d1a7e8669079217e428c82487a50a420e6c67845ad8f4a16b2316c05f009e089422d80910d12095c13a80bd0c5a1a6e8e992f48c5b017c02780910d1219ec231845108c2116c34d860d044a09d417680cb017a095c9df819d07660ab49b98187098a4c14398872b07ea108c2df85dd05be18b486790af0d3b038c37c848f184a226234dc05f009e08940488275017a19e406580c7277e1a3c346846308c219b233cc3030a2231ca336c603092b43448678495215d199e85a90a5092a42da32dc823084518a62e68d28890f0eac63c848716d117b66478d69070a2e022e0cabd15ae0e145824091809e4a9405b8b6f0d1e024224bc3f1229911363c3830fa79a0b9a085c02f02160c3a0b6cca5089a05b47f14091a62e013c95280b716de1d8411280910d12095c19985c126d20dd2048c451262e013c95280b716de1d8433580f1019e12340228b4308b64dcc112805f0d12067412b82ad07660ccc91c8375023e17b41ea9141229a1f4c28683f10356192c0eb84630bbe18a40488ca5089a05b624b90c8812302440b690cd098218120b6c19102d918a69168fe68c0b1f543ed92f70b6210a427290c70c3a420a2f6d317009e4a9405b8b6f0ec202c49b982250cf60c1a2e0c689098916fe367819288b311640a34549a33a448487a8549204916f62b8857b1749165e3fd92cf10fa204c2148ee91e963a1c7698549835e201a296d3c5029a3b642a18eda89f7013c0bd84c48993182c32044c5844a067412b84bb87660d4a259c385192912765af8b6907762e2a24ac6f90719123e26086f909d5120e26593c688b315149e3444f8c86078431c44458a5a48121cec39d09fa488a221c73b0eaa08fc24e87791df10f363ae85a9079a48ba1f2cb0716061b6457f43cd8f522c0c3478aff0db22c1a1c6cdbd1c3a37e42b78dda86f7057c87c425b88e6096c1b941ef83de4bdc406434b96da2e945dd8bad16ca2e6c1dd85f303650c1e02f804d26b50be691c83ca85bb3bcc2eb85d5162907c62608a2083df01ec177930083db1e5c3c6921c836f1da437e416980f601dc80c41438baa0fe476a8f02827f079426b81119d724932082c4b31c9612b207bd12d18461adc71140c58d821afc5f840618b3e03da00bc56d030d005616e8017002a1e440308d5f122e165c0a18a7480c301843c880171aa6041416e4061802e04440308d350f363fec00b81111ad2018469a80c50d7e06da062c111002e018469a879b22ce043c06280171ae2191c67082dd1dd61e4a088c791002e018423b82dd16f2))) (q (ReplayFast.packedGroup 6 0x19ac33e867b044a1a2412b812b069a219c0cc84c103460b6c070819d055a017c0f4835b26364efc13a88f7017a031c06586790c164afc0af41e9860e0c640f492cb10fa0044214910309223fc218cc07700fa3fca183c07925c10b6e06780fd044a013c34482570256219c1a7834d033a19ec33e845108c20544231817b00864dcc02f808503e215a416d844d1d62108c1eb93be8347017c0d1886d010a19e40f886370c023bc20f8c0850e660fc418341a38922122c7ff419989120664776912f22761ccc0c78318833306648199321207e40f474585450a961ccc08081a31fe9066603b80d303e246d48d884cb033107c603b8489092612548e08f4923761ccc0c7c4d7253d03ee95d835b02a2017c1fa84c1006603ec08184c9259618241fe407388a203f4067846302f6010c22d804f044a017c0c7867d0d121a3433d825700e64f341b481f087af0f541ad866b09b6125c2cb852c83e30d3c1a69373044a012413a9255017a031c06586790c16042c1fe854280931304095866b02a20d6c033811f0e661814263804903e210b499582210a8a46ca0f8c1f1220643f41ec83d6898f477c0a243d789820c04875910321fa1be4071936c83e3130403c810103e24b2c0f7c0e12241012643c92f7243222549e28049060101ce07e8225009e063c3448257069a033c09581210cf619f4228846102a2118c0bd804308b64dcc9e6807282db05b48d84147a20243dc7fa8881221101ce33581a703de01cc88690ef220a440476b854509961ccc21686ed10ea1534884407380f204041eb9181236244c47a487330dda46ec2638005110601cc96781e9028e037c1ad93bf23350f5e265854b0a8a3d548da918b0e660f5c3768429238a21d42a6c2a10009152e9e3814883df47048e591b7221e151474681010a95063e228846101fa033c231817b0086116c112804f1c9a3a545da8277018e032c075818f0d26067412b86c9024204ac38081a10f5a18241fe8543238246948e5913b236e4634265854501be07ba2a1c1f102bd0ff603d807921e5063e02782251d2a47740c7875d07f9063e23180fd1d2a010c228822504ee03ac06580c71c9a11840bd818f0c1618ea007c4cb0a8a2034007912e86f7466c8d1917721ee46542a2839b19a50c0687a837b21a9063e0db8609031e0c040af81f10df227720afd19f234e057c89243018602472a1fdc87d121903c63a587471a8d033e98b804f254a02dc5b7876101e2033c05c80b101fa37dc246804508c605ec021845b26e6089402f84510d1e1a2433d8315033a095c1a6834f06ea1134682830723a60fc41ea83fb23ee18ea1fdc2ad0cd6180c0b9830f059a13942c483fb234e150c89143fb8a9a470c8dc86f907f51536550815d0a9a44ca2c4d1390a86472a2a6c2f50121150e0ae8aa087f7088443a92f7265222544229309207505b68cd903323760bd4263888081fb118c1fd80fd02da3a54027822504ee02dc9528f110196031c22d84610d2a1a4c2a18187247648e410787910f36182c31c4543844a3a548ee8165087e06dc4c28ea324fe1b7c36985711be10fee112816d1d2a013c13b80bd26e6017c1fd43158ec60c521fdc76308a20c562b389770e521cc40c840fd844a05b474a804f04ee02dc9528f110cb205441ad8e4d0086116c23084510d264b345da854309960fec83891a3231603f403d883d062a28321fdc4cb176a1be48bc9067233201ec07e804707ae20f40a384e10fe615341fd4543a37e1be48ce44fba4364e82275cd451afe17cc6a944e580f601dc03e901a81af035c070900489c716642ed844a89a7474c1f144d18776337a25cd1970a8a464a24ac3d70121064673a927082e706440b9410b821649320b6c225009e1a2412b84c502da0ccc98b416d809e1a242628731044a095c021845b04721a3c788830325ea05b21b1c3630a8a0e342a1919f0df247021b1c4950a9e472c8888363234d12568df9107233a0d8e03c81f082db0cb42f6816d03f332246a2838516f505b639b816d06c607e46bb8d350ee61924465897a83f30e145bc8b850ae245aa0b6cc93190e325c2b8874b22d5024626592fa80cf1d842474043844a118423180431d2a09dc06380cb02da183404887250ec618240fc869309f6019c84490cf0c3a43420fcc225008609dc065816d018e3a5404887630eba4774726846308c2183430481f8878b048c21f409182da089402182771d2a118c22880910c1a032c06380eb0c050246112804f0122010c74a91dd091e095c34983fd02da118c22884611d360f12247c33306e90f1611291dd1c9a07e61e281f887fb1a541ba833304ad0f160db83018aea351c6a186d31a8107e686690b70d3e43420cdc5091a51063e6ae8d5b0da635820b6c0431d2a013c11281f91e221a4c8ee8e4d08c205b485a9307214905b61128043176a024474a804f03f23c4432c827705da032c1ad8e4d08c61144230845b030e063c85590a9215a411c84f90a70982011c1eb852107fa21c4435886f03364a6c44a9409044241d40b684e30db20f120c7c0431d2a013c11281f91e221a4c2288461031e4c1c862418f88a2024423180431d2a089413b80eb03f2061c5da804f1e221964065835b08c2116c24790cd217e428c82483d70a42011c1fe887110d6066c37083012812433c83c816d000a) (q (ReplayFast.packedGroup 6 0x1b0c160454d825200ca12fc50504bd152e6b286d31ad5152658e85d7165d0d2e1d983331e1e0d2c1a845438a221162296c103027909161d583bb258217bc0ca8245123514ae2c28a38822b0eac08a45158f5a13dc27dc5dd0c8513b6101887f196e0b4c025818289c30edc04b85e503ad0bee2ee82fa89b7080c0c344d78a5626d2269c3b51149133600281828997142c22c44c987ee4842263c13311f1130605b91f8897f02e40648208843b08740ec44a7925a190a24ac32905c1124e99a912285430edc150449185c60ba4074c0e90651067e2f188c70fae04b42cd82030122190c31e8057094e0a9c0cf40c18182134a18ac0c1062906460608190878b03041e2448b818219e2091c0c1024503b606080ec89070304418410d81820432134c0c104d10ac606082b086cb03041b243c381820f0a22fc0c10ca511660608e5487bf03041ef439381820e4a226c0c1102110b606092e6885303049bc43fd81824a4a1fdc0c111ad039606080e487eb030498243e3818240a21ecc0c120850f5e06085b8824f0304093439b818249aa1c6c0c124c9024e060809286f7030427643798182395a1b7c0c119950db606087d886d303043e9431f81820c7a1b1c0c1110d0d3606088d0869703042b4430f818247c2066c0c101990c1e06091da8067030401943018182474a17dc6cf01f10bd611c8ec485df08e44bd42ed8f020fe416d87070e1231fc74942e58256251a0afc5d507f2057c383870918fe391216dc7cd12f10b2e2d3820326390ade08282b70131039e2ee84f70d8e2094321847b01ce1f9c08282b7803e4822150c6cf012e0ba211dc33307660d42110c23906a9087663381da83e31b1c8fe41ef8eea47aa0eec1dd037a0822045c4050d89010602082b70432022c9d687bc83d3030409a926c83670eac0d941d1835a0d5a0a1c57f0226050a0dac3ab267106b63988e7683471cc41f1419f83aa0de40e841998da231320b6c77525a105861db80970d9e0baa0afc6bf103505363d68ec8828f16540c54145826e0ed494e8df281fb0a147c740c181fa03044e989db0db2279a060c68f13c225640608a0281fb03f406089a28217176c45f40fd81fa0e144ac410195e242c41ae909481fb1a5c4f040fb8d66439a071c5db20a903561d483ab1595033e872836120ed02b6185871c814b1d7466140918bc6112a039c591266d017e11d8b4c809331947b081b5035a3fa2021c8cf1d45003e08f803e800b013c112805f08b6010c07e8463019e0544038846108a2001417680ad16de485c335867d0d121a3433d835b033a095c090812b00ce0124942800f00fe0b5416588670ad2047c24483d5092e01cc0488545278210a2048c2f505f645ca039c0ad014a01cc048919d05de460a039c87925ee486444a93c502c2139a007c04f044a03f40678451000a0bb45b792170cfa19ec3448257024204ac0218067250a118c0a8807108c21a34024819d055a0d6c335817b08b6003c05682fb05ea035407180fb0a8a01ca07dd0f505ca43aa071c101278a11643f992cf2652204c2a482e5203221148be40d581aa4f143fd92cf10fa204c048854905ca460a06ad0f905ca43c2048c221265646ca039c483029901261ad866b015a4dcc0248d05098e0bec17a809105ca466c8d1807321ed02468c590ef230201ce080845880934f3417d8f22801f033c00282ed16de485c112804f0d12095c07e834f015a118422d805f0c0a1e1c3c493cd096e0bec16d8f22800b089400791dd0d1a0da407180cf01fa0894027800f23ba1a2412b812b024204cc0ce867b0d1a1a3c335925506b60db41b7846102f601cc2f4864108a2010c74d815108c6116c9b9805f023e34140f884c701f615a41ea804910ce12241b1814d0fe61fec150887d08be03548dd91b1000a4602024c2250d12095c1a781330cf61a34347866b06b617a43208e9b02a24dcc272810b01aa012404884e1071a035a085c8430d120674156866b02a2051c0b681010a9e152a07dc02b0a29038e07e8225009e003c8ee868904ae0d3c0ce868d019e01c448f82e5059a0c3a007c225009e003c5da931b0d12019c12b400f88c203f40bd80cf00e617a4320845100863a6c0a8846308b6013c112805f01c61a3c33e86890cf6095c099812b00ce4efc13a80bd018e032c0858145001e03ec1af91aa828b03ec06a81450c2e0bf42e08385090e0d2a0a2c35f224d03ee2a781f881c7033c228804300e617a474d846101fa0544231817b08b608947268e9504ee0d6c0638927001e12fc06a854f0332053407180e10ff6448c1fd911e81ab035407181ee81ab12fc183830121ae43ac37c80d4801f05441bd84cd001e44c48c080df0289003e266854f0332053405180df0ff64b3c89c887d001d01ce228846101fa033c0a8846302f6010c22d822500e612240af8e4d1d2a2ed413b91dd018e03ac07d819f124e0dec06f9139223644a486d839b19a61514898419f86b6067c26581a3060e249c886419f86b646048d58927220a50240cf93c4828b0c1c94a9105035605120d1c4cb0a8a0666651800d043903ee1ad817b01f6038c07091232242447c27d8a2a81f705ec07582d90196031c05e804f084603ea0afc0fd019e013c112868904ae048409581a700e61224027937308b6010c07e817b08c6033c0a8846108a2) (ReplayFast.packedGroup 6 0x8e442c40dd854a093417b82610e5e0cdc06e42f7821e413445e42ef8ee614e475b8ee483a319243b988cd11e22d142818cc081670e1c05982031cf204ac2d28186833f1e440cf410989c6100412381d081670e145bf8385119200d43b9874d070e1d948e688fd119a227c05988d105de2de417b86b71d9e04245a342ef8ee61d343b282ef05ee1acc2f642ef9d4234b41da82ef06b102ce3a688c9006a473447e889f070a1dcc3b28b7901661c840fc858f021e0dba390c77f07b10dbe0848ece81671d344648035239a23f446c88cd070e02cc383897b0e4208e46e0855a81671d344648035239a23f405987cd1a7902ce464838516f21e041d2874d006a473447e889f11f60e043b987350e0e03ec0594109854a093408482610e5e037619a836f01b922f63498d330d1222f2468c10f02560e04620858f18851f3668a87cd1a4d23268e788c88fef25e47b583f7119a22cc5a287f691930e1c096874d239a23f445988c901220fdc70087f7a1661fdc465cd1b1aae34f463e8d4a9193167c1c348c7849a10440364851977a1ae45e44137828a04da340c39b06a1192e1898bf487b32dfc5bc8b4716d20ea417b4145828a25fc20483d8836b2af45b481b516f1134e3b98735157a2dfc3408b4687c7192c1f1803c826f134c09b814500ba2142462cf311bd208f45e940b3988630fc0598c40917f34cc45ec6d11a5d22d617b8d18874735241d18cd68e431acc39048af865a0d423fcc6b70d6a2f82390d16b0c92380411c83f705251c7644b886082db1c7456c816d15b51a0635b8eae8bff23cc4d986811c1901b61d98ce506ca0374397806c855f1cc4157418d8b3606322cbc7210b2d057e2bd815e8597177c16541f189ee07c2039c5ff00e511161f48444863301e418c47cf8a1a2462190c5cf06411d7e3bb87ce8e0715ec3fc42698ebe09a2193c777064d0f263b8891c87271afc1e4429f8e060a7a17bc5cf05ed07de3a18392823b0ccc9ca4047808e047206fc0df03ed185e30b8ab2914f0ccc94c411b82de046a452c5d511c50436152810c86cb0a941b243d987b21ef2149c2a10526218a44ec0fb1109226651b83b1149d225e5fa83b115ed03ee32480fa912b31e41d58ad6912339ec66948879ab634c42c78d4081f7141496980fa910b2fcc1d88af491072bcc1d88bf0910321f416d8e7c90fb333c1d58af290f333741d58b0090eb0fac02d841e897f100441c44598e86142c63488ed025211620d4c5db0f5a166427e80e30c7212fc0d44871a4ae34da356c6ad1a6521be6e18d5c90db0bbc6e0486b95ba173465a42af866a1534157839a90cf329c432c5cf1965210e4218a6e90c3349c99c8af68337066c69347d592fe1f52200c41308021534180932690b7252c2e989a890b3112c3cd8358875b2d5c1d68b4690af0e9c66d484b9ea2312a424cefd188121164228cd8908f3ab4627484587562bf2421c57b20390b8e3c6879105c520f60998c68906f28b44888a26906314242f987ce896712cc5c34823865a47a240dc81b0b9e175c598481b9b96174c58f480990122c842ea8b109013175c2ec8d848dff1bfc4044819822e413240bc57b0ae2318a408ccbf0ba62b72407c7710cf120364068b230ba63732406c5cf0bae2cd2404cd870bb22c8a403c54d06a5201620980590895200e613904d1bc91fee6a385711a6d1fce3b78b5c8dc31b8465545b19bce16c23edc0b31a7d1f66697857f14f11c363868afc8faf1bc455e47d5826e0ed40a287d386a6104c200839a8f974a3c60247c99b8e35823e0cea10b9e3cea3dec3b510660d6409a839a8ac70ed43de41e783ce158a3dec39b03d20d4a3dbcc7907522f7a3cac795164e175458b47958bae17646c5479395ae175c64347838f062f8c3598be48f071adc3608cc48ddf1bbc78e8d648ef30d441a982f1271d1dbe1c28b688d3b007c04c469b8d3a175c34d47699a36176457e4549963a15246e446fd8dfa4a045cd47558b9617446ff46418c820b8a39dc50f061d0e8e1988299032a0e8a395cc01075a313a265c74109951c762ec85cd19351c4e97583528e1b0ec45fd47078eca17b20f6c799040607b43f2887e875f175c1d746ff8bae175458945238e1a148a37ec5d70b9e2b12378c3b1168d1bae2eb85cf167113b63a18623076a04ac39584ec8dcb0e0462446e18b9232d236ec04b03b516f65da85bc8daf490c09e46c5860210f2356c5711a851a8e55a86b714b119c618086708d4305f431c469f973e15c45d3469d971a1764560469b8baa2afa060d2390f360302340c64f0ca2153233cc773179916f613b830505c516b62de85ac8ce3048c96242cf8a161614167466d83fe060a333cd130d862fca32dd041222206bc89e44358b2a10d2047d2d906e100d601a808e8ca74c5425746419dea0b9a028c051031118ee1c78abc841f02e4064820e8c5b1eb40cf46178c2e36ec2bc8a908c2f15fc2b88a9c8c2b2fec1d48cd8875f0ebc08b87dc824f100409346138d823aba23ec47d07560ec45f446098062007c12a427d82ca09f2302cb4b16b116e63a0830107f916c66dc8dc88b5b2e642ba8b9a86d3007c1b4454d82721532202c5e1083211ac21e8405024510662f0850d0602048c20c844a8b2f1cb4340856a8b1307fc0c54569a68611aa0c6c2030319069e08181a68583))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c63c8c1519150bd61d9930b05ea17b2174cc8d190a323c0af8c86856301b41c38c850562323a15bc6b30d6a327a158cc8d02be321c9188c891efa15d43fb40fb936604cc07d42a5870e08d6099806083ab01fc05880bd03a30ca417341b58cba1c3c293406d80da2862086c57105b5039e28283208167020c03f82e881331b1c086406d80da02cc1c387650e6a39e419a81b501320e145bc8b470b821dbc2eb8331046a0eec0614099813239e403680b3070e179409583b501ce164410181d50782209c278880100e600bc92640e7836a0e1c0368e7901321a4c84b81d0813306d41c380b300da39e419a874d05620a94073838516f202642a58d66813317741c3859108fa1bbc15b87990f2213c43218639040e17f423d81050132007c40042b7870219243b987351d8a22e411c843f10460d42073c5dd0b221d0c36385150f5a13dc41280e70796081c3ce85fd08f61a7495442b19cf202cc1c3812b054a164426d42a59cf201b41c381b50dde074605983350ee61d340e841b5870e02cc0368e79002a06d4127c2a5049a093c097812106ca101c340424f849a1b3c1ab824f0e5e3ea2127c24d054a0d5c158872f049d06d63b285ed070e39e4059806d066a0adc26981b50703175c20b41b59cf20e1c03680b3002a0adc0da841b0e9a0cd426984f1093219243b98735070210fc1ec84e90bf6121a24cc38506621fca243c6490bba1b3c00a877312f62d1411c83f706a212b4398832d0e4a119c90f85bb0bd231ba21fc5070a32335457c83ab05e50e0635983808837164400a87430a2a1eb416991e307961c7c01f921f0c210e0639a91cd11fa0e041b743d99aa21b4c6aa438191fa141c1c041b5870e02cc0368e79056e0cd43a683850eca2de421f85ed0d661dcc8e681b511f90e0657c83db19a90cd62f0880a856f00542f2812b1f0e0adc1268334856f1d9417292310e9a0e142f68dc116fe2de411c857b22d504362c885dd0a2a13dc4128207056e11ea036c06d021a1a2496686d3070101b61c2806d01861b7c3428b8280db0f647ae8735083601b405983871cf220f42768eef0ee614cc38a83850eca121a20dc06d070e39e41ec84ed08f90f6673c8415021b106c086806d0ee60e1c3b287351dce0f647778533070a1c54243c5ed16f231ac5bb441b88360e1c03683d9a3de0e9e06186d309650e066be86d11ae50436086806d016614ac1fb8387246220f42088380874717642e58af887030e0498786e5159a1764179410d80da02cc1c39231107a0e9c086433796c2313a086c381187101b61ec810d090e01b47ae83371e6e0e1c059810d08fa126457d8bf90ee61cd42a386db074512667ae856d0ee61cd41c085470a6a1aac31984990266202c483879b129e1f4a24ccf5d159a30fc5e9808909320fdc20882f3189112662b68907021e31140dd846d0c3a1262243c57b09a501b62438e79066e02cc00a810d0ee61d3439a8f3700da0e1420a93870d6619241798ec50a6608e41a8832d0e3214645bc406d8ada0e1c3b2813300da241c1fb82f30bd9121e19b841a887f15ec5bf441b8eca121c2e043a7874e257a19bc10d066e15ec1ecc38516fd0cde1c380b32462134a086c7730e9a04347ae83371e6e11f445c4337821a3d7405987730e9a0e1c91881d1870a0f62086c38703a239e403683371e6e1d3439a91cd021a23f219bc1d1070e39e4177c24d1b8107463b9874d070e39e40e886ef05de355c68d85d10c2a22e2177c74d066e3cdc23e82ee866f1d342ab916a83a31d3419b8f3705de0cdc0598e79070e1d942f6874d239a23f48b582391102162c0e843379cf21d3438391cd11fa2334436838685df1dcc39a91cd117223f41778b0e85cb080c172406d826601b20e8c3b30e6a04cc45781d0866b1b2c1da83510e5e0cdc19a8469080e106c01941098bb6166c099897f04060ed40ed810900960612200c79b0f324382187c97f02661f3c157862285ef1b2c2d28689081a209c2788193262a4dac2324261902e31642ba8c5c81bb176c2cd82f708b6112a059c7730e9a0e1c3b287350166037413084011cf20c3c1c28b8703f217045bc86b10bae15c48e688b911fa043437844178b922be220ac24d054a0ecc6ef8351080610541cd430f870e166c2ed813300da39dc8a3844b0e62143c20b894f061e0d52200c69304c31d942f6838504c239e4059874d0eca1cd421f84d30802192435987730e3a107428283a50aba4ce457144d3870a2de221fc7650e6a0ecc5bc8401083b1acc3b9836f0a0a2244430440191fa47342b881f886df19243b988cd11e225ec19690e28337426c0cd42619cf203743a683870eca1cd42cd85db026611ac22585030e620fdc1a983b30dde1dbc19882610bd90bde2cd818884c31dcc3249276821b227c1d982a5049a377c1a8835907ee0cdc19a810f025e00cc294840715ea39f475b8d1281f7105c2ff87cf0e76390a036c10d054a09340368261228e10741cd40dd81660e1c73c874d070a03ec0128b0d006a473447e84d311fa227c3b280dd03f10096099859f0822231c030843f004a21644a7873a81f70e1c17b8035161a1d940fc91cd11f623f43b9873501f61bbc29c83a5113a1c3207dc7730eca1cd41d985ed01f62de217bc1330b3e018417b88fd239e473217bc8cd1166232c5a2897b07ee) (q (ReplayFast.packedGroup 6 0x1b963728b2b0b962c52372c5d90b9a3662370c23d07b11b1613c8e9526b11ad61fc8efe8d531afc50446858d0a2d4c3618b928d431a842c0857514811a865d285791485133e2e38ac2880305ec26792a486af10041ab469d8eea1ddc5f546858d7a1aec5a44669802e4962265c1390995015e10e80571b05197658283ab19c119366f1858f1c0518d66df8dc50902373a193c5cd064d127e24f846483af4ae496c81d68c5f378453f410b8bb6042a314cd23114a34d214cc2991c4518763919326863b0c5c18e864287d70fac71846158c8a2372053d1cd11fa227c466916b143637bc6d580a71ba516ee39a853b117219cc38487490b75008e7af80228c231a8431f44bf825204e43a1803307d612fa104c8850ae2225a085c10b23ee08222f7c85f117117263758a288b772c342928d2e8b5f22fc6984597916a344a02bc057096d157635f85468aaf338c1d58b068a97142c045854d12d113ce36384f308164bc22a1c3f91a1a3c0a294ca8b152e057c55645158baa3caa276c09707fe16fa1fec3fd23ad13a68c8852120c90ff673e83fd10890ade15b8c2d0d72308a121c2430f8d136e2d2879b0f224d82104c44f0412190a269c139083912fe09c86c48533340c14c8c22896f087404e80b5249902360468bf8853f375c14f8cee8967081c0c543819cfa15c4448424f849e37142e68b2482130e0408441ad8b3604cc0d644999ef222e2243c5a108d61e3c91742ed8eda1c3444182ed110903e631a862f01f111d652d8a5114aa1dec529443f8d821ae4600441d860212fa20dc64707b1105e2ec9210880f46bc354917a87fb0bb443e41ad835a0d4a1ecc7371d850eee53985ef14e90e9e0f9846487471dd43bb8cf48737165c1c342fd85fa1af435d86b9180d0bf617e8c210d86369a17ec6bf0d82302a15bc6bd0d823892098ca9b05fa04c42f58dfc846708cc17042a592c225bc4ba866312c906be3de82470496158a0c0c7890f0e00fc9a482b681ab035423a8aee81af060415240419f0a3ec47da8f671f4a3e4c7c480d7035e01021c3ca310a8600ca1b2c6b30d622efa110c221010a0f9c19841ef8be607ba19aca9f154e17cc55d43318736201a157c05b0dad034e069929083030a141448180854b0a9414882ae861f0c3c14282891f590c3e7ce829122bd0bd617a836106ba42da17aca1d22d10bbe55a86bd14ad0ba65498aaf154a224c54342e5875620c215bc4b7084504f6017801f02790ac6148828f051244fa0c0c1810d523e82157d1590d524572152cf451f35088602d805d06b1044e0898220853f0a64606424f8bae172459542218bae1ddc1d587dc84271d546ca85c71b3907ee2ee87ad104a13dc417844f25e505b60b68d2c83b3176c22589b70f5a13f4981839d089e398a0d1cd150af229b20b6c5711a7905161d18d170b9a2bca084c62915e903ee56285cd1759030e55b845f07f9026614f88b880db1d2c2ba88b8804b210c2c0857f1a55005e0368c93074e1a4c0128e7901320e1c00b806d018607643c94017870e01b401280991cf2030c3c9838700da009404c8e7901861b8473c8025070e3df400b40c38b8a1df43c087350b3604cc22583f7018621ac5a2871500c205b2061c923021102660368c8f004a0e1c0d18e7901f61dcc03686b30c92084c1798ec507ee08e46e0814503f602641108235065a093c3a380c2849f1cd42d788b8846b0d441aa87990f2204bc0c987e70635088665786d3195907ee762823905e61cd435987730a6e19241d98351065a321c0fd85190ece128a0a2c2130e6a1acc3b985350bf603ec03681448427068c73c802500da0e1c44a81d98b22080c095818683471d942f681d91cf23df407d877300da1acc0d188b9190e15c464441a39efa009403683870e6a0e940d18c871912107476341d980da323c03682b71cf23df407d80250ee60e1c39a81d90a6a17ec0a241d9912a005e101812b1b8208e400b916a83470b943db4145990a31ac64340fb804a0e1c73c8133258a1cc41a983a50eca068c2f6402580da0e1c3b2802503b2051443380fb1d9d0516012806d070e084c1108235028908860ec806d04422194152422184260764012806d070e0cd40998f7d0f9e0c3c408885b22d60abc110421383b2009403683870eca1f0479d85d321662b5a0ecc02500da0e1c73c81d901f605141098387004a39e40ec824f00da0bbc36587730e6a32345ef86b70a6a1c0c45c829b07ee1d24648864d0d0a11a45af84b318f208e41898952849f0ecc12741d980da1dcc39a81d90f061edc29987150e0e25ec0368bdf047a2d7a109c213054b01b464341d980da32341c3806d004a39e410981d9190e0ecc2bd8c8f03f71dcc3598ec5117208e43848359021e1f720ecc8950766025c09585e5128e188c0ec81fb15c1084e73c82a5004b01b4174806d004a051403682b105ea1dcc10987f911721d2403686891921084e03682b1004a0bd473c8773076609346ef835907ee043c1988ca904263272198cddf07ee01b43b98c85190e1ad438142f5856201b41c38e7905df225417787b6828b32342bd8c86804b0e1c1588e79028a0092158c06d05620ba67b98db0856301b4174806d070e39e415888950eca0bd419841a382663b14179823907ee4c2c1aa879b03450cc63b98735056e14d43348c85191e) (ReplayFast.packedGroup 6 0x10de34c843708c90ef622b8ebc87431c7c38b42618b5a0e2c130432780622852069c7710a761a942a386db0d56065419383a10bea06e41de80d28a731b0437044df95a6175c62f44cf8e6e14e45e182ff04821a72201c40b013103ee07d85d3099d07662f884de813316640ec40898e0a022468d80990e0a022442240998e0a022420185ed01321da438387351ad61dc429c88fd1a7a233c964816d098e29da2f6c5ed08061b0c044870504762fea2f6c70501121c1a04cc4030132022438287650c2a131c2f646158e0a02242cbcb81071e29da04cc0890e0a211438280890eca100c6b58771170234b457e87690bda0e3c41488f914ee0ecc087829d17f64e1c361809888071c1404481439e363122044c089074a005c4148941011104363a5810c8113005c04481430336131c7778143002e02240cd84c711f2043c20184219a2a34945098d128807050c00b80890336131c41483b30e0a2424132829d061a4ad474d84391ef236bc58d8596833741645bb414381123b32010c02119d102260448f370112005c0a1819b1052131c1d98421006a1afc20188cf0d622f1a210c90904ca0c3496c92b50b2a097674d84510315066e0cd80890d7e1d943b8825d084223d403692888843311c0368c4284bb1cd435f87710a72235400b88cf0ada050c30a850b121e23a421085e90f620ee41b8825d0cee31d43c946158ee2022435f927f07f21c0a0a1c0890d7e005c7a683331052482c3c5879b0ee2233c35f87350a661c542b680250c2a1a841c7814314e91856285889b087a19143f844a38aea29c20a1c06d14e102260a280170112128c0a184c70335128e0a18089002e1afc0cd829d1a6e1fec201419b8eca3a8a0a1d20b0113005c2518143098e02242ec81778c7628da044c0170d7e128c19988290f16050c3b887350a661c540cd85470d56233c2b684c707661d54044838f12c608f45388a67146e0fdc16082e5201207646a84089957a28f40448176833714ac30a889a82873bbc00b84a30ee21afc39a85330e2a050c14e87710d7e1cd429988a10e2a23e408788290766066c3a485270ebf2fcc9af8d308e932e146358b788287050c1c78a7b18d629ba0a1c705170a19240a146a98ee21afc39a85330e2a1aa45f98b791d3234ba14ec909053a0c34132452787f2149a251c1450e921dc435f80170eca1cd492d84a302ae4a243af838b157a2da41728b7c8ebf1dc45668c3905ca3112251c76524b61afc00b88cf0ada1d1c39a879304361dc429987150a6e176c3238be714360fdc21e850309460d045668c39188a0b9462147498d7e005c77788cf0ee21d9439a925b0d3e49fc35a8793060610e416c8165256a1efa354c7710d7e1cd429988a10d6a1f6a286c50d07161aa235dc771083505de0bb81710375100e1fc84028a1b201c28645098a121d7a32ac57f119d15ce32387488a1b31c435d8c54846f195411b408b8a1a022a12fc57304bd1d7e1d5875e82971acc0a548099d9a348a1c9c5d50725201e35f8a0a8ff30c4c16047f797722e440af8b9c8fbf1d042858763121e1f7c313843107191fce5d18bbb02be2e5a3f3c90f0cfe45823e9c3290f9f47dc73347058d121c12381c76524fe1c0c91a43fb87f616f23d1d2890aea48d23c9cb830716312a3c0c997071625721e2c50b0b160f12382c0230d261bfa201c735080623f48e68705179d100e44f84028dff1d94368cea3130a1b7c3698d6e80871d94021469fa4fe15c49444237867208da34dc38700661cc421d856a8acb142c2c587630ac9148e9e692b106e512462298a24882b11840c544038a4614e21fdcbb504de1242011c41500460ed4414801680471a24011426784e23c4a011c267002e0fec47c802310521a4c3cc84690806115c22d85ff0d361fec2d7857116ce1b7c69f469b802e0fec01188290f3211a4201845711f2116c2ff885f0d26263423e82670e6a47347bc86ff18124e721fdc3fb0d260d5c905461189ee18421fdc80f002e099c39a847d07f623e401188290d261e644c684690d361a14201845708b614e42ff88fd10be473434f86d10ee71b645c146d1974615c45d543fb84ce1a4c5c583fb0da215fc5bc46d1948e29143688a488bff0994484818b0f024b62011c6510c9e23e415181210e321dcc01143fb88fa203c67488fd0f262de499c8abc86af0e3c53d86d314f9099e208801706660d5c09c81290bfe099c234894f07f515de2bb8c288dff1e5437f86d310111ac65d1823d181d07fe0ff87a28d4704941998743048e07a4226849710c50bbe35186b105dd1f3649e893b126a057c49f47c7945e27d41c989fe8f8301fc0588ee28de31bc45c447b7866620ca3c9cb470d6e2e121b2c36510a11e0e344819c8f0302f413787188ee708c41fd80bd04ed1dbe02e8f688edb19ec36b47678f220d4a0a1cb79170228f45bb814315791d56527857917e9038e0bd80e28e9b013420041d180fe02c40e84495810601fc05880bd09291d262ec83d88e771d0c3ff472f87021972022c48d00890b9e3cc92c2808b011417347219d8a35da378c6f11af51c766d48e0708da388a38cc121025e00ca320c3290c811c3e6918d7708da354a114c22910811bae101831a839b3b840e646a98d521bac5df4709847a3b122becda11b1215f454446f18626300a375c6bb1411))) (q (ReplayFast.packedGroup 6 0x20ac16c8e9b03ce09c42fe8315019a01bc25940438eca01442c880150ec61a6403287ad09fa47bc0448073006e02548f1820701da10d4066403d80861a3401e83b31052091c05380bd1ebe09dc1b840a7805600f402185a5076620a491d8f0f0696029c1ff81fa814f08e4099810f014e480c1c08eef1d89029e42f87c3014e45ac3be80e71a61010e01e87650cb21a640218f5f00cd010e01586590eca169434c803d1e1e0d2c21980430d9e177427883ff08ca12b40bd8637092d010e01e83b310523c3c11c8133021e48ec07580b30e8e010c8b582db1616284c6c640b38f2a02cc45185fb12f635e2075cf7901d61fea0a7c0670d3103ae32c8e15008615c458580eb1b1e1b4c6c640eb87f20e0490840439a621b4c699403d807a1a7c075868d251200f434f927f0a0a1d2c3b28659239a0b6c47e880911b207641b28985008619240a7829280871d947518771239a23f439b865906ca261432486d322d623c419b834109be010a0ecc76525121d2c01e869f047205168b58984812b025420785be81d700ac3b286590d3247bc4c2894102121acc021403d8f0200ac32c803d0d1a1d94075838b045a0222075c5db0b360c9c4028671071a099a01ec02b0eca196434c862d0132100c751808912820fdc404877104721afc0a29210805700ac346803d02ae03aa0b0d16b05b634c20abc76307660ccc1a88909029749441bb41238b0e0ccc1a880590e860cc4218831481d700f41d9833306a208e43b280eb024605cc905874722d63c3c3b28173241633a447e889f021e221a093c3b306660d4412380bb017a0f3c1b883750cfa09da091c02b0d1a00f4075920b023233a447e86f707660ccc1a882390e8e45ac90681771e1e043c015812309e6021c594881d10f206ea091d20b023233a447e88cd241a05dc199835104721cdc0cd86bf0bb20f6c50d8cda82331a841c784a314e903ae01e83b306660d4401580eb0d1a4aca075c02b0d1a00f4787813307660ccc1a88239021e217c01a91cd22d623f444f888681cf309c8268d388167200c69b403d8eca496c01587810cb200f4028815f0d1a1e0402886c90b2a019400a8765246a49fc75185cf0af61d1c059809702c20a849b285ec8167165401b81eb0982230c2f492d922e90196193826b08520e34928916080a3162c48780650fce10ec19c838d078a048c02840658fbe1e241cf403d80561a343b2803d02be1224130802b0de60d6c944923524fe217c28285cf239a23f447d8903113e22a4353858f1d4617c4310861f0aaa4c4408c80e1275e139a01ec02b0d1a1d942cf803d248e1c8c3988375251248d442f83b90aea473447d8deb08f23a8a01ec38b011208e43b2814a80571d9432c8699016603ac00a843901ce20a478782390496043c0938065004e021408e802b10c6114c01e402b81624a9405f802b0f9a107c280838f08ca15b415240658cb21d9434c80b301d6039c00a88290496091c09387430872055c03283bd0629019636780151052091c1258f0f07860ccc3a184390ec2047409e8a23121231d478985e908ae118c22e867b1a0a01943c484ac82af005441482470496049c3a18239087219640ab8747062a15b48b582e9071e1fda093c4390ec2161c4d340eb81d608ec07340eb816619643b286990ec2039c3a183330496091c78783b301d605cc2d58127024a0ddc13984b10cf600141ee87330a0607642f283e30d461b3c22992bc83b31d940b985ab07ba043c19987430ec2196443a846509ba055c3b2817319d2240c35388fd113e360429281d9151a0e3c47f8a8e82af14a41c787f2824f0ccc3a18761023a3c4c083867b000a0f7439940eb81ce0ccc3b280b30cb21a643b083770cf60ccc12582471e1e1d841bb800506661804094920d0e86482c10680eb1c120e441b4895d0b7103ae1c78a9912660f8418080c281cf3d34059c6590eca1a64073801502ae10e42ca8e9b115a03ac289851102ca20ac0f38271024e0bfc36780b309160dec037840f08c90bfe414815e824f09ac90a860681cf0c8411d86590eca0c841fe822d0d9e049c1db809704c21d94944923524fe1d2c07391cc824f09843b29289246a49fc4a0874b239a23f444f812705fe394a116c6cf0d32167c2f0840b248e4af43988419046e08b47894437886e03321fec321011248ec0af838b8b3e04b47b5845b03110d961b2838b126d0c8632c87650d320ff428683211e1e043c91d8239161a00d42d685579cfa22445098556864300d4367876504724a2491a927f0e9614142e791cd11fa227c2f383b7012e0c822f3c12712822f1a286c6590eca1a641fe823900c204cc0a5d289246a052c4c243fd8eca08e4286815f24761ebc58485e70d5e00d432c83fd178d179e1d9923b06661d0c2f3879d1e2609cc9e686410172493c211803e82bf1d94404923502be49fa286c50d02663c3a286c765047219644049289246a14343a585750ba22f1c8e688fd119a199478a89408bdb0dc4056c0ad22c116b65998ec525f235d228ec99b1292267c4c88481133903b6076843101d50d0e44f884f119a1cdc3308c6d068614744784127961a1ae40938c4e85ff2c344a08035239a23f444f88b90eee0bfc1a48cd319ae163c66841279606350c40c8d3281cb049c07245999a52171c69541d997362e7c5cc81d91719) (q (ReplayFast.packedGroup 6 0x94066852b07ee2df40768b84819b00ac028838f168e1b0403887d7007a05dc90587470ee22dec2bc88b90b9a2df2028c03d00a201c40bb80250c1a482c3b8802b0e6e293c4988a3d11321b0411e80cd01ea29bc2eb8a67119e48441ec85210a321c440698a7281eb14ac1fb80f5242103360158a4f0d8205dc90587470eca0334916811e819b293c51e823d0d8222643b883330cb2176c085856d019a20140ce83770e4620e492383f7082e068a085ca4f0d821d1c3b880f5117103b62e682f2819b20a4044879109e2042a038c025007a01449058333005619649068833065608e4304810f00b207a40ce822b00e21d8c1b983b9019a0e3c5bc8b7d0afe0082066c5df241629bc5398507004215b4066891b247a17a40a68a7d261a1b643ec40cd876a482c3a3873706de29ea038c02b0eca48b41bb8ce90ec223f44668071071e2de45bd8b830c8e197a038ca4f147a3a6453c4025807a482c3b8802b004a05dc03888fd19d203341c7858116fd03365278a75147a226453d85d30e1101c639b8071071e2d1c3098b7e80e31cdc527861314e900960388763007a014490583330056196490688330656043c02c819d06e60ee40128ce9167e23f41dd889f071e01ce5bc8c2716f901c601e920b0ee200ac39b811919d223f448186a700e205dc03986c11d5e471c5bf407397ea2fe42bb8a4e80e300f4028920b023233a447e889f0e8e0ccc9068833065608e4087916b110d01be3608f2e80a33d3401ec06f00561964028890904ca0c3429883cf02a600ac028806f12120ee491d803d00e201cc3608ac917f230145f4811517ed01ce91d8b0d04ca19642988909061a4ad496c83a500e615b412e4073919e2f1c11e8c0480e301c43608b4680e300f491d86fd0fae0994484830d0e8601c441488f905461e2c95a810f02423de403988a70b7600c42b680c59d3611442ff40738ec6117c138869a80e3196411c810d03390146015806f007a03147bc807119e604240568f1f0d820f64323805080e3057c062806f0b22080c1e0818b030e0134278807101da01cc066405180a21e4a062c02b00de00f493f8765246a173c2bd80ad1e3e1b0406241619e5216620afc659005601bc01e825302be02248f780510dfd04365e3856d04d500f640a9231043600f4044406f821a03c491d802b00de05843be86c117e62fd46028ac90a0a15c45fb8be9239a17cc88a4161821a01bc078923b00561cdc08f87fb04121dc40a281090a6a17ec3af857117ea4d7c6a0414596f215c45bd411f8056473447e81450212047a0a2cb790fae2af45c587712671022e078923b066600ac01a91cd11fa23ec44f8deb028a1df43608bf317f22fd4602858f0be2022c08788c306aa07ac2664145a39a23f40158145161a047e08f8737047a2fa41ed8ac8828b1f5c37e81379172233c33c410d80de4a2434f802b0e961d940568144818b156c5e3408b88f20ee41b8406f80de00ac06281370b3e0184279840b01164dac7a9868d021904de3b286590d3201bc2cf84050672099a086c0b909ea0e9a062d0b300dd02b632c88c480df00ac03780ad24763bbc0448239018a043408f82090ff61dc41ec86470d1a1aa468e410d9dde022411c80c50e6e043410487fb0ee2484435681270ae20fe468a412795ea2fcc68990230581047e23e8bc6821b022411c865905da2f1a056c06f0eca4a24404810d24fd01be01586590e8201bc2cd85db015a0ccc2638133035a0bc4962844b0f221e2c39180d103fe0dcc1e780cb0c161242056c06f0cb200ac056811f04a6022208fc5db040604b436e818c815b01bc015819f023e0222037c02b00de0ccc09b80f1098e04cc11c847d06a61e6c7bc8b33018a22e48b7921080df00ac32c8253015a00ac03740ad815a1a3442f83a500561d943d180c5239a23f47a384ce815b02b41d287650056196417e812701123dac1fb9235251220242ba85d10e961c2a093c02b023f196412940ad80561964129806f811204b42f18f6b18ee104c100850f096d019632c8698808727e403240158d9e0054150804307f602b2021c01511de0dc419c85bc806f00542ca803700ca130410787a707f60bac1b881df06c500f6474890f09b2162c2b28e8503c20dc4002818a8057010c3b2802b0cb201bc053868d007904763d686c9076620a41238f0f111e0b3c2c2852b0bb60b0c2a5831d04424a8c01f403d80de010c1d983330cb21d94015803d014e1d8c9058f0f021e041c04180851ebe07541b9803f0d9e19ec4b589ef10e6140c3e386d312860e3c4ba41078b1a10e41d98829048e1d0c1258314814f1d8c1d9882906661a6436487ad09fa02541bb406f808601bc3b080eb0d1a029a075c3331ebe0dd2053c06f00860ecc414824704963c3c01e802b083a029c0cd80b309da158a059c76106661d0c08e81071e260dd4139867f0cf6341408f924f0651029e015876500860ecc41482470496107401e920b0e8e08e4916816080df010c01e920b0ee20ecc414824704723c3c19987650056196434c86c90f5a049c27e84d3012a029c03783770e3e0bea053c3330bbe0e841bb4095975e1c02037c19b0d7e043c08485570eca17bc1ec86470c2d010e7a6803d8056196401e8043053a4acc4848f5f04d1010e01e802b0cb21e0402180518b220c0c21c871b02ca) (ReplayFast.packedGroup 6 0x2f4041875d0f1a1e447af81d10a620dca013c697002a0064013865913f2239c24a804902c21a3c05681e8809316a400c40278cb200544fc801911ce02f405d80b10e6e1684052878f0f221ea47c68565105a0ca421f897d1362009c599853b0d4a147411f8ec513b1009e32c89f912ae255407d806e8033005400c875d01d500663ae8c8300be196400a89f90162006495280bb00fe009c0408061028208443e0818d00920a3c497406180be005405f80bb0cb201c404283670c0e0182042c01500e2017c32c80b100324a9405f80bd0176021404086030f3e018434583cf02a501864fc80bd0162021403f8083092a280419481a31342304418991450b6e454a02fc95d002b1d74641801480870ccc0f383b302be091c41440158086058400a4043802a010c02f8f0f076620a402c82470602483467b8f36808700540b08043002a2ccc09680611e8d010e0cf801500861ea406680a502c1033600a85c700e301c45be4043802a173c0218d331a6e1b643478d2e8087005402185d30b8e17441e6812d0d1e01846cd82130db2365a021c68f008501c6622838914e5010e5008187002a173c02f875d008648bc3c687910412171432c80e506ee0fec112880504ad010e00a85cf0b3a082200ac05f002a1d740fd40378666052c24740158d2e1a3c00a8d611c32356200ac75d022616a4917878d0d1e1a5c02f8071019a35cc3ae805f022616a434b868f245e1e3403880cd18961dc43ae805f022616a434b868f245e1e3403880cd0a2e19646b786b901c200dc02180151a3a215c07ac3f901a5038635c87711a7e14142b785f1075e0f3442b873701a614543f083f712da3472066c21b0c8e0804107823f0a2e19643b886d913ba03346a1803700860054690884701e903363a787710c8e14142b785f1019a1dfc35f8343115623042a986210c3e109407086e9276d03363a787710c8e0f6419f80cc80e3044c347820700e2312c089820700e21a5c10dca1f18a501c63ae85a9245e1e14347869700e21f7c2d742098db234ba038c23f0eba16a4917878f0d1e1a5c1048d731a5e35bc3b886b910ae01c490842098d2e086c1048d330db234da10dcd470db2350a104c6470d2e0824107cd7d0d72236c2fd894519c5082634b87710db2083c19b8347067e0824780420f8c8e08fc34b83d90d7e348466f806119ee0cbc08782098a06110a103c68f17061a5c5c386d91715044e3ae811300be07ee1d98829048e0ccc347815e82271a5c50081fb030e1b64347811283f72d5c0fd86970cb2260c0c3868f0ee20e2411f8a790c8e3a0c1ec41fb8d1e1a5c5008773030f2e2c9208c52822729e41c48c4a80bf044c34b868f030e017c91d81ad101a172436c881a80bf061c34b868f00be1f2443786d91a5e173c6ac405f82261d7434b868f0b5248bc3c2818703f6017c32c8253064a1f7c1008207062645441048d610db23562104c61b0c1e186488991532402453a103cd5d0ba2174c69090b3160508065c5813b8ee62e1a02fc65900be171c09d41878eba044c2d4922f0f221a3c34b86590402081c05683330a620dda056c209015a196412986c1064a061c10d87711dee083c5c5421b8d8248441ec8647189635bc5c18051062614848a842078d2e1a3c0fd42018eba044c2d4922f0f1e1a5c192868f0cb206b4129843f040202b410382098e563db436c884a840f081c10487711dee083e1898d7c84130f6403786471895081e5ab8b8b0ee201ba100c697035a1a3c0f441fb8aa230020f4c55b015a30143b88659183e106c5fe41ad866602940998766830f212469b86bb1a5d04ee3028b4b047a2f52089c18702761a3c34b81130359079e19981d902ca077e1aa81d586ee49441ba411386661d7432c8113245e1e440ec877882271d7434b8659066615b42c981d90ef20e945868659183e07540ef8d2f1a7e2bfc66d85050225077e3238a1b07b2234c3bb867319a2334c65e8ae283b30ccc3db832b026a07620eac1b514f906b6347819f140206b40ea81b482771d7432c859d0d2e48bc3c8868f02760ccc91c8829027207660ce8376827728040da813b03ab0e240ccc199189504ee3b98b8a81cb1cc419c833b0ad211ac072813a836b29e436c8a80835b0eb45a38b8b147a2d5c5bc86c10ee213520d1cf0b17a5067e5bf8c47071229d20c6ca3707122b320c3c239030e1edc056418784721d740568333105223e43c8922f0b3a1a3c0b2c42f02bf0dd48ee837682a71d7439e827d06e105360a680fd856203f47c5414d85160a041478f96823f306c7088acb18622fb41728c12822b37746ed86d31bad04361f9846e821733ec29340f58e6e175435a40eda3ce1bac12740d38e6e484429983490e2a22840da408b85760a7c1fc8db312a633aa015cd911b422c546758d990bd61422012c6590eca00ac01280290032009c045825501a6496c199883511f1034e32c802b004a0064014825501a60ccc41488330f321e6c7ca808881a73d34045c025003200a4015865904aa022c3c0808500fe48ec41480890f3232e2045c6590056009400c802904aa02f405d8781098e0f3c484808a819b1cdc50b406f848201bc038d16d00790146120803d8e6e3c5a012c02b007a482c038817700a20e3c5a387d70d8200945bc85d70ca90096015807100a20e3c3eb803d02ee)))) (q (q (ReplayFast.packedGroup 6 0x9400c8e11004e1d8401583330e86196460180d501ee01143bc87990f1601946bb823d1a6a01bc178837701a2067402a819300fd020669a8d771d7601fe4528d2280df009400a80191c22035432c80f700ca300c11e83330ef21e6c3cc88f9021e3c4c09e804f00a6016c69a8d77049e3ccc75d806b8216348a032ca4b00ca2b1a027c01911f2196419987790f161d84026c7430ed90116013801906661964022923910523c4c09c819c808b00ac013876100320ccc3a186590f16096c022834f05e20ddc06884e2808b0ccc3a188f9046e0da42a640278056006400a8659008a013490687b7076a0cac09a810f014e1d8c00c8333002a1d0c01286590d3206741b98d771a6a013c9278e4927164a94013404f8cb21ffc16985030726348a026c019005601143b183330e86196402781570ef21e2c0268609045220ac92888ee809b1964012801500321a6419987790ec601345c4404f803200ac0228015004a013c08e81b6809f00ac022858511da142c63485db00321d8c32c804f1052182439d819d0ac21e1420080fe809f009400a801900560114601858511da31a42ed876306661e443c5834f0802226c25f825b04620dcc9278e491ea60534784900d02f2292a026c025002a300c11e8019066623e42178071009e0dcc0268e4901f90116015801500321d0c0128659008a48343db83b50656010c11c810f0e3e06dc1698d771a4634d49168662808b00ac0228015004a006408783330e8601ac1d98829048e057c38f81b70d920b4c1618f331aee348c1c98d3480d7005401280191c220ccc3a1865901aa03dc34c87ad00d620a43bc823900b2176c071819d1cba0ddc38f83a105a601bc6bb86fb2606026498980d680df2b1c5e28573172901ae32c8025002a006434c8c03069e2e2411e806f085e01c4027805b00a607c403540718f5a09dc18282e680df19640d48698809f009400a8c03047a0dc49278e49254a03f2022c02b00320ccc00a80250cb20d541a98f0f04721e643c8879b036e011403584f7012a0dc410b804e80d735dc32e82dd1d8901965d4825f1741013e1b892d9256a18fa022c045044a18741bb404584aa017404c402b80561a3400a80251aee35fc36f8d70807b1dbc030402b80320ccc00a80250cb200ac027803d0f6e0cac02c8d7b00d60ccc3a187b70ec606bc1ea8247076a14f41ad80650cd6450421d87870f12148c0228397078e10ac43d926f13320e54139806f07320b541948b6b03ae02e40c0406f86221be4666800f1ffa0f4a035c659033a4582027c04f07660d2c414851106064aca027c90904ca0c3419987430a621e2c95a92d90d3209c48a0839b0e3227c4151403d8056006401e8f0f076620a41238157024602ca01ec02b002a196401e8065009e0bc402c819d08be4c32027c025002a0064032802b007a0ccc41487990f161e6c027806b00320ccc789406b8cb20adc70880d50e6e01ac299871506661d0c8a0810f0ec619ec36b8873055e35dc08a80530a0631ac3ee8ebb0af9013e09484ca807b009400a8659056e035400c83330e6e0d541a98e1104721e643cd869922ce01ac76292110a8e1b543788659056e3c4c1fb86590c1208e4262805518563aec045402b80320ccc00a80250cb200ac91d920d0f6e0cac2d58173007a06bc34c87611e260014300813107c21a8c24b870f239100f60ec87610d3100ae00c802b002a009432e83b3105208e479c87208057006419986590056014401e804f069e017e2988f12809f19640158051007a0064199805f00c2013c789806784e6401a030c19d1e25017e00c806700a100f63b08659002a009400c8333041a0ddc002819d00b218ba015c325004a00543788659056e035400c83330e6e20a447c87990f161e6c708810f00a2017c92792371ea601840998121054601ac13381f70a6e14cc019844507e204c445888a1096a468401e864d1aee11b4015406191f2493c7a983b9021e20a43c583330e8608341b48f1308e609c4030854d009a16ac0b98493201a11d2030c3330e860da43b082710a9a1db202fc761091e0062028c01500c900f6592863519dd009e04e82c68033009400a8c51002a009402f8019004e3a8c8f78d7b0da6261200cc02700be009400a8b0518663a8c3b880511a6a175c00c88090bba00f46bd91fb03d60184359898480c3175c08b873701a6151c1fb86ab00fd00f62eb81170ee2005401286b91dd600f2028c051004a00545828c331d461dc402f873700c235ec04c840307ee202435f85d90d1a48445f3823f1789018602f85db004e16940128015160a30cc3b887370d72018440485d900de00f48b6921280df00540128eea80c3176c2d2840b102a491c278820b1aa62edc28184670b9a07ba028c025002a017c01380610b4a300c3608b0518663a8c3b880510d823a8c3b885db080601c4037407f8376021c0f840718bb22022030c025002a300c7a78b051d461dc402f80270e6e1bc416088090bba169400a802518061b045828c3300c2014669a81170bae0142030c6c1002a009410a806e80bf00540128c51002a48d40128ea9130a2e2411f91d11d8901267088737158e2dcc5e88ba917962ecc35982e4804f005492d40198d7e03d200ac75d002a00a405e802706660064345827706ed00660138019002a1d7432c8cb10666) (q (ReplayFast.packedGroup 6 0xccc0ea875d241a48b43db923b06660cac0ea8745241a473447e889f2416043c1ab807280430064009923b00861a4c00c80130f6e0ccc0ea875d036d004e010869300420064024801300a608e401a8025006e3bbc42f8735021e016c3fd8771028a108435681270ae22fd43fc8af680b73bbc03091cd11fa227c0734037806e0064012885f0042014c02480350142004c1a78251049204cc20e819b02ee482c08c87af0bb2016c357835700bd016e099811924160ccc0af83a10a5e016a030ceef110a199c4678d3680bf1f5c09b405b8c0208343b881770bb211f40d385ef0cb61b0c0464035802600640248021021e00dc0298061004a217c02d82f7006a473447e889f00bd016e42f840d0d960d3c128810f0666059429686932416016c413819309e24c5424684650ada473408488fd113e039c69786d91a65016e0bb85ab02e608343d791cd074223f42e2889f0c02039c546805b091a196a012c021006e0092030c0210d96004c00c8049069e09441248037066610742f0815f0d261ebc1d0405f88fa3de458685bb01ce34c435b8bf280b708340ad8b0d14de41345384049803200dc0108023004b1a4c0db4013803200dc010805306660d5423e8239049209440098049004a017c349805b0e6a03c47778061181212643fd86ad0ee2049c2b88bf515ee1fe468a406181e2203c34281451171016e11c805a80bf014c17b4049804200dc349804880b7300c70886f11a4634d439c82c1160901260db920b06ae04ea009c0190042004c199835504920124022404f81e222e2009c019066600841aa8251006e014c02d804f0e8a05cc2d58693064a01841b883b9249e4a94187801300bd018623e800500263de41778b0d117229fa02fce09149a28fc52184f91481016e199835504a2092420880c080a70ecc1268828806f1a54010c019002a00dc029805b1e1e043c6b4816d1ad60084696405d802a15246b48d6b1a7a284c696405b802a00dc3868053074635a4078816d15fa34b42eb86ef1171014e02d8019006e010c19984c702660d4c78787990f221e6c02e859b00a64b149a98aa903fe13f4113405d802a0e8c4228d6915fa355c69e85d30dde01b202dc699006f00643ae805b076600dc414405b808606b43ae85a9245e1e143c89239105204bc30492050e75010e00a804300a3165c6b4404386661d0c3ae8043009e057c0ea8377105208c43c8878b09ae1cca027c33303bd013659d8d031c0e1c7414c819521d9006600c869300321a2400c86950da1003e007844c8093130413b808e80671cfc39687270c9e00ca022c1a5030500ce3b1838d0c4d006600a801902863c1200cc01502860062015c77100da15d437a88fe8033006400a868f004f359c6b186d91ad500962ed859b0ce20c04204843c804300846a540199ad2005600c8015004a279200cc0190cb200ac0138033053a09a49594033808a1a3400a80190056009c02280330cb20ecc41483330b4a3c4c13980050b120f3c0a74033808a009c0158019002a0094019868d0cb248ec06a83330de2017c32c80f71c2208e491d83330e861e6c1a78049009a0b7432c80f70e6e14d414d92111d8a022c615404d9c22166c37284c9089501263cd878b0f221e6432c82f10ec2169426d831b09e21fa431c810523fa1bb420783788067005400c802724760094015804506661d0c41488f9098e0a8c3c5879b0242099c061803307de0fa402e80490cb203dc1278e1101aa1cdc3788325023e14d411e829b229608d404540458032009c91d802b002a00940278239008a3c3c0998051009a197432c81cd1c22016a026c6c90f5a0ecc2ee83a1006d01160278019004e48ec01580150e861964304804d069e04bc0998699008a02dc06380cb1ea607cc03085dd083e182c2d284fd00c9018632c806b083e0182035c7ad09ee1844363847a80cb488c78c40458cb21a6403285dd05a601149c540658f5a196420f85a509fa01843cb87010f9e0c8a030c4fd0b4a1eb402e881f0c7101762d2839c80b70b7490883d90c8e36b2026c659002a00640158027009e0ccc1a9869900a60134063879105ce1ff41b84053844a01c2027c0270056005400c865910521e643c883b30d320134063804f09fa0a0a027c26f00e101363cd879105ce011691491fa804f00ac00c83330e8619640138761008a013419583df009e06bc28891410876214c02982730d05014e3c285df12a2024a027c32b026a1edc1998060809b0114013802b0032041c02280270056006419980150e86009432c804d0ef20e943cc878b0f36450402782390f76014c02a805d0101014e19984c51e25013e012801500321964199802b004e0114026877918061d0c3c591410f361e641d288f9009e014c02d8b891d7635dc11e8628809f009c00c8659066600ac022804d0ef223e4217878b0e860e1c02792d6809b1d8419985db18d2116428588ed0b0a1e143c58401105218240ce856101fd011601387610056006400a80250cb2011490687b70656049409a81d90472091c08780331e6635dc2768d3523ce01aa022c0270ec200641998015004a01141d98f13105209cc002806506ea01341b592d9256a0e441f0815d0669013600c83330ec20ecc7878829049601347894065803201141d9882904960ccc0138f1304e210740154045802a) (ReplayFast.packedGroup 6 0x28c00080ab00f201dc18c8ff71eb63f5423f816300223fc200dc5df0f56168c02a8083013e006c98e82cb0c72113c102804f03ba074c18c818f2626364c41c8ea6809f177c2d1931d040a1eac31c804f012226e42ea8080809f168c03e807716ea4c4c00190390a3e013c4f680818b9627da027c7990b46013a00dc08300aa177c3d584ff09de006c0fe82030c56021c040849109c50206041809f00aa006c10189b90baa0202043c1dd03a6108c18c401b89fe168c2ef87ab0c7a339c00d810302e9006e2ef87ab0b4618f427f8ce70f3221fc496801b02e9020e02a868f0b464924041808701120714230808a8113168c347860d035602240e7804b0fca24b400f83d100f201f4885905121b200e47c1408b830a39ac498408993aa01e403b807b1fda11cc7f5867508923fc2043c4ef00ea49243d5873d00f201dc03d862b039607041a68ff91fda0c2c042cebf1fdd020e92489d50bbe1eac39e807900ee01ec98e81cb03823fb418c84731fd619d423f8ff080ab13c416580551261016e755805a8103015449c407f89e213ea02ac00f02a20152039c6470a7101c6224865280df0ffc01785e5043a123424f40478a42011c2c185b30fdd018653e838319290106020828505123dda020cf750522423a015c6d900e20104347802a8083358c39b86b900c23532015c3ab005601c42f8806f123625cc03987370d7201840204073801e331a037c3ab0056174c3b888b300de120470340718d2a1a241d587570057174c2f8802a80df1cdc3f64017801e005a036c00f03f101ae00792e280d3003c7cf406583c62b82030c77505c9017e2ea854280bb169c20a931c80b3168402c405586fe492c1c18c348083003c65d403b801e325a016c223287e0db2002c005005a1a3c410402d800a01a4020931b005a00ec24e927b168e0ecc17185f6807700b4002806900824c6c972803b24f62d1c171922f0eb21dcc34b82b48077010424e402d80c20016020931b1d9e01441e58151093a00b490b82251d2a4efc00280bd0cd6465c7d880db00760ecc12583f5002e2f2c0178bd1080e1b8c21683ed235221dc8d6403b80824c6c1e5849d005a4efc8cb8e9522f62d1c159902d00aa1e0a016c04126363b3c1e5849d00a205447cf8dc100de170402f8fb100761214182801d005200b4018822f0d020ecc707943f245201745ed403b807645ec10c919724f6090c2fc405f9d9e01446e0804126360f2c24e805f24f6019413a80b7168e0ecc170829701360d62032c955003a00c434083b3168d017e242830501de0074014803106460ecc3404041a636017c76783cb00ca4efc242830500de0074014802d006208bc14786810766383ca1f8323107e48a402e80ef0081019602f83cb00da01ac145806f00be0f2c00280651f6101be032915480d70f2c035406d80be0f2c148806ba32e019600b938080bf01a402f806480d33a5c18287590d1603a491783250f1a1e44162406580ca1a3c34b8f7f00d20a2c410919706be42b2034c00522a21a3c410915508c21a5c8ab86f90361019e2688d7c80cb3eb414580611f25017e148828f00be4544030c68f1d29017e3478e968023151403480110f8900e601c80d9269a0aa2008d29b052a109c008814880bb20cc0d0405b9992493202cc1330026121a02bc00f0795004e398872300260d4a029c00f1d9d01460078668809f178c8ec80910a1e015a024c049149d00f6063803c809b34cc1898bf280930c4c53e40438972429201ec0b5065100de16b8324806b12a432140338c96350a012c0cb0cdd008e32b80c7002900863d582fa80330fcc238401581e60ca2009c791245d003e007801500261a244e84013801e02fc05e80bb016233fc7af8370801f0064199800f0ec6004c01187290e4e3754012868900410096484826504e609c495a87190876242a011c0130d12003c00c83330e86004c8a0802112120994138871906aa00140334021806a004e00780190026008445392b312120994328826f10521e6423492d908b6051a010c019001e004c01080530ec60ccc011878b04b620a402c80330d260092019d2a5000a493c1b94025872e1f2c6b686d92599008e00c8013001e00943498022804b008402c8024804700640098023036e1a54009402580660f5a010c3330e860d541a9824904a21e2c01981908027003c00c8013114e4acc4848265006209bc47c92b50b2a0312009c01500320144007876319421e4491c825906661dac1bb882900b22dbc11280c701960f0c3038f0c801f003c3468012801f004c344801900260ccc7898019004a48ec01b8133021e008402e8121002600f41a58031076620a43b083330e8609cc00280430fa61624219830708ca0f9c0074043a47604cc08785a500b900f600c8025006e04cc087923b00260ccc010805d1e2600640908013025e117c099923b0ec20ccc3a1801504e214c40ce87190f321e2c26d81a707d6125c2398f530326022402640378032004c1998f130032009491d8021006e00f419983530f163c3c1aa82f100261d843a18273000a034433684db0b4a0c1c21b403d802a3c3c1d188450a9235a42d88c1f009d00de00c80251e1e0ccc1aa801306a61e6c01e4035802a1a3c0284025802a0144010c68f00270064009923b00421a4c021402180420064009923b0f6e))) (q (ReplayFast.packedGroup 6 0xd60089332805f2fe42da8c00805b00440058385001a31446278c530d1e007e36c8c4a8023007c00583850d2e0144016802f002234d2017c13301b9004600583850d2e00b4028801109d63384007938123de2c140d980088023002c1c2869700a200b48f7865d19c2007c0079381160a1eb42d28d7f0ee21a4c6b4883d1a6a0024076819503661e842f486db104a0044691402d8d26002c1c286971ad21cdc00f8d7f0ea61dc4028800f1abe00b469a802f076a04ac6e0862305f208e419693810d1a35c436282630c8e416c01a8d450b2a45a4290851b1b6900d628285f1079100be34b800b070a2c14670869700160e146af8d7f048a0022016c00b070a35fc3ea8ce100120914582401f80160e14006869718a1002e00580170075006e1d983248033168402c81330e461c94389400d80d20df4005c00f19321a3c648800f0d2e1b6464a4009801e322c6aa83851aa61a5c3478d510db23532001c3b100e50006000800f134a0e144ad40018002000c4ee400193c6000434a89ce8003002c4f480090daa00044c08771076200342e689c68013256c005800113020ec403b807b0d7a0c4c15e400193d200044e6807900fa002446f86a5138e22342e189e30f5626fc23b89c48013278c00c89d70da61b7c00488368033275c4f186df00350006000894d00320eac4d6401b8d0e275200cc9e9003201e403e8995138e20ec45d86db057d00662e9807900fa01dc1d989e9138e20ec45d86ab0372043c91c89a5048a26b2008c7370ab9003639b8988801700044a640038d2e278a000c9e30006003c000807900fa26044d689e9139a26941d487a110ba1a9441d89c680131a2c4ea4001801a0004004831900ee01f403d901b001640ac9278482801701f400480770002002c75f903a801b0004004831900fa01dc03d901b0196032410f40098012032c06483cf00220032004c00b0002006447b801f00ee01ec73f807500123334017802c801301ec03b88f71fb6408473f847f0012006c0b4402f876e437c01e402da49a0c7c0178103002a251c238401f818e0442006c00111ee01dc03d8e7f0e7a00349de83cb00ca33343ae810c801b0004005800d13d1006666492b70023016c005800100f201dc0428ff880170004903800b019207940f0831909c218042c980628017000472792070e7a01f403b8e8906322b8415387330c0e01dc03e807b2036032c26c86cd00162752006c07700f640843d29014801721a45da9010800300041a2809700161ea43fa89e90d2226e400686bf139d00364e7816100f201f403b800d141e34ac44683f9122900364e3807900fa01dc41d88b70c66126c1fc89be800300043d4800b812e01f403b89cd0016222c4ee884d1371002e4e388b100f201f441d89e8801311fc39e875b1bb215ac00c80c91ca100060df81c3038e025c1db873d035600443ce82df000216740b08359013d00061688001001205842fb809e80133884225400180fa01ec8309119230e05ac000809f0c3627cc2e58a0e800301f403d906101460024000833d24f1000e0d580a3001201e403e807b0c1a1eac2ef8003076e0044924800b05a2007c87681c3037e418488c85a3230e190c0b5803903ea3e8c40984550dce130c8bf400b8e7a1eac0088f630bbe002c006401b8a9e2712006c4e50f56006a005c5a3003e01f403b83b700224924166900b0592409c3d585df00ea40e4005903b0c7a18e40fe844920621504006901106120c1a006c07d00ee40c405180ab015209fc4348196801701dc03e801f06320edc0089249059a402c16490270bbe1f8c156860d03560034815800b206200b406f90010c5640dc37c8b86805b01f403b828d08a23d92005c07700fa002c9e69010801709fc005400d8e7a0a9c18588890eba08ca005c00d00164cb200fc0110e7a1eac7b185df00373ac47fe8a06802301f403b807b068a004473f805b1d1100461a292ab012e4dec00892b1055600fc065842280230d1403e807b1d663c843da813f1e4d000e3d5807d00ee01ec0018345270a39fc790937b24ea04fc67640038022006c1da84470bbe1eac34785a3006a007c6c1804b00061f940df86428007177c0f6807d00ee01ec0ed8003040a09b4023901b1eca2ed4016816f2022409c143892480971eac9898490808f01f403b903926260f9c7658638803f006c347803513aa168c1da80112472111c19e85df0c1a06ac03b807b003e076c00182030096011c80f847308fe404c33a9034808f01dc03d8047202e3f7c2398159201e2494131892a808f05c4023404b80fa01dc81790391fc60564023401f8b4606ac051800900f201ec025801f037e013c0b3904f21e243a408d8f80803f168c2ef931d00ea24b49a8801f0f79013e051800900f201f402a40358b461a3c008801b076a111c3d581ab0146002403c807d09e201fc48087b90596081401a804f037e12942468055a2163e0c828811b21fd013e257921f00de482201ac6c700fa01dc25084ab04da40e481b80031eca409c37c816f1561004600d84470f56013c2d18011006a01fc25081bd0631013e027801a806b177c0e48034809f04ac2ef87ab0d1e168c3a6801109e201fc480844f08ca06f40e9807109b20c64218880080231eac2d185df02561d3409a8125009e00440de81750c79013e18b84a68023) (q (ReplayFast.packedGroup 5 0xac5fc91f50cfa35b436f8bfe800b00b41d9800702660ed43cd800f00020f2c001931b0022002c1c2817b02fe4dac002800d05720d7c4708008801b300c600805d0ab10026001800f00024c6c8b8828b2285001e007800126360f2c001801100160e0c0038a4f009245248b8828f186e12347d34003805a0004008800f277e121400e80290062006c340400180ae002c1c2800d00023144347800d0002314c008801f189d000601e80030002002c00a82f5007a003c00c818908b600241ae835f10e2411429090928013002c0008015031200842288101007a004c25d87250ace1a3c004845b00320bd4011909120b6458c2a285211a4d008e005826306c235cc6978d590ea234fa010c009000200540c4845b007a006400582f500220c94017802100460a141b090a480470c948ad905b22c6148402640218022002c1ae835f00ce0c4c8474009800200f4008800b001e47d43928759097600241ae933f00ce1b6402740098022000401e91f50e4a12ec192800b002a0624228810104b2116c00c82f5001213a40218d268013004414280330a8a4242000c015007a00040058b5b0022003c0bd80af00760c9401283b310aa009c09587a723ea1eac01087590bee0c5c01a80370c6239643d9862500120554494846d0b6e349491f80ce802b00f4000801108c600ec00a817d0b46008a00ac0110002118c01d83250766005400580af007a0d6401b80f90b52259a01fc011007100f60058011070a00e66bd8d7f0da635da000c001004f0144001c68f00810006008800b070a000434a8689036d0006022810f00160e140018053026634d4013818b05ea1144000402780160e146bf800f0b4a16546af806d27021dea000c00b070a000c0228053026604bc4f2812100221a6422f856d0316116c230930d0016040401f8385160a34d42eb8d690e6e00446bd8d7f0db21d4c35c806d0a8a1504000835d0e5e1f42000c00121324244849907d097a0efc3f5400380221a3c013800b0b52062c228810105ea00fc3478039008a043c008800d0096313c6be8d6f13be00643b886471a66175c02a8d43008e00f40018c0080ab14fc2b7805f1aba3204690404b801616a40c5845102020bd43478045021e012c03589eb1ae6006413186471a6e013c01e80471a8e14fc2b7805f1ac23204692404f8022002c1928c050626423c1af915a80971a3c3698034808f1d6c2888566807f0044006803f0d1e0104022812b0332313a020c01100160e0c00781b500c100fe02880530256011201dc00b00820d841af803a807b00f41d98681048e0fd201ec3b304962d5201dcf990522456a01cc01107c9) (ReplayFast.packedGroup 3 0x3000a00043478200800b1a5c001c001002e2e22000c00b070a00fc000800f005a000c34786c48007003c000802d0e86004400583850f16000c3988725000a4b7a001c001001e000c13c800b070a0044002c68f0071000e01683b3001e000498d800300160e141128355000a0d7c9c0855f057200b41d983b50002003c7a980b70d1e09ea002c001044a001401683b3076a003c1e580030022002c1c28009000e23847a980b704f61a3c3788440800f00b400780010796089400483b3000e0ed43c8801100160e146018c0518022fa45648bef17ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42031 : (runProg 6 (evenMask 217) (s42031,get4 s42031 0) p42031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h15 h28 h32 h55 h64 h75 h84 h93 h96 h100 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s42031 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,Z6940,(R u1 Z4 1)⟩,⟨Z795,Z4595,Z795,Z795⟩,⟨(R u100 Z1740 100),(R (R Z5244 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3663,(R Z7191 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z972 28),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1920 u117 117),(R (R Z5427 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2655,Z6060,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z3861,Z7372,(R u1 Z398 1)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2080,(R (R Z5573 u93 93) u117 117),Z2080,Z2080⟩,⟨(R Z2928 u119 119),Z6384,(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨Z590,(R (R Z4203 u32 32) u96 96),Z7668,Z590⟩,⟨(R u28 Z1398 28),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2261,(R Z5709 u109 109),Z2261,Z2261⟩,⟨(R u62 Z3193 62),Z6767,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,Z6979,(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z4651,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,Z5300,Z1765,Z1765⟩,⟨(R Z2477 u64 64),(R Z5857 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z298,Z3710,(R Z7229 u75 75),Z298⟩,⟨Z1049,(R Z4875 u127 127),Z1049,Z1049⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨Z2726,Z6144,Z2726,Z2726⟩⟩,⟨⟨Z469,Z3974,Z7437,Z469⟩,⟨Z1224,(R Z5017 u117 117),Z1224,Z1224⟩,⟨Z2151,(R (R Z5605 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4292,Z7720,(R Z646 u93 93)⟩,⟨Z1470,(R Z5155 u84 84),Z1470,Z1470⟩,⟨Z2284,Z5736,Z2284,Z2284⟩,⟨(R u55 Z3229 55),Z6818,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,Z7031,(R u1 Z41 1)⟩,⟨Z882,(R Z4759 u84 84),Z882,Z882⟩,⟨(R u100 Z1846 100),(R (R Z5342 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2505,Z5902,Z2505,Z2505⟩⟩,⟨⟨(R u71 Z327 71),Z3759,(R Z7268 u75 75),(R u71 Z327 71)⟩,⟨Z1102,(R Z4911 u84 84),Z1102,Z1102⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5492,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u62 Z2790 62),(R Z6220 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z490,(R Z4035 u117 117),Z7495,Z490⟩,⟨(R u28 Z1290 28),(R Z5050 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2194,(R (R (R Z5621 u32 32) u96 96) u117 117),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6604,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z681,(R (R Z4432 u32 32) u96 96),Z7824,Z681⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5183 u84 84) u117 117),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2320,(R Z5761 u109 109),Z2320,Z2320⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3609,Z7112,(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,(R Z4795 u117 117),Z924,Z924⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5380,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2584 u52 52),Z6000,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3809,Z7309,(R u7 Z343 7)⟩,⟨Z1123,(R Z4962 u117 117),Z1123,Z1123⟩,⟨Z2046,(R (R (R Z5519 u32 32) u93 93) u96 96),Z2046,Z2046⟩,⟨(R u55 Z2837 55),Z6304,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4148 u84 84),Z7585,(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),(R Z5091 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,(R (R (R Z5637 u32 32) u96 96) u127 127),Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z6719,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4462 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1677 1),Z5211,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2391 126),(R (R Z5792 u109 109) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z6910 u75 75),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z6950,(R u1 Z12 1)⟩,⟨(R Z805 u96 96),Z4610,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1746,(R Z5264 u117 117),Z1746,Z1746⟩,⟨(R Z2452 u127 127),(R (R Z5828 u109 109) u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z267,Z3670,(R Z7199 u75 75),Z267⟩,⟨(R u28 Z978 28),Z4857,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R (R Z5434 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6080,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,Z7383,(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6414,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4227,Z7675,(R (R Z596 u75 75) u92 92)⟩,⟨(R u28 Z1408 28),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2271,Z5715,Z2271,Z2271⟩,⟨(R u126 Z3198 126),Z6789,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z6988,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4706 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5307 u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2487,(R (R Z5865 u117 117) u127 127),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z309 7),Z3716,(R Z7241 u75 75),(R u7 Z309 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4882 u109 109) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,Z5466,Z1966,Z1966⟩,⟨(R u55 Z2735 55),(R Z6172 u75 75),(R u55 Z2735 55),(R u55 Z2735 55)⟩⟩,⟨⟨Z476,Z3990,Z7456,Z476⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5032 u109 109) u117 117),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2162,(R (R (R Z5609 u32 32) u96 96) u109 109),Z2162,Z2162⟩,⟨(R u121 Z2959 121),Z6500,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4344,Z7772,(R (R Z651 u93 93) u109 109)⟩,⟨(R u62 Z1509 62),(R Z5163 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2288 100),Z5741,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),Z6832,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R Z7048 u75 75),(R u1 Z45 1)⟩,⟨Z899,(R Z4765 u84 84),Z899,Z899⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5346 u32 32) u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2512 57),Z5930,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3764,(R Z7278 u75 75),(R u71 Z331 71)⟩,⟨Z1106,(R (R Z4924 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5499 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z6244,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4060,Z7513,(R (R Z515 u3 3) u15 15)⟩,⟨(R u28 Z1302 28),(R Z5062 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2202,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z6636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,(R (R (R Z4440 u32 32) u96 96) u109 109),Z7837,Z689⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5187 u84 84) u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2354 62),Z5768,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3620,Z7141,(R (R Z163 u3 3) u36 36)⟩,⟨(R Z940 u3 3),(R Z4816 u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1876,(R (R Z5393 u109 109) u117 117),Z1876,Z1876⟩,⟨Z2611,Z6016,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z363 71),Z3824,Z7335,(R u71 Z363 71)⟩,⟨Z1127,(R (R Z4971 u93 93) u109 109),Z1127,Z1127⟩,⟨Z2054,(R (R Z5538 u93 93) u117 117),Z2054,Z2054⟩,⟨(R u55 Z2843 55),Z6324,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4162 u84 84),Z7601,(R u28 Z558 28)⟩,⟨Z1359,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),Z1359,Z1359⟩,⟨(R Z2240 u75 75),(R (R Z5641 u32 32) u96 96),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6731 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z4467 u32 32) u96 96) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1694 65),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,(R Z5798 u117 117),Z2401,Z2401⟩,⟨Z3412,Z6918,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,Z6965,(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R Z4630 u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1752 100),(R Z5277 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2456,(R (R Z5833 u109 109) u117 117),Z2456,Z2456⟩⟩,⟨⟨Z271,Z3689,(R Z7218 u75 75),Z271⟩,⟨(R u28 Z987 28),Z4863,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,(R (R Z5438 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u116 Z2703 116),Z6108,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z452,Z3877,Z7392,Z452⟩,⟨Z1182,(R Z5008 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6428,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z605,(R Z4260 u93 93),Z7697,Z605⟩,⟨Z1449,(R (R Z5144 u84 84) u117 117),Z1449,Z1449⟩,⟨Z2275,Z5723,Z2275,Z2275⟩,⟨(R u126 Z3203 126),Z6800,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,Z7016,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4715 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1793 100),(R Z5312 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2495,(R (R Z5870 u117 117) u127 127),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z318 71),Z3733,(R Z7258 u75 75),(R u71 Z318 71)⟩,⟨Z1078,Z4895,Z1078,Z1078⟩,⟨Z1973,(R Z5480 u127 127),Z1973,Z1973⟩,⟨(R u62 Z2774 62),(R Z6184 u75 75),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z481,(R (R Z3999 u32 32) u96 96),Z7469,Z481⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R (R (R Z5613 u32 32) u96 96) u117 117),Z2180,Z2180⟩,⟨(R u121 Z2963 121),Z6520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z656,(R (R Z4392 u93 93) u109 109),Z7798,Z656⟩,⟨(R u62 Z1520 62),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2304,(R Z5747 u117 117),Z2304,Z2304⟩,⟨Z3318,Z6852,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7062,(R u65 Z65 65)⟩,⟨Z910,Z4774,Z910,Z910⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5350 u32 32) u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2542 121),(R Z5964 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3780,(R Z7287 u75 75),(R u7 Z335 7)⟩,⟨Z1112,Z4945,Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u55 Z2826 55),Z6264,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z546,Z4082,Z7518,Z546⟩,⟨(R Z1336 u92 92),(R (R Z5069 u84 84) u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2208,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2208,Z2208⟩,⟨(R u57 Z3030 57),Z6660,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z699,(R (R Z4448 u32 32) u96 96),Z699,Z699⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5192 u84 84) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),(R Z5773 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3639,Z7163,(R u100 Z185 100)⟩,⟨Z958,(R (R Z4829 u32 32) u96 96),Z958,Z958⟩,⟨Z1888,Z5405,Z1888,Z1888⟩,⟨(R u55 Z2630 55),Z6031,(R u55 Z2630 55),(R u55 Z2630 55)⟩⟩,⟨⟨(R u71 Z367 71),Z3835,Z7339,(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),(R (R Z5550 u93 93) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u55 Z2851 55),Z6340,(R u55 Z2851 55),(R u55 Z2851 55)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4170 u84 84),Z7634,(R u28 Z562 28)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2245,(R (R Z5645 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6748 u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z773,(R Z4524 u109 109),Z773,Z773⟩,⟨(R u65 Z1703 65),(R (R Z5236 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2407,Z5808,Z2407,Z2407⟩,⟨Z3422,Z6925,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z6975,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4639 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5288 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2465,(R Z5847 u117 117),Z2465,Z2465⟩⟩,⟨⟨Z294,Z3694,(R Z7222 u75 75),Z294⟩,⟨Z1032,(R Z4868 u109 109),Z1032,Z1032⟩,⟨Z1948,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1948,Z1948⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6124,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z461,Z3881,Z7428,Z461⟩,⟨Z1205,(R Z5013 u109 109),Z1205,Z1205⟩,⟨Z2138,(R (R Z5601 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2950 121),Z6452,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4274,Z7708,(R Z620 u15 15)⟩,⟨Z1459,(R Z5148 u84 84),Z1459,Z1459⟩,⟨(R u100 Z2279 100),(R Z5730 u109 109),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3208 126),Z6809,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z7023,(R u1 Z37 1)⟩,⟨Z864,(R Z4747 u117 117),Z864,Z864⟩,⟨(R u100 Z1799 100),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2501,Z5878,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z322 71),Z3739,(R Z7262 u75 75),(R u71 Z322 71)⟩,⟨Z1088,(R Z4902 u127 127),Z1088,Z1088⟩,⟨Z1977,(R (R Z5484 u109 109) u117 117),Z1977,Z1977⟩,⟨(R u62 Z2783 62),(R Z6200 u75 75),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z486,Z4011,Z7479,Z486⟩,⟨(R u121 Z1276 121),(R Z5041 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2187,Z2187⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6580,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z677,(R (R Z4427 u32 32) u96 96),Z7812,Z677⟩,⟨Z1553,(R (R Z5174 u84 84) u117 117),Z1553,Z1553⟩,⟨Z2313,Z5755,Z2313,Z2313⟩,⟨Z3322,(R Z6884 u75 75),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7089,(R u65 Z69 65)⟩,⟨Z915,Z4781,Z915,Z915⟩,⟨(R u100 Z1859 100),Z5373,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2560,Z5980,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z339 7),Z3803,Z7301,(R u7 Z339 7)⟩,⟨Z1116,Z4955,Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u55 Z2830 55),Z6280,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨Z550,(R (R (R Z4138 u32 32) u84 84) u96 96),Z7567,Z550⟩,⟨(R Z1340 u92 92),(R (R Z5080 u84 84) u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2220,(R (R Z5633 u32 32) u96 96),Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z703,(R (R (R Z4456 u32 32) u96 96) u117 117),Z703,Z703⟩,⟨(R u1 Z1666 1),(R Z5204 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),(R (R Z5785 u117 117) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,(R Z6903 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3647,(R Z7183 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4833 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R (R (R Z5418 u32 32) u93 93) u96 96),Z1897,Z1897⟩,⟨(R u116 Z2642 116),Z6044,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z386,Z3854,Z7349,Z386⟩,⟨(R u7 Z1143 7),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2071,Z2071⟩,⟨(R u55 Z2888 55),Z6360,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4179 u84 84),Z7639,(R u28 Z566 28)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5117 u32 32) u84 84) u96 96),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2252,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z2252,Z2252⟩,⟨(R u62 Z3183 62),(R Z6759 u75 75),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4560 u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1729,(R (R Z5240 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2426 u15 15),Z5814,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3428,Z6929,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,Z6941,(R u1 Z5 1)⟩,⟨Z797,Z4602,Z797,Z797⟩,⟨(R u100 Z1741 100),(R (R Z5245 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2449 u109 109),(R Z5821 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3665,(R Z7195 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z4849,Z973,Z973⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5430 u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2665 u119 119),Z6068,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z418 65),Z3863,Z7377,(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R (R Z4988 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5575 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2933 57),Z6392,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z4204 u32 32) u96 96),Z7669,(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1402 28),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2268 u36 36),Z5710,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6773,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z6983,(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R Z4659 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1779,Z5301,Z1779,Z1779⟩,⟨(R Z2480 u64 64),(R Z5858 u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3712,(R Z7233 u75 75),(R u7 Z302 7)⟩,⟨(R Z1070 u93 93),(R Z4876 u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5460 u117 117),Z1957,Z1957⟩,⟨Z2729,Z6148,Z2729,Z2729⟩⟩,⟨⟨Z470,Z3976,Z7440,Z470⟩,⟨(R (R Z1229 u84 84) u96 96),Z5018,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2157,(R (R Z5606 u32 32) u96 96),Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z6476,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4318 u32 32) u96 96),Z7723,(R Z647 u109 109)⟩,⟨Z1472,(R (R Z5156 u84 84) u127 127),Z1472,Z1472⟩,⟨(R u100 Z2285 100),(R Z5737 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3230,Z6823,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R Z7038 u75 75),(R u1 Z42 1)⟩,⟨Z885,(R Z4761 u84 84),Z885,Z885⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5343 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2506,Z5906,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z328 71),Z3760,(R Z7272 u75 75),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z4913 u84 84) u109 109),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5493 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),(R Z6224 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z491,(R Z4036 u117 117),Z7503,Z491⟩,⟨(R u28 Z1291 28),(R (R Z5053 u117 117) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2196,(R (R Z5622 u32 32) u96 96),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6608,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4434 u32 32) u96 96),Z7827,Z683⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5184 u84 84),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2321,(R Z5765 u109 109),Z2321,Z2321⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,Z7114,(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z4797,Z926,Z926⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5383,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2585,Z6004,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z344 7),Z3818,Z7314,(R u7 Z344 7)⟩,⟨Z1124,(R (R (R Z4966 u32 32) u93 93) u96 96),Z1124,Z1124⟩,⟨(R Z2051 u36 36),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u55 Z2839 55),Z6308,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨Z555,(R Z4150 u84 84),Z7597,Z555⟩,⟨(R u28 Z1351 28),(R (R Z5094 u84 84) u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2237 u75 75),(R (R Z5638 u32 32) u96 96),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u121 Z3060 121),Z6720,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4463 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),Z5216,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2393 126),(R Z5794 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z6911 u75 75),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,Z6953,(R u1 Z13 1)⟩,⟨Z806,(R Z4618 u127 127),Z806,Z806⟩,⟨(R u100 Z1749 100),Z5265,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5829 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨Z268,Z3671,(R Z7203 u75 75),Z268⟩,⟨(R u28 Z981 28),(R Z4858 u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1925,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1925,Z1925⟩,⟨(R u116 Z2697 116),Z6084,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,Z7384,(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5004 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R (R Z5581 u93 93) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2942 57),Z6416,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4231,Z7678,(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1409 28),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2272,(R Z5716 u127 127),Z2272,Z2272⟩,⟨(R u126 Z3199 126),Z6793,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7003,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z4707 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5308 u117 117),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2489,Z5866,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z310 7),Z3718,(R Z7243 u75 75),(R u7 Z310 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4887,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨Z2738,(R Z6176 u75 75),Z2738,Z2738⟩⟩,⟨⟨Z478,Z3991,Z7457,Z478⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5034 u109 109),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2166,(R (R Z5610 u32 32) u96 96),Z2166,Z2166⟩,⟨(R u121 Z2960 121),Z6508,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,(R (R (R Z4370 u32 32) u93 93) u96 96),Z7777,Z652⟩,⟨(R u62 Z1510 62),(R (R Z5164 u84 84) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2291,(R Z5743 u117 117),Z2291,Z2291⟩,⟨(R u126 Z3302 126),Z6833,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7049 u75 75),(R u65 Z62 65)⟩,⟨Z907,(R Z4766 u84 84),Z907,Z907⟩,⟨(R u100 Z1851 100),(R (R Z5347 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2518 57),Z5942,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3775,(R Z7279 u75 75),(R u71 Z332 71)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5502 u127 127),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u126 Z2815 126),Z6248,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z517 u3 3),Z4064,Z7514,(R Z517 u3 3)⟩,⟨Z1313,(R (R Z5065 u84 84) u109 109),Z1313,Z1313⟩,⟨Z2204,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z6640,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z692,(R (R Z4442 u32 32) u96 96),Z7843,Z692⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5188 u84 84) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z5769,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3632,Z7148,(R (R Z164 u3 3) u36 36)⟩,⟨(R Z942 u3 3),(R (R Z4822 u93 93) u117 117),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1877,Z5397,Z1877,Z1877⟩,⟨Z2613,Z6020,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z3825,Z7336,(R u71 Z364 71)⟩,⟨Z1128,(R (R Z4975 u93 93) u117 117),Z1128,Z1128⟩,⟨(R Z2055 u36 36),(R Z5540 u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u55 Z2848 55),Z6328,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨Z559,(R Z4166 u84 84),Z7602,Z559⟩,⟨Z1360,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1360,Z1360⟩,⟨(R Z2241 u75 75),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u116 Z3114 116),Z6732,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z758,(R (R (R Z4468 u32 32) u96 96) u127 127),Z758,Z758⟩,⟨(R u65 Z1695 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z5799,Z2402,Z2402⟩,⟨Z3413,Z6919,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z6967,(R u1 Z17 1)⟩,⟨(R Z810 u96 96),(R Z4632 u109 109),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1753 100),Z5283,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2459,Z2459⟩⟩,⟨⟨Z287,Z3690,(R Z7219 u75 75),Z287⟩,⟨Z1023,(R Z4864 u117 117),Z1023,Z1023⟩,⟨Z1931,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6112,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z453,Z3878,Z7400,Z453⟩,⟨Z1195,Z5009,Z1195,Z1195⟩,⟨(R u121 Z2125 121),(R (R Z5598 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6432,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z606,(R (R Z4262 u32 32) u96 96),Z7698,Z606⟩,⟨Z1450,(R Z5145 u84 84),Z1450,Z1450⟩,⟨(R u100 Z2276 100),(R Z5725 u109 109),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3204 126),Z6802,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7017,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R (R Z4720 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1794 100),(R Z5313 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2498,(R (R Z5871 u117 117) u127 127),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z319 71),Z3735,(R Z7259 u75 75),(R u71 Z319 71)⟩,⟨Z1079,Z4896,Z1079,Z1079⟩,⟨Z1974,(R Z5481 u109 109),Z1974,Z1974⟩,⟨(R u62 Z2777 62),(R Z6188 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z482,(R (R Z4000 u32 32) u96 96),Z7470,Z482⟩,⟨(R u121 Z1265 121),(R Z5038 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2183,(R (R Z5614 u32 32) u96 96),Z2183,Z2183⟩,⟨(R u121 Z2964 121),Z6524,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z657,(R (R Z4408 u93 93) u117 117),Z7804,Z657⟩,⟨(R u126 Z1544 126),(R (R Z5170 u84 84) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2306,(R Z5748 u117 117),Z2306,Z2306⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,Z7064,(R u65 Z66 65)⟩,⟨(R Z912 u84 84),Z4775,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2547 121),Z5968,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3782,Z7293,(R u7 Z336 7)⟩,⟨Z1113,Z4949,Z1113,Z1113⟩,⟨(R u71 Z2012 71),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u55 Z2827 55),Z6268,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨Z547,(R Z4123 u84 84),Z7519,Z547⟩,⟨(R Z1337 u92 92),(R Z5070 u84 84),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2210,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2210,Z2210⟩,⟨(R u57 Z3031 57),Z6664,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z700,(R (R Z4450 u32 32) u96 96),Z700,Z700⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5195 u32 32) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z5779 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3373,Z6898,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3642,Z7167,(R Z188 u84 84)⟩,⟨Z961,(R (R (R Z4830 u32 32) u96 96) u109 109),Z961,Z961⟩,⟨Z1893,(R Z5412 u117 117),Z1893,Z1893⟩,⟨(R u55 Z2631 55),Z6032,(R u55 Z2631 55),(R u55 Z2631 55)⟩⟩,⟨⟨(R u71 Z368 71),Z3837,Z7340,(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R (R Z4980 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2068 100),(R (R Z5558 u93 93) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,Z6352,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z563 28),(R Z4171 u84 84),Z7636,(R u28 Z563 28)⟩,⟨(R Z1389 u92 92),(R (R Z5113 u84 84) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R (R (R Z5646 u32 32) u96 96) u127 127),Z2246,Z2246⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6749 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4527,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1704 65),(R (R Z5237 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2413,Z5809,Z2413,Z2413⟩,⟨Z3424,Z6926,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z6976,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4640 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5290 u109 109),Z1757,Z1757⟩,⟨Z2467,(R (R Z5849 u117 117) u127 127),Z2467,Z2467⟩⟩,⟨⟨Z295,Z3696,(R Z7223 u75 75),Z295⟩,⟨Z1044,Z4869,Z1044,Z1044⟩,⟨Z1949,(R Z5456 u109 109),Z1949,Z1949⟩,⟨(R u55 Z2722 55),Z6128,(R u55 Z2722 55),(R u55 Z2722 55)⟩⟩,⟨⟨Z462,Z3882,Z7429,Z462⟩,⟨(R Z1206 u32 32),Z5014,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2140,(R (R Z5602 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4280,Z7713,(R Z621 u15 15)⟩,⟨Z1461,(R Z5150 u84 84),Z1461,Z1461⟩,⟨Z2281,(R (R Z5731 u109 109) u127 127),Z2281,Z2281⟩,⟨(R u126 Z3209 126),Z6812,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,Z7024,(R u1 Z38 1)⟩,⟨Z875,Z4749,Z875,Z875⟩,⟨Z1805,(R Z5330 u93 93),Z1805,Z1805⟩,⟨Z2502,(R Z5886 u75 75),Z2502,Z2502⟩⟩,⟨⟨(R u71 Z324 71),Z3741,(R Z7265 u75 75),(R u71 Z324 71)⟩,⟨Z1098,(R Z4903 u127 127),Z1098,Z1098⟩,⟨(R u7 Z1981 7),(R Z5486 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),(R Z6208 u75 75),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z487,Z4012,Z7480,Z487⟩,⟨(R u121 Z1277 121),Z5045,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,(R (R Z5618 u32 32) u96 96),Z2188,Z2188⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6584,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z678,(R (R Z4428 u32 32) u96 96),Z7818,Z678⟩,⟨Z1566,(R (R Z5177 u84 84) u127 127),Z1566,Z1566⟩,⟨Z2316,Z5756,Z2316,Z2316⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7098,(R u65 Z70 65)⟩,⟨(R Z916 u84 84),(R Z4783 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5374 u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2567,Z5984,Z2567,Z2567⟩⟩,⟨⟨(R u7 Z340 7),Z3805,Z7302,(R u7 Z340 7)⟩,⟨Z1118,(R Z4958 u109 109),Z1118,Z1118⟩,⟨(R Z2024 u119 119),(R (R (R Z5516 u32 32) u93 93) u96 96),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2833 55),Z6284,(R u55 Z2833 55),(R u55 Z2833 55)⟩⟩,⟨⟨Z551,(R (R (R Z4139 u32 32) u84 84) u96 96),Z7579,Z551⟩,⟨Z1341,(R Z5081 u84 84),Z1341,Z1341⟩,⟨Z2223,(R (R (R Z5634 u32 32) u96 96) u117 117),Z2223,Z2223⟩,⟨(R u121 Z3047 121),Z6715,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z704,(R (R Z4458 u32 32) u96 96),Z704,Z704⟩,⟨(R u1 Z1672 1),Z5205,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z5786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z6905 u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3649,(R Z7184 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z4834 u32 32) u96 96) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,(R Z5420 u93 93),Z1898,Z1898⟩,⟨(R u116 Z2643 116),Z6048,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z387,Z3858,Z7366,Z387⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z4984 u32 32) u96 96),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2072,(R (R Z5563 u93 93) u109 109),Z2072,Z2072⟩,⟨(R u116 Z2917 116),Z6368,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z583,(R (R Z4186 u84 84) u127 127),Z7656,Z583⟩,⟨(R Z1393 u75 75),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,(R (R Z5650 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u62 Z3190 62),(R Z6760 u75 75),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z785,(R Z4575 u117 117),Z785,Z785⟩,⟨(R Z1735 u36 36),(R (R Z5241 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2427 u15 15),(R Z5815 u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3430,Z6932,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z6942,(R u1 Z6 1)⟩,⟨Z799,Z4603,Z799,Z799⟩,⟨Z1743,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1743,Z1743⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5822 u109 109) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3666,(R Z7197 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z975 28),Z4852,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5432 u32 32) u96 96),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2693 116),Z6072,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,Z7378,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R (R Z4989 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R (R Z5577 u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),Z6404,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z594 u75 75),Z4215,Z7673,(R Z594 u75 75)⟩,⟨(R u28 Z1403 28),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2269,(R Z5713 u117 117),Z2269,Z2269⟩,⟨(R u126 Z3195 126),Z6775,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,Z6985,(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4679 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z5302 u127 127),Z1782,Z1782⟩,⟨Z2484,Z5860,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z305 7),Z3713,(R Z7239 u75 75),(R u7 Z305 7)⟩,⟨(R Z1072 u117 117),(R (R Z4879 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z5463 u127 127),Z1960,Z1960⟩,⟨(R u55 Z2731 55),Z6152,(R u55 Z2731 55),(R u55 Z2731 55)⟩⟩,⟨⟨Z472,(R Z3979 u84 84),Z7441,Z472⟩,⟨(R (R Z1230 u84 84) u96 96),Z5019,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2159,(R (R (R Z5607 u32 32) u96 96) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2957 121),Z6480,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4319 u32 32) u96 96),Z7724,(R (R Z649 u93 93) u109 109)⟩,⟨Z1500,(R Z5158 u84 84),Z1500,Z1500⟩,⟨(R u100 Z2286 100),(R Z5739 u117 117),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u55 Z3231 55),Z6825,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R Z7040 u75 75),(R u1 Z43 1)⟩,⟨Z887,(R Z4763 u84 84),Z887,Z887⟩,⟨(R u100 Z1848 100),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2507,Z5910,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z329 71),Z3762,(R Z7273 u75 75),(R u71 Z329 71)⟩,⟨Z1104,(R Z4914 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1992 7),(R Z5495 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z6236,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z492,Z4055,Z7506,Z492⟩,⟨(R u28 Z1299 28),(R Z5055 u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2198,(R (R Z5623 u32 32) u96 96),Z2198,Z2198⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨Z684,(R (R Z4435 u32 32) u96 96),Z7833,Z684⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5185 u84 84),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2348,(R Z5766 u109 109),Z2348,Z2348⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3611,Z7119,Z141⟩,⟨Z935,(R (R Z4800 u32 32) u96 96),Z935,Z935⟩,⟨(R u100 Z1866 100),(R Z5386 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2586 u52 52),Z6008,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3820,Z7323,(R u71 Z361 71)⟩,⟨Z1125,(R Z4968 u93 93),Z1125,Z1125⟩,⟨(R Z2052 u36 36),(R (R Z5534 u93 93) u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u55 Z2840 55),Z6316,(R u55 Z2840 55),(R u55 Z2840 55)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4152 u84 84),Z7598,(R u28 Z556 28)⟩,⟨Z1353,(R Z5095 u84 84),Z1353,Z1353⟩,⟨(R Z2238 u75 75),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3071,Z6725,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4464 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5218 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R (R Z5795 u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z6912 u75 75),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z6955,(R u1 Z14 1)⟩,⟨(R Z807 u96 96),(R Z4619 u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1750 100),Z5275,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2454,(R (R Z5831 u109 109) u127 127),Z2454,Z2454⟩⟩,⟨⟨Z269,Z3675,(R Z7204 u75 75),Z269⟩,⟨Z982,Z4859,Z982,Z982⟩,⟨Z1926,(R (R Z5436 u32 32) u96 96),Z1926,Z1926⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6092,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R Z436 u75 75),Z3875,Z7388,(R Z436 u75 75)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R (R Z5582 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),Z6420,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4239 u117 117),Z7679,(R Z598 u92 92)⟩,⟨(R u28 Z1410 28),(R Z5138 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),(R Z5721 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3201 126),Z6794,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7005,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4711 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5310,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2490,(R Z5868 u127 127),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z316 7),Z3722,(R Z7244 u75 75),(R u7 Z316 7)⟩,⟨Z1076,(R Z4888 u127 127),Z1076,Z1076⟩,⟨Z1971,Z5470,Z1971,Z1971⟩,⟨Z2744,(R Z6180 u75 75),Z2744,Z2744⟩⟩,⟨⟨Z479,(R Z3996 u93 93),Z7462,Z479⟩,⟨Z1235,(R (R Z5035 u109 109) u127 127),Z1235,Z1235⟩,⟨Z2171,(R (R Z5611 u32 32) u96 96),Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z6512,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R (R (R Z4371 u32 32) u93 93) u96 96),Z7778,Z653⟩,⟨(R u62 Z1518 62),(R (R Z5165 u84 84) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2297,Z5745,Z2297,Z2297⟩,⟨(R u126 Z3304 126),Z6835,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,Z7054,(R u65 Z63 65)⟩,⟨Z908,(R (R Z4767 u84 84) u127 127),Z908,Z908⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2535 121),Z5956,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3776,(R Z7283 u75 75),(R u71 Z333 71)⟩,⟨Z1109,(R (R Z4939 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5507 u127 127),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u126 Z2816 126),Z6252,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4071 u32 32) u96 96),Z7516,(R (R Z518 u3 3) u15 15)⟩,⟨Z1322,(R Z5066 u84 84),Z1322,Z1322⟩,⟨Z2206,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2206,Z2206⟩,⟨(R u57 Z3022 57),Z6644,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,(R (R Z4443 u32 32) u96 96),Z693,Z693⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2358 62),Z5771,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3633,Z7158,(R (R Z166 u3 3) u36 36)⟩,⟨(R Z943 u3 3),(R (R Z4827 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1879,(R Z5399 u117 117),Z1879,Z1879⟩,⟨(R u55 Z2625 55),Z6029,(R u55 Z2625 55),(R u55 Z2625 55)⟩⟩,⟨⟨(R u71 Z365 71),Z3830,Z7337,(R u71 Z365 71)⟩,⟨Z1129,(R Z4976 u93 93),Z1129,Z1129⟩,⟨(R u100 Z2057 100),(R (R Z5541 u93 93) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u55 Z2849 55),Z6332,(R u55 Z2849 55),(R u55 Z2849 55)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4167 u84 84),Z7615,(R u28 Z560 28)⟩,⟨Z1378,(R (R Z5108 u84 84) u93 93),Z1378,Z1378⟩,⟨Z2242,(R (R (R Z5643 u32 32) u96 96) u117 117),Z2242,Z2242⟩,⟨(R Z3120 u92 92),Z6733,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z769,Z4515,Z769,Z769⟩,⟨(R u65 Z1698 65),(R Z5233 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z5800,Z2403,Z2403⟩,⟨Z3415,Z6920,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3472,Z6973,(R (R u1 Z18 1) u3 3)⟩,⟨Z811,(R (R Z4635 u109 109) u117 117),Z811,Z811⟩,⟨(R u100 Z1754 100),(R Z5284 u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2461,(R (R Z5836 u109 109) u127 127),Z2461,Z2461⟩⟩,⟨⟨Z292,Z3691,(R Z7220 u75 75),Z292⟩,⟨Z1025,Z4866,Z1025,Z1025⟩,⟨Z1934,(R (R Z5440 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6116,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z456,Z3879,Z7405,Z456⟩,⟨Z1201,Z5010,Z1201,Z1201⟩,⟨(R Z2131 u109 109),(R (R Z5599 u32 32) u96 96),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2948 57),Z6436,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z609,(R (R Z4263 u32 32) u96 96),Z7700,Z609⟩,⟨Z1455,(R Z5146 u84 84),Z1455,Z1455⟩,⟨(R u100 Z2277 100),(R Z5727 u109 109),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3206 126),Z6806,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z7018,Z35⟩,⟨(R u65 Z856 65),(R Z4737 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1796 100),(R (R Z5314 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2499,(R Z5872 u127 127),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z320 71),Z3737,(R Z7260 u75 75),(R u71 Z320 71)⟩,⟨Z1080,(R Z4898 u117 117),Z1080,Z1080⟩,⟨Z1975,(R Z5482 u109 109),Z1975,Z1975⟩,⟨(R u62 Z2780 62),(R Z6192 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z483,Z4008,Z7474,Z483⟩,⟨(R u121 Z1270 121),Z5039,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,(R (R Z5615 u32 32) u96 96),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6572,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4418 u93 93) u127 127),Z7808,Z663⟩,⟨(R u126 Z1545 126),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2308,(R Z5753 u109 109),Z2308,Z2308⟩,⟨Z3320,Z6874,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,Z7068,(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4777,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1857 100),Z5367,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2548 121),Z5972,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3786,Z7296,(R u7 Z337 7)⟩,⟨Z1114,Z4950,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u55 Z2828 55),Z6272,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z548,(R Z4124 u84 84),Z7535,Z548⟩,⟨(R Z1338 u92 92),(R (R Z5072 u84 84) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2212,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z6676,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z701,(R (R Z4451 u32 32) u96 96),Z701,Z701⟩,⟨Z1659,(R Z5200 u109 109),Z1659,Z1659⟩,⟨(R u62 Z2365 62),Z5781,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,(R Z6901 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3644,(R Z7177 u75 75),Z194⟩,⟨(R Z964 u84 84),(R (R Z4831 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5413 u117 117),Z1894,Z1894⟩,⟨(R u55 Z2632 55),(R Z6036 u75 75),(R u55 Z2632 55),(R u55 Z2632 55)⟩⟩,⟨⟨(R u71 Z369 71),Z3839,Z7346,(R u71 Z369 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z4981 u32 32) u96 96),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u100 Z2069 100),(R (R Z5560 u93 93) u109 109),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u55 Z2881 55),Z6356,(R u55 Z2881 55),(R u55 Z2881 55)⟩⟩,⟨⟨Z564,(R (R Z4176 u84 84) u117 117),Z7637,Z564⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2248,(R (R (R Z5647 u32 32) u96 96) u117 117),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6751 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z780 u15 15),Z4544,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,(R (R Z5238 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2415,(R Z5810 u127 127),Z2415,Z2415⟩,⟨Z3425,Z6927,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z6977,(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z4646 u109 109) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,Z5292,Z1758,Z1758⟩,⟨Z2472,Z5850,Z2472,Z2472⟩⟩,⟨⟨Z296,Z3707,(R Z7224 u75 75),Z296⟩,⟨Z1046,Z4871,Z1046,Z1046⟩,⟨Z1951,Z5457,Z1951,Z1951⟩,⟨(R u55 Z2723 55),Z6136,(R u55 Z2723 55),(R u55 Z2723 55)⟩⟩,⟨⟨Z466,Z3883,Z7430,Z466⟩,⟨(R Z1207 u32 32),Z5015,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2145,(R (R Z5603 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4284 u109 109),Z7714,(R Z623 u15 15)⟩,⟨Z1464,(R (R Z5153 u84 84) u117 117),Z1464,Z1464⟩,⟨(R u100 Z2282 100),Z5733,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3210 126),Z6814,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7027,(R u1 Z39 1)⟩,⟨Z877,(R (R (R Z4755 u32 32) u84 84) u96 96),Z877,Z877⟩,⟨Z1817,(R (R Z5332 u93 93) u109 109),Z1817,Z1817⟩,⟨Z2503,Z5894,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z325 71),Z3754,(R Z7266 u75 75),(R u71 Z325 71)⟩,⟨Z1100,(R (R (R Z4908 u32 32) u84 84) u96 96),Z1100,Z1100⟩,⟨(R u7 Z1984 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),(R Z6212 u75 75),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z488,Z4024,Z7483,Z488⟩,⟨Z1288,(R Z5047 u117 117),Z1288,Z1288⟩,⟨Z2189,(R (R Z5619 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6588,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z679,(R (R Z4430 u32 32) u96 96),Z7820,Z679⟩,⟨Z1568,(R (R Z5179 u84 84) u117 117),Z1568,Z1568⟩,⟨Z2318,Z5758,Z2318,Z2318⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z7101,(R u65 Z71 65)⟩,⟨Z917,(R Z4785 u93 93),Z917,Z917⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5375,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2581 u52 52),Z5988,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3806,Z7303,(R u7 Z341 7)⟩,⟨Z1119,Z4960,Z1119,Z1119⟩,⟨Z2030,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z2030,Z2030⟩,⟨(R u55 Z2834 55),Z6296,(R u55 Z2834 55),(R u55 Z2834 55)⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4140 u32 32) u84 84) u96 96),Z7582,(R u28 Z552 28)⟩,⟨(R u28 Z1346 28),(R (R Z5088 u84 84) u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,(R (R Z5635 u32 32) u96 96),Z2226,Z2226⟩,⟨(R u121 Z3048 121),Z6716,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4459 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),(R Z5207 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2388 126),(R Z5788 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z6906 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3651,(R Z7189 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R Z4835 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5423 u93 93) u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u116 Z2648 116),Z6052,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7370,(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z4985 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2073 100),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u116 Z2922 116),Z6376,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z585,Z4192,Z7660,Z585⟩,⟨(R u28 Z1396 28),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2255,(R (R (R Z5651 u32 32) u96 96) u127 127),Z2255,Z2255⟩,⟨(R u62 Z3191 62),(R Z6761 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z788,Z4579,Z788,Z788⟩,⟨(R Z1736 u36 36),(R (R Z5242 u32 32) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2432,(R Z5816 u127 127),Z2432,Z2432⟩,⟨Z3441,Z6934,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z6947,(R u1 Z7 1)⟩,⟨Z802,(R Z4607 u117 117),Z802,Z802⟩,⟨Z1744,Z5262,Z1744,Z1744⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5826 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨Z247,Z3668,(R Z7198 u75 75),Z247⟩,⟨Z976,(R Z4855 u117 117),Z976,Z976⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5433 u32 32) u96 96),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2694 116),Z6076,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,Z7379,(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5578 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z6408,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z4223 u109 109),Z7674,(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1404 28),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2270 100),Z5714,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3197 126),Z6788,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z6986,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z4683,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5304,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2485,(R Z5864 u117 117),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z306 7),Z3715,(R Z7240 u75 75),(R u7 Z306 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4881 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,(R Z5465 u109 109),Z1963,Z1963⟩,⟨(R u55 Z2732 55),Z6160,(R u55 Z2732 55),(R u55 Z2732 55)⟩⟩,⟨⟨Z473,Z3986,Z7454,Z473⟩,⟨(R Z1231 u84 84),(R Z5020 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2161,(R (R Z5608 u32 32) u96 96),Z2161,Z2161⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4334,Z7727,(R (R Z650 u93 93) u109 109)⟩,⟨(R u62 Z1507 62),(R Z5162 u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2287,Z5740,Z2287,Z2287⟩,⟨(R Z3234 u64 64),Z6830,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R Z7042 u75 75),(R u1 Z44 1)⟩,⟨Z895,(R (R Z4764 u84 84) u117 117),Z895,Z895⟩,⟨(R u100 Z1849 100),(R (R Z5345 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2509 57),Z5918,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3763,(R Z7274 u75 75),(R u71 Z330 71)⟩,⟨Z1105,(R Z4919 u84 84),Z1105,Z1105⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5497,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u126 Z2812 126),Z6240,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4058,Z7508,(R (R Z514 u3 3) u15 15)⟩,⟨(R u28 Z1300 28),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2200,(R (R (R Z5624 u32 32) u96 96) u127 127),Z2200,Z2200⟩,⟨(R u57 Z3019 57),Z6632,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z687,(R (R (R Z4439 u32 32) u96 96) u109 109),Z7834,Z687⟩,⟨(R Z1579 u15 15),(R (R Z5186 u84 84) u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u62 Z2351 62),(R (R Z5767 u109 109) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3613,Z7124,(R Z162 u3 3)⟩,⟨(R Z938 u3 3),(R (R (R Z4813 u32 32) u93 93) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1871,(R Z5390 u109 109),Z1871,Z1871⟩,⟨(R u116 Z2602 116),Z6012,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3823,Z7326,(R u71 Z362 71)⟩,⟨Z1126,(R Z4969 u93 93),Z1126,Z1126⟩,⟨(R Z2053 u36 36),(R Z5537 u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u55 Z2842 55),Z6320,(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨Z557,(R Z4154 u84 84),Z7599,Z557⟩,⟨Z1358,(R (R Z5101 u84 84) u127 127),Z1358,Z1358⟩,⟨(R Z2239 u75 75),(R (R Z5640 u32 32) u96 96),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u28 Z3081 28),Z6727,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5221 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2396 u109 109),Z5796,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3390,(R Z6913 u75 75),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z6963,(R u1 Z15 1)⟩,⟨(R Z808 u96 96),(R Z4623 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1751 100),(R Z5276 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2455,(R (R Z5832 u109 109) u117 117),Z2455,Z2455⟩⟩,⟨⟨Z270,Z3677,(R Z7216 u75 75),Z270⟩,⟨(R u28 Z984 28),Z4861,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1927,(R (R Z5437 u32 32) u96 96),Z1927,Z1927⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6104 u75 75),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z440,Z3876,Z7389,Z440⟩,⟨(R Z1177 u119 119),Z5006,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2119 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z6424,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4243,Z7682,Z599⟩,⟨(R u28 Z1414 28),(R Z5142 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2274,Z5722,Z2274,Z2274⟩,⟨(R u126 Z3202 126),Z6795,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,Z7010,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4712 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u3 3),(R Z5311 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2493,(R Z5869 u117 117),Z2493,Z2493⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z3732,(R Z7245 u75 75),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1077,(R Z4890 u117 117),Z1077,Z1077⟩,⟨Z1972,(R Z5472 u127 127),Z1972,Z1972⟩,⟨Z2772,(R Z6182 u75 75),Z2772,Z2772⟩⟩,⟨⟨Z480,(R (R Z3998 u32 32) u96 96),Z7463,Z480⟩,⟨(R u57 Z1242 57),Z5036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2175,(R (R Z5612 u32 32) u96 96),Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z6516,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R (R (R Z4372 u32 32) u93 93) u96 96),Z7783,Z654⟩,⟨(R u62 Z1519 62),(R (R Z5167 u84 84) u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2299,(R Z5746 u127 127),Z2299,Z2299⟩,⟨(R (R Z3315 u96 96) u127 127),Z6836,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,Z7056,(R u65 Z64 65)⟩,⟨Z909,(R (R Z4771 u32 32) u96 96),Z909,Z909⟩,⟨(R u100 Z1853 100),(R (R Z5349 u32 32) u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z5960,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,Z3778,(R Z7284 u75 75),Z334⟩,⟨Z1110,(R Z4944 u109 109),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z6260,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4072 u32 32) u96 96),Z7517,(R (R Z519 u3 3) u15 15)⟩,⟨Z1331,(R Z5068 u84 84),Z1331,Z1331⟩,⟨Z2207,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z6656,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z695,(R (R Z4447 u32 32) u96 96),Z695,Z695⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5191 u84 84) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u62 Z2360 62),Z5772,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3635,Z7159,(R u100 Z182 100)⟩,⟨Z954,(R (R Z4828 u32 32) u96 96),Z954,Z954⟩,⟨Z1885,(R Z5404 u117 117),Z1885,Z1885⟩,⟨(R u55 Z2626 55),Z6030,(R u55 Z2626 55),(R u55 Z2626 55)⟩⟩,⟨⟨(R u71 Z366 71),Z3833,Z7338,(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z4977 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),(R Z5549 u93 93),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u55 Z2850 55),Z6336,(R u55 Z2850 55),(R u55 Z2850 55)⟩⟩,⟨⟨Z561,(R Z4168 u84 84),Z7627,Z561⟩,⟨Z1385,(R (R Z5110 u84 84) u93 93),Z1385,Z1385⟩,⟨Z2243,(R (R Z5644 u32 32) u96 96),Z2243,Z2243⟩,⟨Z3124,Z6744,Z3124,Z3124⟩⟩,⟨⟨Z771,Z4516,Z771,Z771⟩,⟨(R u65 Z1700 65),(R (R Z5234 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,(R Z5807 u117 117),Z2404,Z2404⟩,⟨Z3420,Z6923,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3473,Z6974,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4636 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5287 u109 109),Z1755,Z1755⟩,⟨Z2463,(R (R Z5837 u109 109) u127 127),Z2463,Z2463⟩⟩,⟨⟨Z293,Z3692,(R Z7221 u75 75),Z293⟩,⟨Z1027,(R Z4867 u127 127),Z1027,Z1027⟩,⟨Z1937,(R (R Z5441 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6120,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z459,Z3880,Z7417,Z459⟩,⟨(R Z1203 u32 32),(R Z5011 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2136,Z2136⟩,⟨(R u121 Z2949 121),Z6440,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z618,(R (R Z4264 u32 32) u96 96),Z7701,Z618⟩,⟨Z1458,(R (R Z5147 u84 84) u127 127),Z1458,Z1458⟩,⟨Z2278,(R Z5729 u109 109),Z2278,Z2278⟩,⟨(R u126 Z3207 126),Z6807,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,Z7022,(R u1 Z36 1)⟩,⟨Z859,(R (R Z4738 u32 32) u96 96),Z859,Z859⟩,⟨(R u100 Z1797 100),(R Z5319 u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2500,Z5874,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z321 71),Z3738,(R Z7261 u75 75),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z4900 u117 117) u127 127),Z1082,Z1082⟩,⟨Z1976,(R Z5483 u109 109),Z1976,Z1976⟩,⟨(R u62 Z2781 62),(R Z6198 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z485,Z4010,Z7475,Z485⟩,⟨(R u121 Z1271 121),Z5040,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,(R (R (R Z5616 u32 32) u96 96) u127 127),Z2186,Z2186⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6576,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z675,(R (R Z4420 u93 93) u127 127),Z7809,Z675⟩,⟨(R u126 Z1546 126),(R Z5172 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,Z5754,Z2310,Z2310⟩,⟨Z3321,Z6878,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7078,(R u65 Z68 65)⟩,⟨(R Z914 u84 84),(R Z4780 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5370,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2556 u117 117),Z5976,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z3801,Z7300,(R u7 Z338 7)⟩,⟨Z1115,(R (R Z4953 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u55 Z2829 55),Z6276,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4128 u84 84),Z7557,(R u28 Z549 28)⟩,⟨Z1339,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1339,Z1339⟩,⟨Z2217,(R (R Z5632 u32 32) u96 96),Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z6680,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z702,(R (R (R Z4455 u32 32) u96 96) u117 117),Z702,Z702⟩,⟨(R u1 Z1663 1),Z5201,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2367 62),(R Z5784 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,(R Z6902 u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,(R Z7179 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4832 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,(R (R Z5414 u117 117) u127 127),Z1895,Z1895⟩,⟨(R Z2637 u52 52),Z6040,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3841,Z7348,(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z4982 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,(R (R Z5561 u93 93) u109 109),Z2070,Z2070⟩,⟨(R u55 Z2882 55),Z6359,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4178 u84 84),Z7638,(R u28 Z565 28)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R (R Z5116 u32 32) u84 84) u96 96),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2249,(R (R (R Z5648 u32 32) u96 96) u117 117),Z2249,Z2249⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6753 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4559 u109 109),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1712,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1712,Z1712⟩,⟨(R Z2425 u15 15),(R (R Z5813 u117 117) u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3427,Z6928,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z6978,(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z4648 u109 109) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R Z5299 u117 117),Z1763,Z1763⟩,⟨(R Z2475 u64 64),(R Z5852 u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z297,Z3708,(R Z7227 u75 75),Z297⟩,⟨Z1047,Z4874,Z1047,Z1047⟩,⟨Z1954,Z5458,Z1954,Z1954⟩,⟨Z2725,Z6140,Z2725,Z2725⟩⟩,⟨⟨Z467,Z3885,Z7436,Z467⟩,⟨Z1212,Z5016,Z1212,Z1212⟩,⟨Z2149,(R (R (R Z5604 u32 32) u96 96) u117 117),Z2149,Z2149⟩,⟨(R u121 Z2954 121),Z6468,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4288,Z7715,(R Z625 u15 15)⟩,⟨Z1469,(R Z5154 u84 84),Z1469,Z1469⟩,⟨(R u100 Z2283 100),(R Z5734 u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u55 Z3228 55),Z6815,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3533,Z7028,(R u1 Z40 1)⟩,⟨Z879,(R Z4758 u84 84),Z879,Z879⟩,⟨(R u100 Z1845 100),(R (R Z5341 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2504,Z5898,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z326 71),Z3756,(R Z7267 u75 75),(R u71 Z326 71)⟩,⟨Z1101,(R Z4910 u84 84),Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z5488,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),(R Z6216 u75 75),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z489,Z4028,Z7490,Z489⟩,⟨(R u28 Z1289 28),Z5048,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2191,(R (R Z5620 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z680,(R (R Z4431 u32 32) u96 96),Z7823,Z680⟩,⟨Z1571,(R Z5180 u84 84),Z1571,Z1571⟩,⟨Z2319,Z5759,Z2319,Z2319⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,Z7103,(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,(R (R Z4786 u32 32) u96 96),Z919,Z919⟩,⟨(R u100 Z1862 100),Z5379,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2582 u52 52),Z5996,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3808,Z7308,(R u7 Z342 7)⟩,⟨Z1121,Z4961,Z1121,Z1121⟩,⟨Z2044,(R (R (R Z5518 u32 32) u93 93) u96 96),Z2044,Z2044⟩,⟨(R u55 Z2836 55),Z6300,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨Z553,(R Z4146 u84 84),Z7584,Z553⟩,⟨(R u28 Z1347 28),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,(R (R Z5636 u32 32) u96 96),Z2232,Z2232⟩,⟨(R u121 Z3058 121),Z6717,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4460 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R (R Z5209 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2390 126),(R Z5791 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z6909 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3661,(R Z7190 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,(R (R Z4836 u32 32) u96 96),Z971,Z971⟩,⟨(R Z1919 u109 109),(R Z5426 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2649 116),Z6056,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7371,(R u1 Z392 1)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z4986 u32 32) u96 96),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u100 Z2074 100),(R (R Z5571 u93 93) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u116 Z2923 116),Z6380,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z587,(R Z4200 u93 93),Z7661,Z587⟩,⟨(R u28 Z1397 28),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2258,(R (R (R Z5652 u32 32) u96 96) u127 127),Z2258,Z2258⟩,⟨(R u62 Z3192 62),Z6764,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z791,Z4580,Z791,Z791⟩,⟨(R u100 Z1739 100),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,(R Z5818 u109 109),Z2434,Z2434⟩,⟨Z3443,Z6938,Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42031 ok42031)
