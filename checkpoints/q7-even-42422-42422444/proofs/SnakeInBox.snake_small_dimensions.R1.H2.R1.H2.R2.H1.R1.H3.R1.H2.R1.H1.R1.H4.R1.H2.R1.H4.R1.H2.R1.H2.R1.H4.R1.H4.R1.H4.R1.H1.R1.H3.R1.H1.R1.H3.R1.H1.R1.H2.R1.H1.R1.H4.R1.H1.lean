import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31088 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035926879402246196) (lf 7969822184643240591382) (lf 155653)) (node (lf 1035923583015338118) (lf 981883680853508148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1035944470984310868) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 6124949611188743929864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1400971) (lf 1035944471588290644) (lf 972867686445547556) (lf 1400971)) (node (lf 1062946280693858444) (lf 1035930175722176566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695949) (lf 1130494775062216712) (lf 1695949) (lf 1695949)) (node (lf 1040497) (lf 6272640657369000624136) (lf 1040497) (lf 1040497))) (node (node (lf 46732801187861) (lf 8412526031313100505116) (lf 999907975907491910) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 864793390150582330) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1103489670912180246) (lf 5973385289) (lf 5973385289)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 10537353356) (lf 1035913684658733084) (lf 10537353356) (lf 10537353356)) (node (lf 1597507) (lf 1116998269160849472) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 1130500274902138922) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 108856349032468) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 126453166161974) (lf 882790193923620890) (lf 1335435)) (node (lf 3825606665) (lf 9150449850652492824628) (lf 3825606665) (lf 3825606665)) (node (lf 50033081294923) (lf 9150611998930776129622) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 909801896485748744) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 119855828156506) (lf 7453340380972290916390) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 109958276907062) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 137997836943368) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 6789194527430081380360) (lf 3514795) (lf 3514795))) (node (node (lf 5972959255) (lf 7379535384781250838556) (lf 5972959255) (lf 5972959255)) (node (lf 532537) (lf 8043744288718243676218) (lf 532537) (lf 532537)) (node (lf 1558297154224275530) (lf 1130511268944838682) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 891789696731185164) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 981879282806997036) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1026930673720262728) (lf 46734412161093) (lf 46734412161093)) (node (lf 1071983720075411622) (lf 1130522265537675312) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506547) (lf 891803990382395412) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221568645) (lf 102262098051083) (lf 828753594659684384) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 954862085505450036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 119855224012890) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7969669054559328321544) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 126452897923174) (lf 828759095439196208) (lf 1302663)) (node (lf 106114751766673) (lf 1026938369496236086) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 137998105378828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3490073) (lf 7453367386077380771848) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 8043681221830785957916) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 102263037968442) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105785658223678075989245982) (lf 138002265882656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375437) (lf 828739304229896204) (lf 3375437) (lf 3375437))) (node (node (lf 12013854883) (lf 900814491930394668) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 954875279644983372) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161893) (lf 1103512763341062206) (lf 7584161893) (lf 7584161893)) (node (lf 85771235541020) (lf 909835981346619412) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 139273) (lf 1026930675263766600) (lf 122052770775072) (lf 139273)) (node (lf 1351104630041640972) (lf 1035926877456089140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 126452293828710) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 792708304429383688) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187981) (lf 136348502573176) (lf 7305793463174249873470) (lf 1187981)) (node (lf 1387139475112869924) (lf 126450951569462) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415255) (lf 134704670638100) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 675616911396077580) (lf 3260711) (lf 3260711))) (node (node (lf 120409073885339) (lf 8486466129995403804700) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 954868682575216704) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 999881586956746772) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 1026915280557473836) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520195) (lf 8486466160781729382484) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307430383788) (lf 1130534361642156102) (lf 130307430383788) (lf 130307430383788)) (node (lf 1026915279751708683) (lf 828744798566613014) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 548899) (lf 98964502642699) (lf 855766399552307222) (lf 548899)) (node (lf 7046750245) (lf 98963563135028) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 1117009263874408532) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 7305541231908302716936) (lf 974931) (lf 974931))) (node (node (lf 42333143965709) (lf 981902372551442443) (lf 7453250308979743342630) (lf 42333143965709)) (node (lf 4228259887) (lf 102263037575222) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 1103483072902791176) (lf 1679505) (lf 1679505)) (node (lf 925761) (lf 7231871349203642138632) (lf 925761) (lf 925761))) (node (node (lf 5838921751) (lf 810733703289798684) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 8043681238323460374586) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 1130522263792844822) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424565) (lf 6272586616372495335436) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 85770363600924) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 954873079682203720) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616135) (lf 1130512369530224682) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457387) (lf 765702099425329172) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 136348770959414) (lf 6272640667264605274138) (lf 1597603)) (node (lf 10920940896786848202788) (lf 7896125296833490157620) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 58829979607107) (lf 117655261233238) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1071931485487005704) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 125351439925259) (lf 882796793409601574) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 981896874993221686) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 7010591485112017682440) (lf 3244301) (lf 3244301))) (node (node (lf 2214764553) (lf 8412553052910864777244) (lf 2214764553) (lf 2214764553)) (node (lf 12886417588) (lf 963872583295090746) (lf 12886417588) (lf 12886417588)) (node (lf 122610245066907) (lf 137999044902938) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 94566456148012) (lf 4362346525) (lf 4362346525)) (node (lf 97926090784102505085681668) (lf 1035937872975020104) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1130534360165761072) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408249) (lf 792726996127137812) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 981890281211904064) (lf 96764002959392) (lf 1105927)) (node (lf 6862972516324592599178) (lf 963869283418030132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 1035953265735155812) (lf 13758980293) (lf 13758980293)) (node (lf 8523800631) (lf 693629111553441800) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 136347495776267) (lf 891809490222497840) (lf 1695903)) (node (lf 105564995960976) (lf 1117010363385823286) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761367) (lf 137999044263956) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 900805695837372444) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 7822320312737077985344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967038159) (lf 16845176864) (lf 14967038159) (lf 14967038159)) (node (lf 3539277) (lf 693636807732150292) (lf 3539277) (lf 3539277))) (node (node (lf 8338730055520019054755) (lf 8412670155297269645356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 9150548943038434689100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 1130514570298343492) (lf 66528037642313) (lf 66528037642313)) (node (lf 918820090991050763) (lf 111057654333460) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 900799099506311300) (lf 109958679560203) (lf 747687705076613156) (lf 900799099506311300)) (node (lf 130304007577771) (lf 1116991671688314932) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 136347898544234) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 891787497707929608) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 6862963500321660567580) (lf 891817186803892286) (lf 1204243)) (node (lf 1387139475112755220) (lf 136347495776310) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 16845176852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3457321) (lf 747674506507747340) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539944263818) (lf 8486484144393913319452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 981890279399964736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 1130496976098770982) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 765696601867108372) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 1035922479812231212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044291) (lf 963886876946251860) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574823) (lf 138002266128458) (lf 69826572574823) (lf 69826572574823)) (node (lf 94566456066059) (lf 972859988789952534) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1204357) (lf 109960491499574) (lf 891795196571336726) (lf 1204357)) (node (lf 3825524745) (lf 837768493851426868) (lf 3825524745) (lf 3825524745)) (node (lf 14564270279) (lf 8486484176279750525014) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 74768938336264) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 1035945571099918422) (lf 792724800862027814) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 963875879145439286) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 747672311913824264) (lf 3227907) (lf 3227907))) (node (node (lf 117657878806662) (lf 963856087936057372) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543159) (lf 8486421110491804434490) (lf 4362543159) (lf 4362543159)) (node (lf 136903762043081) (lf 1130534358420930582) (lf 136903762043081) (lf 136903762043081)) (node (lf 3359031) (lf 7453178237092054122508) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 963880278936961096) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 138000118644778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 882795691481792532) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 954865384912748602) (lf 7453232287984164061210) (lf 1409359877)) (node (lf 1400875) (lf 9150503893848021368884) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 117656200806486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 6124994647185017716744) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1117018061242564708) (lf 972868785957175334) (lf 1187979)) (node (lf 4362477613) (lf 112158642372662) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7231979435594699227144) (lf 3260687) (lf 3260687))) (node (node (lf 5972860937) (lf 837755301054070812) (lf 5972860937) (lf 5972860937)) (node (lf 16644571321) (lf 8486529196882861523002) (lf 16644571321) (lf 16644571321)) (node (lf 1126021967331803290) (lf 137999849668640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227975) (lf 7010510422517748121612) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 837764095804915756) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1117002666804592712) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 134702523285560) (lf 66528037642343) (lf 66528037642343)) (node (lf 3219847) (lf 882806686598234132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 105562445316160) (lf 972881979022753824) (lf 581639)) (node (lf 837765199679471754) (lf 8412697181293080428596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 1117018059967381604) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 7010456377123196321800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 9329164394) (lf 7969849224932702535736) (lf 1140957193)) (node (lf 3959857203) (lf 119853881704502) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 137999715434516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473693) (lf 8781541966586139164680) (lf 3473693) (lf 3473693))) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 9150485886046581620800) (lf 69823350956087) (lf 69823350956087)) (node (lf 1004422578034032798) (lf 1103478676735262756) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473749) (lf 765694402843820052) (lf 3473749) (lf 3473749))) (node (node (lf 6778363941) (lf 8043744281021662281772) (lf 6778363941) (lf 6778363941)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 134703328591940) (lf 61030076604459) (lf 61030076604459)) (node (lf 981870486713761803) (lf 130849266532372) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 109960827576452) (lf 963882476215304203) (lf 7010555471708161441828) (lf 109960827576452)) (node (lf 97318390243469) (lf 1116991672091082804) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 137997836255240) (lf 1958095) (lf 1958095)) (node (lf 16779215084) (lf 6272631650169745866760) (lf 16779215084) (lf 16779215084))) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 891820485338775620) (lf 12013723795)) (node (lf 134152566751396) (lf 136347898544182) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798001593970114710) (lf 137998775877654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 855760899175251980) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 981870489130188828) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150611986836148224064) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 1130511269750145062) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375461) (lf 972862187813158932) (lf 3375461) (lf 3375461))) (node (node (lf 1368103) (lf 94566456573996) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9150566961834990714964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110621361578709332299202606) (lf 1130534362850115672) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 900818890580885556) (lf 7231862349700968775702) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 1204359) (lf 117656804573238) (lf 738675003700281370) (lf 1204359)) (node (lf 7046832165) (lf 8412580087702768582708) (lf 7046832165) (lf 7046832165)) (node (lf 119310502109321) (lf 981902374967394390) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 828737101985120264) (lf 2007267) (lf 2007267))) (node (node (lf 112710479126669) (lf 119853881704455) (lf 7969822193439333613606) (lf 112710479126669)) (node (lf 11879702699) (lf 105560230330422) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1103500665089097736) (lf 6107586627) (lf 6107586627)) (node (lf 3293443) (lf 7305676339897124077576) (lf 3293443) (lf 3293443))) (node (node (lf 3825393685) (lf 85769423601692) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 7896161328929044070458) (lf 4362543157) (lf 4362543157)) (node (lf 16711885001) (lf 1130496975293464602) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 738667307118886924) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 810742499382820908) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 981894677446475848) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1130507971886301232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 765703198936973332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1035930177937129530) (lf 747687700647411744) (lf 2483134469)) (node (lf 58827831894059) (lf 8412670159695316156468) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 1035947768579670106) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 7010438362724686807048) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 126452897808486) (lf 882798992432857130) (lf 1695889)) (node (lf 7583834161) (lf 116555749425206) (lf 7583834161) (lf 7583834161)) (node (lf 12544182333624451366932) (lf 1130511268005314572) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 8191210127429340741640) (lf 3227927) (lf 3227927))) (node (node (lf 5973155849) (lf 9150449837458353291292) (lf 5973155849) (lf 5973155849)) (node (lf 1414164371814629418) (lf 1035930176393625658) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 138001057775648) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408201) (lf 7453250294686092181516) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1117002667207360584) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 1130514569895690302) (lf 8121032807) (lf 8121032807)) (node (lf 136348770959367) (lf 972881979022753812) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1630343) (lf 105561572507659) (lf 107759119400992) (lf 1630343)) (node (lf 24741897609229) (lf 981883683269722164) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1117018060370149476) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032793) (lf 8191047997842755108872) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288473609) (lf 9060728944) (lf 8781541992974418231352) (lf 3288473609)) (node (lf 12148170899) (lf 125351439925302) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 134702522892308) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211553) (lf 972852293282758664) (lf 3211553) (lf 3211553))) (node (node (lf 102815008792731) (lf 9150539909450900865052) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 918839885556187200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130507971080994852) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 882787994900283412) (lf 3408215) (lf 3408215))) (node (node (lf 125905692565667) (lf 963864886713696300) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1117004865827897420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 1130522267014070342) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85769423388683) (lf 8191048005539336503318) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 352267) (lf 1117004867103031372) (lf 7231979450987862016036) (lf 352267)) (node (lf 792728653582860428) (lf 954865381221548086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 134699301470216) (lf 14966972615) (lf 14966972615)) (node (lf 8523604031) (lf 7231862342004387381256) (lf 8523604031) (lf 8523604031))) (node (node (lf 945853788618670227) (lf 774704906270769180) (lf 1071964470836527172) (lf 945853788618670227)) (node (lf 31339772698647) (lf 7896071256936496496698) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1130500273559961622) (lf 5973401685) (lf 5973401685)) (node (lf 3391789) (lf 972854491231715340) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635348) (lf 1026906485403975708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 105560633327680) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 96760244731924) (lf 3506533) (lf 3506533))) (node (node (lf 95668720124038) (lf 864790088797044788) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729259987013) (lf 9150611997831264501844) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 630578715964833800) (lf 131407076245678) (lf 131407076245678)) (node (lf 963869285364187188) (lf 747680008495218710) (lf 963869285364187188) (lf 963869285364187188)))))) (node (node (node (node (node (lf 548871) (lf 1035926879670681652) (lf 828744801788035094) (lf 548871)) (node (lf 3288653861) (lf 1026919677798301748) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745221) (lf 116555749605460) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210993) (lf 6493884492663606050824) (lf 7584210993) (lf 7584210993))) (node (node (lf 1663115) (lf 116555749425163) (lf 1071946878650482724) (lf 1663115)) (node (lf 1433647) (lf 102261695397942) (lf 1433647) (lf 1433647)) (node (lf 1695945) (lf 1130496974085505032) (lf 1695945) (lf 1695945)) (node (lf 1040449) (lf 6494001586253917896712) (lf 1040449) (lf 1040449))) (node (node (lf 83418980840616371454885892) (lf 8486313007608072929308) (lf 1071965570348154950) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 864793390553235514) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1130512368188047382) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 675616916899020812) (lf 3309873) (lf 3309873))) (node (node (lf 1286284) (lf 85769424027676) (lf 1286284) (lf 1286284)) (node (lf 4765294659) (lf 918844282663174216) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1130504672948715562) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359083) (lf 118753161642004) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 9060565046) (lf 891797393312579610) (lf 1597579)) (node (lf 7046897713) (lf 864790092957876276) (lf 7046897713) (lf 7046897713)) (node (lf 50032947060803) (lf 1026938371241181270) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 972852292208459784) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 119856096591962) (lf 7969849215037097885734) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 109958679560246) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 7010555456314998652936) (lf 3547567) (lf 3547567))) (node (node (lf 3825393673) (lf 7527109337371195686940) (lf 3825393673) (lf 3825393673)) (node (lf 8120705081) (lf 8486466146488078221370) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224275482) (lf 1130512368456482842) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 972854491231813644) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 1026915279751790636) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 9150611991234194735176) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 1130525564072607792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539315) (lf 909818389160312852) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 855775192826560544) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8043744285419708792884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 182524098199620) (lf 1117012562409291866) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147479) (lf 8191029983444245594120) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 126452293746699) (lf 855780693203468336) (lf 1433735)) (node (lf 864788446912544912) (lf 1035945568885194806) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154915848402) (lf 1130534357749841932) (lf 134154915848402) (lf 134154915848402)) (node (lf 3522841) (lf 7969876220142187741192) (lf 3522841) (lf 3522841))) (node (node (lf 32437673631771) (lf 8486403079600620503068) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1116994970223247418) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070935) (lf 138003205521440) (lf 14967070935) (lf 14967070935)) (node (lf 3440973) (lf 7453340366678639755276) (lf 3440973) (lf 3440973))) (node (node (lf 15235080355) (lf 918828889500385324) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 8043744298613848326220) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 1130534361105285182) (lf 66527500738633) (lf 66527500738633)) (node (lf 837755301926486044) (lf 972886377069330452) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4899086345) (lf 1035937874518523976) (lf 6494001601647080685604) (lf 4899086345)) (node (lf 1351106279510409228) (lf 1035926877858742324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 1117019159881777254) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 828737101985218568) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456905) (lf 136347898544139) (lf 7969876249829001691198) (lf 11879456905)) (node (lf 1387139475112869908) (lf 126451354222646) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 138003205521428) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309863) (lf 693631310173995020) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 963856089681149980) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 8043744292016778559552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 134701181108260) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 82470351585300) (lf 3440987) (lf 3440987))) (node (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 963886875604074580) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1103500669518282826) (lf 1957999) (lf 1957999)) (node (lf 94565113888779) (lf 855766396733489174) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474139655) (lf 7305793441184017317910) (lf 77978150488493595035746308)) (node (lf 3825606695) (lf 1116991671687888948) (lf 3825606695) (lf 3825606695)) (node (lf 12101532535098123517960) (lf 116556689178708) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 974899) (lf 630578721601978376) (lf 974899) (lf 974899))) (node (node (lf 42333143932933) (lf 981902375839809622) (lf 8191120071929467584550) (lf 42333143932933)) (node (lf 7449485359) (lf 900825483422728246) (lf 7449485359) (lf 7449485359)) (node (lf 1646737) (lf 1130504670667014152) (lf 1646737) (lf 1646737)) (node (lf 3187075) (lf 7305658325498614562824) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 837755296490635292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825655861) (lf 8486403096093294919738) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043093) (lf 1130525562327777302) (lf 136903762043093) (lf 136903762043093)) (node (lf 3473717) (lf 7010456379322219577356) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 1116978477951549468) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 1130514568553513002) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506539) (lf 792723697592205332) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 9060728886) (lf 6789149501329412243482) (lf 7158066364012550996100)) (node (lf 10920940896786177097736) (lf 8043699249423435006004) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99739700883462732043010058) (lf 1117010363385987158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 5682272789415183171592) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 125353386180708) (lf 7453376409769309945894) (lf 385041)) (node (lf 16040583343) (lf 1035940071326974006) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7969822176946659196936) (lf 3162383) (lf 3162383))) (node (node (lf 3825475605) (lf 837755299711893532) (lf 3825475605) (lf 3825475605)) (node (lf 136352328261812) (lf 8486484160886587736122) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245001371) (lf 1130534358689366042) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178821) (lf 6272640659568023879692) (lf 3178821) (lf 3178821))) (node (node (lf 4362346513) (lf 7084387488397454164012) (lf 4362346513) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1103486374658949176) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 855780690384781332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 1035933476740448320) (lf 855785088431357984) (lf 73735)) (node (lf 783720904639398026) (lf 963869283820683316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480331) (lf 1035953266137808996) (lf 15906480331) (lf 15906480331)) (node (lf 7986798679) (lf 6051225685288554807304) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 136348770959466) (lf 972874283515314224) (lf 1695919)) (node (lf 105564995944592) (lf 117656200593462) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 16441933844) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 7969885227341442498568) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 9150503880653881835548) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 138004682096672) (lf 14967038111) (lf 14967038111)) (node (lf 3375445) (lf 82465519747092) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 954857686519414828) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 963882478899740748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121098345) (lf 1103500669115629636) (lf 8121098345) (lf 8121098345)) (node (lf 954848888546885643) (lf 1071967769371164692) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 900799099506311300) (lf 109960491827272) (lf 8781397866791225835556) (lf 900799099506311300)) (node (lf 95119232770189) (lf 98964503085108) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 136347898544240) (lf 1695947) (lf 1695947)) (node (lf 2056379) (lf 972852292208558088) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 7379472334386467536924) (lf 8781623061066245931070) (lf 1812111379)) (node (lf 101716973740197) (lf 8456585270) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 138004682096660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522857) (lf 765688905285664780) (lf 3522857) (lf 3522857))) (node (node (lf 8043618171440365453450) (lf 981870487788011548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935485086) (lf 9150566950839874437184) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264581) (lf 1130500274633703462) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277151) (lf 855768595756695572) (lf 3277151) (lf 3277151))) (node (node (lf 1026919682161262724) (lf 1035922480751755308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 8412697198885266473044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 1130534361910591562) (lf 69826438324327) (lf 69826438324327)) (node (lf 98965106638900) (lf 82470351667222) (lf 98965106638900) (lf 98965106638900))))) (node (node (node (node (lf 1335429) (lf 116557292929078) (lf 972859989864153110) (lf 1335429)) (node (lf 7046897703) (lf 837768495193604148) (lf 7046897703) (lf 7046897703)) (node (lf 13490512009) (lf 981902373625217110) (lf 13490512009) (lf 13490512009)) (node (lf 1666396739890462770) (lf 738665108095533064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017446539126980612) (lf 1035945571368353878) (lf 7010591501604692099110) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 981890277923356726) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 8781397851398063046664) (lf 3252619) (lf 3252619))) (node (node (lf 117658348609670) (lf 981870486713974812) (lf 117658348609670) (lf 117658348609670)) (node (lf 466999) (lf 918836585679126586) (lf 466999) (lf 466999)) (node (lf 14564368585) (lf 137999044313114) (lf 14564368585) (lf 14564368585)) (node (lf 3408183) (lf 7969687071156861091852) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 7896017206044386557996) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 9150548940839411433544) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 891802890870751252) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 963872584167505978) (lf 8191102050933888303130) (lf 2483101701)) (node (lf 25841543503907) (lf 918833288486420532) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416455883) (lf 1117010363788755030) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 6272568599774962565128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 125352782102539) (lf 1071947978162110502) (lf 1187975)) (node (lf 3288702993) (lf 963886874261880886) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369477) (lf 1130496974353940492) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293455) (lf 7305766411889671651336) (lf 3293455) (lf 3293455))) (node (node (lf 3825475593) (lf 7379562406379015110684) (lf 3825475593) (lf 3825475593)) (node (lf 136352328261812) (lf 9150611983537613340730) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020317460381850) (lf 138000118136864) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 9150422824656682041388) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 109959619362888) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 1130534360702631992) (lf 62129454243913) (lf 62129454243913)) (node (lf 3416479) (lf 909828284765110292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 1116998270033264704) (lf 999903577189629984) (lf 1122439)) (node (lf 1417261) (lf 8486484157588052852788) (lf 1417261) (lf 1417261)) (node (lf 15906480325) (lf 125352782151780) (lf 15906480325) (lf 15906480325)) (node (lf 16712130775) (lf 7305604282303086018568) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 136348502524016) (lf 855785091249979448) (lf 2214731789)) (node (lf 3959873587) (lf 119854284357686) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 137999849668628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490077) (lf 8191264170624869285896) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 8412670146501176623132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 900825487046672448) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827033) (lf 1130500274499485732) (lf 1827033) (lf 1827033)) (node (lf 3490133) (lf 792716001010696212) (lf 3490133) (lf 3490133))) (node (node (lf 6778429477) (lf 8412679162496524402732) (lf 6778429477) (lf 6778429477)) (node (lf 47834058006599) (lf 1026932873683042380) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 1130534361507938372) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1026906486276390940) (lf 6051225692985136201750) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1138699) (lf 1026932871938015243) (lf 7969786163542802956324) (lf 1138699)) (node (lf 130304007577765) (lf 864793387331960886) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1103464381204840456) (lf 13893198023) (lf 13893198023)) (node (lf 8523800671) (lf 6493992579054663139336) (lf 8523800671) (lf 8523800671))) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 909834883848290372) (lf 14161207443)) (node (lf 134152768102564) (lf 7379562422871689527354) (lf 134152768102564) (lf 134152768102564)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 882782497342128140) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 1026906484061798428) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592305) (lf 1026926276613275712) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1130512369261789222) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 84669374873620) (lf 3391845) (lf 3391845))) (node (node (lf 3691372583) (lf 1116987273641852972) (lf 3691372583) (lf 3691372583)) (node (lf 8486466157489704943750) (lf 981901275455766612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361574202983892762670) (lf 1130534363252768862) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 900818890849321012) (lf 738672809240461334) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 1335431) (lf 117657073008694) (lf 747682203089240090) (lf 1335431)) (node (lf 3825508361) (lf 8486367063997741006900) (lf 3825508361) (lf 3825508361)) (node (lf 14564270217) (lf 8486529212276024311894) (lf 14564270217) (lf 14564270217)) (node (lf 2007251) (lf 855758700151996424) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 119856096428122) (lf 828753597881057318) (lf 95118293049477)) (node (lf 11879702695) (lf 105560632983606) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 1130522262853320712) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))) (node (node (lf 5972877333) (lf 1116978477548355612) (lf 5972877333) (lf 5972877333)) (node (lf 466997) (lf 954865382698156090) (lf 466997) (lf 466997)) (node (lf 1117012018962530504) (lf 1130500273828397082) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3391803) (lf 747674506507845644) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 837764092583657516) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 9150566955237920948296) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1130511270421233712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 792724797103849492) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 1035930178205564986) (lf 882795691481792544) (lf 4630618117)) (node (lf 58827831861283) (lf 8486457135990288580660) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 1035947769519194202) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 7231799291609604079624) (lf 2007221) (lf 2007221))) (node (node (lf 1302667) (lf 126451354222603) (lf 891806191687614506) (lf 1302667)) (node (lf 7583703057) (lf 1117009263874179126) (lf 7583703057) (lf 7583703057)) (node (lf 1531270608053633044) (lf 1130512367516958732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 855758702970912776) (lf 3277079) (lf 3277079))) (node (node (lf 10330573028833030750228) (lf 864776898818342940) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1414164371814629402) (lf 1035930177333149754) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913148743045081579550) (lf 138001460477984) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195211) (lf 7969759128750899150860) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8043735291414593568844) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274569) (lf 1130522266477199422) (lf 7047274569) (lf 7047274569)) (node (lf 774704900767711243) (lf 999903577189629972) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1122313) (lf 954873081225707592) (lf 108858631045152) (lf 1122313)) (node (lf 26941055082509) (lf 1026919678603984948) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 126451354255462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121032761) (lf 693629116385280008) (lf 8121032761) (lf 8121032761))) (node (node (lf 3288604689) (lf 8456634379) (lf 909828286778523704) (lf 3288604689)) (node (lf 12550824099) (lf 125351842578486) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 138001057775636) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244321) (lf 8781623031379431981064) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 954848891365916700) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608856825886) (lf 7896161332227578953792) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1130511269615927332) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 891795194289242132) (lf 3424599) (lf 3424599))) (node (node (lf 125906229436579) (lf 981879283881033772) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 112158642667596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 1130525565549002822) (lf 15906676941) (lf 15906676941)) (node (lf 1116978478823964700) (lf 738672804677025814) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 614411) (lf 112158642372619) (lf 855774096133701668) (lf 614411)) (node (lf 1062946280693907620) (lf 963872580610506806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 137997836353544) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 7453223270889304653832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3557007381) (lf 810733698457960476) (lf 909835983359918150) (lf 3557007381)) (node (lf 34638307680295) (lf 8043645209526441345082) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 1103483073842315286) (lf 5973401673) (lf 5973401673)) (node (lf 3440941) (lf 999876089398591500) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 1035913683316555804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953567416) (lf 105561572851776) (lf 12953567416) (lf 12953567416)) (node (lf 130307497435301) (lf 134701315325990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539301) (lf 101158828113940) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 900818886352879668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1026937271729553492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040706222) (lf 5534653800828964536328) (lf 16040706222) (lf 16040706222)) (node (lf 963869282075574283) (lf 7969786155846221561878) (lf 963869282075574283) (lf 963869282075574283)))))) (node (node (node (node (node (lf 286739) (lf 98963563118603) (lf 7969849206241004863510) (lf 286739)) (node (lf 3825524773) (lf 1035926877187260468) (lf 3825524773) (lf 3825524773)) (node (lf 48933166948361) (lf 1117009263874359380) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662138928) (lf 6789032397843495747592) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 6789167522324991524902) (lf 1155085)) (node (lf 3288719403) (lf 102262098051126) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 1103478674856214536) (lf 1679561) (lf 1679561)) (node (lf 991345) (lf 6789149491433807593480) (lf 991345) (lf 991345))) (node (node (lf 1237015) (lf 810733702350274588) (lf 1071967769371410506) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 9150449853951027707962) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901705) (lf 1130514567211335702) (lf 8120901705) (lf 8120901705)) (node (lf 3375413) (lf 6051225687487578062860) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 85770363551772) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 7896161336625625464904) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 1130507971483648042) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391851) (lf 6979584020) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 9329000502) (lf 972862187813208090) (lf 1335443)) (node (lf 7046832137) (lf 900818889037381684) (lf 7046832137) (lf 7046832137)) (node (lf 58829979623499) (lf 1035945569556414550) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 999873890375335944) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 1035953267681312868) (lf 8191210143922015158310) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 109959619084342) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 134699569807372) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 7896044218846057807900) (lf 5972877321) (lf 5972877321)) (node (lf 991289) (lf 963872581952913466) (lf 991289) (lf 991289)) (node (lf 1558297154224209946) (lf 1130514567479771162) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309887) (lf 7010501415318493364236) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 94565516623916) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1026930674659786824) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720617126) (lf 134701986414640) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3252619) (lf 972868784883023892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 102263642112058) (lf 91266444738592) (lf 13221601413)) (node (lf 102816082665643) (lf 8412679166894570913844) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524098199564) (lf 119855224062042) (lf 182524098199564) (lf 182524098199564)) (node (lf 8121147447) (lf 675614717875765256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 126453166358630) (lf 8781505959779352690736) (lf 1695879)) (node (lf 105564995961004) (lf 117654858416182) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154714497220) (lf 134700240912404) (lf 134154714497220) (lf 134154714497220)) (node (lf 3195163) (lf 882780300735184904) (lf 3195163) (lf 3195163))) (node (node (lf 50029859676187) (lf 900805694897848348) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998013082) (lf 102263038017594) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967070927) (lf 138003608223776) (lf 14967070927) (lf 14967070927)) (node (lf 3457357) (lf 8191264172823892541452) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 918828890439909420) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 8486466156383682871372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032805) (lf 1103490773510832196) (lf 8121032805) (lf 8121032805)) (node (lf 864776894657298439) (lf 999907975236206612) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 598025) (lf 1035937874786959432) (lf 6789149506826970382372) (lf 598025)) (node (lf 97318390292645) (lf 1035926878798266420) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 136347495825514) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 855758700152094728) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187977) (lf 136348771008632) (lf 882809987549134910) (lf 1187977)) (node (lf 11363446580124630417428) (lf 126452293746742) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 138003608223764) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375401) (lf 76967961591820) (lf 3375401) (lf 3375401))) (node (node (lf 6862900449933387776138) (lf 9150548916650155622428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 963875880890449984) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007363) (lf 137999715991588) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 738675003700232212) (lf 3473755) (lf 3473755))) (node (node (lf 810742502000967812) (lf 1026915281496997932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 963886876006727764) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929895) (lf 1130522267282505802) (lf 62129856929895) (lf 62129856929895)) (node (lf 94565516541963) (lf 882787994900365334) (lf 94565516541963) (lf 94565516541963))))) (node (node (node (node (lf 1106053) (lf 102263909990454) (lf 882787997316579350) (lf 1106053)) (node (lf 3288653833) (lf 98964502659124) (lf 3288653833) (lf 3288653833)) (node (lf 13490512069) (lf 1117009264277127252) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 675614712372822024) (lf 811091) (lf 811091))) (node (node (lf 42334217805837) (lf 1026938371845161046) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 3154468903) (lf 918839882200645686) (lf 3154468903) (lf 3154468903)) (node (lf 113263389507728) (lf 1130507969201946632) (lf 113263389507728) (lf 113263389507728)) (node (lf 3195139) (lf 7453232278088559411208) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 864776894657511452) (lf 86871553228934) (lf 86871553228934)) (node (lf 3825655861) (lf 900822187572265018) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 134700241584150) (lf 14564384969) (lf 14564384969)) (node (lf 3506485) (lf 7231817308207136849932) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 810742494550982700) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 954873080621727816) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1130522265135022122) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539307) (lf 828752495148040212) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 864793387331960839) (lf 7010510430214329516058) (lf 1089541)) (node (lf 10920940896786848202760) (lf 8412634130898297126964) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99740291179273090748661770) (lf 117656200757334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 675614713043927048) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 125351842578443) (lf 909818391173873702) (lf 647185)) (node (lf 8781505959783715651750) (lf 112157702848566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 137998104789004) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 828737105206640648) (lf 3211535) (lf 3211535))) (node (node (lf 5972959253) (lf 837755300114546716) (lf 5972959253) (lf 5972959253)) (node (lf 136352328261812) (lf 981886980462428218) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126021967331868874) (lf 134701180551200) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162439) (lf 6494001588452941152268) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 7379535393577343860780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907571876035) (lf 1035937873914544200) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 1130507972423172152) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539321) (lf 96764002959380) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 105562176880704) (lf 972878680487821344) (lf 188423)) (node (lf 837765199746654346) (lf 9150548929844295155764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980237) (lf 9150621013826612281444) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 6272586614173472079880) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 9060728938) (lf 1071953475720249392) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1026940568519524406) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 16844587028) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 8191246156226359771144) (lf 3391773) (lf 3391773))) (node (node (lf 50031738740763) (lf 918820094346887196) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099727) (lf 1130494776941264932) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391829) (lf 738672804676943892) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338083) (lf 9150539918246993887276) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 1130522266879852612) (lf 7584161865) (lf 7584161865)) (node (lf 954848892238331932) (lf 118754235842580) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 109960357789828) (lf 1117002667811340360) (lf 7453250307880231714852) (lf 109960357789828)) (node (lf 130303739125925) (lf 1116991671688364084) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695943) (lf 1130480481410842632) (lf 1695943) (lf 1695943)) (node (lf 2056429) (lf 74773770272776) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1071961172301643838) (lf 1812127763)) (node (lf 1098979476296319140) (lf 136347495825462) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 1130488178931875862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 792710503452540940) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539877081226) (lf 981870488190664732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 981890280339488832) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731139018789) (lf 1130504672680280102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 882790193923571732) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113556504708) (lf 94565517049900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 981901274113589332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 134704670769240) (lf 69826438324303) (lf 69826438324303)) (node (lf 98965375074356) (lf 6125057705276382412822) (lf 98965375074356) (lf 98965375074356))))) (node (node (node (node (lf 1597573) (lf 116553870131211) (lf 8781623039076013375510) (lf 1597573)) (node (lf 7046750217) (lf 7379562419573154644020) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125705) (lf 981902374027870294) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 747672307484491784) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017453136398098442) (lf 1117010364661170262) (lf 7305739406784581795878) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1026926274868150326) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1130512367248523272) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 7010528434717234380808) (lf 3260675) (lf 3260675))) (node (node (lf 2214780949) (lf 1035913683047727132) (lf 2214780949) (lf 2214780949)) (node (lf 8120639543) (lf 9150503897146556252218) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1130493676758532122) (lf 16711885013) (lf 16711885013)) (node (lf 3424567) (lf 693631315408535564) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 810742498443296812) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 963880279876485192) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1103483075587145776) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 972867685371379732) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630585349) (lf 981886982408585274) (lf 8191210137324945391642) (lf 4630585349)) (node (lf 32438747504683) (lf 7896161325630509187124) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 1026940570264436826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 6493929528659879837704) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 126452897759334) (lf 7969786166841337839658) (lf 1302673)) (node (lf 7583703085) (lf 981901273039798326) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522516036) (lf 1130500272888872972) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 7453340364479616499720) (lf 3326223) (lf 3326223))) (node (node (lf 5972959241) (lf 8043645193033766928412) (lf 5972959241) (lf 5972959241)) (node (lf 1531963) (lf 1026922978078392378) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 138000520839200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293511) (lf 7453232280287582666764) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 837764097147093036) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 1117002666804641864) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161895) (lf 1130511271360757822) (lf 7584161895) (lf 7584161895)) (node (lf 3383707) (lf 101162049536020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 105561572507655) (lf 104460584468512) (lf 1237127)) (node (lf 26941055131685) (lf 981883681927544884) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931085) (lf 1117018059967430756) (lf 13758931085) (lf 13758931085)) (node (lf 16577781975) (lf 7453178234893030866952) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 136347495825419) (lf 8781532985775163473976) (lf 3288473613)) (node (lf 12550840499) (lf 1117012562409111606) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 138000118136852) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522845) (lf 909801898499457032) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8486457122796149047324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 8043699256020504772672) (lf 69823216705591) (lf 69823216705591)) (node (lf 1818840) (lf 1103483074781839396) (lf 1818840) (lf 1818840)) (node (lf 3539285) (lf 828744798566531092) (lf 3539285) (lf 3539285))) (node (node (lf 55528894341157) (lf 963864885774172204) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1035940071998275660) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 1130514570432561222) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1035913685531148316) (lf 6125012669280108625942) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 106507) (lf 112157300195339) (lf 792723701350400036) (lf 106507)) (node (lf 130304007577741) (lf 900822184887795766) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 8523735135) (lf 6789140484234552836104) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013756563) (lf 774704904928591900) (lf 972885278631592004) (lf 12013756563)) (node (lf 34638441930791) (lf 7527136375461634375738) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 1130494776001740822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326251) (lf 891789696731086860) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 1026906484464451612) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 1035933474928508992) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 1130514568285077542) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424613) (lf 90162369658900) (lf 3424613) (lf 3424613))) (node (node (lf 6912663591) (lf 94566456623148) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 8486529211176512684116) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 134706147213416) (lf 16040902862) (lf 16040902862)) (node (lf 954862082686615563) (lf 7010510428015306260502) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 1597575) (lf 119856096297014) (lf 765696601867157530) (lf 1597575)) (node (lf 7046897701) (lf 864790091615698996) (lf 7046897701) (lf 7046897701)) (node (lf 972888033719779464) (lf 1026938369899003990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007219) (lf 882780298318872584) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 119854284357643) (lf 8781478932684030279718) (lf 112710479093893)) (node (lf 12819243183) (lf 1116998268757737526) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1130525561388253192) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 8191120055436793167880) (lf 3350935) (lf 3350935))) (node (node (lf 2214780937) (lf 85770363125788) (lf 2214780937) (lf 2214780937)) (node (lf 8120639541) (lf 9150539925943575281722) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1130504671874973722) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 855760899175350284) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 864785690750533676) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 981894678385999944) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 1130512369932877872) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391859) (lf 828753594659684372) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 102263641948218) (lf 90166933094432) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 954862084565925940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 119854284488794) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 126453166243942) (lf 909820590197129258) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 116556688949302) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522401300) (lf 1130514566540247052) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 8781505937789120135176) (lf 3293463) (lf 3293463))) (node (node (lf 10330573028832359645192) (lf 7822320292945868685340) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1414162721943142426) (lf 102262098444346) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357382577569822) (lf 138001863180320) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260747) (lf 7969786150348663422988) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 864785694911365164) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 954875278705459276) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 1130525565012131902) (lf 66528037642341) (lf 66528037642341)) (node (lf 810733704162213916) (lf 104460584468500) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 73733) (lf 963880280480464968) (lf 111057654333472) (lf 73733)) (node (lf 1351106279510458404) (lf 9150611980239078457396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 1117019159479009382) (lf 1695823) (lf 1695823)) (node (lf 13872496543862660726840) (lf 738665108095631368) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731940489) (lf 9329164400) (lf 972878681561825336) (lf 9731940489)) (node (lf 12550824083) (lf 1117018059967332406) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 138001460477972) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 999873891047030792) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 8043744272225569259548) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 8043735284817523802176) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1130512369127571492) (lf 7181492323) (lf 7181492323)) (node (lf 3473751) (lf 909809593067159572) (lf 3473751) (lf 3473751))) (node (node (lf 99517413499013) (lf 9150566939844758159404) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 1117004866230616140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 134703462809670) (lf 15906676909) (lf 15906676909)) (node (lf 918828887084204043) (lf 747680004065984534) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1155211) (lf 963886877550231636) (lf 8781505953182282924068) (lf 1155211)) (node (lf 1062946280693907596) (lf 981886979388424246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 14093884494345342271550) (lf 738665112659066888) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5704491029) (lf 7896017197248293535772) (lf 8781560015069509140550) (lf 5704491029)) (node (lf 34638307581975) (lf 8412580091001303466042) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 1130504671606538262) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 76972793430028) (lf 3457325) (lf 3457325))) (node (node (lf 1286298) (lf 1035913683719208988) (lf 1286298) (lf 1286298)) (node (lf 12953567408) (lf 1116998268758130752) (lf 12953567408) (lf 12953567408)) (node (lf 1099008066820260036) (lf 137999850209318) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359079) (lf 104457765650452) (lf 3359079) (lf 3359079))) (node (node (lf 126455045701766) (lf 954862082686631988) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745223) (lf 1035944469642133588) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 5682227753418909384712) (lf 131407076245678) (lf 131407076245678)) (node (lf 963869285632622644) (lf 792716004769005590) (lf 963869285632622644) (lf 963869285632622644)))))) (node (node (node (node (node (lf 548883) (lf 1116991672963498036) (lf 8191210135125922136086) (lf 548883)) (node (lf 2617548809) (lf 98963160481844) (lf 2617548809) (lf 2617548809)) (node (lf 57729259970569) (lf 116556689129556) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 7010393326728413020168) (lf 974947) (lf 974947))) (node (node (lf 24740152582149) (lf 116557293273172) (lf 7010528451209908797478) (lf 24740152582149)) (node (lf 3288719399) (lf 1116994970222805046) (lf 3288719399) (lf 3288719399)) (node (lf 13758963857) (lf 1130500272620437512) (lf 13758963857) (lf 13758963857)) (node (lf 991297) (lf 7010510420318724866056) (lf 991297) (lf 991297))) (node (node (lf 3691241495) (lf 9150395794262824747036) (lf 1071975465952804952) (lf 3691241495)) (node (lf 1515577) (lf 864793391492759610) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 1103500666028621846) (lf 14564384981) (lf 14564384981)) (node (lf 3391797) (lf 6125012663782550487052) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1116978477548830748) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 954873079279550536) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130511270018580522) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 747687700647411732) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 9060614198) (lf 84669374922778) (lf 1597587)) (node (lf 7046897673) (lf 900818889976905780) (lf 7046897673) (lf 7046897673)) (node (lf 58829979639883) (lf 1035945570495938646) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 74773770174472) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980976582794) (lf 1035953267949748324) (lf 855775195645329446) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 963882476215304246) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 137998104690700) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 792708308187611144) (lf 3195149) (lf 3195149))) (node (node (lf 5973155863) (lf 8043618171436002656284) (lf 5973155863) (lf 5973155863)) (node (lf 136902151184565) (lf 9150548933142830039098) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558295504352788506) (lf 1130525562596212762) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 1116987273641377836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 1035937872572366920) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 138000521297968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 91266444738580) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 102263910547514) (lf 855780690384781344) (lf 13221798021)) (node (lf 102816082649251) (lf 8486466143189543338036) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 1117012562812010586) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800663) (lf 8781325793804024987656) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 7517061131) (lf 882802290967740464) (lf 1433759)) (node (lf 97318457409680) (lf 117655261069366) (lf 97318457409680) (lf 97318457409680)) (node (lf 134154915848388) (lf 137998775795732) (lf 134154915848388) (lf 134154915848388)) (node (lf 3244315) (lf 8781532959386884407304) (lf 3244315) (lf 3244315))) (node (node (lf 32437539397651) (lf 9150485866255372320796) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126002723126591642) (lf 1116994970625966138) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070879) (lf 16442523680) (lf 14967070879) (lf 14967070879)) (node (lf 3490125) (lf 909804097522712588) (lf 3490125) (lf 3490125))) (node (node (lf 15235113123) (lf 7896161321232462676012) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 963882477960216652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258185) (lf 1130512371275055172) (lf 7047258185) (lf 7047258185)) (node (lf 900805696709787676) (lf 108858631045140) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 79174032212100) (lf 109960223391816) (lf 7010510435711887654948) (lf 79174032212100)) (node (lf 97318390292621) (lf 98963563561012) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8456634474) (lf 7449731143) (lf 7449731143)) (node (lf 136905573990584) (lf 882780298318970888) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1450129) (lf 6641602571436743295004) (lf 7969885257028256448574) (lf 1450129)) (node (lf 1387137825643986964) (lf 7517061174) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 16442523668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408169) (lf 738667307118788620) (lf 3408169) (lf 3408169))) (node (node (lf 8043492070650799079562) (lf 963856090620674076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935583390) (lf 963875881829974080) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007331) (lf 1130534359360454692) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 747682203089190932) (lf 3490139) (lf 3490139))) (node (node (lf 1026919682631049378) (lf 1035922479409578028) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127007486173379) (lf 9150548947436481200212) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826572574827) (lf 1130525565817438282) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116987274916986924) (lf 891795194289324054) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1138821) (lf 109960223064118) (lf 7969885235038023893014) (lf 1138821)) (node (lf 7046832167) (lf 7896044232040197341236) (lf 7046832167) (lf 7046832167)) (node (lf 119310502125765) (lf 8412697199984778100822) (lf 119310502125765) (lf 119310502125765)) (node (lf 811059) (lf 693629111150739464) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 1026938369496236043) (lf 7010555472807673069606) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 954868679756480566) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7969741112153366380552) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 954848888547098652) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 900822188511789114) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 137998776467478) (lf 16711885015) (lf 16711885015)) (node (lf 3522869) (lf 7305604284502109274124) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 7084360466799689891884) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 963880278534307912) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211631) (lf 855774093314916372) (lf 3211631) (lf 3211631)))) (node (node (node (lf 872488965) (lf 864793392365174842) (lf 7305658335394219212826) (lf 872488965)) (node (lf 10920940896786848186376) (lf 918833287546896436) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291233317385855918090) (lf 1117010363386036310) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 6051207670890045292552) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 8781559997477323096102) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1117004865827602486) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1130493675819008012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 8781478916191355863048) (lf 3244303) (lf 3244303))) (node (node (lf 3825377289) (lf 9150422815860589019164) (lf 3825377289) (lf 3825377289)) (node (lf 16644513972) (lf 981886981804605498) (lf 16644513972) (lf 16644513972)) (node (lf 1126021967331868826) (lf 137999715434528) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211591) (lf 6789149493632830849036) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 8043618180232095678508) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 109958679838792) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274597) (lf 1130525564609478712) (lf 7047274597) (lf 7047274597)) (node (lf 3187075) (lf 855785088431357972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 105560632983563) (lf 101162049536032) (lf 319495)) (node (lf 837764100167843978) (lf 963869284760207412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1035953267077333092) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 6493947543058389352456) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 8456585227) (lf 7305766438277950718008) (lf 1187857)) (node (lf 3691421747) (lf 1035947767908483126) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 134701180551188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440925) (lf 891787499989942280) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 7896161312436369653788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 900825486107148352) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099679) (lf 1130496975964553252) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424597) (lf 747680004065902612) (lf 3424597) (lf 3424597))) (node (node (lf 3557138469) (lf 954857687458938924) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172896167501956) (lf 1026932872743518284) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032777) (lf 1130525565414785092) (lf 8121032777) (lf 8121032777)) (node (lf 963856091493089308) (lf 122052770775060) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 109960827576454) (lf 109960223506504) (lf 7969759141945038684196) (lf 109960827576454)) (node (lf 130303739125901) (lf 98964503134260) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827023) (lf 134699301371912) (lf 1827023) (lf 1827023)) (node (lf 2007277) (lf 6125057697579801018376) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 7895981168451274506268) (lf 7969885260326791331908) (lf 10403111059)) (node (lf 134152768102578) (lf 8456634422) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061472918) (lf 134700240994326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244331) (lf 828739301008375820) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 9150566931048665137180) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1026926275271098432) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 1130507971215212582) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3514795) (lf 891797393312530452) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631049348) (lf 1116987273641803820) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 981901274516242516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110620845065368920025317422) (lf 138003205652568) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 837768496066019380) (lf 7010501420816051503126) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1138823) (lf 116557561364534) (lf 1071939182069088278) (lf 1138823)) (node (lf 3288637449) (lf 8043645206227906461748) (lf 3288637449) (lf 3288637449)) (node (lf 13490495625) (lf 9150566962934502342742) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 792708304429285384) (lf 2056437) (lf 2056437))) (node (node (lf 95118293082253) (lf 117657073336406) (lf 7453313359374526644262) (lf 95118293082253)) (node (lf 7449600047) (lf 1035933474257109046) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 7231889363602151653384) (lf 3285391) (lf 3285391))) (node (node (lf 1543675913) (lf 85769020948508) (lf 1543675913) (lf 1543675913)) (node (lf 8120639543) (lf 918836587021303866) (lf 8120639543) (lf 8120639543)) (node (lf 136903762026697) (lf 1130494776270176282) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522871) (lf 8781343810401557757964) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 981894677043822664) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1130504673351368752) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457393) (lf 90166933094420) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 981886982677020730) (lf 882790196339834906) (lf 1409392645)) (node (lf 58827831877675) (lf 8043735278220454035508) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 1035947768177016922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 6789077433839769534472) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 126453166194790) (lf 828755796904312874) (lf 1433745)) (node (lf 62126769446957) (lf 116555346772022) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522515988) (lf 1130507969470382092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227925) (lf 7969849198544423469064) (lf 3227925) (lf 3227925))) (node (node (lf 5973155873) (lf 864776897476165660) (lf 5973155873) (lf 5973155873)) (node (lf 34638576050203) (lf 1035930175990972474) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 134702522892320) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 747674510937079820) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 8043645201829859950636) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 109959619412040) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 1130512370872401982) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539327) (lf 891817184522125332) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 105562176995392) (lf 891820483057057824) (lf 1368199)) (node (lf 26941055131661) (lf 981883682330198068) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480269) (lf 125352782200932) (lf 15906480269) (lf 15906480269)) (node (lf 2039929) (lf 7969687068957837836296) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 136348770959472) (lf 891813888269008952) (lf 2214731785)) (node (lf 12148170915) (lf 119855223881782) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 138000520839188) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178785) (lf 8191327221019652587528) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 954848890426392604) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705583) (lf 9150503900445091135552) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 1130504672546062372) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 855766396733407252) (lf 3359063) (lf 3359063))) (node (node (lf 99517413499043) (lf 9150548925446248644652) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 112158642618444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545428901930) (lf 1103500669249847366) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85769020735495) (lf 7010456384819777716246) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 221195) (lf 112157702848523) (lf 828752498369429540) (lf 221195)) (node (lf 130303739076749) (lf 918836583665713206) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 8523735103) (lf 7010501413119470108680) (lf 8523735103) (lf 8523735103))) (node (node (lf 14161240211) (lf 774704905331245084) (lf 999906876395864132) (lf 14161240211)) (node (lf 34638441930775) (lf 7822284280641524072506) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1130496975025029142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375405) (lf 909804095509004300) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 9150611967044938924060) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1035933475868033088) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681061) (lf 1130522264866586662) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457381) (lf 91262015504404) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952352403462) (lf 1116987274044571692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1026937270790029396) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902830) (lf 138004682096744) (lf 16040902830) (lf 16040902830)) (node (lf 954862086377865268) (lf 7969741119849947774998) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 1204363) (lf 126452897726518) (lf 855768595756744730) (lf 1204363)) (node (lf 7046733833) (lf 864790092018352180) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 1026938370301657174) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 891787497707831304) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 1117012563684425818) (lf 7305766428382346068006) (lf 112711552966797)) (node (lf 16040468655) (lf 105561572507702) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 134699302060040) (lf 14698586323) (lf 14698586323)) (node (lf 3482023) (lf 765686710423339016) (lf 3482023) (lf 3482023))) (node (node (lf 3825475607) (lf 7084387479601361141788) (lf 3825475607) (lf 3825475607)) (node (lf 8120639541) (lf 954865384040333370) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1130507970409906202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 882782497342226444) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 963864884029079596) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1130514568956166192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424627) (lf 855775192826560532) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 102263910383674) (lf 792724797103849504) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 9150539922645040398388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 7453160220494521352200) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 1117019160754192486) (lf 7010591507102250238000) (lf 1695883)) (node (lf 106114751783085) (lf 981902372551442486) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 1130525561656688652) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408153) (lf 7305793433487435923464) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028833030733832) (lf 7896107269240841109532) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015911211163) (lf 1116994970223198266) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357382309134366) (lf 138001997414432) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3342667) (lf 792710507210866700) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 900814490990870572) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 9150539935839179931724) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454227529) (lf 138001460822078) (lf 62129454227529) (lf 62129454227529)) (node (lf 85765531074571) (lf 107759119400980) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 4899020805) (lf 981894679258415176) (lf 118754235842592) (lf 4899020805)) (node (lf 1351106279510458380) (lf 1026919679543509044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1117019159479058534) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 747672307484590088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 136347898544135) (lf 1071957873766760504) (lf 11879456909)) (node (lf 1482805) (lf 125352782102582) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 138001997414420) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 1071931485487693832) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 8412679153700431380508) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 954868681635692608) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 1130514568150859812) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 972859988789870612) (lf 3490135) (lf 3490135))) (node (node (lf 125906229502117) (lf 981879285223211052) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497987) (lf 8043744303011894837332) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906480301) (lf 138001997692998) (lf 15906480301) (lf 15906480301)) (node (lf 963864884028997643) (lf 792716001010778134) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 1269899) (lf 963886877818667092) (lf 882795693897973796) (lf 1269899)) (node (lf 1062944631225090188) (lf 1026922976333217846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214409) (lf 1130493675550572552) (lf 13893214409) (lf 13893214409)) (node (lf 1040505) (lf 8781388844198808289288) (lf 1040505) (lf 1040505))) (node (node (lf 5704687637) (lf 8043591149838238384156) (lf 972886378143219782) (lf 5704687637)) (node (lf 65425170161703) (lf 8486367067296275890234) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 1130507970141470742) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506477) (lf 1071933684510261260) (lf 3506477) (lf 3506477))) (node (node (lf 10537353356) (lf 9150620974244193681436) (lf 10537353356) (lf 10537353356)) (node (lf 12953518256) (lf 105561572900928) (lf 12953518256) (lf 12953518256)) (node (lf 1099008066820260004) (lf 1130534359494672422) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408231) (lf 107756703186964) (lf 3408231) (lf 3408231))) (node (node (lf 126455515504774) (lf 963869282075590708) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166964745) (lf 1035944470044786772) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 630578716770140168) (lf 131407076245678) (lf 131407076245678)) (node (lf 981883684142137396) (lf 7010591492808599076886) (lf 981883684142137396) (lf 981883684142137396)))))))
set_option maxRecDepth 524288 in
private def p31088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae0c38173015e02448f4c6ab0f5e1a928f3c07d007a02828f2c66b1676179c59b51e380aa01a48f0c03d0301466e235919aa3bf118c2338dd48d3b1cdc057869d0d691a4e34991dd8d5e02ba8edc7a50e61476602780511ae5475e0d78250a3ab36748e9c58f070e0f728cdc07d0cd2466a8e8c387099a0f728cec6692339473e8b782a3004a09428cec4e50aa1463e334846308ce27b66cf91391b3927a603f918e93b727a44f685eb13e923c689c8dda857b0af4057468f80ce00fc668400386d2000c347470388d60332347d1b903de0a9c02b866b0cd2460c1b681f9017603240c281a5033a004c01481af037205fc21e87030d1e34d468d8cb51aa636046d18d9f02e6147c12c88f08d1f01348ce89db0d1e095412b8cae93b701344ed8d5ea33b05fc3348cb31a9e34646998d8b1b1e096c0b9851f11e11c0e0d080bb03de467467b4003854e015c8bd80028d371ae43d286ae857b1acc15e869b0e0547362e88d04a39701dc03c8d18a38f00f402b80668007000c8d9c2a7231b015c0fc40038cda0a9c03e8db304f60da43348013004a00a48d191c9016a03240c281a5014a028421e843f02de000c0d0918c800700948d181af002619b41538db304f6015c03c8291238e013400189db1a36368c6cf80ed08d2147c2e8842f23660542364c7910d91276e10b82550d1e019c64b468f852201e433484630ba2276c11f86ed0d1e1ab405780db1a26147c6a240039aa634546978d611abe03b406d8002a3930a9c8d551c78cda0a9c6d9827b0cd60db48cec025234600a433480c9034a068421e8cf919e633b46828d0b04aa174428f89daa31b33dc6998d811a32363c6c580db051601dc076800388d2147c0014db38cd6471a1b4c66d0cd646341b4807d233a47041538db304f6471e0df8250a38b00f40354db3a33a47048e18db300ae359c1b491830436465465151c38cd60ddc1b251c1a33a359c1b491831afe081c651803d225946fe06380c122f546a6153836ca33b352c8d480c3233a328c1b48043237b460c03351a986d2010c8c191a9225a328a1b4cd4b06d2068468891b1822a33aa1b4d18d2372352c14e866b06d20ddc8d851bb8f621b128dcc66d0cd609f41408081054646d28dbc281236b06ec12846978f621ab2001c1510d8a1b2434786970d5a1cf40578003085546ce36487910e7946368c68d4b236336cc0958ceaa35f19ac33491ad80fe05a28d3c66b06ca465e1b6829d06fd46368c680530186328c8d48d4aa31b19ac8cb918d1b520ddc1b480b5058546360f78d93231a09546b382571986465c6a591a7194646a68d581a1235146ae335836ca353047468851a78086469606e8066a34706748b75197a31a07bc6c980b7053a36a412a82571ace330c0218d4b232e46760948ceaa32f019c65146e18d761e44370518d8cd646348c2836d016e468a8c6d18d232e46728d1c2a7053a35fc6d4820d0406328c6b391a1807e019a8c6c6690c52187c0d281a1033a37cc688918d1bd644e46f084f1099a27428cfc7b50f35467633486290c3e06940d0819d1be63444695851f1bd644e46f084f1099a27620f7c66b010207ba8cdc44d087144ce0419132a3331a6c37151978cd218a430f80bb019206940d0819d1be634ac6a585390a3e462c6f59139087213c4477844d02fd465601e80668f0b1ecc3c251938cd6464614e836ca31f19ac334918e83df0a8c12641e783ce004c0f74419883201b28c7c0ef02d946366958d4b231619a428f817d11e1462e0b88ceaa31319a42328461230f378489c8deaa30b19ac06080c306d9460e3359181816a45fe05b836ca2fb015c153917b837207e23cbc1a1021901b6029806c8d3f1a7c3cb51798cda189c30b803f0082160a8bbc015005207928bac041082d45ce06e806aa2e327dc34089f2a2df19ac334916d80fe05b238bc68513e90d9e313861f0b3d0d961b380c706c91a8e3518716a2c7458c38c516b8382070c3195169821207d47fb51678c6a145c3305165829605e2383c7b30e0d133e32583d5099d1c463da8710a2c71ed43825161892612da8afc10906051e7e3cf8612a2bb1b3c3a7c7ab0e9d1b0631a86628d431a84360515b80ca13ec72051598e961d863da8760a2af18d433051558e961d5e3da8756a2a703ec17151518cd60d0c1a282db0495453e171914d8d9e1c263d58708a297071c152824a813302640bf5149821213428a3c6270c3219c28a2c2a1049513d627a9143892212d28a0c011004e0f1a0dec1bd03760d1a89fc343068e44f604081bb0546092a271c4e509c603e289dc05301c6019a88fc393223d44e60418473072610f21a3c66b068d1cce39987910d7544de16a82ec89d31954274805908e60fb289ac05908e60faa899c475087944c602c86610ca2194c1f9512f88fa0332896c05300cd1da63d78768a25719ac5a346678a32199a894c6350ccd449e3358b40a24b014c891c0e300d5448614f85fca23f020c239843489df13bc31184e8a23b325c28f8c9ca233020c1c69118a237014c236841307d9105e02980e5082e01a288cc44908d610d288bc46d08260faa88ac1e303b600aa30dc6290c3619c23b9c7b30ee5444e2ef8670a2231094293510f8906122c066510d81ee059a885c62d0c46168c2ce82a903f1442625084a3005508060df82a10401) (ReplayFast.packedGroup 6 0x284218ac1ef24c219ac893810724a20c5492b47218cd62c6c4f481ef198e20f4083925124ae0d2c30b862b19ea03fc50882f105ee0df20f7c1070cd6449c9289257069607bc1bd8315864e2cfa17bc29b22f507be3358a83020e0bf417b925124ae0d2c0f7866b15060424592883d19a6336c197837d199a0a6c090811d03f2338c63880130a22448a0f7c66b14222a0c0848b250c2e18a407f8b1b0986142c197837a820f49ac0f7866b062a2844541831306ca1c840ce836d054e0a740838a4914aa365c1018d56820f19ac0f78a83062a28441b2883d020e1c863358cc902fa03ec49543158c2e18ac177926b0c2e18ac178866b03de2a0c41e872106c907be335926f062a208c54c926b23061edc1bb8a1d13d206748d1836d00220aac0339263248631ec0c4811503de385a50eca9906ee344c53082a70556287438c4a61a30619a45688aeb1046187c3358629247a0db467681a51a4e14e456284eb0a1a01bc92747b7862a185c31587b705de281a3dbc31b24c2497c69c43158cd649b418a87b714920dea52ac3131ad929268c2837f234e0a740ce81a11a3a33b417c917b1a2d287668d820d18ee33540f747d7855e0df23dbd26b062a4614390c10723791c663eb8d6a862b185c31582f1062919f668a8d1b043234a2331c62b0c2e0bc218ad26f0c2e189c336866b06260c541b28a1d1ab2074c2bf8b6e862b0c5432482d30c2e189c336867f0cfa0cec38c871d0f6a1eac382871505c20c040e982090406198c2bf8c508cc7185c30f86631b7e0ddc6d3467d862a19fc534864905a6189c30f833b0e3a1c843d587290e2a1edc1818301020a07c40fa8a4914c219f42f1859e949319a452a861f0c5214dc29c926914910c56169926f0c2e189c3368b7b1b5a31a418a927314d60cec38c87b50e0a49c2939c8cd0c2e18ac93982f1237a49ac083c9e90cd60ddc0ce91a323060db400882ab00ce498c083924303de321a931ccf124c649d60948c74a37b347c6648d13025231dc01f91bca4e7185c31582ee9b5b0b4c189926f16f6185c315866b06761c643da870524e636b468e819d06da0bbc153829d14d635b46cb820305c149ce30b86270cda0c9c535927185c2072c0e9857f18a549be335836f24db0d94935d26519ba045469d52698a1e13aa933c6b3015d499668f89e919fd498e66389e91991498667e89e91a391d363d9874ca4bf047c08a8cdaa4bb0b44171525b85a20cea92ac2511b0949461b7866b24aa494489352578cd6495a92cc5070985495e5809255a4aa0d341aa8b7aa4ab2bac1a78a98a4a71a24633525186a22a0a927c11d18ed49363428c66a4970b4417052499b72118c6e1524780fe19ac127824d004a031c8b749e9833627a2922c2d306aa0cea921c11d022e3332920cd190ba2349290ac03f2429447688e8c76a47f11c4066521da43a0abc3eb82ab0cd60db406485faa47b19ac0d0836ca47306741b651e781ba479a919d2332472329c0b88caaa47305dc0b98cc8a467333468981751959488e06d8caca43b48c490a8011007e48743cb820319a20454679521580a6487a8fec11518e11e5e02a8796a37348846994d5b855646aa66ac053030a46f4008810d23fa33b40c38cf093b70abc0f7468b815e1a5c37641ef86d21f5c66a804f0516485406d92332472276c03d80af0d561a2c352923d005a00f401f8041237207bc8fd8203195e356c2208092a3f7488c8fd8cb2a47b48cc8dec0532379276e919923513b61f5a904c20f1bd1276e001861f0c4e169c02983690cd20394033800f002a00f401f91b92416276c904923b88d610f291cc6690c52187c22e846908ce48d46ed81a50aa248de2a984eca46b014c072841300dd45ce233846308ba014c90191df197a104c01e9172a4671f5c918c20d041e3282917c11d1a0948b608e8d02a45719a46c591391b11488608e8cf6a42b1f5c9109214a45319a421c9203087e00bc0485227836a163c0fb5209a412357a912c203041a31fa911c25b04ae353a910c053243a487e0728066a43b00fc907c2031a5d335633581a123060db405e80cb054601549078d33021a00440338cd50252320a907c9e9241e344c4f48055021a00440338cc9243704a463b520f93d20154334810d022600440138067087a05f490a920f041a31c290ac20d18f5483e3348171025204b464b8c9b0ba2136c88e896aa39f19a464b913919291f5e1b4828b000619ac90791cf242a01540d0836506da0dbc05e80cb054635a408689e91a2e34c40c392110cd2009c21e8cd302fa35d40b885d10fae486605786ab242f1a2c36b81aca39f19ac039807700f2345c6b4819d239d483e06780d91902014c9075215800633d46989213822a334a908c66908c6119c6ba91391ae51a6e02680af0d36042a907c0d901aa32048ca8cb0a41b1ed438c520b8b16163c6ef520984a609540f78d8aa40f036406a919b18d94816064836ca40719a404191390872113465d52018b12316a8ffc0db01b231ea8fec189031e344a8fdc255195d2b9e5758ae70bd22b828fccd750b1e3752353c7b10d4d47de8cd8cb0a3eb19a468b8d250b1e44e46914b3f8cfe2cfa8f9ccbb13ce32fa8f8c571233f184c8cf8770a3df19d462051ed81c2010c050519d8f621bb24f5c41300d1279e23c919c93b7279c4f585e713b5)) (q (ReplayFast.packedGroup 6 0x614025866908d2486c1be805f24fa01dc05786af0f4a1cc49368ce31a6235bc6ba8d6b0cf649fa671c0c7041a081c671527f86e2147c5b6527d83f249ea02fd21b03f2017c93dcd17041a346a90dc46924de07e40c280c90176012c334921b020e345c93d91cb1a32490405785d1227210f435791f51a460e041c687a51a421cc4893527b83f249e650e82071a29486e234926f1a9206840c280c7018202ec025866b00ee02bc35786b10f4a1e44398876b00be49b490d8d3b1a8234cc33d851f04a2150401284c90221486e234926f030a012c03b80af0d5e1e94398805f24da1ac43c8876b0d561ebc3528d490342031c05d866b24f619ec93c851f1b1609341338253243632f293dc077018e02ec3358d85049a099c129921b196d49e60c2853ca4ef19ec28f853ca4eb19a46c28d8b0cf6147c61d526d8192031c05d804b0cd219ac20f843d00520e041c682511b0e35a4939922a80bf11a49378185009601dc05786b10f221c8c35787a50e621aac3d786a51a92068406480bb0cd249b489c8439087a10fc1c0838d233649d465c805f197605cc9144cb980ee35c4658803502e6024202fc0770096163c1ec805f07f647ac65c5275809634c469f8d3d24e7163c893526d830a19a4934927324da36e2939c67b066e0dd41ad52698cd219ac9348d3aa4e31744596526f9a92068493581f9018e19a433580d701b203446898d3b1a8a352c69a8cad04ce466c69992699a820cdc2e8851f165935266a49268a4db147c8f7c5d123dd49ae6a481a324d333d410a8d0e9adb19a423184671ad9498e129824ca4c317446c24d49823a35248d8525f834a34ea3cec7b30f3a184a6a4c2151a91365e334866b1b2e0d341a88b2e952719a43358a9316da0d5457d52598192031c2fd5255841a493e10a8da6a4870cdc1ac523d818e02ec33581af036a49526ddc5531b75486e0178173011d484e6c98a1d1acd33362ff8da8862b466c6c541f9862a27a40fc811d199947a614782851b3146f606480c708be118c6ed8df30b37166c2ff51b58ba2379a8d8c11d1a61468614b8d92a2f704746a05179823a352a6b2c217044a359218ac9e91a1e0c541128cf8a24f0fec1ec4dad8b0e07ea18ac9e9062a33d406082f719e6087c68743159b5a0c52891c11d1a8936ce23491889b5b085408e8d489b2f19a43358ad7069e29f26b6cd41227234fa18ac9e90629355e08e8d3a9aa7366417e8cf89a8719ac14e92389a1349445804697801602bc34b868c8de71db43794ce38cd6354c6c080812369336e1be833299ab0a7c2fd4cd199a234aa50ec1bb1439334619b8d92999310f46cf4c53837609f2628c2991ad11cde393873684cf01f4335826704992f5e8f480ae96f71ab40574b6f9b020cdc6cc4b3f810205a250ec66b0102099412741f9822e07e2466ca1d11992c9633f8c5695d70cdc0a74a61866e08f2508c05705ed281e03c823c90472924057478f853209420b4c66b02d11c6e3d9871a8d3327a49218315998e07e60948cf083df1a045bd4169837e0a8412841078c2e18ac083834b24a2495c0f788230f1e0df40b48cc902fa07e41aa89852466037c07d812914d631dc8d082f083f3041c928925706961e3c1be816902fa245c91980df199207bc503921a82d3041c928925706961e3c1be81ef0cd219ac03f81f9062a1a640cf81690306037c5088a07248631c2508c10703de1e3c08a83148d33041c0f7878f062a07e434c811519c91a66575925124ae0d2c33d8a1123610c560fc8aeb13d20c544f48b3e8be71bcc005876d0d3107e64f4807f24a2495c1a5837d1046185c334862b06a60d544678a6116de031c064819f1a162c9467a81ff1b660bdc0fc858719ee0bc46798029035e29ac0e7843d047e341437684610bf61ec42f98d10964b27a45308b6f016a331c1aa807f24a2495c1a5837d0cd219ac5eb816b03062c6c4f4804310462c925ebc0b513d2331c03f801102ae2c6c4c28177195209c40504b6f93d2298459fccc700fe494492b834b06fa208c334866b02d245bc0c1801101be2c960339274963733cc1048d0e95b30a6c0fc4a6185fa484c1aa925124ae0d2c1be837b060e208c30b862b05ee0bc4535882305ee0bf41aa82d3055e319c5308c5303a61704170822914d31c2c374c7990dd1298630b86270cda15fa3c7c10703de208c92892570696185c334862b0cd629841a9835518822344467837d1a2627a467882fd1a620a6c0ff8db305ee07e42c38d3305e234bc0128029035e29ac0e7816b02da27c411f81830192027c376843d0bf62f5c3d88d411a9610842f9c78f0be5281e41186170c5618a4033803f008245e417884c515b2281c55b81d301fe3342530c825020e07bc411925124ae0d2c334866b06fa344c66689e919e2045c63d80e300ce2956008803d030605aa524c7910d61287650e8cf1026a31d250ec125024231ea466cd091a86047464d4823919a0d5441142f581c60df20f7c1ef05ea33b46648a551a4e068c335883d14922c6c50e8112949319ac0be8a4894ab0bd4893810724a2495c1a5867b142234aa524c0fd1255287630b862924b128461be87b7853e1c8623885fa862b031c064819f1a1619ec2fd8d1085eb19ac89386170c520bd42618515167d0bd64f481ef198e19ac541810716361c8417a831501fe) (ReplayFast.packedGroup 6 0x47366cf820d1ae92c4e335808104a2006c5894d3d9b3e362c1a5866d0cd603846a0837d1a5f32f413e8cfd84ae46fa589c66d0cd602041268251019a06ec5894cdf87ae3376264810e999300740664b1381c20a022f9c66b01020a9412880290cd211dc21e424188e2189c30f808102d20a940fcc5a30bfd000606380c903f2090406880011956466c2fd9288870b37cc2668d10862b466c65f42f79b7a32dc28f926e8157363c659851f0629000612080d901ae34d4941824101ae0344656919b1a82000459f8d3324b2352c2e886690cd634ec0558337070a2cb469e842308aa2c4a055c24101ae0344656919b1a82000459f8d3324b2352c2e880d91a6a02ac0fc91cb018234ec93483371a8a068c67880ed0be60bdc69745f3809600cc0d985f30485090600081f90192031c334928f0482348c89c859b25112bae19b81548483090494781f900022cfc8e581850192031c02586690cd633240d281a315d6337466f91cd2272488467e86c50f621ab493580ae99fb05440a980ed066e33fa66fccdd1992068c0d28241251e0324334866b19fa337c8c5913924d748b49248337165e2cb42f69178a31734fc8ef81732405337e67e8cdd018e0324000928f1992069457581a3048207e459f91cb030a012c33480af0d5a1ec436286ed0e76462c66f9139237a03b40aa83371aad46f667f8d051a7333342184cfda442332266ec0c701920004664859b239933269478001167e0324063925919922bac0d08d38999349640008cc9251e46f412081f9167e472c0c2804b015e33748e181a119f9337635887910ed61ab43d8873b0d8a472c0c2866919ba054c0a8800724d60cdc6db8dc3227210c46dc526b8d621e443b5926a99bb0614935918b251634ec0b88cdca51719a4335833719be2cbc5969139236b19ec8da518ba316352a935cd851b1e4a4c6c946b58d6a02ba6d3c3370cd6369a917cd0b0a3e3412672cdf30a3e461a120d28f00020324063866919ca06940d18aeb0482473489c859b245a047494a522d9a22118c68251cd834648b2663cb3f1b12166c6634aeb95d60a3c1488db70b36370a575cb3f1b0a36242cd91a08483090467281a3034a4a3c0fc8001167e472c0c280c9018e012c33480af0d5a1ec436286ed15d644e42cd9221245e053c00280ed04864734688522f99ca48840d28537066e49ac69d522180022cfc9108d3295d7340c6c48db701da2baa120cce503460904945922f252b35b46a5522fa51e03240b9918b08c6480c91751238f4a1a42663d22b08c6364a120cce5034606940008b3f25160904216d1a12529090667281a32516052c0b7928f03f2000459f91cb030a02d405d804b0cd202bc35687b10d8a1bb439d912319be44e46638d4b24be350466685d1085a090421f808d04a6029c6564cc7834605c408e8cc699bf34fc0b88cdea247000459f91b899cb339494e91231a154a7667286690a3e48b489c929ba45e3502916d28f24594a2e000928f0192031c2cd922da45a34fa672c001251e46f459f929703f2472c0c2804b0cd2068494c8337051e02bc67286ad0f621b143769259029e001411e824304a64a2c6ed8df3227246d2945c1f900022cfc8e58185009602bc35887910e464a3c66480b5018e147c8c3867b25160d6a8dec0c9018e19a42fd8db31bb646f49404ce580022cfc947929703424a6414781f92396061402580af0d621e443919259253635140b88ce4a5374a6414783370cd2147c8c3867b06b606a469f913924d1461e3349186a53319a46db8dbd2272147c6dc5297a456147c6c752959b0a0a446e14d3986d20a448dc4cfd9a72047467e52938cf614f2948c43f08714a3e92c800107a2031c06086270c3e4a362ce81fea5170dbc161528980022cfc0fc9287820e490469544318ba210c293bd2771b1d48860008b3f24414a16334867b0a3e25c28d0c28f234136b635787a50e620e04014804b07f636b41ec5283a386068469ccd39024633c26b2d25f1a8933f60998cfc999335946648d99034234d408e8cf89993359406480c71992463c2fd8da8924305cc4904cc980022cfc6b28d8103f2346c19b80c9018e19a43358cc91b3a44e46cf859b1b52369e2e88677168133361478337000e00240aa8429048533260fc8001167e472c6b28d81051e061402580af0d5e1e9439880c9017619a46d38401199a0f641c083871991333606480c70b0e16246665281a272379a910c1a32441477e8ef8de108be37aa93fcdbd034633fa93ec6ab015d49be8cd8db8a4db08946c8526b9b7a068c90dc11d19fd46fe1b88337135546268f482891b09359600091bf1ac9000692c8000a24f19a423084651b72352689c8db6800335240d0800100bf017c14a82971add017e6bf82931b8500069378d49034249ac06380bb0cd6017c6bf8d4b1b8637cc0008d9304a206ec1038d66800307e46958077030a012c8c480af0d5a1ec436280c9017619a419b918b029e054c000851f1bd610e421f91eb19c7466c661405fa4de35240d0926b03f219a402f8d791b7a349c6718d8f066e449c231846711e323c46f3512799c6363c0da81f91a4e01dc0c280c90176012c33480af0d5a1abc3d887a50dda1cc412185d11bce44e421e8ddb07020e342c791271b9d338e06380bb0cd609440dd82071ac1017e9378d490342))) (q (q (ReplayFast.packedGroup 6 0x44e46e78df31bb6119c148804b015e1abc3d287310dbe32e441c526f8536332241ccdf30522376c23380010096189c30f866b1af2169c0da858f03ee20e41ed82fd0992044c685437381560d746c7808302d235e493783729b9f19a489c8ddb07f644646e7526f80020a64664435d81560d7406b8d44a4d7162459b51f79af237cc313861f0cd6376c2d38dc38b1e2cda133c29904cd0d7691080ab1bce0d746de8dc3232735e400191c31b5e04cc6a24dc381561c0e1b984238002464a1aed221015637cc1ae8b3f1b4e363a1aed221015637cc23180770322012c14b80af0d5a1ec43768d7906ba363c2e88337036a090a1aec0ab1af248846f9846300ee06440258297015e0d741b9c20d1b450d7604086ad0f621a3435587af0d4a02ac03b804b0cd60a64133824d04a232fc12981af005e0d6e955808f08460bde0a4800a81574884000837301560d741ad870301a20bdc1538cc900051c0e055922106e60d741ad88450522020c6d9819300ee012c33480af0d561ebc3528dc30006366438182f68d27095c3494dc386e60d7465cc29b1b850d6e0c98077066e47dc14d9283010619a48fb80cb087a0e341c0802905360a3c11891391b66012c336866b015e32e435786b10d6619ec3d287910eda1cc4391879306b6466c13e89b524de17c493582b71b3949be02b858703f949ae02585f107b20adc1fd8d9aa3ef01841478057046219a489c80831b660004025866d0cd602bc35887910e46370c65c867b06b6466c88c846b04fa10e40668b45136a121c15b8d9b161e0fec6ce4cb99b660a3c02580af0d561ebc3528da9010619a4671870384ae11ac349d29125550d760558373244232e41ae869301a20bdc14e92828d2748841b980ab19720d7442280830cd2032c21e838d07020a0c89c8db3032601dc02580af0d5e1e943988703053a4a2c349858f0e311c0e910884500964a646b792731b690d760418669019610f41c683810506187c89c86270b4e36cc0c98077009619ac19b835d015e03449018ce30cf62cec2c791f686bb0a0c30f86270b4e064c33586b10f221c8c381867b06ba2cec0fa91ab9ae646a62c48d7c8e071ac43c887230d5e1e94398861f0c4e169c6d9804b1afe37846e9870307f614e41eb4cb986e6000465c8cc9250532e6055922123522114148866906e644e40418db3032601dc02580af0d561abc3d787a50d4a46ac945919b223211ac21c843d087e0e04937858f197234c28d5cdc306e533260418669199146a6910861f0cd20dcc89c86270b4e02ac3358337235219ec95751a9a53e370e33480830002332623580e7199210f2381c66b167607d41ae40ab800219ac0558703167e46a46c2470381561c0c6e182a3053235bc1068d989b871c0c1b980830cd219ac9564d3d8bce17a48f2814b12f521161b48dc28e0702ac6c291ab0156361414e926a81570dcc04192211b66064c03b804b0cd219b438180cb050610e421e843f005200541c0838d108a2cfc14d92971b0e360401a83fb01b202ac05780850d5609f43d786a50e56024c1d591fb0ad207a2422c373010619a438180cb087a00a4141866b108a0a641278d3d2507466c9414d3d84a6488430f866906e644e431385a71b66064c335929f0cf6466c69e92af96822cec2f28b449a7b01dc02580af0d561ebc35280830cd210e421f814b012a48a46588cb50b1e34f294fcd7f1b5b08346d44845a442364c94f80d101551c0e1b98083244236cc0c98077009619a4381884500ae2cfc94b91a1015e44642358d871b5a10f20ffc05703fd1c0e04180010cd6033c06880ab04a2006c3814845a4420d2c02f866906e6020c6d9819300ee012c33580af0d561ebc3528845253e4ab6128802924754aae0178092a53f19ec9108db300ee064c1a5805f009602bc35587af0d4a187c33483732272189c2d380830cd64a5c6b4858f1676052c055846b005e4a440484845810601dc334866b1b2609341288253005206ec21d8d67087e1134019809319850dce28f884506e636e4153829d23990dce28f929f1b16211414192211bd636cc0c9807700960cdc33d92ab0536367c06c80af0d621e44391837306b54aae910851f1bd64a7c6c588450506030c6d9819300ee000402592a700c202ba953c51f1aea19ec19b81930d621e44391876b06ba0bf4917853f0992044a94fd2211b6601dc0c988450506012c28f82991b3e036405e81691aea37ac1518db90cf634f42c58de89a7b02bc359876d0f26180c2f84845a442147c6f580010cd64a7c95392a91b1619ac19b867b108e211406680e71a794a9e910851f1bd64a7c6c582911b66064c03b804b254e02bc06b8d40a54f488428f929f1b16000433592a725530db46dc52a78d621e443918deb0522064c19b867b06b60dbc9528d9f06e23502952c0b905914a8e2c48de8a54337ac313861f0cd64a8294fc51f253d4a862d391f916754a7e335808102d209446ba81bb040e357a94ec4770bf548869108721053e0aa46d1820d1af146ae00091aaa52b3664947c2251b7d488639082a9053e0a0c06580bd0a3e064c03b8669244244e421c919b089210f41c092830bea161c349928b9ae64a261068d9c8d27012c232869324dd4a0e06c80d1196949be025873107b20fec6b8820d1b3549ae6c09269841a35a2910c2a9053e) (ReplayFast.packedGroup 6 0x526313861f1b5900ce05580010cd219b4335803304620cdc41e841f227211d40a489ad19c649bc6ce920325064ad40428257230e17b413e89b499c7020c33480ab08ea10f489c8001003a08c40a0866d0cd6338c6f28d9d2406021412b827d1a7e05fc0b988e899c719a423a9139083e0504313861f0cd6461c2d39203010a462c0bf892d1a7a24c24d6c149015620f4019833708ce338c15b892185524a7215bc0830cd211d421e838d003a000421c833704620d2c336866b1bca466c2a9848504fa0df44908d87161a26b415b8af29b0f0ffc1fd8dcc924305040bf866b1b3632d469a83fb1241338e0418669015611d421e838d087205043358dd3089a338c1fd84851a9605fc49041498cd202ac000883d08ea15442648083087a0e341c08439087e44e4019828f032201dc02580af0d561abc3d787a50d4a1cc46c38dc7006a05246bb926f1b3a480c12b8092829320f40418669015611d421e838d227200041c08551099200cc14780770322012c05786ab0f5e1abc3d287311b0e371c01a86ad0f621a3435281b5001605249144d8780960f5c1ff83fb0aa6373241ec0ab000219a46c3845d0aa2377c41e8dd513ce13649458d048b370aa42cd483d815600cc6c38ddf08ba0cdc2318427107a4a0c955525189b2233241ec66b107e20f4000845d24a237949488d7f05fa2a0a928c34b0cd649441be8b00a56b0d2c3358d9d1a7e0df4956c37116013796313861f053e17fc65785a29bbf117c2a98d41026a37926c3c033015600043348d871bbe369c6ea89e708f234142a884d9251704946f24ddf9b0e02ac8d092ab25160aa42cd92a31b3a08946ef52ab8cd200048d085511bc24a4426c81251be14a8e14d85faa51719a40558001234215442648033051e0cdc6bb835d2522495414f928aa52337844f38d1086bb064403b835ca5174684000866b0bf6378402c89e7195e3444944c2fd1019468623c847d1bc1361e019828f00ee064402580af0d5e1e9439880ab000219a46c38da71b1a1544264917b25460f6a8bdc3ff0aa637926c6c46f0155361e6c68d871bd637be15487209b0f00cc14780770322012c05786af0f4a1cc435687b10dda1b1405580010cd233348bd80cb0552361c2a84d8d9b1a4734019828f00ee064402580af0d5e1e9439886ad0f621bb436280ab000219a4666846f0aa213241eb840107fe154c6f74d8d9b1a0a6c8bd87211bd545ee019828f00ee064402580af0d5e1e9439886ad0f621bb436280ab199a0bda6c6c3d10156189c30f8d8d1bd611f46d6c29f03f13636019828f00ee064402580af0d5e1e9439886ad0f621bb436280ab000219a4666846f05ee154414f8d8789924aac1eb4d7187fe37c217bc001009619a4237855109920f5c1ee83ff0b0e17fc9484033832202ac03b86690cd600cc041913908ea10f401482f7197205a42f9825105324a2c233929e9973020c3348475087a0e3421c841f069605049158d8708ce0fec6c9919b253a1214659817f053e34cc1be81731b020dc449942f78cd2000423a85510992020c21e838d070200a489c834b009619ac17b81690be6094402f8299015e1abc3d28731253e4a2c02583d707ba0fec2c78d7085ef19a423a8083087a0e0420f804b24560bdc39887a50d5e02bc141929d234100ce0558001107236b401991df08c6279c8bd922c806736b414b8191015601dc000804b0cd202bc35787a50e6200cc59f8d8b162636244f3847919ee154426c81251b192c4e59f838708de0bde000804b0cd2154426483d707fe32e2019cdad052e064405592ad00660bdc0558b131aef00043348d7313ce11e467a855109b204946bb4b13800219a458980cb0aa24a244f384d9041a4ace6d0812519f12c4e000928908f22c4a17bc2970322473403b804b015e1abc3d28731000219a41c382f71ad632ec065855109920f5c1ff92b18aa635da65dc0810cd609440dd82171a990bde1c3804b015e1abc3d28731000219a49584033810201dc02580af015600043358299143a099c126825104a6006c0d782f7195e00cc6ea4caf88f20d6e07380cc80671ab43d8868d0d561ebc35280770096357465d803306b50bde03b804b015e1ab43d8868d0d561ebc3528caf0066081c6ba8cb1070e0bda657c6ad0f621a3435587af0d4a01dc0258d5f195e0e1c01782f785ee023a956c29700ee064402580af0d5e1e9439880010cd2362c6b492b31b12279c23c92ad19ed4ace000804b0cd20e1c958c58f07ba1324957c46f0aa136b605588391b2602040b48d7f242636b2956c55101da0bf4264869aa5570ffc948c5531be1484e6c9808102d235fc1039212907311f441c9283855217ea41cc669000211f42a88373232620e491089e709b2373c939cd8d024a33da910c70304823622381c3d108be1c0a8c9c289052635aa41cc00106e6064403b804b015e1abc3d2873110724a2c334847d0aa213240c8807713ce373c6b4835d19ed373e1528b12907319a4000847d0aa213240258839070e0f741eb858707fe17fc1528cb98aa6363241cc3d10e0709046c5437388fa33521aec0ed05fa1a6a055d22101560d741b983151b7a1c0c8c94315862a01dc0c8833710710c560688314907337cc14886692272376c2338083009602bc35587af0d4a20e46d1919b08d61a4c65f48398cd2)) (q (ReplayFast.packedGroup 6 0x51414d8b3f00ae00cc0008d9b0bf635746a4835b1b75357642280e719923574066435b8cd219ac1ad4dbb8cd2364c6c2867b01ce228c0664d9b88de11c45758b091b3635c46664d9b88da36da6b8c6690cd60cdc33d8b2e961311c42368de095d711b46c442f7828a0a6c000866b06da051414d8b3f006601dc000804b1b36335421680af0d5a1abc3d887a50e761cc46dd8d7115d60c549378b0922f60e1c62882f69ae301dc0258145167e0a6c6cd8cd5085a02bc02b8033000219a43358d7106b70cdc41b835a9b37051459f80770096366c238842d015e371c2378dbc9b8f1ab43d8873b08e2051459f846f0629366e0a2829b167e00cc03b8001009611c421680af0d5a1ec439d8d9b1b7736144228cc918a236e26cdc077009602bc01986690cd647bc6b8c6b10f221dac0199293242535764508db89a930a6c59f805700660004334866b199a1544955926f1a920cdc59688370ba232bc6ea4d499b12139426c9272999b19a43358ddb1b1e37cc89c833724e2379a575c6af0f4a1cc435687b10e761b140a28b3f006601dc000804b0cd20c542a884c924de0f5c584800715d50c5601980771be6363c18a8de718a30e1c2184b138322366a584c6af0f4a1cc459f8b131b1507e60c881931b790516000866b232200cc334814503f2117466a924906e635220fcc145006600040fc8dbd1a7611bc66a83731b6e279c90d41f9828a039c01980010cd2064c0fc8cd5108a0dcc6db8059227236e445080cd05323572450c6690102498444d4373908a35bc33486270c3e0f442c785a723ad07e60a28d6f00ee012c235846d08e236e46db805f108a0e1c2c780af0d5e1e9439883d9080236fa0a2c033000219a40a281f906e622844d6913913ce48b4955921105fa2b5c2f68ad0935b19a422e80330282477c0418439233644642a9848502fe371c8c58dd9080a2502450c66908ba000401981410cd60f4423391df010610e466491190aa6121414c8d8719a22c220fcc66903f236cc6f9846708c64a046dd41f988ba33520a2c8a108de064403b804b00020dcc02f80af0d5e1e9439881451ba607e20a2c66900021544264804b2556154c6b88144914300cc00086690cd626b466a8ccd1af235fc33d80e7165e228445180cd066e3142666c19100ee012c4d68cd500be02bc35887910ed600cc334866b252a0f4489c8ccd253a0cdc59691b5165d4a7602c8001253a363c951c0e723994a760c880332525461e0b99284999b064403b804b015e1ab43d8873b0dda1b1401986690cd6484c8c380e7066e06d4666842b106e054c11e843f011a05bc12980a719854a5601986690c4e187c2d38dbb252a163c8ebcc371876179c61c49ad88e2017c8eb846d1359475e01986690c4e187c1e885a723ae35e46bf91a98cf646a461d51d7832201dc02580af0d5e1e9436f80cb017e00cc334866b252a163c5958c3b066e0d5433d8d8f23ae07da94ac0330cd219ac6f9921323df0cdc8f2c679165d473604082990199379604184389b7719a4313861f1bb637842d3867b187631042f28c449b1b037c0664d5da3de36122a0c67b0a8126b601986690cd6376c6b98de10cf62cbc19b8d89143a081c6ae48cd9ad2099c658428b9afe16346fb414587a20f5c1ed8381070e4a2c8fc8dea815732dc1338d84806700040558033028a033c06b80d901a234ec69a8cad053a01f42378de4828b0514055800103f3016c2a981f913ce23320fccd3f026a37620a2c0ab006605140fc828b000636ec09a8d3a851700040198d5b252907e60a28d8d006602ac03b804b03f221142338dd305161cc43d286af015e061c69a820d1a6107e60558d8d006607e41ff8dbb11d70aac2fd41f99b1a0f440a281f9135a117c3348033028219b441e80bd05560a946cc8db91b0a466c21c8cb704fa05fc69d848502e6095c475483d87a220f20fcc6270c3e0a0c0fc49ad87a202ac6c680330c4e187c4d683ff1b760aac0fc49ad828a0f440558669000236342a884c900ee012c4d680af0d5e1e9439883d707020e1c94591cc935b00cc0c3883d055634ea41ec6270c3e07e20a2c3d10cd202ac0008d8d0aa200cc03b804b0cd60514937829b254621148ef883d0522366c05789ad2551366e335818706da34ea4d6c3870536015c264800100961abc3d2873107ba161c0fd802101ce338a41ecb3f0cd6366a0a2c3d11b1a00cc05580770002012c0a4884508ce47946e987310f4a1abc0578187028a350469d829d1991051601983d11b1a0524422846700ee00048f2804b0156374c39887a50d5e02bc0a2814d030e1cb43d786a5028219ac20f89ad107a02140178091084a05fc4954dd388ce0f4433480010aa213240258dd307020e1c94591f922f60f6a945c6692453020c21e51e585060a4414a805f1ad202040738de5a30a03326e9c4670cd200042a884c900960f5c1ee83ff0b1e4ac259ecb39168217a459e4b398cd6479459c428b85160a546b54d9b86da3612019c0ab000219ac01980cf01ae03640688d35107a0cdc656807d1b3611bc67192031a8234fc698805913ce37946788d4b1b9b0bf46d6c5d11505366e01980d701a232b403e80d91a6a20f419b80cf00023634671919b1359338e02b829b019926b61e886270c3e19ac0a485a71a82352c69885d11b8520f669982671959) (ReplayFast.packedGroup 6 0x5b217dc9e905f64a6c4f48003020e17448dc42fb93d21b1201ac7b700be1c640018001009619a433583850aa21324349841f010610e421e843f0052009c1c0838d22de34846958d1723ea00d41fd846707ba1cb439787350f5e1ec43b6872b0d1a1b8c1d583a90f1e000c083855b0096472c68c81b5244e002c10a820705fe0bec24a91f08d271edc34c8834870b187c3db862707a2169c02f871900060004025866900660e1420f8083087a009c1c0838d22de34846958d2723ea0fec233867b07b2230c39887a50d5e02bc068919b19550e1630f87b70c4e0f442d3805f0e32000c08380010c52477c46089e9056e13c414c869300f20e142e891f91bce341433d8838870b19a4335807f000205b407489e9000600cc68883851afe0bf434d80d71a95230630f862707a2169c00180011a56345c69388a301ce19ec2c780810532230406642b78cd219ac15b48a380064a1a38cc003020e00040658719167e228c5848aeb0ba233242368dd49147032c06287b7167e2284334866b017e00040b6802503f6189c30f83d10b3922860018107000234ac66492408e33032c0008cc90e3120e62668c268e331edc06580bf000219a4335883513d205b401282510e311a4e30f862707a2169c6c786a50d2520d600181071a56345c93c92408e33000c08391b90d8a174494d47038ba233da362d1791a211a966c9858f1ad11a4e6c98d6919ee19ec17e8ae4885f0a4c6b442f79aae499215bc07f235e05b400c80cd01be060a0a2c9e9237100ce0ca81991a1627a469340079ade211433486270c3e169c6db858f186d00168dd872e800701840a28005000e00cc1b4800304820834908403385ee001e0028145006619a43358007056e09042178337165a2cbc2f6837d1a9610c61b88afa885f001415b8db30cd249244228dbd2272119c4d642b7800a0adc154845d0bf50ade002845d0002016c33482b71976449c6de8db70aa2139492842b7885e001c002845d00660504334845f08ca0adc6de8db91a76020c8cd91190872154c242817f196e361c0b98940856f0014232845f028a00cc19b8431056e377a218c2310cd219b43358de7233609f465f8257135d10be0a28b131b3105a66cb8a92800f00140a280330cd2001c6d9824102d2119c2318315135a0df46b691391b720dc454943158cd223c20b4cd93010205a41068d7e8483463c6d44007800a051400080071b0a0904915841f08c220e46c7424188ca1c0c65c8d8e800f11746e74005828a0904002800700061c62003c2f7000b09040a2803300ee0004025866913da20d459f9189015e1ab43d886c50dda1cec4518cc1062a00144228db7227236e445085d1086210bc0038009087e054411f816f04a6095c65b80e1014d00166cd918913da01dc334866b066e2cb40aa800501d603b411e8257240633ac8de8d710ba233344f38dd4862b330445189ed00ee012c1208145106a2cfc8c480af0d5a1ec439d86ab0f5e1a940198669062a21146288db90106466c2358693196d0c5666088a313da01dc0258241028a20d459f9189015e1abc3d287310d5a1ec439d86c500660004334866b066e2cb45978155000e03ac6638ceb1ae217ac18a83dd09921542663c66b0cd200cc19b8b2f08de0c5433d8cea998320d459f8d8519770514589c0331b2e0df454948a393da01dc0258241028a20d459f9189015e1ab43d886ed0d8a228c94782a900ae00cc03b80010cd219ac19b883702aa001411e825708e2033407082251981228e59f926c906b09046638cbb114600cc5898d7f1aee20d46bc4cbb914609041e88cbb19ba0cdc6634cdd8c3e189c2d38145006619a43358b2d165e2cac2f5929e9977090466380331146187c31383d10b4e27b403b804b00be02bc35787a50e6209043348b131afe35a465d8dd3235235e265dc0cb19752c4e1068240914727b41208145162647a44514cc7841a35ba589c47104820514589926893db06440c38d3a914700cc03b804b0cd219ac05786ad0f621b14376820d1ade0cdc41b815502a600140b7823d04a6095c12a8cb123da3532120c1450482228c001924f1ad5228e12082f78002356a120c145006601dc0258d99032209046d48297015e1ab43d886c50dda1cec17b8d9d13da228c59f8d391b01228e2368d991b5200cc6638da3106b19ec3348c410c4e187c62285e50b3e30ea17bc1451b32064403b804b048236a414b80af0d5e1e9439886ad0f621cec01988a3167e360441a82f707fe0c542a98da0914736a4451846f1ba509062389283028a11c46cc8191006601dc000804b0cd219ac8c980af0d5a1ec436282411b3a373c6638b6f23ca368a120c1451b320644019807707a209045b7815501d6335a4f6c66913d91c661068718998f0004334855109ca13649594b138002373a451c3d10c3e189c2d386691b3235ac6d48da3113719ec2c78c3a906b01dc025814523d202bc35787a50e621ab43d886c5046200cc00086690cd62dbc41a815501d2001c07683d719ba33e21adc669188a30f42f58c3885ef36646b88da8828b00cc0008669028a015c59f829b05ee11741ad8cc70bf62c4c42280e7019a228c2f6889a962736cc01980010cd219ac6668337135a20dc657435b88ba0a6c1e88cc919aa477a17bc14505360004589814505360004335836d05ee)))) (q (q (q (ReplayFast.packedGroup 6 0x169c33481a31bce19ec9508c3b066e052c6c5898104ce05fa049c0030192052430f86270b4e476403b80c7017619ac04982fb02da08c450e8267049a09440bf8253035e0a2c18a8d7319ea34c44668d4d070e03b40b9803901a6002c06c808e862b0bf458d428b851646ac905828b8cd219ac5408acf029624520b6c61f0c4e169c335816d051635cc6b48d7d066e174493542fb8c3e189c2d386690cd635fc6888de105fa37dc2c68a81159e33440a5826702fe245217bcd0505fa2b8457285e715c50a2e17e8315066e33da0b6c66b02da053619b8dac828b0004641833705f5024e00180c90292031c05d866b034605341458093028a363a001c003000210bc64640038cd6000c040829904a2006c21e82f6885310a457385eb0bca2bba21ec0e708da0332217c003010219ac14c809381260942214c669159e2b842128aaa88471a1462242f78cd6000c040829904a2006c17b838181ce0bfe23780cc85ef1edc335800301020a64128814d0127038c049414d8c3e189c2d380010cd232046518c95223a226c64e40d9a2461aa2049c01b0067004c033402d97ae024a001c6270c3e19ac0168003250e06440c781f91b7235bc6c2884519fe279c2e885a71b6e001c2c7814d166d000e06c8d1f032a00cc0018cec81b306440c781f919fe000e4f38002805b472c000866d01b21edc94382f7070201640168c8d1b72211407185d1082601ac01f803d23c248cc13f8d59196e096447a4087800232341e880590cd24a64209806b007a4784018d23312d500b601886690cd60cdc0168d751a0a37ac02781b501da0bf45448a830cf617ac6f381f708f2154437184c90eda1af4085402d80620f4419b82fb01c600b417f82fd1b4e3442016c3370cd219ac405880d14fa2a0c213851f0872174421480ed1afe37cc8d081b50aa213241ae810b0d761ae43c887a50d2a1bc4363800b047a053c016808704a605bc0508cc287030bdc3db92870c3e0004313866b0b4e108c6468db91ade36dc422805301c6163c2e88381000d108e30f87b70c4e169c17b928701b219ac19b84231aea34146f591f905fa2a02211c2f70f6e4a1c19b80d905160bec23780e300a619a430f86290aa213b4286806e870b242c1a8891e862b19ac17e8d031a2210e46e142ff9b4e35fa17dc0010cd6320463a8dcd19450bde3db928701b200c40008669190636146c58d6919ee364c02980e305fa118c0b683d105ee11e42a884c906ba104c69980d3238a32ca17bc6691b1e4a5c33d8ad682db364c313861f1b12169c352867715c9036606c87b7250e0bec17f89e707a20bdc07180310cd20c546dc8d3b253221142e8841323c605b44b58173196d0c564f383d1250e01548e583851b4e35d46a08315009e36cc6b892a7082602bc0b680d319790e1619b89e707a2038c334866b1a96339420991e302da249c1b9c17319850bfe30f86270b4e0bdc07180550cd60bfc6dc8d6f1b6e21141b9858f0ba20e0659b814b12f6478403342ff8c3e189c2d3833705fe35d46ea8deb0b1e2ce217fc3370c3e189c2d386690cd60a2c2a884db05fe174459b920b23550bfe30f86270b4e19a43358d7f1bc237c46fb83fd0b1a2cac59b8b0b084a1214588428b866e19ac14585d1168219ec8fb428b8c3e189c2d38de11be6147c14542fb8f6e0364237846d05f636e46f38deb066e19ec95042fb85f636f46f983370ba247da17dc61f0c4e169c28f8d9b0516001c2e88844851719a433583371ae20a2c59542f7800219a4313861f0cd632046468c9719460cdc2e88b2d223a279c2d38dc3192905166c986270c3e36242d386a524e903666c587b71b26118c6b4804f0002320c0718d1900aa00c48e58d3301b2051405780d3232a32ca0b6c03d01c6015403541459b26118c6b4804f0cd21abc3d28731028a279c2a88d8909920e1c35283dc828b1ac43c8876b1b26118c93b8d8481b3364c313861f15d611bc23686a51b1e169c93a4071808201c2018c031051e0a346b74031885e3612001c47d02910006001803100024722018c69905fe108c001c00300620bda01ac45d08be166c6db4031806a000c01882fb00ae2cfc15b892101b2062c0a289e91a25036633491390106000c000866b01b205b469140d98cd2020c000866b070a05b40018001009619a468d8ced239634ac06c8467015e1abc3d2873108d64a2c1c0838d1a420fec1eb84c9099a154469343858006000402589e91a36472c69580d908ce02bc35787a50e6211ac945802707020e3469083fb19bd0bee01a80310cd2020c000866b05fe05b60b68027247500c60188385167e0bec45144398e0634421d4cd9f1b0217446d44031800600042388031070a015c154859b1a4601fc1d491ae87570bf40854385806a0bfc4f48385006a495217fc00324f500c623880010cd219ac17f807f235e05b400c803105520ea606680d781c2060a018c47105fe27a40a2803501ae20f41528031253505160ca818b19e1035e06b80d91a6900c61c3845f00f6464c4f4804b015e1ab43d8868d028a00c41c2d1b119e900c6334866b00fe00040b680e9009606d40058031041a335a17fc0350006346c00182251a510ade8f491891b0100d600182f70f6e000438c8035167e0a6c15b88a0806b1c6400180010cd219ac01a8693010644e421e8d23004e) (ReplayFast.packedGroup 6 0x2040c88077009e0eac23180af0d561ebc36b8315032201dc06d804f08c602bc35787a50e620004334846f0aa213241ae8c7513ce474c64a43ab809e036c1b88081032201dc0008669194611bc2a884c9062a1b6c36e87a50f221ae435880af08be4a4407683aa862b037401e8053035a05bc21e80a2851714dc8c9819100ee19a40bf818501961544264828b1a62352c6b68cad009e0354057835d0d5e33c43d289e70e62474c69f428b832201dc1b880db062a32c40b987c505150c560c88077009e0a2c0b98cc308c60d740578ca90d5e47cc3d283870b1e1cc41ee428b8cd20a2a17bc00306fa017c17b8039000219a46518c7b223a32741b8867b16d90bde1be817f08620dc418a82f7009e215433d8d78886305fc6a58d4524664a1218ac37105ee118c0a28cbf05f705cc33b893a85ef19a46f98cc30a3e05cc49a41ab86fa464c6b58d35048236a402781451b460c54027819100ee19a465a80d3015e1abc3d28731030a032c2a884c906ba33e44f391d4830b0204336866b236e09320a2d193032201dc334851f0cf62db40d5853d015e29243b5409380060df402f82ad0126051411e8053030a01f406e82fe830b000c02f837d012619b4335827d02fe0bdc218800306fa464c0c242f7a32635a40278292847b00043358ca3190631ec2e883372559024e6c08da71b51017e001805f01020a9433582510376006c00986270c3e024c05a80c90bfe0bdc17d823c85ef006c00980010c4e187c17d8c86812719b404082a50cd6093412881bb0502006c0098093234a08f600092251901024e0008c8701ba48fa02fc00300be35d49048d9e80bf017c06480c70bfe02d406080030c4e187c1be8145034608f4049833705ee00f417dc9eb0b450bde000866b1902321c63d8c7506e20bf4539423d80060df402f80c9018e17fc0a281a302d2161c8c9819100ee19b4335827d02fe0bec19b82f7047a10c66988cfd196108f602781b5047a07dc10782fd1a1d08f60da804f0dc61b7c3b687a50d661bbc121823d084e095c91180ae85ef19ac6b58d351aa60bdc65a42fb9b0235a41078d9080bf000c17d8d8b066e000464b80531b3e0df46a08371085e037401e800708fa01ac313861f0826017a003c6690cd62bec5838001192e014c6f3853915f2001c2aa442f9b16367c336866b1a5d0bee0019193032201dc334866b06fa0bec6b48d6b1a620cdc1b880db105a2c0457d8427015e1aac3d786d7035a05c466942fb80060df423891930cd205142a884c9030a0bec19b842f007210c221ec48500d510c62a980010cd219ac63d8c9b23fe0dc45808afb084a109c57a835d08aa121463a8c9115e6279c1fb8c94885f000c8c9837d030a0c560008039190d0bee000803919050616027819100ee19b4335827d02fe0a4c19b81b505f6061418a8cad04ae03544d8823d084e1a2a18ac315066e0614336866b06e246fc58091fb084a00fc57a8373882e116a18ac0010cd631ec67e8c6c85f70cdc0278077000219a43358c871a6a32d402980e501a605cc474892b124e0964212842723d600dc3474293832201dc3348d81196634cc0b980d506e20a2e0d68937126a1b74213882282931ac4057414580060df403480390cda19ac13e817f028a0cdc0a481850a3e351467e8cbe830b19a43358afb135e0dc412b8cac829319a43358d35196a368c0b9851f124d05163348d81196634cc6c7817306e2147c49a4069800219a43358c83190e31ec88e83370861017e2d185f4807300f402991a4800f143403440038cd6000c05d80c7030a001c68f8d251a2e01ec02782930f6e4a1c6958a1d04ce093412884631a2a32ac12980130072017c01680d31a25017e0008c770882105c69040078006031c05d80010c4e187c3358007028a32343db805f0292361202fc1450f6e4924422805f000635bc91e8db9000232340038185016a03042e8828b034e497c20991c5009e00046468077196e034c05786ad0f621bb4035823f007e09646ac428b816a068c043416d807e44ea0a4c251005205b20a2c145000e000491a8c96828b1edc02f80070006031c05d86270c3e19ac0a48145143a099c128817f005205b403b80010cd2320463a8ca318f631fc636804f05fa118c01c817301a6245c8f584251225051600181490f6e001c05a80c1028a104c8e2866b02fe0a2c19b82fb0ba248cc49542fb8cd635fc6a58cc31a220bf417bc17312150a2e6c98d69196633dc69982fd02e619dc48e416d8b3e446a0a4c7b7000e0f4400180b5018e02ec33581a30156104c8f18149002600f412880d8829302d4060806a81b319a433580d9066e05246668d71124e0dcc6a541498cd6147c6728d45197e17440b9892a81b3364c6598d33230e363a055c0011946447464e8c7b1ae2320c133817f230e31b2049c0b5018200048ca8c82800f01dc0018185019247640a491df00be024c6dc8d6f108a36dc91e83870b1e036467f80ed000e17446c280ab143a356401c800b0d1a1ec4356872f015e47440698d64800f187c6b780c9029221146db858f0c4e169c3358007166e052c0be897a81b335bc0648149108a36dc2c7861f0c4e169c334810524fe34ec28f80070ba23614055826702e605fc4b440938c3e000c06481490c4e169c0498d751bd647e417b80c9029237ac8fc861f0c4e)) (q (ReplayFast.packedGroup 6 0x442087c055021d10f631b857c887318dc2c244318c6e1602217c6370b0510b631c84c6885318e426044278c721312035c05300d50bbe31d82ee85e718ec17942ed8c760bb220bc6350cc90d263358348868b19ac1a243418cd60d021f9c07f2219059e03f816682cb01fc0b2416b80fe05aa1f8c6690a690fbe02c83ee87d701641f843ab80b20faa003c41f000d000600091ce875319448ab43758c7644da1b9c39322690d9e01f91248403015c100435d8002328a1adc00119390c560008c9a85ff000464b42fb8002325217bc00119210af60008c8a855b000464342938002320a145c001190109ae0008c7e84cf000463d4241800231d211ec00118e107e60008c6c8357000463b414f800232320a6c0011941051603b80eb02e2053a06cc70b015f1e6437e40ab8bb619c2034c5df04f5019e28886530cc1017e02c83f280631db439240078006350c001829d0cd60db4064803104ce05fc2fd836906ce001c0558106800f000c14e866b06da03242fd836706d219a402f8003053a19ac1b680c9006217ec1b480bb00d2004c1338a1d034a06848e18001223a001c1b38429015e345c67682f91a3900c6033803101b2000c8e1829d0cd60db40d0866915a2051401e81a5230a460c035841b0aa905160008c7519160be464040d980ce041c001829d0cd60db40d081a5238648bc28f8d45023e36ba018c067020e000c14e91c30cd205fc01880030cd60db40d281a1245e147c6bc8daf01b20be448b40678006470c14e866b06da032403385d10bf6470206ccd4502e632fa057c51f1af236bc1028d60815719a405580af0296261469e8982815f19ac59e40ab98820d6c2f48c36810f1c9c39f405f86b6179c02f40679ad2360c1098d90806b24d43418970800f19b41b940038006021c01a805300ce469405a8006810f27a40008c7523fa31ea034c66b0f1d00d603f86690cd62952003c183235d000e0038003000231dc90a867c8007001c0018b3f0f6e4a1a003c003167e472c02b80010cda021c0348c8d1b7236646c28007108a1744072803500d600fc01e91e104f647ec91988f4806b21146cc8001191a189c30f84131b7e16746db86012401001e6cc8d3b01b6061c0008c8d167e0adc1548007006a36dc0288387015e1abc3d2873108e217fc2c38dbf07b20fe48ba8db480d3021c1be8003167e00040348c971a8210bc01e814c80d3000c043837d00d202ac0a2833701b2053602b921e828b03941be8b3f056e015c6c08d931a660dc40a28413238a34cc0bf82fb1965051659f8d811a660dc406d84630322472c6c48051015e1aac3d786d7028a01f418a414580a205fc14940ab8006021c1be806903222cfc15b91cb00ae0aa4003847101ca17fc2c380ab066e487c06cc6690cda19ac01e91e1008248cc22d89271256109449140ab9b0234cc9108d891b22036c0288387015e1abc3d2873107b208641fa814d1a9d01a659f8001190e01a411e82a908fa17ea043c003167e015c00086170c4e187c336829b010e1edc0558c8d1b72361442285d101b236dc2ce8dbf03f6162400981b9082e35642bf8db50ada3122055c7b7010e000c14d8b3f00ae000430b86270c3e19b433580ab192e362c6f5833701b237542ce8de903f6162400981b9082e357c2bf8dc90ada2cc2055c003010e1edc055829b00ae189c30f928d01b3038c209806b001e0054657854b222d02ae59f80011946369c641403381c6015c0198ad8810f000c59f91cb00ae000433481f9015632346dc8d851a7636f407184610a3e1edc422842d0ba222640438db718a21cec3d886ad015e034c8ca8cb6815702ac6f387b71bd619ec0018b3f1b1635040008c970cda05140b68cbd02fe09fc6af817304b223e2055c0030f6e02ac071829b167e015c313861f028a05fc06c83d10b3a00cc0fd414581c6471a003c47b0b35000e0038d170006346c1078d28800f001c00181451add05a6029814d807e01aa0a2cd99041e36fa049c7910ed614f202fc5e51875001e02f80032326064403b866b06fa001c05d80c7012635d46cf8deb1a82013c1b880db0356379c0d18d0524ae0bf45398a9f066e17b42f38d8b24c60af2049c007018e02ec001837d00be19ac04981a3028a09340c2826b029a34c49078d34829b094c0b49193032201dc0a6837101b6495c2138241051633d4026860305790a2e92b804f057a179c1018a9f05fa33ca120cd7f0406359a0a6cd6b1b52354c1ba83aa828b0df48c9866b028a09046988d331a9633c417e814c848305a40c8807706e2036c92b84270872013405786b10f221c8c12085d1086235a2120c1911afe364c17e9242828b19ac1d48b6f1a11024e001837d00be0bdc6b58d35048236a46d1804f0289001e001837d00be464c0c880770002024c64b8d751b3e37ac6a0804f06e2036c00380810516021418a86dd0f221ac48b980ae8517367c6a080db00ee32f40bf8173127624dc2f69218835735046f5819100ee19a43358db30cf602bc5b68b070d56052c90b40079b3e35041b88001192e014c1be82ad1b1610bc19b807d007a037417f80068127000c1be805f012606ac17b828b06ba000401c8c7a88630bf41d5c677153d0d760409193032201dc000837101b60d746bf8c8124220c5436e87910d6202bc02691d913ce33d21aec0db06e2) (ReplayFast.packedGroup 6 0x383417e836d1c352cf6169811d026a2cc41818609096d2ce67bb8e111e960bf41068f7d06ee3de244bc00f064e02c489683070ea6225c3f782cf05c61c34348808300fa01fc597810910661ddc41b8493166f12dc09081251c21225e44b8ae6965f3d2477081731e952b9e3a98307064e02f4010918d135a0b4c040807f165e0b8c3828ae71662042417e888b02963d9a598cf51066e3d22597c07f0ffe1ff40a581091e912b9e1698711241a0cec0a5888b1163193c8af4897801e0c9c05e80b1225a0c1c3a980bb010601fc57384c5098214dc247836d05a62cb43fe889705c60d543868f571c361a4409284b6912b124427c84b6910b210c3a988b115a21f6c0a5889f1052020c03f8ae7098a130444a8537091e127c4428b2d8c9e042427c80fd09a2455425b4b2b8ab608dc21285d8963712dc589c2e316231aac3aa4b07893e1302458c8b10fb62b4603e807f02fd22c645888cb046e2b42458c82905a61f9c458835511c922c6058807d001e020403f833b0e3a1adc583827d04f217740e588b111ae232c585c55b161317042b84b0786ee3f5c896901f023a39423a9c0bb0ea52c06345871e95a301f4040807f1e1240740bb8f68959f2b445678f7d02ea3c72568cad1203d2bae31d867095cf020c03f84a509812b8636a830295b3194c20b4ad19ed605dc7854acf82e205cc7784aab82ea3c8a549c045014907160e281c70c652a2603c828524cd2a0e2c783da94e701ec23086ac94c3131c88c42218532092a105c20b1d4e0844848420b8446082c1108e90949319fc5244a558b8616f45d44a498d0a31824f4c68513d116c62d885b70b562e8250ec6850cfe2eda4f6c9eb13da1a043418b7c93db31ac3448b8093d71a1433f89e98d0e2dfa4c2c0551309279e252880a9363141c41e49af8ab615ca394c0470e5126b6329850f22ad261602c84ee9303020415180cc92f703d48b6496b808e00aa0cdc19b01de043a47ac47311e924de13a82cb81be0292162c2cb016e0b12495c09f0305249e49385cb0b822972493ca6d0b8a296a395c72b06fd248e2ac8570924317b43b8491f894a131a48bc63522ae187c33849158c5a10f2489c2a306d5242e28a88a291f3146445148f587260fb2478c6690ce10f3e2b181d909b50f161e28015079d23a607080a4919b455c31084da91871aac17048c18a86155245dc8c30d0222ea451c49f0985228616a834691371d343b9856f0c1a12d244cc49f084d21560ef82f0908b0edc216483d893a130a41cc3bd085d20d68b1925c905b179c2eb48238e9e1c72405c161098d1f162b1802a8f6b01dc03d879b09261d8c3a784b68f67158c2b0802a8f63127c24a47af820205ea3d5c6a904c1199633287648f4b0b4419e47a38376092a3d0c07b00f21e7e2ad85d88f37124c293479985460cfc91c4795802207923c9c38b081e0eaa3c8c04501451e3e3c8818f0f1d1e463c88fd7032e40d23c8c195032206647ec478f832606448034733809a1334363873302151e2631d863703d50d66144837124ce00c41ac45f9853e11c42fc4783833603bc0b245298a520fca3c0c0b9016e17ea3bec19b02191dde252854309291dd60b291ad01ee12523b7c2c70edb032c2464597883601ba2cac5950b2e18ca3b5c51d0aa10e5e1cb83950c651d9e23683ec8ebf10441f546eb84ea1baa3adc6bd0ec614823a9c01f02191d1e02a81a101991d160d1810c8e7f1e5c39dc01122591cc6007912c8e5b0d84066472b853a06941c04727834a1c9a394c38f07951c9e155912e8e4b06942a8472385a20ce238cc46d07551c561c583c68e1f00a41e447038c6a19c2380c1bd03c91bf619a83628df302d41b646ef8afa1c12376c46d00bd1bae22b80a48d271a4c2bf439181c21154052438f87220e3c31946e3808609dc22c80a48dbf09dc33846dd85c20c0436ac7110e0913ae01f912c805b01d401644e989d213aa369c07914c11b3603d8c508a8311a42a046c788c24742362c63522611b0e335913e8ccf18d4333423f80f208fa0a8c07702a1055603b815487b301441ec408f80ea023a1ebc05107ad0f7602883dc87b701441ed415380ee054a0fbc04f03ed042e026810a885701ec215409180ea024204ac0750129090e03c824280cf18d403346bd8f561e7a35dc7ab0eb51ae63d587148d6f1eac3ba46b38f661be2358c7b30d99002e3d2800a8d5f1e9435b46ad8f5e49f2355c7290e1d1aa639487008d4b1ca4375469b8e521b5234cc7290d851a563b787668d271dbc3af46918ede1d4a347c76f0e8d1a363b786d28d171e643c4467d8f321e02332c7990e8919863cc87768afb1ed42be46138f6a1e0a2f6c7b50ef9166e39387948b0b1db43c945838f221daa2c0c7a30c2515fe3d086128afb1e6c309400b8d22002a29ac33703220a3c1ac4145830e0512299c05715b114c632891668a5f02048a5452d8102451221ac083086902a603e80a8814b01f405244db8c6e15fa178c63b05e110de04184368877020c21d41fd80ae07f20fdc05703f50946040825084930204124424b8102092a126c0810499093e040824e868719ac1a144c38c72130a263c6690a5d13163348530898319a429944958cd214b21f6c05907d9043602a810c82270154089406f80a601ba051c07d0145028603e80a0814f01f4053411180aa))) (q (q (ReplayFast.packedGroup 6 0xd1c1b6452d837e14b2660c0ef0f2d23ce66088e703a623ca660c1cf03a224022fbc59d0caa043a2fac5f5019617da024c06f00da02e400a83aa805b00b466083f500920fec2008ced00aa014c120867119ea4032676c05519da3402024c05500a600b41208cc118e601243384cf18a3e38fa024c3f519ea343a016c02d022e33c40168cc100a604540244d15892612d2678cd1507ea33d41fa8cf100a6099a68ac1150059344e0bb81711e2534462038dc49983344c6608d109a2700b40948d1180a6016402a8e3d005a04547344d09a2ae33de31184c299a310f4661c62d084d00b66618cf700b2014c0168e6900a60126733805307f239b201dc075050e035435a402d9a12330c67b8cd100b2014c6888d131d7e016402982fb07ea00b47048d150ce100b6029805905f606341fa80d3007619c406280c30166016402980490036123421f85df0896092c7648e9908c20a340168257058e3a9268ac0c50166115c2464d1399ee330c0298e1d07f2389a688c05318dd343e02a80531c760fe47224d09998633dc02c805700a63a2c74483f91d21330e66184071a12016402a9011023a416a661c05919ee342402a8cc29a1310041fd8cf71a120fec67b8401023a4162685c11d2019342602a900c99ef0fd46768053047a33da682ce0d1a0710047b14cff8eaa1aac1744403829a19c21fec3fd08063afa669ccd31c4533f620083ff1f99335e66b90ef081243c266bc40519ad33e61fd840107fe43d267bc67119eb03140598453091933ce76783f71d89337666e8eca99e319c4676c01d001a18e431b83ca99d700ec12b802c99cb001c17f4cdf8c6e02aa661ccc32015337676183f91db1335e20390fe99a3334402980591c3e3f147e384090aa63f0a668ccd108020ffc7e685531f9d33460298e2500a63344669c3fd1c4d334602985531c45333638586e9045532a62af84da8b4b32a474845a18b4a18842d04cc9892a059a663ccc7204605d47904cc782ee05c47874cc3823a415a660c05900aa3f9c08b8f80997f32f47088df902e6383a65eccbd1bfe05d47244cbd82ee05c46fe4cbb83aa15d2655c05500a632aa65cc5dd0ce132de07f84bc996b015c02a81251969224632988908ddf1bbc1704cb380ae01540298cb31c6232d60988f4e9967015c029812502363852657c2cf03a61564491864d233d224602c8055093a13b2440c88103ea204a40cc89103ea2062093ce2d024e398a655c12f195632bc658ce19023e3832657c05500a604ac656c1151c6d32ae02a812f00a638b470881191cc504be0978133023a04a47aa412f825e3dec0918f4a825f045c0978fe09953080c7534ca382c205f2650c70705c532761078e729937397c1078e60992f0854112903e992b03fc92e870d0d222252648cfad1c2e08547cd4c8d96224972645c5dd0871321e2af85a2990744b4009918c857700f415d4419808210621f6c47b07d93206824820d20891ffe05c80b70bfd1bd68b5918c8b37147c0aa410b831e03b408542bb81ba01aa159c0510b1e01ec2e881b5056608fc37a919d0b362dec15d85ee85670ad415987ff0bdd26162868985221d15ae38286ab0afa1eb42b5865c98ff31fc07d80ff12a531fe48080fd147131ee7c98f9509963d3263bc66b0ce11bb6376841c98eb0e9425e87510eaa198435585730c1e0b92638c3a518db156c2b746098c12182c58d4c5186d20aac2fb4c498abe10f25ebc68f0ef12dbe16c82f0968317942ae85d2967b0eb41dd802a9673011405448c3a1aa3abc1fd90d88ae3156c2b888c30ef52cde03e80810bba077c13f4b3181fa2252597c1d10ae92c1e32886c095cf02f456cc0212319242e2878ad891f304fc05e80bb06da0dea2bfc57f11bb1a4425a48858d2215fa09fc13f110a225e342887f8cfe2372419c513085120c62b8881b8cc21c2a408c2cf22a5200e16782e28fff161493347fd9eea05cc77347f78a061972398c0b10e611fce157834b06f91fbe2ad85708fdb0db41be47d3817a02ec04187cf86da000a3e3c0b1017a0b1a09fcad1027d1f0611b85d48f7b1094290413f817a00848c683270ea61fdc09f87bd0f8203ec3f647c1801e0c9c058912d0f811f0e28588168f8305e403f80fb0fde1ffc0a587c10212046c08b87fd0a16395a3e0c07f1faa38ac0fa8065100614c43f947bd801e02f4010918d016244b43e087bd0a2a205c3e7810922b61f1c42285310fa607ac3ea81d303ea3fb209fc7f7064e0c1c3a9808100fe04fc3e087c30f7a0b4c17187050e22145440887cf102f194c8ab481185a62cc20bcc08300fe2c1a09fc13f0fee1d4c03e807f02f2145441e883302122cba0bcc13f0fee242c573413f8fee003c19380b1225a0c1c3a9807d00fe20343f68b2f05a20b8c38686a10d1a205c09f811d0a2a388a09fc179027e052c032881d11f2204240bc4f30242228c0bc814b10391fde0078327016244b4183875300fa01fc3e68831101a1f043f6881705a20b8c3868691165e2cdc44a881b0106124c3bb881c8f9b1f3407e80fb0fed1f363de80ff0f9920c644b8327060e1d4c041808100fe20c43e687f705a60b8c382871115ce1ddc43f8b318c9e04245988302912f003c19380bd00424634058912d060e1d4c05d808100fe225c3e187bd05a60b8c382870d0e221a4459c8b3d1c2a) (ReplayFast.packedGroup 6 0x148624b85209ad70b8438387588d771aec3b147d381f61f4a151c34706860a8c1254d69873e109a6b3c2cf01f60c348a7817a9acb354c4d7483190620ba26b0c6250b45237646e8c6c98e30e9463888dd91ba1de26afc4930922305a39ac5850e69357607f84b69ab70c2c1704d59874e226a67cc6150c321672589c10d09e11e7e118879e94672c4c25e4a3199f21de23f0ca330cfe28c23e2c55d0bd61f821e0c43909b60f043e2485b805a216a6abc2cf05c1354e40d82e89a9f2c4c584413b8eaa1a6409d4d4d8caa0f942734bd7859e0c241704447888e2f5c2b94d4b8a32455a6a4c70905c20c1c3604d45808602a233ac6750ba53506167830f05c134fe185871e9a5707446894d25859e0b9a691c3010daa200a49cc81b05cd210649c86871081346600a80a29a2f010c07080a299f31a4425e493993161a0c49c4cd796ae1a0c5ee4c978282247a640c6550b39300e1c98473086d2ff62498491181d148629c8520974f11ac91443bf877e109a5b5cba70d0619fc5b54ba796da1a1c6234b5f965a1a0433f8c08965b302c3428c0c952703240864a838532094252ac025004e094406592289193031c06488c8944700540f54487890e033246cc62d0b391c8e8b18722919f1a443bc48c984a200a491448c78c5a188427348bb876a3122459c7a90e0e1d3417188ad8c2212da454c55f1121220e4418c02913b039c16448918ca21672441c5e917f921ee2f385eb175121de2f385eb17fd21d601582dd10e712a4319479b892621643cd486999fe12ea42cd1590969210633f893a905b1854338480ba39a0df23f4c7e916c21a045af47e98d061a2460547e58bca30023f1ca410d0228f23f0c3d50b2107be0f7868324a51f765d38bae83df07bc5bc47d98612200a3e9c30f10051f3e1e087a183c210ba3c6c987020230223c5c78b0d0219fc632478ba49a31a23bec77d0d021a14470477d91b219fc46947658eca1a043448a228ecb29bc3418a1e8e9319fc3428a6e8e831b4c399c6810d0a29c238fccff09791bde2df8c708dd706fc15082508da729bc33f8a6c85670a942fd4285850a0aca368cc9719011b360cb87328d8f18bc1a1403b809e00ea2cdccf919ad064e0c9859a8d1f119c54145ab8b562952309c491165917ce14786d28a83117c3664199833215022ebc0510d8d07060e081fc8b4f16a4491455781de1df2294c0e10dd5136603b866900f6349489c8d2300f2346459f8d170be634ac313861f09b1149e334866b02d6009c8d680c92452067400140c58cd6030c060801d0cd2031491487ce88f30b541a044458a1622421ccc19f0a51097e33587d2849b097c402807700f601d403c8445118e149c1268f451e723c441cc87e508f21c7c2ab8841067e3d0c33c88da873301d403c807b1e721bdc2ee826d115a3c9c3d0878b0d1e111c2b68f46849b149c402825f088a1bdc21f85a70fca11e4368871f0aae21041cc87d9049a175c301c46b1bc90e6603b807502f60404441846b1bca10dc24f838d084d093603b80750a5a0e64065847708e6092c1268029038e10ec0b084c71e0e3c5c787862309b10e666f2843700520e64405824e8a4f201412f84450c06038446386130dee10fc03b807b1526029c3f284790e3e1d942ab88410d2a2274293879b091e109c441469582c21312309c6f70cde19b403d807500f2177436f826f115a41b43d0878b0d1e111c2b690bc8c07201412f80e10dee10fc2d380a5002a176623584368baf05842638631068d169e46386f700f601d42ee88ad0c061e822abc07700f21e92222c25f118e201412f844489b3163c2d388ba888b1bdc29b8695087e1f9422285e088f301d403c80af039e0982222c07b00ea01e43c688d5088a1d043a486130d52175c2ec82610bc6155c2ae81cb117619448ab84310b3a11e426c8792888b01ec03a84448f1b19fc46d469580ee01ec03a85dd115a1e843c5868f0d2a111c292839f074e0e8c44e888310d2127c419425f900a097c34088ce8dff1a04344885884bf1bdc12f807b00f21bfc3d0882d0f191eae0dc918c8f1b1fa42ee88b28dff1bdc12f87870d6e1a043f485dd11661bee2ad880884bf01ec03a807904be175c301c6fb0f15097e03a80790dfe180c12f46ff80f601d437f86fb8d1e111237bc07b00f21bdc2ee85db10ea21dc3ee86fb105a21ea37dc07500f21e3435487aa8def1bec03a807910e6177c3f088ad11521bdc3d5c2b504bd1bde03d80790dee184c41688b28df701d403c86fb0fc6231c3f287a103aa1eac3c647e38bbe21da37dc6fb0fc6177c6a088748df701d403c81d504c21bec37b87090c261e8469f860f0ab20b8445d8685060e2c1c4644d3f80f201d40ea82611a7e1bea3f1c7e31a831e842ad87871a7f1adc4044b0981fe2252404c1d31611201640488049a7b14242144d3b885234e6311915690131a044044d35853607fa699c5af03a234c611589230ee61b9a697c025002207aa694c1b903f9349e31785a29a430b541a14d1f81c2029a689c3a7135d2aae6898aab2049192e32586430c8e318a2e4c5bf0b6617246264d1b974e2eb42f28bb2974f17a42f38ba69757172c2da8baa9747038c1644b9f8b9a172c5d145bd8b5216fc2de8baa8b632e8c2d88b9e9a1f06ec0f44d01893e131a2b3c567005533d61c5871899db)) (q (ReplayFast.packedGroup 6 0x299a3cdc0ff18e911463408a4088872edc3418b4e882f058422884c0838f105c4d6878b082e071c4d6880b08862adc443879b0d022f623a1c5e10ce1110e20b81c7135a202c3358c05177e2fc4212889b17160e8c22187430d6e171c636489b8a1a120c2f08de51bc619c2405c54313cd071e20b89ad0f16202c4f681c716be1214550849316a20e9444d89f1175b27cc0ea8a6c901727b43358aeb1b1e1df4244848108ae05fc0ac880b1b852d465dc868117692a864438c46944f2ee43418b5093e3378468a480b86be202c1a044b58652242a243cda71395105e20b89f11542289c25a8c2b18d230fc29c848715d112d655b8bad0f360e9c4ee84b5182d2eb65e68bc9155e14e42434ab7988e1e6c5ee4a27882e05841518013144d2a8620b89f117ce3034550814102c22fc46f385391cad2a86151817f002623a2513c1611b5d27c633589c18bc21c0a42cc1d1132112d624884b50ea219846954417882e21623f8c1590fe121663c589ed10b227044f88681185d27c629c8b5f0d02121c57649c18132221e3408c4290b330cc6068c6b0922226c2428bb8890f12446e984868b23191c3248ac8899f19446a54417882e12140be8141099e164442c8493110e0e9425a874b0ec2148c29c86811851221e5c78c3d154121665f18c39156d16462428c0713e2319c5d98493074a16fc25a87510cc22cba267c41710b205f40a08485110e1a0426784930b22194463883a511ba16b46128c3d15c51d7624085508b23133c249851d0c6a36e40a08bed18e1133e2ad8be51712191c29c84971382194443b8bff0b5a0f5426785910cfa1d724e0cbe5092e2ae428e86351b7205042434887890a363c4438493182618f43288c3711362a9443789c1175a16a46ed8dad144d304e609889b1b9a2a945ca8df39bd6289a443c485171a273c5f4888718162af42df84970c9e376c5208dad864e36b41bd815906be370a6edc55b03aa0b3c6ed4c7197222a8c61ec539090d30e629c8b97892e121a42cc1ef082e1fa424988590ca212145cb8c370d062d3c7248b74986f2edc7248c6090b31fa4249851d0c6a36e40a08d4b172e304c3418b65169e14e41d288590a45304e5db8bed874a171c46e4b978d121a045a9889b874a16fc46e44179ce6026420b863d0ca2121461c8b97182631045f68c3d186e0e942df83d50ab217a444d877f0b2130e67448c390d02306461d8c71173930e660a8c39173212447244c71892216a46384417882e31043408c3c9bbf02e42a844179d12105c5698c151b9a37ac52b44178d0230646f98491064e105c6ef851917393a265f7868117e502660b0834306be0d8404c4e7399461a5634a8e698d061a24622469596da10ce3408b688133363c0b082a30132006c06684330a8a1a5272bc487157539261d285ad11b938265ae868917dd379e249849717cd370e244848101992a4e6e1842685c3379c170493983aa24e44d7447588ea2a4a6ffc32f06f1360632a86330acf15942b3456b8c8a15aa6bac39f1ae9344e1d784269443011c1e4852d805207a20e3cd8f02c21b0c15183470a5a071a41ecd810642288235ec509107915361b582ab054e16820e4c2cf0c921af20e3c161068e071c014834306c2279c252854d0982072404c84368f4f0e9c5188d128ad70b3c187857d0afe15ac3d382e10ada1972377c2cf061e1bba243c64f090d37f658884ba9b5336a438244878212121a6fbc3a7074a2e0a6f9ca5918322b5c6f8cbf31bd70b3c1868d4e9bd3233c6894de7903626ba243c4870a45378646789ae8ccb19942214885910a12ea29dc1490b0614ea6efc5bf074a140446e4521884a14826edc57d0ee21fba6ecc09d03053756167830d01fe0b8a6e9c14102f9373e3298dcd864e1b024ccc1d31331372632386491581371e2ad85d484c307541308dc581b20ba2228c45102fd370e1df83af05b936fe2df82cf061a34ce0ea857093f70c4c4fd46bb83ea34ca2c9c55d0c9a1794268c1f50b25121e35d84d088ff11fc24344af805212ba6dec4bb119e31b2491c5ad12451e7e0ea8d568f3710941d38d150f361d440a0868b0f3e0d1a6ddc38f079136e633582a3068e009401484af038936b616a83271b59181615a860496370b3c2498b1a9b6f0aa437a4db581fe28ca6d9c4910afd14be335852e9b5f23a40bf447588ea37926d6c6c305d936a63b0852293f31d844fc4d5b859e356a6d3c681139d356e0e78d5a9b472cf421e4913868e244c1a14da1877610c26a7c0ff1a9d367e0dc85a29b3b11d421b44f5874213d26cbc55f1b2d364e32a8d929b3706ec1104d998abe10c26cbc3e519010c0e16783029b270f942d149f9892644421e3c01300520f1a191c317064627e26c8d13909cd35be15a825c8fe302ec6b74247805a1fc20e4c01b0392091c0664d8f80fe00841514d81863e0c646c04d8b8c7e19143208ae49b13037c1634d878b9616e45314d8586860d1404082dc957f01fc0408344954f2b145538425157d0b7616d82dd0055360e06580b9058d2a4e89c8de5152613c26c0c30b15392e9e5d3845a8a5f0d04297863290db00b44364d7f871a10da6bec6370cd60b6c2b186329af3145c69d4d77839e0b826bac48f085135ce24e850b085135c62d1859f08f60eaa6b7c0c7034a454245dc5db117535b631b85db18ed) (ReplayFast.packedGroup 6 0xaa40ff4f0f8342044a650c0ff19413c2e2a2846b09290de625a8479239a0de26c8c10110050c3e167830f1a9d07b602381ec97af1b545eb4a07a2663642215c0551b0a03bc01540958b1e162c86b4087870e117c028807b031e1ad45bd8087233a1a9c2158a0702960252761d16b03f90f5e22f838707ad03ae075818702a13afe094811d1ea51ce63a6873885c3074c1704ea9822e04547364ea585a215f2750c05700aa014c7188fdd02523d3a3e7c5df0f9d20e62ed8838879f17741e74be38cd62f8a1acc18b06b13a2616082bf019939ce2ee8c769cc7144c2aa4e57a2ca453492e445b80fa020c22d4cdd8b363372724c6230c4a03e206ec0dd014938d62b083b30879379e09481151c69378e34188529bc3124c25d4a9d87862a725cac49f094645b25c0c43b0005192e5ca8b80873b129c1ce46418c96190253dc1e314f51f062f5855d0f81097611b825c923f150c48f4cad825e398c6568e189bbf48741564ddb8d561eb432e4dcd8766128421348738caa21ca6dfc07f01020d1a349c0830d2536e60d2834284ab095485a8f3d04b241ca12acdb904aa096c79d4db99e52095c837499b86a20d3c4cd46b7855a4874001415f82be1ada6d7c237067136b6020806c9ad706ec127431f8cfe0c7a505c3130636282a699c2d505dd34560ce916c8f2b00943ca4693871a00aa18fc31f0d2531d621d8561071a10ba633cc671f06388c08e8f5e98cf30fc72081291fd130fe08a81171cd530e631384da98570cbc15e423f8ba208fa5f1c029004a19a48b691a301922f369458002977318c43178c74975702d46ef4b9b855617fa5c3cb8713ed0c0e3248302972b2d1c1a68af082b7056c2634a7b95aa0bba111c22314f529d61a78a7497270e2c56a4229839e08a25c7c1cf24952e1e6348237168d2d2e26d8b058c5e0bc257bc33105d92b5616b82d900552a761d98a6a872301141c84a93a1863aec10690a694f72c141aa8a9c82af055c0be4a6b96de0bc416b802a93df18dc26d86270ce1277675690c1041a426a4d7c34f06a229ea181c35106120c0a436cea91f5e04a482547f186420c4c54e47e395ee0d54547422386a20d3c543420b8416089c11182131d05164631f85908a47148c84682151d411d765d58ba90b722ed2396caef069a2d1237bc09702fd1ade25684c68c8319046134523841e08947424323907a0c7c19144b586be1cb2243c5011739007624385010039121e5f484fb1719026624385010131121e5ad84fb1691026627c8b4a803b13e45ca400d801a00740298059079a107200dc099096a006c32b878b09e6155435b87f1090a1204244875d15a2148c2e184ff0fc6216c6e1835f06f61bdc18382cd1a66121a291c4f30aaa1fc4240848915a2148c53586f786fa0d0414c8c3923991ade27985550a0a1fc456884890a460df423c8299058d148e242835f0cfe21bc6e1401b813221b400d89ef0f15006e04c84f30aaa21b43f88537090a1204244875d13ba27bc535880b00362d7c0a08aa109262d4429183a50ec61adc37b8bad135d277604c84f3096a21b4242875d1b9e2d7c56a8681152521b627985550fe2120465185508e87277443641c7838e140427c8b928ad7302427c8c2e896b27b42b58099170e12d42798742970f15ac25a8099090a1c5a00dc3430546006c1a34ad58a022ed2549c5011771283632a859e8ad702642b584850e2e27b404c89ef89e6205a4eec50109f22e3a436cbe309f62e1a38bc7e90a0213e420bcb910d022e520e3cbe709f62e2a04cc66b038e18e433885e1038e19ac31c8671082e1d74283809918ce1d2432b878b0ab619fc211871710da1a14577486d83aa19143778685092e30c2349c3171419105e24f84168133345433581c70c7219c46d685e10eba1454289886d15261d7428a850701321a4c4f78c3f15d231a461581d50c920b3c1868d6b17991a4e289851513ba1a4c56a8681061a2bb256ac30b15e11a4e2ad85150a0e144c5a88ad50b221a045768c2f059e2f3424b869295ab27dc6358af10b7e30124eecc4313ba2b546df8b9a9b5b19ac0e386390ce2319c2f08dad0ebb19ac31c86710aaa114c3f88429093e12743ae4dad8a2a1d02273c4ed0e8a139a6d3c3fb0279363e31f864515dd35ce08e90009a2b34544f6475d8eba155200dc01b1301345633587030bc2071c68a84531ae534560e3866b0e0634542f087438c721d0c2aa816102b21d72695c0b7016a0daa68ac1c70a2a27b23a1c66b0e8531d61ce82dc98e30e2c1f74a938c622b445494c67838e18e43358aeb03062adc2f045ad8b5a317a61ec1830086304e47481828ad718e433586710bc215ac16a82ef0a2a0cc22b5c4530859071e2b581c717e3195c3c54bcd8a722f3246ec7a90cb915ae0e386850cfe2bbc0e3865716be1a1433f866b11ba18c430e82d50ce229bc2f0856b082e124c62248dd838e195c5af86850cfe23746518a6f1826311246ec1c70cae2d7c342867f17e219ac57585e101323114249848511ba2eda61cc01b049530de084900091bb0e942e188dc982f0a741b54c13892615ae2ad856a980b0b3c6994bf193d6071a5f6c49309222d8a5e6c49722911d0e55b817e838f071c30e866b14d61d0a55bc4570ce129ae30e866b0ce2299e22b818293e30ca436049e78c4a455a44dca6b0d02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194405e8081004201fc8c685a30c5e38ac1a3813e9c5702f4010918d1d1601fc72980811d3202ec00f8347021a0d8c71e8eb3066e4a22712ce25017e02f401085ff03f6162e768858b1d15389645f88a70176007c2e3886500ce043c4498e3d02122082710c0811d32020c7648ed10ba2232c45488b68783176c1e04ccd999a0b92707c5db0879330e1de8cc3107136e62608ebf09291e862ee83c30f4135fe06f80a29ae718dc7394cfd8c6e18ec67e4d3d82da0dfa682c67f14dd340e30e8dbf11f13406671859e90b3216451c4cfd84e2079a67ac3331b61113622680e108d612324c2c985019933c660486811819107620e879181c211543c849858a922612483c95901fe241a3e6c6390c762b443e64cd385a20cf611b833c89a319342684cc9a136400c17e90d2845329a41144c4d8bda1c1257fc6390ce12b660e9830b059e15c2387c0130e1d29ce15386f494c300a48c64a5d85ae0bb24d1c5dd03be32a24c6c5dd09b525c60cf8db892df07d416983008b4b25bc2d28e7c92df25bc106820720e925be834821721211dd626b86f481bb00f406e4769808623a236dc35505a60ce236cc4970f791b5e23e88ea8d5f176c21c46ad893a34f2353c17702e23c1a29fd0cf0b1a424a258cb7715fe0d5454b4421854a09421e4c46d07d50dbe28a915686af0a5c85690fb0b1e441214bc2972156162485742978b1a162c87e4289851205d40b88f1e85133c340bb9020846b08d477a41cd839a3ba2124c01500d5090677c8f7102e63e0a11acf8102e63dba0e6cf6702e63dda0d7c1cd035d08ce0e781d114b907b60f68a03039e268a0f6c1d303a226320e6c5b90b8a172c62541af835e31542da8c4c835f16bc2e08c5e835b171c62a41a595b203320d1c20d1e6d054e0a981a30242047c75541a382a638dc09b8e4082a704d40998d72828b008c1e440eb8d0a23da048c67f0d0a2622047c4491afd00de0e28248801745d40a9812d001615540d18c668017154c25f851302a604ac0699175199202140c1803706de04540d289b100ea18e467a800b1c86090471e8cad031a014423281ad0db21b5c8dd86a70d5a0244047843f01d638ac6bf81451c6606bc71c82970512391c6f384711e4d06be0ce833f0ee9051614782571c720ddc6f340eb9c8605040758a6119e1002e28989b119ea12fc0a980d322ea332401b836f034a01d40cd8a610016061c0d686d90dae46ec35380eb028a024404781cd03da01440d786ac83db3b3428f8ec8839b108476984651d9106be1298335050608d40d78e9d0a3e3a6a0d7c24902070094088400b81a645d44d8819b02a6069401b8cc900ea0dbc31c84b11cb2394c72a818d00a20e1c0d686db0db21b5c35786a714e6023c141825306ae002c08181af0466073416f8e4d1c9609240f6857b18ed0d5e0748110834b04a40a9d175199202140c18153034a0d5c2aa85130a2a251c342894486af04742a981a3026a3d7a0d2c357136215547128513097e33d449f8e1f099a38340cd8e0f1a0229847a2894082a7034c8ba8085030626c4664836f02a6066c7aa85150aa606947b981ad12de1b5c7068e250ed21194266853f0cfe25924b7c1a50802066c29ec11d1ec506960cd83f519ea387c08e8f5a82a726c41fa8cf501a645d4042818319920dbc6818187035a1b5c3b481531c3e06942aa8d011f8a145488c8fc108c214f20d2c553026a3f0a0a9c36f01a633248ba89b11a06061c0d686d70ed202140c18153034a0d5e2a981a312e106962aa8d011c4a145488c84650a7a38820a9c15306de034c66491751362340c0c381ad0dae1da436c91bb010a060c0d285551a02145488c811d06ae06844b7810f01d205421abc1871ec23d74232853c834b26c42a9846f034a228c2a8415386de034c66491751362340c0c381ad0db246ec0a9835692e3388c1e9c1211c190d5e68280ed02a2147488c896f0aa633f4669415380a20dbc0698cc922ea26c46818187035a1b648dd86d707ea33d4042818300ea068c68091191ea225bc4ae815307a61ab41ab897092df25bc2008e251e8b147c710496f9f9e147c7e441a39362154c0d184c30946043a29ec51f12de19fc29e4d0387ea33d47a44cc99ed233241fa89b119ea05cc0bb8d031e893dce0c681891ec1340e0bb819b07ea33d408e8d031eb53da666483f5136233d48ba816f02e605dc70f8e0f033638347aa85150aa638942668f689ed714740b34f699ed230bc2e78e269ed317347134f558aaa0e642614f519c363edc2008fbc9e93383c7a2cf6f08023dca793c67108a6039c2464f23864e44a278ec40d19e933260bb91750c7208f43388f270986154c289917513623c8c7a28f4908a605dc0b9816f1e3a3cf46bf8cc89e93114c0088027079217743428b83011a26fa7a2c4531e87044c79ec0b501921232793d17502ee05cc0b784bf0aaa0e6470781351ee13c8e4d8817702e605bc8ba8b510a2a15542618e1707323c726bfc46b1afd0cee169833a9e43473423c832e9d7f067c0b24e178346044a658c12b1961379e75f8de71c2d3c767a4811d1c1d32c60978cb08b2f03942cb41bf837e0a848c64f178f5600fc05b912c9d873b0c0ff80f3018e0432239c113022202d4008806a872711cc1c9805e9e27087c70a4735853e4a9489045ef8b120f7439a85ee9e23) (ReplayFast.packedGroup 6 0xa3477692a31dd50e3e1c7896a904b3b9c10c8eec9043083c77e40db81b63b92393c4671dfe1e04393481d9dfa2036104816d1dcd1ff62c7838308ce0f723eac83524b51f1e04b81828f731ee463c812319dd1ee6099811f18e512c62588b3b069a2b923c7cadf16e60d3459a47538ea62a541aa8afc8ea70d441a78a7e8c9712c41a8834f1501137626e84d50c6504e609c899d13560d544de4139933626a41a689b4824f049c735904d02463fa2093c127024a04e47f042238446192a398c125026204d47a546ef816a44b236ec6dd11da03fc47346dd81f603f44c846d1823a34da363c6350c760ccc1918cd8844f18d431d83330646322210ec21d20ee426c1038eac843b087410a82091ce90876832821f1d09086e10d9069044e39ba10dc21b043a3a42356c347033a0d02291c95501fe240a0d1c1a30a46380c1078e008a4708541128f2c83473cfc0d18e0a8417082c29189dc8d3b1b4464d8e6c8b7f03fc07e89088b4b082410a8e7e88b7116c81c82151cb9116e10f82091cbd02f664880bd1c4e08347d340bd817a083c70a41478b4a116c0a385be8bff17fc4a78501127d17fe27d84f9127917be1a88a748b172af458f834d16c113de5948acb069a2d9a22dc5a50432087c1048e82825f04bc6568cb11c220464716407181c601c2206c0e300dd0f5e009802907950e1e27c8c6686c7103421e43098c8a1bba12cc49109ee12da12bc5db04b103b606880ec8107124c07e84b680fb020c03e808100fe023479c8f09084a052c41f42419556090200bc0170d0a095a14bc3b7122a20ca12cc3bd08b5095e43f8016846b0edc35641e58a2621120d2c00f004207aa0bac513098503b6343868510a103462eb88f8817b08541128f9a8163096412b8f8a802f005c05f8023046a26b41d584cf00bd021e312862f0b3900be327810915c1005e0438017005d01ce3fe8f6480973c6480c81751ee9005e05d80bd01da0dac55f80171c6620bc7154017810601fc26280ed002e02ec05f80b1017a069410a81e506d6020c040807f009640a484490870a3e20dc424834d1039012e0768017017602fc05880bd034a08540f2875300fe0dac3c7804b010601f40398297206240bc7838fd5205a118420080d1099a0a3c34e83d6852f1d4c07680bd01760dac10a8017017e02c40d28083101a42847fa909f0a3e1334200885f00ce222a0f2c0bd01760dac040807f21164294406903281db23e400b80bb017e02c405e81a5001e0204010807f0bae2afc67686250d820ddc07681e5028f0854112821f20c503b62eb807d001e0204010827901da07aa017cad1010e085410f8227005e210c2eb8807157e20a41a588e5059e192436e402f9196021c1138215017a00848c6802e81b32e3c06c825c805f0cd43ed8087009602f405d807d00e601fc14b81470612117c1c3858b047208ec414813f06c6214c1a68f31205a034401781428b1701f4040807f20523cac0ba8f988613020c03e807f1e6a40c40ba8fa2828f01f403f8f33205e05d47d041438286051c34b42978096020c03e8073010201fc84b8f2f2056425484280d1005e050c0a3845f070e08e411d869681ab05d478d4087852e021c05f80bd0176005c05881a5190e035432886c71075021e04387c7010e1cc4040807f061223e455f834706ee162c31286c1117d0c2614b85dd166e1cc405f80bd061227c441285ff0b163882184c07d010220a445f832b100e20f4429864d03ea0c241678abf069609fc18081cb17ad0c2605e80bb06c600840fd882910a6201c42188bf06120d3429f40878e62021a11ac8d70d0223920a8ccc7046903b603e808110c9021e0768087052e02fc03e807f1736162c71085ef15a2083c3ea8e031c9e05cc73040ed810e02f4010918d01ab02f405d808100fe211c6764087810601f4039808100fe228439888210f7220a44658853157e1d4c42188a7069a394474a8e071d6a3a8c71c8239046e08ec06a845f070e063c076808702921a5c21286c901160542410c2970e62228441088d10b16212a410c2970e622344410858b817a02fc2ff802103f6224c2c54821817a02fc2ff88bd118a208445b85e706a23af2468c0bf017a17ec45448a7810201fc74c8e371ca5224e2c685ee90cb177413e48478c4a349a363c08100fe0d243638d609077239405e80bb06da22846f1482f810601fc31184c0852f1cc414b45bf993a39ba14bcae71c4a02ec00f800f004220942f7858d117e208441788b7052e175c8ab810d03d616fc08482091c5d0a5e05e80bb06da0a5a417c0bd017e17fa2f7c0bd017e17fc2f7480d866e20bc4068351108d17be05e802103f6020c74680811c823a4c2c488b68b7f163445380830046003c040889300ce142c43283cb07f216fc74b8ec11d8e0a3422f83870ba217ba412c625017a00840fd80bb010201fc6768349052e209445b88d1107e16341aa8e86852f1d4c05e802103f602fc04085ff052e38fc720858d104223141aa883a9c833a042e88e929c7f3a542e88ebc852f02f401081fb01063ad471f8e8d052e0bf44104e33817e02ec4d6855095cf02fc05e8ae70bf61682715c55322ad228655f88f88baf020403f88a0800b175c00281929c4b38947158e329c6f0cdc7594e339196020474c80831d92174476880bf017a17ea715c6510d82)) (q (ReplayFast.packedGroup 6 0x49a0a4c5dd085d042e11b86da82070b3c6a740f983ba0bc2077c0e1014103a63358afe81b716c42d585bd1769033e16a82f08127444c2464019837e284413f4005800a00646fc4005800a033c776400581ca001477f8efd002e014c08184710125033e0028eff1dfa005c02981030011024e06682a90ee9001677e80050b0e162477a803f81ca1612002c0051dd2208440e8eec800b001477e8d351a522092002d2351dea119c77e91751de60fe41c183d923b601442f180171dca014c00281030b42024c01f81b9005615942fb8ee1142206fc8be81891dda3bac77880db051d024e2f192350b4206fc77e91751dce48d477a84671de60fe41c183d90e5e4674072801702063bac41281b319c60a6c2358ef7058e094c11f4031807e01b200cc005020620f4772400981ce0a42002c02701263b840a48ef5000a3b8c004845d08ca117c77d8ef70a5610d47728485101a2122004c0931dc200440048eed1dca047489d8df8801300244108ee880130a541a4829b1dda036c0498ee1054e3bc40ca82a0800b052477a80931dc201341418077031e064c77480051dda033c06d858700123bec26684650d6a1cdc1ed83dd07ea0e0c779820d1b5a37e2004c0311de2007c00c81491dea1c9c0188ef1003e001477680090032040c06d80ef019a024c770818f00ee0504026828301d2009c0088b7b23760db419a82dd02aa03e428e828c8063001477681931dd2024c77082fd006100160028eff01263b8400f8103053e20fc077c00508e23bfa067c0051dfe11c408180051dfe3bb4004801f00321ffc06640318012036c01280310486070c4228eea8063024c7708019003e040c0cc400981b6001477f81931dd2024c0a08e491dc2063c0a48ef501d2040c06582ab054a3bc477582fd066e00c4121815508ca147477d8551095248da002c1931dd203bc00281491dea064c774858f01263b8414c829d1dd63bc40da86e105fa042c2658efb0aa63be2002c1491dea064c774858f01263b840748019003e040c00480cf01b60d640668eed05fa0be4237846b1de23bbc77d8ef706ee1bf4002400983263ba407780931dc2064c774800905f23bbc17e882f1de100260a48ef508ce024c770818f050601dc02686b50e6e499c8cc81931dd2163c0fb8821001206c477683d91dce0fd403283671bf10d660a48ef501263b840748019003e040c06780cd08de11ac77d86cd1ded064e0c98349804a07f2146c4a91755070e0498ee100ee01340e1424381263b8403b804d066e070e1ac8ee48333117414680cc8327024c0a4814103260aa414a41939c92021c2ce862d01f105260498ee1002205246fc883500d9052604981c280631b2c01886f3036a0bf42f982b10a6903be4108eec8127024c0778eed05363ba440e85991bf103be0778df9044a3bf2077c093016e1cea056c51d2451024e00f8093052a064c77440938172024c77882951dd2166439f8df8812703bc77180f101d200941a5809302921b240cc847d08ee02b477d4199852a3ba400f81939dfa040c10782151dda20a46fc40ad9dee064c19b80ac8293009c07880f3012603bc771819100ee0a0c14a8ee9009e06640a4801f0032040c22e80cd04863bec1c080e51dda08346fc4243994e32942328ef50b2a20dc1f641998032007c08180cf247d024e0778ee303220d2c0788019003e00940818eff0332033c066846d08de11ac77a8efb1dee19ec28f80930e7a1504056c84b1dd5024e2378efb08d63bdc28f80ad0125066677f80ef1dc6064414a8ee9009e01dc1418243069205248ee858323b60e4c26481991dea1ff43478ef307ea36b441d8df8833313240778ee3004e006400f810309ca3bec0cc851d0a3e3bdc3b3847f223d0e4e0818112869303c4077846908ce118c77d8ef51dee138c1c942438206090c32a811284873bfc0778ee303220d2c14a8ee9009e01dc07980f1050603a40138011004a329c65286330abe212c7758349036a0cdc37885f30486094c2e88ef710a20524364815503d21474773913303a23bec33d8b3490a303c407780270032007c081845d08d2119c21b8efb1dea11fc27187188de301dc14180e90de246743648b7b02aa119c231851d1dea44e477b484b86860942422c33504a10a36072884485070a341418295804a4632146cee900320a5477f810308e20a3241fc8291089042e14a84cd0b1e042a417c10306ee0daa148c29f247d08fe148823e901b03940374599842a3bf2081c1031dd216646fc8efd105e2034776482f9dfa040c3bac20f1dd116662cc8efc8be3071412845998206085477441c390963b92081c103105e37e2081c83f018e329c65281c30be23bfc0ff81030b321dd241fc0c7231a02d4009912d1dca212c6fc482f816a031c64145f19df204d477241c39dfa3b9409a8ef90bc6031c10a8ee9107e3b848c681ff0206070c26f8c8087b713341ed4103820646322c2c4130492446a150c58705423bac14d8eed05523bfc02682831512161441785f10c023bf2417c67b1df6154c4178ee48dc30a0c14d829d1dd23bc40da82fd021707dc370810a909704747704849823a37e2422cdf9107f0474772483d823a0434770483b88023bf241bc0e508223b946fc81351df120d67728415105f048477c482980a6038c066428f80f20a3c8ee428d850e) (ReplayFast.packedGroup 6 0x4422298c00d221512be3c2877e86332c2418c8cfe891f177c575445b8a56006a223c69104b10e5e2ad8396888b356446e43878bbe1c0a19dc14b0106208c19d425d8fde09743bd4353804a12ba19fc14b011a05ea161c41f088d091e19f91ac826739140998fea8247048c08f8e6c83e7062416341038bb62baa059c53f05e1015e16981f306a60c0202ac0b305e1014e28180fd047d00363ba8313001900b60468262801b1df465582c3005a003419389ad00a6217442d880f0206091a029c9ad058600341938519099e015402987f910021fac0fa875280ab220443e87531025014e4d684cf0a32015402980ff00ae0e1c40c405780ae32cc7d242c388b6199c22d8595001a14c419382c31172207c45288010b822b6445a42c3801a0c9c22d85950a2e123c22282c30eeb209c340882a858707d43a9888d05861fe23a9c05700aa04247fb805700aa014c0848cb51c61116e016845a8e7f19441b7448f891e15922dfc3270ccd116e433868110dd0b0e2d78cae818713e48a140b38c62130a006c0530166030c00682c300ae02f402a869d1bce04542df820f1d410be634e812d18cd03061b7851519ed016622d903d1cda081c822400d818602cc02b80530592003417c8059115602f406088d30b8a1a742dfc05500a604540948e4482ef1a740bb81a280b3016402b8053018602cc164814703be0ca217cc73f0572015c02980c301660b2402a8de70d39003602b8053018602cc1648059005a1cfc2ee85df017a0be443088ab001a0ae445785cb0b7d0be602c802d0e7e1d4c15c886705f200366a586230cbe130c006475380a6030c05982c900ae02f401685bf0b8216bc2e288671172133c46945bf80aa014c75381171ff914fe3188426862338b408d8e1085f31a1c46940c5884e18c4177405980b216fc39f40c1818a1c0a02cc6670e7e030c060836b00b2015c016880f10de0d4417c86c10ca2218c188853e85f3015c02a8cc905f2429a39fc8570d022132043c62f0c4a18ac31885a31b6e021a39ec5db077a334239dc3b51c1d03de07b817c8dab455c310843080e701cc0fe46a98c6e19ac6be88748b5b1b5418240738ac606e426d404b809601ca0b8d059206e05c47df404b809605dc0b88f0484bb1aa412e41ad835a17145cf85cf174106b62d681ad176916b62e08b9e899b133408085ac8e5f27d41588b7e8e5706fc23c472785620ae44f945a78c86169a37ec51308591bce88484268de30d5458146eb98b21a0462a46e785524632370c49716b91b6e33f86d98d0a2f6a256c6690c6612b4255802a8daf1a0c618438d871a0ed421b415582aa000a2eac62d118e300c24a4385870a175449846cda1f242e42e890f2832f06340cb8fea809b01340278ff885f30be480446cb83a22662364c30d19291ad64c58681130d1a3e617867b8d0230ca23ec47d09f2140c564447d956613f455d40b181620012231c47d08c51996534822e847f0e9c518823e8c831894317859e8c7f17bc5874145801e05122dfc6830d0e238214dc1fb04020a6c13c453b8b7e256c07d8a408a3f0f3c6d143858baa0e12230c0770a3e118429d45d58baa24ec1aa890c8bef127421445f3991a45822f1c90701fa03ec51f45d5869e0d3448e45c99f0a38441128f788b873e147548fea83870b440e145bd84f208040a345b7828249122d8cfaf209604547ff43dd897a2c441ee45ad96220b9a2d5c7530f1d108631786250c5618c40e286eb0842167a07ac0f502d5169e322863f159516962c8864f15e1006e2b4801a8b1f18642c744358cae10d223dc61f0c4e17d42d1847b0cd244e4475800280ff45bc29380c500fe009c5e68183053a3632142c4670509166608d8c3e886b18fc32041c7886a071a2cac3b71af1164e1c58395084d163e310862f0c4e0a522c4c2a703fd1616326896e8b0719444548c8719520aa43d544ed815e098a1ccc39909d915be16988b08acb1454261454f8e560dea2a0c5df15fd14d62af88388a57177c63b45238ab21342272c4fd186d138e388874a899b040425e44a98b6a250a23fcc450296262223ec47d18be17ac632447d8bce17a462e446398c631ac2f28c6882b7153c0ad445f839e074452d445d8a062fa221ac50509fa140c5c243ed8b6a164a1eec2d105cd0f6e6a985a687b3074c6a9880887831454894439b8dce08aa1cbc2d30f39084631188d8840b084410243939bee2e241d18bbc87070ed4357438180b22e4a1b4c32106262a2a1b3c39707550d660128029078e0f041e543498a4603f407d8a3a8673040438f4337869a0d545a9418180860602170c3a71b790b762a4846d09dd0aae2ea8b0106710a963d981df02910a860ef8a6a852b0e5c1f7421d83a61714418421b8c761b041758632842726bc5484211843a084c10d40db81b6172410885c30b6e312a108c5c9052a3152102c21d043608441028e7c852b15a42e485ac8523009400881e8851f0e6c21d428d851a42cc84182071dbd0a362d28e93043e41aa141c3a705c1090e5828430847f0e9c2b741f78abe36820e1c1d30ae106d61f28c868367143427741b1836203f407f89048363255c07d8a3c833306644a880fb146d066607e80ff11fd06564c380fb14d9064e31b8cb8831f3b5c76d867b1d6d06262ef848c82ab1b5c1b44153884a199436c412782a6))) (q (q (ReplayFast.packedGroup 6 0x1ba4cccbe702122aea4c8c97d130e30bc60480fd16621d5434c8aed0212260212ec1d104b921ee43d8bb6931f032c902458da1b242742c690de83df07bc4be878a930b2ec42e68c648fbb1f745d949838eaa1a644c0c065027921861bf837b23220a74430497d864e0bbe360862505dd1ce61938b068817019420545a981fa08fe2d48559047d102e1d080fd08161ce425e496f8cd2064a4b5c3bd1031255e122875292ab183425d44d18aba17ac26849439b9a02cc1e1879c8d7b2fb435e493d83ae1e7249dcd750af90a8659b81df05410ee637e83b903ae01521dfc3bf05dd24c60ef83b701f112ce2598c6c925b2d3c3408b52922b074c6ab4801818a2b441d98800920f09fc541828092070aec0c1472ba2fa1caa47ac1d303a2263a445c625116d0a9615284d2887317745a542a59b4e12e20abd01308e61b9a0a4c11102ae044a07ccb6f054a052431780f88543177471a843907860a821dfc631077d190e28788c08b4b190c2d244218c3a10821acc02106b11fae3f5881995a20c3a3bacad10ee920461868810848f067412345618ac2222a0a1c07702850c7625a8818843b0c7410e43798bae0de21acc01306b110ae55f842a854b2cdc152480190020bca476c11105b20bba3f5cad10fd5136e2ed84da91cf43dc88083fb1db923868748ebb07f64392433c63110cd056e3bb8c0302b52376238848c91b318ec07c8dba893b19541f2849d0a12139a469c3b9106523464968983123223dc0858988917f045c80948a5839635a42ba48679a260efe1df87f88dcf3f3482f81291db11b861aa856e8d7b1b845ad43b987721a1e29f817481ef19b407b86328b9f0d5450745b98a260cb212cc68504b1128e28685b8869b06d43738d96862f155c1a6430f8166109c0f188a484b322842e7830f04b21af434386570b9e1b8c28984a3062e0cb6197854e862f195c196831716c91b8e289805509861bf40c18629111a2bac3e386e282b7150c0ad430f861e22fa165c87f04e20b2a187c25910ce19fc2e7865711a20cbc53789ed15de0c3c2a748d18cb6268c45d8c12918f0dec298c29d10bd0e5601483950a61219e33f886684b3173c00b8259117e231c2bcc3b70af2090a463c67f131219fc43388bf0cfe09642e786571176196c4d180a916be2f6c4fa80fd09cb02340024317862e1392251c1110946130a462cf0f06f522062818ab88d4f17145fb465b83c607da32cc3e10ff1175633f8988861f143418745b9894a150c6a6444789fa140c5f2430f98160c3c61842598b9e1214223825903ca173a14bcd971bde06d212cc685052e195c33f865b0cb21d045af89f515de26245ed8d9102020234386868d0d2205ec12c9161028230c448f8c44888f1a1422384850b9d111e2238639052e173c32b8d1f0bc219fc32c87410f1627d462b898917b6144c63b81d5011a2d1479482371ad63cea223c2970b9e121432b867f0cb619643a08b5f13ea315c4c48bdb074e075419c42978d0a173c46285dd052e1214223850d0baa192c6c3831d0d4e22042dc8d9102021c3433f86590d22458462245b98b7225f2223c6570cfe196c3a08b5f18622bbc4c48101088e3642462c685117f19fc2e28c56917b0b3c45346a78b722b8a2eac7770a86023c2ea843c8c970f941e7855f036a1b9c64044b1877210b20e6c64b0961021e30e808681ab073435380d520351ef624987bc9173140c5fd434d980613ba0afcb59069a2c5a0adc15b094a057c58948b78c620b6427348b585ae0bc2457cd9f0a6106d632a81b4915705046b348a7820228ca452c1db0a7d1dd66e680550986128c3ba48a18cfe2bba23fc47f1689224e6ef837c911b0e440c145cf8b9e2872223c4470e19159e2b3859e8af3076c0f1853f106512fe31b8579097d222e1d88e0e910316e45ff487f8086060a43ec55f190e0e2c6b848758282334a437c65716bd1e163c28430886f1ddc785843690cf16e46304865886218b4214451f8bba147a431c0c710c302d4163485f81ce0b1a25fc4bf0c6521760188dad0871216e2e285b9189d056e252815a90af25e44f2808d17a5214e0cd8d20849f09ec127827c90a3026c0c1445d89fa1172426c46d06cd20e641c925c903f1a1459244a7894e207a425c4931bfa4972424c56f0e261c6c92245f78a0e17da422c5070aa913a627784e907d223d231fc09f02fd17be50e8b508a9f2b442a78554866f17bc54585ef066e2bca2f7c63f069a17bc552483fa00a3adc08e9050849f010c0f541c5838a093a41ec0470a7d20ee92e84971073052c6d448378a7e130a1c7c2eb071d128621380b3094612840ee81d700551db605b876c906b011449b4831863627ea417c32f06fd20ae06f82c8905306740be482783ea3e9a412c1670522033a411c0b70919208628d8dec8de7037c053400d801a1bca256c00d09591aa600686a88a3f003428f454f801a153a150c00d05410a9600682a486b300341ac4567801a159a40fc00d1b010e3e006838e80130034004481d801a261240cc00d1e41204e0068e8886f300341bc480f801a2ee2349c00d0d2520060068a7a896b003425a47f9801a2b523f5c00d15391ece0068dc28f3b0034535478f801a36123c2c00d16791dfe00691cc8efb00344c04775801a4452066c00d01991d4e006910e80570034015453f801a) (ReplayFast.packedGroup 6 0xc9c1be8127035a053400589b122fa0c541e282eb099218ec68b83af0aa60a1426b84df09c2155c4738633123e0a3c0d1869d00ca034c0c68ea71d22396c76a8287009e11821d7c127064e002c4d8837d22fa0c540d689b10dce14042828cf087030e046334315943a02f45c580fd128d0a1605e869d062a0a120bbc17701790e062828501062a32fc4ac43758abe00aa165c5f507ce1d748668edf041a42ca144c5bb12fd05ce0a88cbf07f60a2400282cb02e63db2015c873094e00aa150c11705420b2a18ac315022e04a47ee820d1fbd0c5618a8f79041a3dda18acde7023a08347a7403b9bce0c5408a8e431c7a38c471d8e471bf6119401d4315800a38547148e1d1c3e119c01dc7fd0e6e00ea165cf7f07f63e02150c129023a3d641fd8f5a850b04547224127916a05c206bc027079502ce82c8d0b1d89002e0598903001502ce0598327024e0dec1bf829d01ae09c46c440d7801602cc06b832706fe0dec14e8ad102fe06743d94127864e0bca06bc00b01660c9c1bf82f3018b0b2c0c140b381ae002c31d80b315a20dfc1bd851b018a060c0be85f91a8619c41d789368167035c005851b016625ac00580b3030618ec0d6814d156d02ce00580d70a36060c059881905420e42059c00b01ae146c0c1813f0c7606b40a686710166011438789370266051c36f8a20816702cc250876881af3c8c00580d7024e060c4958390824f035c005863b03de1dd40e38315024e08862bd8670824f002c06b81ef0872155423783911e7a049c0bf41ef878a05143878055107a130a093c5550aa2058442340d7801610b40e3831501ae03ae5338aea81af002c2aa846f01ae1232005c0eb1186002a06dcea91c89002e0f780db024e0c9c11081db035a053400584530e1d002e075842d01d6036c1108327024e076c0d681cb060e13cc2c98427077a002c21a865d0d0a1ea459287730fde248c62d422181b6049c00980291339049e09381ef81b60c9c2f7412781d6036c093813f0442011c29f84c301d6088406d813f024e011c29f832703de06b40a68aeb05d607a42ef88d90c7a13cc183800b0cba1ea43b988a5103d088607580db024e0c9c0f781ad029a2bac142804504410a1609f82f110ce0e0404381fd028e24dc110c0651355012e025820701a907be0f78259001507be09380eb01b60ecc1e1899d0af6053457541dd83fa051a093c0eb024e02ca0b8c133028d049e075842d01b603ac09f800d03c600440ee817101d6036c19381ad029a2bac2f08593084e0ef408885f5024e0f9c7e89017022e3b7a093c0db01d60c9c2c98427077a17d4694814d15d60444225855311ce0df40cb913d03de1e2c09385bc83df43cc87890c721f242a414290b882e3036c1bb80eb064e164c21383bd027e00340f181ad09e60774021801111320c1c11084790bde05ac00584350cba1a143d4871b11a205c40a883fb197a389a005c0db060e002c0f740db9336036c463837e86db0a741634255915e2a9206dc0db05da0dd4315848f06fe0db41bd418f831e35c206dc0eb04aa077c31d83c101b60534338827306fd0f9e43d87dc84ab0dfc0ef863b04e62c1c0d6840284073c3c42941338a6646cc1be4127880e0f9a075c0eb0e86049c4cd8031009201bc19382f1116a021c071851b04a207f48659081040642c2091c1230265049e0758743024e3c8c1288ed911f23f32128c2591309049e4be851a81d711cc15d81270cae071c28d803100da01bc06788b5002202dc05a80e304a20594120827904aa03aa47cc11702ad114e2298aea8a5b0f2c247852c88e7049c32b851b04b2071c76c863b08e6404c08b8fcc91db1a1433f89f4908f15543b786cd9e7a11bc1be917f09190db614e8f3d06d917ee2de86cd07cf0fec47c418f8c82211c1f385fa824f27ec0c783070a3623b44cd812684cb09946cd49fb831e0c1c17749dd8ede0dfa4dace7b1cfe174473848af8d022a8a43dcd1b10f519ee2de88af07f219ea457ce971d8e1744760467b9d923b442e88e988bf3011c17945bd9daa3a7c2e88ede861f166c67941f39e4e023e23785548017063c33d81f3001602cc461830f0b26109c1de808e827f175c09f43bd8c5a188c457408f88c617d40328ede80171e44005808f07660f0c4ce408f9e3a230c0d6814d15d6114c2f0870f011e0a6e04382f0811f0a6c2de85f908c60a32005c08f1186002c1de857b03be1dbc35b8aea8017230c0d6814d15d6114c2f0827306fa45f434e800b03451dbe073876e8b27109c2c986230c5a0fbc1d58d7101961eaa187c017061e06b24d5ce6d0016382a47cd10321f6174485d48c3806236b405947f98d022f720f9c99b057a2bac3fc846d06fe0dec073829d03e51fe64cd82bd15d618ec3fc837f06f6039c14e82c7054209a404981ad216e11c423590db0ba2230a3fcc99b057a2bac3c887f9035a3d04005904e8ff315ec1d983c305da0dd447c87f8877f30bc621853918d50ebe1d783be933b1e74067813e933700c417949918bb62bfa33dc5151e45063e0c784f31e46071a0c7c97d0bde25f428d863b1322063c239867b133a04244cd447382263c3c23980c7016a03241be831501260b1a4cdc99b0bce3d7c07e898a933b1a04578418f8a362f9c60689990bce01944cd81131e1e385c2399259031d266e80a915b0f02)) (q (ReplayFast.packedGroup 6 0x1acc8d991e704c63fb41068e2e836f2fe46108977075e138c59841438b2219e41aa849d15922abc55d847d09220e9c2bf855b15d1029e5438b33163a2c9c4d98b1503a20e9c088853102122ce47f8406185e20b5c318806111a6002a030c05d00ae0e5c17882d70c620a8c1438683014e2dc446983a280bb0e5c178858b094d015e1cb82f105b20b345a3898b17ba27dc046805d00c2015a053c36504463c9459c907880c3044427080a716722264278405d872e262c5ee89f7011a2d1c17882cd1286015e6198c0d09222bc432788df13160c3c18981f301fa2cc427c874b0eaa1c443ab857d0d321a6c02b830509a60e2409e817b036e119402e806102850e5e17885930b360c9416c81110cfe0e5c2d3845d0b8a13dc32e87a90e9a16c227bc4f723ce018a2dec6851816111436d43978cfe2fec6118979092203f41cb45b1888a25345988bca8b370bc44f5800b0c620b5c469459385e227ac2c5c62f05b20b5c3c2800a8ad72f9c3708aba89ef256c5e08be9157a2fec4e7808d0212171478144a786ca0cc416284a689c3262c5ee89f7061e138427b453d8d0a2d12253c4a704461fc485f4531950e24bc5998b2713662c5408481d109ef023478044f1968e262c623830f09c2052c7e944e780ca3812151c4e10d060a8c4dd44e198b207444fb43978cfe09642d3845d0cba1ea43a684b7163e2fec603839715790fde27e8c30851f05f40c18043051d029e05480a700220fda26ec03902da09f2223c0b5088d129e3938b7d0e4e129a151c1d116e1092e151824b07e5135e16a83470d5a20921d8c3b10d5d12fe5fc85c1181112be371800a89531fac400877510320bac25f4481884a1202253c2b51375114e2298be68943196c32c8086893b2fe44bb8add0c263082240cb41095e0fb223ac1fd1a522972239c2bf0ea5118681e8ff3023a39f2229c3a71791112e7f981251cf9111e163837c88731a1418a443596de1272213d15d1661100e6af84ba81870e9c06143a399ae0e8c513418d831a2f62027c3c9009d0ff61cf883287ef02d40b243e99bce3de473081171fbd0f7e08e8f4c879702c47c443c38c8a1112125c0c704961ab21a7c34f06a22a120d9c3df03650ece2ab891303420d0a1d7cb3315ba15bc610439d8f460daa1c0c381026a048471c43819cca04947f143758c4a0f9445b436b86821ab41b54315888e15aa187cc3302122bc208fc8e1023e3ac420090e0823f101c1fc8eb2823316c408c812b023e3d5a08ccf7d02323f8a16ecfbb20a604a475c42cb8d021a245a9425185ba0b2c12842dda1c23ac41ff90e2859710141fb8eb285430a841aa835115e90a8653b834f15190a3e0c180a5016a45b2144c28910ee220a109c4f704260d544d78af88513302c3f28c06850f210434189bb011a2d5a142c58b0fc60d3c1a88a7884d31f9c11b884284cf1a243418bb684a33adc1fd90e683e730cc6068613131507be2318c50831b0e9c604415582b2040e1b08d208017002c018806f019e02dc05a80e30fd903ae01882f0807717c413c400b807603ac31582ed0016242c0aa81df020503ae01d837f01d6055431d818784e619c20aac03b06fe14c40aa40eb80760dfc01d80ea82ab00ec1bd410780060bfc6ef8a11000d03ae176820505ae14ca026c3e9010d00ee005803b009a03ac083889306ee000c33491390c3e18a42a9919b09e2155c0bf410784ce19a430f86290aaa063424484810a96055400182ff0efa23ac1bb8293055a17444ed8187020d040e0d6814c81d70134334861f0cd618a400581030006460c4c7848c809b0134075803a809b013401d863b0ce2060c13a876e83471554073846f091904fe7e688bf1db10136026803b00160df40be8193105230f406782f10c4a056c4bd40b391da45c2026c00b009a02cc0f7404d8076002c09f863b0ce217840c187c710a209dc22680930f3a0bc4317846d073900ee193800b00760ddc02686290c3e19a40018103000619a489c85ef08920bec0cbc2f707f205320c6d13909ce009c503410388ea009c21d40d389522512026c04d02060134247804d007618ec073818d058e0a6414f83270bde06b419380d30f150636225867081a701942de404d809a034c0bbc85503be18bc4c640db83be322a026c00b009a036c059c5070789018e03180b2824f178457540db8076039c193863b01a6024c0d6846b08da11c433882690bde17ec3c540d38ede00ea026c03b0c7607cc01d832701ce0134236848c809b013c2f7404b809632fa01dc12700760534156837d22fa083c145403b8076040c026837c80c7036c2e1404d8076049c09f8327001645f4575848f035a17bc148879701a6013426484890902154c22584b50eee05ac059806301b64184822904920ba409c0cb828708c1036e094853c81a726c42aa84570a96150c0b383808167036c713404f99ba166c1fe830e80770df4093804f03be18ec005832705d645f40f180a9112604fc0ed8375227a13240c6855701a619c42a9857b0aee13742fa82cb007609640bb82888077239c0cb80b300760fec1509010807700ec736418d9e7a0a8c676898f1045034e005813f06fa013c31d812705d6078c0ed81df11260dd4193917d1e7a44f44d888c105ba180c24685f5059602dc6768167004e45043b3859b19ba19ec128830e809f) (ReplayFast.packedGroup 6 0xa3c3b6839c8157013c05580db19be30f2055c00b01b60b140278819019e0bc41b282d902220c4429183c904a20734142821307aa14047658fc3022e403a027c00b0662013c32f850304860bac31d82950486076c0f180db001610a40778671015615dc79e821b095a092c1f9836502e614261c2811e885317d400580db058a18ec12181db03c60f9c338857704960d9419b90ed218a089475e424b8c76086c256824a809f090c018804f0bea002c12181e303b610a417583e70a1200c41d980988a130d9428444298a7e10a2291c5f506ca0f9c19b90c520fa085c75e4509866e1c5c87543118072060a04ccc6701321cc42ff81a90621140e0188dad048513f61f48063017a1a74112820f022a38c21c7c63b071d09261f583ef01720922048c0910d6913de0d8853b0bd20d22134c269119513b60d7814c89cf13b4273883289e30d2c001405580aa178a276c5dd0ac6076421744e78c5a1e8429f44e3876e20ca270c7f917b1136e3408a5e89af2f8c0be44d38e421672259c6771b8d12c618d8a6c84b70c8412d44a786420c6c50d425b86362852058c0050162096c7d444a1828205fa24ecb470d022d0a23ec773124511966f4843488bb14ec34081b0887305ac4f543a38e360c020b5c32504b205ac21c845d095e0e8a22ec43908a71214005444ba32e0dea223c32f10c1111630f882c886f0cbc6d843c38052288a180cdd324b507ce36f818283af33040be416b864a27ac12c81d7001612140b541d782d6075c31c867f03e6177c338852b11e210dc29386571212284c52c814b065e34720f9c74917e219fc3428aef180a27d20ebc1d70e922fc433f8ad91579075e3a48bf10cfe075c56c891c83af19fc0eb82cf0c8a156c6c883010e161c1433084b30af9075e0f98abc82d715a436d89eb04b20c9421c800b07860e8c28984b102d6075c44b868682d70e8c21c800b0786144c258867f0d0a35141488d0f131223b404688a309ae11fc0b58f148873096433f8749086f1a1432b8aef15b21e2a21ac3a70975100e2f483ba878727ac1928052863303fc18c43bb8b5e148a1d7c01312790e5e1858914850713242d2421d8cd21214301800309061c920ccc4a5086d050e0b7819881d333f433840558cfe14ea029c259043a050c029805505be03a41cb867f075d050e1cb80550cae1b6c5af878b0506182c0a1421d80aa19fc10e8396875f195c0e9853d05a215c43c5421d8cae1a143c589890ab603ec10e40e98cae03a441780d184ea060a02ac67f014e01542e280d080ab1d2400583af0a2601521d7c3970747195c3428d8f02850e5e33f80a7072d0e0e05b86f906f907ce281830081db14146ed405384b2014a068c5cb18ad017640d8cba80a7029c32b805d0c72014c33f8657070619fc053865714be2b7c4f281f309e60cbc2a780d080bb029c33f83af00160e5c1d181d101da1ea43b98b2f00ba0e9c36c40ed81da420432e850d0b4d0ebe053867f0cae0e5c1c1c6cb07050e8e4d489c5139e140c1e140d194be27944bc80fb039e3e32029c4af01a2014c2f08c76872f1a1462b438989fe2d7a030c4b500c10cf628d8554865b31d400141b78cae1a143a08b5f036206da053c057063e029c34288a0814f056c05389eb067a015c12c865711da0cb40f94383865e41da19ec0570e910cb6279832c814f0c940534301820206de30488b30cb9029e053805704b21a141808ab9141224640808d8f110219743d487070e9a06da180c0a710de015c3428d050d0a175412c86451b221aac3d687f6859b177465442c3820237f46c842a381c60a02143c4ed0e1507ce3228ddb1ab5029e05383b70a262192053c0a702b7177461c8192814f029c02b831e814f1a1402b82590cae07cc379840d1b1e0cbc05386ab0f5a19744d8815a814f029c14381cf1ab60ba407d8918850f24145178a25011a139a0f9c9eb00ae195c41741b790060b8c4568ab882b7141427e8b9081f3084c19b83d50399029e4ca88f70fa6269202bc057014e03e2076c50300b9018618e837c80af033c076805700c227aa02bc0570fd6195c4f58b0509b607cc1788625036e056c21c41f380ae096417882cd13d6195c6c58861060e19740be87a902821c6c342867f11da1e2c19e8b44836f0b640be897b1a2a030e0638446814f03b44f5800b07760eb43ce405d8d0a302a02bc0cf01da195c02989eb0706002a029c32500ae01744f5800b0cfe029c12c80c300a627145e081d10a1a140c840405384b2030c33f81b7123a2af402985030c0e11120dbc645028719fc5af85030b79030e33f8adf10ae25e45fd8645117219743d480fd0d621d340bd80830282247c61a40a780ae01744f5800b0d0a19fc5b7843510b62f6c62b850913ea262442285f703a2023468f91750e8a112c794405d93d61a1433f8aef00ae0174030800b116a07f4342867f16be31844c4850d0a0603f40fa8fa480c3002c25082f080bb08d4005405785e218c416682d705b20e5c02b805d00c2029c18382f2814f029c0a181110b2206dc0f980c31236269c557847d03a203f43d38ae88187030c4b28bc913ae114c0e8808d01fa0a1c3a8874b0cc202bc388857504c6083c18042878976100c30682c31b71030e143874b1662030c4a542878e2222c20f9c959177e27344cc856b03a202343898fef1e02)))) (q (q (q (ReplayFast.packedGroup 6 0x2702128cbaf038a2e845db8aa306a22d3c0058a25031e26fc0ea82cf0c9225141288b890a2a03ec2ad81d505ce24e449d870484a3156c08082e70e0a15f424881f08463125c29c875a831f08c45db8aa306aa2c341a88b4f06960d0416d81c51742002c51283970e1619f433b83bb17520df409982bf0c5e18944d6818e846307145d08bb715460d445a7800b144a0e5c385868b046212cc5d741c5838a094451241c5838a09de1868aa2838b09dc5c481c51216105c5db8aa3059e0424650871311620c0c1a5837b169d09de1e081c5838a07c64d68416838b07145d48bb7154619241288a25060e04240f889bf04870b3c0fa85ad1ab507c65518109038a2ea45db864904a22894167830703e207d418241f18bba07145d48bb7154619241288a25059e18d43518baf0aba160424b88f1173107165518251144a0c1c32881c51b3226b420b887d03e22edc32482cf02120c143898ca1048507164d68251038a17748bb826d8abe19446b887ab01960aa41d588a8838b072c32891570abe09445128c490b060e7c023838b04da07146b8426da2ae13cc43587c309aa2e2435480ff07ba2c32128c00b0885090e1b78b888453077c02b42218b6a0ad40fa82291ab5086e1aa8584842f0d541554137856a04da0e2c7ab01961e4a09bc1cf01b104ae198800b065d04665498119044a085484741199d46083c743403f82560464198837d025604641978331001605b41788597038a03d44458375007d04ae10b81370256165c7dc41dd864a1fc208cc1dd0232085e7d7812d0b2e434208cc1dd042e076c08c4217826e04ac7dc421391ea28640e789b883bb077428c850f00de005c17a832883bb26b407a81c483b703d4288806f00da02d4008810c838b071408a81211f7107167ab812d200905ce823820f2085051e4e481cf1471047e4b8855082370edc40c40f987da313440140f58222044c00886ee8047031c01140ef98ce1cc40778599025a38b2077c73107a63842027c381107d008e05a82c8802f002c19880170ca2008c335862706ca000c1b988910b4611dc1548a612515008e0058331009e046c01140d397421a045d2404f8046002c198801705e21c0c16b86310ca218ec02780d30dea02dc06580d794ce1232069c903028d013e075853319aa1902024c04920f6430c10b8eba80930774751821f20e1008e0058331002e008c027855f01820122027c2eb0ca218ec10d81db077a1eac06583668093008c175800b0662005c328863b0e52008c175800b0662005c328863b109a005c00583310ca2008c175863b077a012439585a124b2153423c852f04da19c2024c04f0062002c31d804901ae19c422b80d281af00c400580491a2e034e0b98557023d008e069802280930d942844023802e008c024829a8047033c17882d901f218c400b800b0662021c1b98db901ea044416b822101ae1944077800b058a033c1b9863b06ca084c33881c50aa61c6423684570912069c01180cd028e0aa41214213858a051c3b6918c81df002c247801705e2033c04382d70c7619c421080ef028e09e48c680b70196084a125cd7f028d090e03183e900ca171c10c8cbf136a25ca08fc365023e018c2e385aa84431944121887d06b2463415480cb0f2622a206bc0f9002e0bc400580cf066e13cc16c8631010e0dcc6dc826701ad084e68c83aa83bb08641128e7683b718ec31983951ae105960df836b054e11e2077c2c5113a039c07740f980160cc41d4801681d7032c952404f8016099c49640178016005c31580eb0cd60d94001841f029e03e40004017809e007c088800f00da005c03140d795162bcc5a4893306762d3204cc36b053a11e2027c099009e035c00583310c7619c406083c5027f11640c140d78132002c19880d702371c0c08d87030306115c3b4411b84ee060a07bc2f9017903ce09f811b0262391206bc00b1206035c06782f105b204441e4816481df032c0c440d792060bc40e080f6815706fc69a82788133013c05580db013236b406980ef0022035a055c099009e034c1e280ab008e14b2055cdad00160d640fe81470e6a02aa069c00b01820cc204cc04f0132034c079811102260a442478f3c81e700c406d806281a700c400580d30406155c70b811102263c3c079833700220a4405a84c7091e028c56782dd1282252429c893e81a718ec0188d290016034c0c384fc81a700c469482c509f9026604c859701a5036e2e685bb0b8e312a069c099019e002c198865f0c76034c0ed80db1d86070414a816483b7033c005863b091e0bc431882d9022205941f583ef019602e400a82c9014600ea0b2c365023e018c2dd81cc81df044403140d3819e002c31d833706ca03dc76181ff03fa02dc0638013004a00a40b283af0142018c56780d281b7002c16281468133013c005833101de34ec06d848f0062002c7a1809881b700c4005829101b505de01c82a300dd03be00580ef066103de2fa80ab87ce0a32027c04f1b5a002c19880ab01ee197c0bb8cdf09520b141e3914103fa0e3c0a340f7809e002c19880ef0af61c0a077c9e705e102ae02780ab10aa077c2ee88b505aa1e4448340ab809e18ec11080aa81b7044404c40ab80160cc402780c1058a36b41ac81dc809f002c198863b01b6013c055865f0486337c38181e303b60bac2bb80f7095a) (ReplayFast.packedGroup 6 0x41440b81f10c6a455c30f911315a2023c0d141f19a72041440b841722520f7403285bb060e130c0f8812507ce03fc1108ab283e3130c20b85bb138e140407f8fcc824b073c174870b0dd208ac11781f5056a2b1a082c12507ba44a4183915700ce18f40c18039020a275434089d8820b041411081f0820b2b1c121810501dd0fa67e68f6302423e12092c31102490f9e07f84c317c90f4e0fa82cf0c9a15640e988090ee21dec38886a50d560c1411581171a4904961ee858700ce245c2ee81490bea04946188acb184630b42ac880912420fb2092c3d30b6a17a480b8edf024a441a1e9cac7183e30a42d781d307a50f7640b9129064e292c89483270d02293a1e9c4d112421fba1e5c7ff11b90eee1dd8c26877b0ad401643bb8d0230921dcca650d02298a072c0e5149d0ede3408904876b1a1436943af800e2f321cbc21d0aa90e560e789d287271a1433f83f68637352c18d438f830600e4031438b9a96143c00b4381821238ea1bacfe51cce045c7bf4373859e348a1b7c47504ed0db6038899086d718a42b2432186422c1a1b4c23b1b310cee2e6833a86cf144c1dc435d9176180a124cdbf04910886185822084cf19a413340ab9a5202aa1acc3b709cd0d160788110804300841d7433b8a02102a19bc4af0b710c968ba80ee8643133c18dc9ad002d0c363348007170108ee136856122ee177471a829a8473162472f8e8f025a38520c5c8630225022e1fa85bb00ca21747484089884a052c72b87d524ba062c38587050e1a1a2c3b0920d0d1a444429287a502f6183424c849b047208ec04580890ba611a434b4303856a073c3328d7685f317040e9857510360b9217ac1d308f900be167802f10050bb664f8ddd07f6374216eccff09710b66194866685af3c3c1be42c99202257c4948c9512a50ade08880ee8557225465b83a1082d0a361b0837c8087010c067425b8d9627940e78a5e849312d41a042318ce218741a041dd8c8e124444240d78bc6001205fc0bf135a035a05fc0bf01af0c4c192828d15e102fe06b80bf060e199c005831303ba0c6c47d41f18d022b2a0eec3070782035c333800b0626048c58381f1063628144ff85bb07aa01947e382491c4d048e07e80fb13f903963408a4a81af02fc18381dd0cce0f0436086510c7a0c4c1b4832115222a3c4868a9f152e039459887510cfa1f1454c40bf860e08c40ee866706d20c1c11881dd0cce02fc05b80d702d226b406381130d8219440918313064203962dd8a9681af08c40ee89ad017e031c08980b7060e1b0431286510cce0bb4253806f04b616ec09140bf8462077418386c10ca202fc07380e5056d02fe05f83070462077433386c101ae1112118c30706f60dfc14e8ad10a9e02fc07385970e8e12d40668861033a05fc31f827104ea12344f784450822199c118862709da1edc2ce42318f7219c205fc2ab0192032c05f875300160c7c50582ab060e03241bd91a706fe032c05f885f03261d4c16b8231135a2c1c78780db02450aae16b80cb01720c1c0ee86c10ca20b2415542d7819602fc0648753017201ba15bc307055707fc105428d8d020a32154c0dd03050a8e122835f068905de0188176853731246548583008e1c5214acc49081e160a10bc55d0bd6085a148c1d11325085e11b82d3042d0a3e1bf836d06f50a361898aec812b09dc04a858c82e705cc82a428b816e0a7c680418988da19c422b818911d109f62e586a684ef410413b8e851f3a04b484c841b04fa01ba143c0f1021909f607290411d0a09de0948f9c840f33a46738670830b01c466f41079f2e389c1038fa680e3189c3e785dd131a10f41da8455020e01ac03880b7030a09f2083c449020d099e33588c922dd094615a8d5b039e0a1a119c32f1aa907e62b9869112a907ce005850d0aaa153c23781f282170b4c08583550e3a1ae445841f380160554245806083d7317c3408c628347068c128828e835718dc217866d0c65065e43f819709ae07aa0cbc1f303cd064663f84390bc5026616a8098816302c41e5414f83ce358c028c0510466074c4cb40518466278a003c05104ce005403680270052053c67280070d26065c000414f802a01b402882ad24620a2a028c01500da19a40138029167e14cc8d9918d05260ab415b814f0006031c06582a9240e107c349916f1bca0d7400082f7035610fc0288467089a064467581f884cf00540368029031e189c30f814d04ce11ec1ae859f1a35099e299918d055a0aa4300835c84630da40f8c00b10610716391925c831f17bc0e2894504ce2d3c0058a2515460b3c0c7827710221c1438888b103e107162218635038a2e84118845b161a26b420b8aa305a60a341bd882908950a360058a25031e07145d08307005e0e5a118c231088509462aa81a308de3cf4957837d096a0584070817e84632a8c0e28ba1175e156c0058a25176e19241678251046226b40e28ba110d6105c14684f30a2a2e241c98db2851b15540d1846f1e7a4abc1be84b502c21bda118cbaf0016289458682311732190c20b828d0aaa068c366428f86fa4604246428d8a2a1b245c44231859e2edc32481c51742156c5c18425046207c2128c1c517422ebc0058a25170618d44df85e103aa31dc4788445161a2e646a487871655063e0e28ba1176e18d45518355161a19ac0c7825108b6)) (q (ReplayFast.packedGroup 6 0x2bb4382920d02fa16dc63540a9981201742aa84f31946310c576837b060e2c6a02ec0f5185e2b4402e8b4306c20d7c3d9875317b2063c27a87550d56041202ec34b01ea30bc02e86d3095e02fc054874b0e2215bc576405d869603d46178aed017e017207ac55509e621142868c09001602fc36980f50696046c5a185f30faa325c621411b8aaa143400586d315da211460480bf09e6202c58d8c42820b02fc4018aec81eb0dec2aa850d025502a66178895181101f6498811b0af205e42eb82570fce1f6c44f887904d201f2021c043015101ee0e78d6e80eb01d433f868511b501d603d80750dfe236a03dc68300ea213c03a86fe80f3155428c844c80ef180c2ec84ab098d01d6082801d0a32002c03a890300f601e40a8866b0cd2136414982ff14aa099a03ac105003a1464005811f100a05ec07a801d0a32002c28784f300ea0e1c0bb816480eb01dc03a87bb02421f7a0bdc52709b105de31a824d11e201dc03a80ff0f6a0aac3e887550d361eba0b2c07700ea1f244388121884e1eba08fc105003a145428c800b00ee01d409087f481eb007428c800b0a2a01dc03a80f50fea047c090c7cb1ace205208fc01d0a32002c129812081eb007428c800b100a0074279850f0a32002c07a825300ea01e405f80ff04c2047c3aa86ab1baa1efc090c903024205461268702823f007427980ff0f6a146428786350556225408f412180f213649238292823f222444788710bb623c207ac0f50d9e1c243a7811f020212dc30880bf05c5047e59887fa81eb01dc03a80f4820b238c34088d481eb03f40bd40f385aa059206acc53050102ae350813c808310b40208836814316441418c32803b0074079405b896a0d0a00ec0ab03fe07840bb85550a6e122c0479129003a132403484cf01ea0c9c183805b007213ac89680c10306004c007801122ae07f431186250142367409081050982047c26480d50592074c1db8908820b122c75f819f12ae092206ac5f5048203540a884f90412132c1449016814304840f680a1020a23ca0ffc48b015645d427586d483c3122c00a912d0155068e1048f1282ef00742648069082603ba092ce150412384a090cc7b01460d2463f81f502410416309885881f3121440640f5890a03ce40680ab803a132403480ee8143074c47981ed0c26051a040c1bf1a6a09ea034ce170aa901762b783a30e25012e02e879e803b0ea400e4045901a08f200ec04b22520c1c19381050472007402280a10396016c03489ff024a2b041ed8ac680d307d40908a4512be307c60e80fb01f1012e894801d064e04140348239060e25845238ac3178a306c07d82cf03f22f84612842d073e0be2022d129064e041411c8045003a012c0408961148e306c07d81d301e502068948307064e041411c804500d2007402580ef00b603d44ff88fd145229140ff81f50156292c0bb8a3501fa16a40408f7682ef44a41938239020a03d447e804513fe07d4183801d009603bc02d81ff015603545258a450b5e228c0bb822d055e09e4123837c82ef44a419389ff0dca17b42018a4e824316bc69840f5a2520c1c19381050472011400e804b01ea049407d895f0b5e0f4c4b140f581e6068c0e980ab158207d47bb8fa5010304847a7404b864e3c3c0cd811101ea0094008802703fa1e3c025892511fa24444b0895f12ce07d40e9835520cd007611c91570c4200744c680810226218c16b4081803a0c9436a401da2520c9c0828069008a08e400e8795022203941dd817701f602041f485b5178d05de48888ef0442258a040c0fb000a0fa404685b513a9007600e91570c42177421e83ad073e07842ca8069079e44a46948623064e041411c8307010203bc787819b0226385c21580c70192017c2fe838d07e205dc09281b1069213dc2da81f5216505de0bb8201148e2f84608884b164508061ab81f5154d02062ee862101ea13740b6808106fa147c3cc8e4883ff27fc52389930d762912034c4850039011600e81050072092c022820103fa34a40ff8d35002602dc034424ba2ae1074310873b1a3e17741b14045a25200e411c8327008a028669782b6808b00e411c8105008a03bc78781110226004401380b5019202845e68386808b00e4082828d008a092a146c039047200743768027056d08e6033801c82ef38547d281351eed048e2ab839909dd007640b801c8147048c48780ff11f501a60508069014503ce7ba8f9502423d3200ec417051a16ec0829129064e019400e812503ea20340bb81fd004a044407941779d1e04b472f412593fe03ec488401d901a0a348948327003a27fc0fa841700ca08e470a8e1b0402070452783410b9d007620b8065051a16ec0829129060e007448881f5059e33340e981cf12be23bc2ee81771c4608f42808aff129d0076406841700ca0a348948307024a388c2808ab30c9a07d411c83731c2a08040e0801d06820d5458c4125882e019414685bb22520c1c14882e5024a267a172d129060e2b141b582e90e1619843f782e486d7074c172cac106d6064a148d129082e019414685bb060e07d440882390e161ba43eb822c851b105c8948327020a01946848a4712c203ec20b8be10a02090e4068e2283f3074c1d382e50e161c3433081f88457218c1464105902e04148ab8651077507c60d182911489068e0e98394820b) (ReplayFast.packedGroup 6 0x3c6ca8f170432355200fc6350c6e06b46d84019839e278200ac01f002a0064112801e802b005400c800f043e354200fc019001e321400a821918f900663378c9f1a8e04a4103401580320054023801f001e18dc30c86150c6a18ec0d785a322fa336a00fc051008e007c2088c9919c218dc31a86390c7606bc0c883e50292045c683405180a231bc0968c7880a304d40988cca808f003c64f8da501aa003c31b866f0c7606e40df824f03cd007e0c7801f031e18dc31d846d008e327c066805107860eac26f80bb1a1903561068d7a817719bc08b8206808f18dc31a81ac8033011c00786370c7219bc31d81e707861e241e6845501a9005605f8c891b62003c1128d94801f005400786370c6a10340d68c9e802b005400c8f1d01750056007818f003218d431c80151bba0ffc41040158c72003c0c780190c6a10242008014819b10242028dd08177003c0c780190c6a18e40e3851b00a3372c2038dec803f0bb400f8d111925007e1fc8401191d005628d8dd6801f005405d801f001e00643e6913b021e332c1108c6e802b005405f820104b236c200ac0510046038c05f814f040200541bd81a10425014631a80e30c6e18ec0748051040a03340d281af045903a60bd80e9040b186430a80cb057e0a2c11740e98c6a038c00c86370c2e18e4337863b019a089c0748d2f09d6060c08782410bc60812113c6370c6a358c0d781a587c6002467c417b829e038e31a863b0c6e02d405c80e3044e0b040d2817b00a234b463e8129199d05ee31d863702f618d431d80bf0465089e07180bf0c6a18ec1998d37044e04a436342238b4606ba0a7c6370c32185431a88631b060b1c0a7828b035d006605f8018834b18dc31d81a51026079a110c11d1989084e1108cfa840b31bc08e8cca8033084c1028619044600640198d928033088c00c82c1057e340c11880c9103908c600c82c1057e340c31a863b065e32241bd8d370e8e047467d42238c6e18d431d81ad086d084e00c86370c6a18ec0f3821300a208ca109c63702a9006611182130cde18ec31a8323040a186414e882b0032364c11c422381d6081431d863506460cac6d586190c2e19bc4f58223046206fc1598a0c8427008c31d863506560c8c31b81e71aaa084c0f68c1704b60d446d542418c6e18d431c863b0322331211cc6350c6e18ec0d68cf4845f187431a829d05320a7c1a0822308c63702102c6370c6a06bc102822c829f18dc31a863b029d08b631a85f508c637d2110c6d11911081612c85f51bea292431b82050bd6179421c8c56840b18d43c542018c7618d419741ff82f601420fec0ff1a7d07e611d8ca8831f063c165818f0d0217bc00e800b0a1e145420b8b8d1be609520f4c92b078907860e88c58834f0af48e1830c830f0ea45838651071627c20bdc67f04b505e638d8cdf0306113c278830081131a0c605407580ea02220bbc72f056a0ae44de416b8062198a015c02b0abe07a20b4c3a703a6059605f81f90c1e18442b988cf08690206694808082b31bc45bf40718bba01c4196415582d6207a0a9c68315dd05460e783bc82431a04029411f8d06010208dd0c9081a3b3a082c1a912b903d605f879a8153146400e40738a2a0072035c3290781014e2118c4700d60074029406b8082296456b8423188e01ac5ce85110a2e37c460c404195ae0c4c020805280d701ac2118c4680d702fc07a806507ea02a40058a5915ae0b3c03585dd188a277c2e6830280d70fd4054800b14b203d40398ad7059e00746248ca9073e08ec285806b17e502a65b6807301ea0c8452c80a9020a2fcc07f89ad1832124408d82cd0bba072c624839f05b9046e60c8bf314b2277c0e78318820b1cfc03940f5986a171c1fa8e6916da002c52c8ad715b23102039c06500e630d461d8ad701ea0fd4005805281eb296418581f50b760bd40e9839a811702fc1174073988a2b5c61d83f500e617744ef868904422db40058a5880e707d4039808a81a7328438686bf0eb21a4415240a98a0a13ec62389ad183101ae2438db480a739a45b640418846311c39c804103ea30ea020c3270e720dba00acd3d01a600e4035837f058202a48ba912d0026003c00a82f301ea177c0c180530082178c06b8fb51f1a3ec449381d30bb22f442208fb28083144c02040f580720dfc1799175015201ac13f859701ea046c49380ff085a041208dd04f025a4372082c27d097d03d67da8f8d041206fc13b40d3881a0dfa054c16d22ea322a035c6c1160e1884035837f058202a43338169131a036c0c785c101a502a61bf8b071a6a1b0430f8635030e0812035c6c10ca62314801904f022a3ed202ec15902f900360068b4300c21b4c02e85550a0e0412030cad100160554245848300c20de2006c555001a0174369800b18d6143407a8182801b060c0be80e11cc615542838335023601ac0068b950151046e635806b030603d47318f3c801b0cd48b680250022060c1df8c4318d630bc568806b17b203d40068c65073e054a082cc2f0aaa13cc0be8ca30282310c1df8b9715d903d6070855515a2146c2418105168612d41be837b063a056407a4105817e30bc0be8aed02820d5442440f58292069a054cf0b091901ae2aa8489090a146c6ec806b0306113422b87b115fe0efc1ad405d981203fc604805d06f60c1c0548b4324ba))) (q (q (ReplayFast.packedGroup 6 0x6de02384e0836b011c24e41b3808e2eb20d4c0470f190636023818c834f011c1874195808e06520d2c04708c506660238b86832f011c8954191808e201a0c4c04711ad060602388e482f7011c46f4179808e30ba0b3c0471499057e0238aae82bb011c5ec4157808e252a0aac047130d053e02389f2828f011c4fb4143808e31aa09dc04717b904d60238b468263011c6194105808e2bc207fc0471685032e0238a70814f011c576409d808e262a035c04713ad006e023801b1ada1baa032c0470d1d015e0238a7100d61b4a004d2590011014e24f801480a30d340dc81b4808f0144029805700a2011c2ed865713d6034c2234053890a014a02bc051030a011a028c05100ca1b6a028c05100a604c402380510cd2064c02b8c130cfe04142d380bf04b20e4c32e87a90e9a1a144c48c311662302a032c051008e19a40c980a7039619fc12c80bf22ee1d2403281990726169c32e87a90d661c1c6ab891d13520544577406580a2011c33489eb0326029c32b80ff088d014602380a70396195c00a80650452076402880cb076a011c4f58029045219fc0238259017e195c342878b16be02745778493031e0c241a6855d1491032e05386570452014405f8259072627ac0148229036d01960328047187a029a032c67f002a011c0538d45017e195c47686850db61e2c4c48aef084a02340328a491a5207d413b8f351bca10ec06580c9004e45dc3d1816705d63c1c1a3847e80cb011c05388ed1a8a005433f804704b2195c34286db0f162624212808d00ca0d747a34105808e079402940ff82c20604380405783c6015a076c8990029036e251801481a3125400a409b8542057a04bc1f51801024e1d0818e80e319b4335890717c605fa014c029032601c40c182bb0126056c0144071805225bc49581930bba02a404b8ca9014e07bc03840978052064c0c18039012709c444940298622024c1be81d700520a9c27e40298052024c568837d10521d4a049c02901520afc03c861f0c4e13b4049841109a5024e568855508e6152c10e407981a2027a014c92b120602fc0c18135005209d40d387028053002c07f890300520ab40a6821904d500a61be8135003a240c0c7892b00e60f142a9850f017e060c01481490cbe026c04b8ad10e060414049826f00f2263c2388ca3101e0d1c0ae80db02660d4c07640db80c6159c06d41359206002c05f8183065e00a61bf82bd04ea027a010c029004104c648f85430332155c0d9410182021f52096c1d505d10486344802b80562d9208fc5c7031d046e26783ba80571a045b3400f801e00aa082c00f031103fe007819681eb003c426403b801e00ea049c00f012500de007803681db003c53940e9801e444a071cc6b161631a2069c00f18ed02ee0e98146813f003c3384065831e014c032809f04b2072c32b867f0d0a1d046c78aef01da350204fc047014e330c023809f00ca014c0c780a70bb6096432b867f0d0a1d045af8d6d19be11148a3861b1b1e13fc5a2862b035619740bc87a8813f011c0538cc304b20194029818f013b195c1c481b680cb0c7c029c67f001627a2023c15513d50106007813f0ce1005600a8694803f04240e78e2e802b02ec00a801f003a143c0a485151206063c0208ab517be01940848e450b9a2fba020c0530176063c1d0809f002a02fc07f801d09e632dc3aa86ab24ba143c04e86990082011c032813d01a604245668d7314f9034e00a801d0a1e2c846b98c0e808302ec0c780411301027e05d800b002a007c00e850f0292240c0c78a01148601940848e450b9a295a04ec0ff039e1c7a029c015003a13cc05d800b0a1e14540298aa914562eec5e182cf01fe02fc0848ca10d7e038c09e4053801e005400e8515003e143c27980bb0016063c029809d08b635b45288acd17d6303c6e482cf17fa03fc05f810901a6200a04ec0e91206027c43080f50139027e00e8515070e177c04f81e9000e2e9a07ac00f06ee060c4498ab6813b003c1be8d8303060ebc04e85290ce103a64818cdf1256224c43083771b060eba071c0bb01ab01940c740bb802a146400e869480d7179c44d4041934204244e84015802a2a8201ac3a5031d007e01a818f00d6007c02082d8806b00d4035c04116d500d64d6806b006a25a4020893507ea25741e483d512da16cc03282b9023500d601a83a880d702ec00f804100d502ee06a80fb006a0fd4020806504861404704403581aa02fc02084f30a1e145405d80e301d200d40d487e90d7a357464a875515f61aac1748b69039e0cec4db80cd16a900d6020803481d301040828b6281c7019428a80d5017638441fa880c81ab007c4d68a4309f6010450b88ff0352280408480e30a2a0352071c0bf146e050c09d8b3081ab007c52b801f135a290c500810909f60fd48ab81570ca216cc52940cd801e14aa05dc0fb01fe2542020c121008101462ee8aff04be0d64018831f1855010602080151885010600f801d09e602a40c785150a1e010447f8a01146e290c0a18b31021202fc4c14041824200742878c15008204846f58ad2808f074c07a4041803a1454054818f09e6007c4a88ab5028602fc08488110e1a1a844c0401f802a010444380470b7e007a023c00b003f010408f8432802b19fc029400f840202fc00a86370c32185431a801f082636c411180151b62) (ReplayFast.packedGroup 6 0x164f680dd00ee048c05f800b028601443a580050e22036c0bc802f01fe1b84053405196be27b400580d7007a12ec25b839f1b32014418a400593da01dc06e8b5f02460b7c0ae81430e961d543b0869b000a0382091c9a3017101de06e89ed007a2d7c3698077017217740df80ef82b6124c6548c4903960e7c43440778da627b401e8b5f02ba053c03b860f017e353c17181790e0a1c3400787610d1a1a4407f810f024a0cfc04880ef001901de0a786d3039e1b4c091815d16be01dc04986d313da00f40a182e70e0a1d8409b8179001e049407f84931d4a19cc07041378922191c2be41258a1a08042aa40778da627b401e814316be048c17381dd0e1a05e43488de10402003468f807682470b3c05340dd93da00f45af815d008e063406e81230da606cc0b24123808e03740a781d102ba2d7c4f6803d01f6002c06b84650f1500160a7803d0a6e14e4006817902aa001419f80fe81bb27b407d8047007a050c0ae8b5f02d21b4c00580d7086a1d443a5868b0ec203743c5855b084a19d43de41038a421e2a06ec047007a03ec00580d7086a1d2c0a1818901b605e4323878b0ab615f400480a705a603fa06bc4910926036c0bc40d18f1604dc3a040b583e60054068878309d1016e2e081c2801327b40048163016a032402d8631040a0052004c9ed00120afc1af824508f237fa004c9ed01ae20bc4f6866b032603ec4098207001211b4235821101a1035e4f687530015017614383b280af003c06b866b032603ec32a80570bae002c28683e50246040c151875280af0cbc335800f032602fc069803d06fe09cc1148f8c801f003c0ca80d30bb627b4092805d00ae0aa405f8061065e0a3c06a87811d5d0176007819501a627b44d881250322176c02e878b02de00f40db80dd0942067a0c8c1f30402058400a4011855e20ba007c9ed001e029c0a1864913622d7c0178493000a0b3c0aa81a905be19ac3c581bf10060b0c382839f0afa15742ad81b9008e337c0db809300a23662007c9ed000a19ac01e8681028e02fc340810501221e2c401870b0cc2094437d811519be011a002c0050e820b540c8866b13da00bc11580cf0d8606ec00780111ed500163a0866b13da024407d803d19be045400241bd8016079a0ddc02505b606f40dd86ad1ed506be05f82e881bf071c0a3408f99a61e2a030c08f00c2023c16a80d7058a2bdc079839d016e0cc4275820a811f065402e80df046a138c289808f00a5037e4f6805d01be00f43c5817d02de05040b081b70e82067e05f81cf05d22d7c4fc87048323175c0c8419581a605f406b85e0811f1554047876a82fb035c00d4171a2ee0ec20b7c0b301af00a44f6407780ee035a05cc0b901f617740ad8185007a17d40db878b043206942128fca82b707bc04f412b837e045a05cc0fb0bba00f409580b909d608f404f412b82b603ee0d7803d034a17d47e84077822a0242017c22b00ee00bc048816101bf03740bf4077805e0184048402f83de02fc0178cdf00ee0cbc24280fa80ef114c017c115005d010e10081f30a1a034418b8014805f00bc3a0803d02de00160218004805f02fc01e82df065e037c40182cf0e0a1c4403b820106f60d2c017407781be0454455807681bf037c082407780ee0832041cb5f0e1a1a44041402f817e00bc4588130822f055407f883b02f100be05f86810e8200bc0bc4115816602340db410f8442024c25e40df8d02029a065c681031100f601e80df0152032c5af403d81be02a401e80fd012103be29b80e18f7a1e2a06fc0cb001600f422e40c3801617740fc40a5881a0e0c037407f801631fc08f814c80c7002c0d8821b029900f60c18ad1005205f407080c3007a466c8b78003002202943d98485053a0aec35b403d8052060c070809f08ae00e40528769002600f4054876f02e100f601e81830052027c22b876901c2029401c80df072205f4065800d067a066c031807f008e07dc2da81b881bf00a40be80c303061554286850f00160376197837b234e037a03fc07f01ba0454733856d1cb90376717856d1c7501fe094811706ea15b47ed403d8aa603741be818302fa067c047807f013e14a401e801101c2153c00e8ad1063a03ba06ec18301c2023c0be819f00522b4425a812b090a0374474801101df084c100810f01dd04ae2a7801d025503ee0ff81e7035a41da065c07303c203ec11681950195037e1bf809f01be09d4147422d9362060c15d817d033604ba0f0c073025603ee37e81e101f606564d8800b0dfa144c034832481f701cc065c1950d02032c07d809c8453011c0e98740831f16ec0c7422787f2063a111c407031d0886280818e843b0f540c7421b8b9a063a10cc51d1bc9084e28e916c802b131c00a420d898a00520b1c1630029081e2a28014840b151c00a42018a8600520b0c161002907ce252801483df19a400a41eb80e60cda0f4c0bf07b1070e05f81c2824b175c0924137817e04da0f1c0bf04350786014888c833b11b43af407d8b2a01f2061c19d0185076605f8302824b373c0f9405980b2018c0928129022a38bc1048e30824b049410f83de83af384c10a8f86823b3fc473c811d2075075609d80cb02d22cb2023c0470dd5038e02380e2838f011c0f0400d808e003203ec04700f906fe02384b08143011c05040d7808e035a0dcc04703d5)) (q (ReplayFast.packedGroup 6 0x1e0298045000e0156061800280a7003c02280e501aa0ee4022803d043a03e41e48e1e80a302a40014047800602a408f801b001e011c028803508a1001e0018387101a001a028c0030036007401e800f09e6226c63687790d2212f42284047808a006c01e800f149628f424880351b7a226a022c0030a1e0072021c00f01aa047c22f81e7120639f201dc90b000500de08380318346075a017c21b036100b67de82251c350006001801d0a3219ac052814d005a00a400082fb044e223417b402d8036018c11e4007803601fc11e40018006187c36083d1000e240c000846d083e2f348e186b6803701cc0014015830604fc41a401385de000a007c97d0005002e4cd80030576002c0048365002e00c4481806d00de05ac20689b10ca6004c05b918d05e218c401d8037001e004601f8172801f0a141c2813901fa02c2006c9ad0005002600180090ca6005c699400980060c6c6994005a252000e4f6800d000600140f7800f0a82064c00880ed028a0022008c0050006014c0ba400f801a0014017400d817e1e2c006800f000626c40a7814302f203fc08580a6801b003400780b301a206d2007c003000a014c0f7803d001a1d040c9878b008e02fc2ad81e9008e000c07f81c303a606b41fe8d64800b00f400680031362010c00287410052003c00885390d0204aa008c00f000a00a4001878b001a1d0401e817b0286027409a80bf00b601d4023836d0275003e002878b001a1d04021803d0cd603340c980470ab6003c0f48142801f1a040ae802d0ec6040a002c0b3002a001400d8044800b000c007800d00221e2c3a08005039614d40ff4005817e00f41748705241a06d4168800501b1004600881b6802b02fc00a800d0e8100560288003090a010c01e89b1039e06bc38586e9002a050c0538539022e19ac66f878b008e06b456c4015839e121415a821b00290146008800d0fc2055c0ae815f022a0942008c43f00220116001800d03d60cbc4ee4011801a1d04048808d007a00340e781af0e1602bc00882628087000c4d88064805b000c4d8814302f2029c24b81c8801f02e407d800303ca03ec0dc800d000626c40c7800f0bea0694841802d0b1e31c4218402d8372063c00189b1220608740b381cf00d5003e0dc818f001a000c4d8917707de00b410e8167001e05e2016c03d1f8d003e00189b1001a45dc1f780fb0372063c007803d039600b40dc80031362051c03585e9043a0f2c881402d817e0ad4174870b0dd2005606a808a801f1cf4001400d8006002c006800f01960d9a007c00b00fa1214093851313620e5a006c003001606041b38003095e02740058485027600f468f84e5028d000e4f68003002a00340058045028e2cb415a80bf001e16d42e081b9008e22ec09d803d020a0a5c0508131034e225427c87510e961d5405787110d3204f410f8215005a0c1404e82d300c204d2007c045165a003c0988055000600540a389ed007a22543a8869f0c09003e0068045020a27b40058003001e06e4229813b0f161204021400f93da000c0068015008a051c0078135056a002c14b8051008d01564f6800d001601540d28297008a000c00a8147056a069c02b803d13d9015e7d6818b1ec50156022801501be011c59689ed00aa003c09880e30ef21a4401e889480ab011400a80470006051c15a813500a309743c5400d801a1ccc001401580061a040288015165a04ec4f6800d0e82268c02380030b82002c01e805505c21e2a02ac4930922036c0984051817227b2022c681000500564f6800d08a61d02006c01500061a040cb89ed007a003409d8cdf008e1e2c2ad81e8801b02fc00180450166003404889ed007a073c6e28150808b00540018681032e27b401e82df017203a40ea8b5f008e02fc2ee80ee802b0b4400682df000627b402a80bf16be0b8c3408d4f0e1a04c43488015028e02e402281b703aa043c3258046808b03a42428044802b003416f8055017e000c16882e30e1602bc340809102a204ec24280d504360762006c9ed005227b40018681016600f405f81cf056a0ba438580af00f6098c042817f033205044f6803d02fa05843c5819f036d00163f98dae800700145af89ed007a01443698057030a176c0a780d301fe005466f800d228e186c3c584450c5607bc11b81bf192a212c0e28179073e0d2c2a481ab000645dc056401593da01443698b5f02aa02fc2ed80d301fe06140a7803d24ba1c149068c9502f201dc0f982010f1621d400a4077a41a052c0474057800a014436989ed007a2d7c023805700ee055405a80ff019a053c05f8315005e020c09640b582f21b4c0df8c9480ef011c369803d1256006c05f814f036603fc3c5823701b21fcc0e24057808e014436989ed007a2d7c02b80ff00ee003405f82011096121401a407780a21b4c4f68b5f00ae03fc16880fb008e055403b81ef01b608040748035016a06cc27984cc80ef05544f68b5f00ae03fc02886d30926052c03b80bf028619e4080407782aa1b4c01e81bf1071014622989ec800b2d7c4f6803d00a2001444a8178800b27b406e80770246003c07f80050372053c0a180a7042e1e2a028c005037227b406e80770246050c3a5871100a2003c07f81e3014d01463a587610ea21a2c00281b913da037403b814302ba05e40818123029e00bc07f87c10f15) (q (ReplayFast.packedGroup 6 0x6c026861f091e00340038065000601440078fb900fa01bc03a8077047e016a007c017001e006c009802d05aa006403f802f06960d04122803300e6033c01383711ea63e6c17e80808067006c01682d5005e0d2c1a08245003201b405e402f805a006401780bd010a008c04180e70efd00be00c82d5005e00c603584eb019d00be00d8341007e09140398172805b0144021802d00860144017803302da3ef47cf82091f1d00be01180050086014400680650226013a009c00d00fa01040298017002600ac08484f900620194028804300d2401200fc07d00a500762da801c80370114002807d007a006c00f804700a600ac27c804b011e0264032802f0b6a432a025c6810035011e344801a808b005c007402d805a00fc7be402d805a3eaa021c04500bd006e00b801b0062054c00b801b001a010c009800e808701f4018800d00ca009401e80190406010c084803509f20222021c00d0dad00d68098ffb041e3fda018c07d001a014c025802b0026000c00c820309f2010403291690085006e03e800d003601940148051006a014c01880410056010c023809303ea13e48758f11214500d601a8045869e1cb201ac07d00a6006c032803d00a23ee47d582b100ad006e00b800d002629bc341804a802f006c01a801700b900d6341801b802e00d400b868915dd005e167801b00fa014c0228016803701f402987d90e1a1a4458480610fb21c343488b090036018c030c6890dad017e0498040800b001402640478d0617ac2f4804680af13e4110801f13a9005e006802a800b005c002404d81220012022c0bf1a9d00ee0308004806f021c02683e10025009e7c285c91ef23c5c1078f76804b00dc002c03b013604440788027004a044c06480c71e1e066c002804500ae07ec2fe805f068602fc04a807510d9001604d808b000900060d0800100a101e603c803c813700142cb812e811b008c046408182a6010202dc09b01022ac200bc05b002e00da033c41500cd017634080408003000402e409b8002026a001c3210005026600081870005024e000815881230c6c001408f800205da046c001182d022e0ed8002810b000407540238002008a041c0010131020600082a080ff00041d9407d8182000a03dc001070901de00085aa80eb00040e6407380022e8a037c001050901b6000889c80d7000469540678d8a000a032c5190005018e287800280c3197c001405b8ca6000a02bc65100050156000890c80570004015405380021fa2028c00106c9012e0008a1e808f00045bc404380022dd2020c001153500f600082c4806f0004194403580022a7a018c00116fd00be0008b768053133c001401f80ce000a00ec003135a046a00dc8170005006600080f2802b00040904013802e004a007c0010ec9001e00185dd0026005c0ef85191199000600180a9003e006400081850006011c000801d0032177442e8029001e006c00a805103620c1c00384f300a6020401b81cb0672024c5568bd5031e209a000c003005201440238307000e00742798001005e0b3c4538093006a2f3a017c00f0036005402881b10086001a000c019000203a2014c003002a014400e800709e62464014897503a600d40fe4029803200040c94019800600540288007003a13cc00c801f005223dc48c81cf03f900a60018051008e0c1c003801d09e6229c19c82cf039e269200fc05b0005006606a8003003a003c00d801500a200640d8801f135a165c0148e2722ee08ec11383ef1c3d007e1cf801900a2001c00d81cb039e1abc4e58093138500660288007003e074c00c401f8006007c00781e70036005400e8031005e088c2cb8e128063003c0f3803d1f2d007e001800f008e079c00d8015003a0c1c003801f008210641eb80311f2e028c63f804b0db900c6014800f003600540178031044a14cc7c54041801e006c00a8f91005e41fa014c00f00360054709802f1cf9007e0018015008e0c1c003801d09e6003c0f68055117a23ca00ac003015203540308903135a052401480510002001c007801519be079c020803515b6278400f8c1e8083000c00780290002005466f81e7008202a406a8903135a052402880071d8a047408f8018802b000c05480d500c2240c000809f007a005402b80931c39015e00180a901aa00f400e8047135a0144183800709e62f1c02b8aac80c3000c054805b807a007402389ad00a20c1c00384f300362ae45f280d500af200c08480ab0e19014600180a9007a00742cb805080ab001c007801b0175014e001801b0536000c14a801c80a3086c06a8e26808f000c0548046808b1b040014043955a05a456d4007800602a40038045001e006c01e80431b5a450408880d51c4e383410d8a4b02122822021c003003a00f406a80430b2e3872021c003001e035400e80470002197c022803d0b2e389c1138e1f033a03d41a283690085011e001801d007a02fc06a85971c31010e0038045001e006c08f80d5145a291451c8a0301260e0200ac90300360f1c00a81330179001e022800f000e00a40288043120600040a48cdf037a086c23081f103da03540848e4480870004028800f000e00a466f8a5b00862652003c0030152011c022800f00a601540038a5a80ab0154001800f00b5001e0018053008e0114007800700ae016e2ed8ca902e209b202bc00f09b5) (ReplayFast.packedGroup 4 0x4a000c04680510032000400884fc8007002c002801f01fa0094001800905aa0064067807f0026003c02a800d00ca00ac00381090069003e0128003019e0b5400980090032003a001c015000a0094021801f01fa01ec006800300ea05242da838e802b002c0028025001a0134003803b002a3adc0949050802b001c01f9050802300c4028400b8d12002a007c07f0029002e00780170016009401e80210a66008c4958011018a01645b7810c802300f401c816d00e201e2005c04300a2002c00881188017009400d82f100920704043800b006e0f8c033401b804a000c6944017804a0024007801905aa01fc0678013002b019418880f680270994041400f800a007c07e86831311001e03e805309f200aa002c00f0d02006c002866b002e0054003819314bd001e00a801300360014007800905aa006403f800d00ca001c6118c4f15be16d400e4015804a003c00980050036003416a807f003200243358065091e005403e85c1003a2b9455e8ab109f208fa00ec07d0212404c7fc84f9012d004e002802900120092002c045000a0114007801b001a000c0038013001a007401384f90029009e03e805100de17d414490ec803b01f42e085b5003a13e45fa4013808a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31088 : (runProg 6 (evenMask 217) (s31088,get4 s31088 0) p31088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31088 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4294,Z7253,(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R Z5319 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1828,(R Z5782 u127 127),Z1828,Z1828⟩,⟨Z2885,Z6718,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4570,(R Z7562 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5426 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5980,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6806,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z459,Z4946,(R Z7830 u116 116),Z459⟩,⟨Z1363,(R Z5517 u117 117),Z1363,Z1363⟩,⟨(R u12 Z2257 12),Z6202,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3534,Z6903,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z5050 u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1659,(R Z5652 u127 127),Z1659,Z1659⟩,⟨(R Z2610 u116 116),Z6452,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3789,(R (R Z7075 u74 74) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4352 u91 91),(R Z7299 u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z987 20),Z5350,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1873,Z5805,Z1873,Z1873⟩,⟨(R u121 Z2955 121),(R Z6742 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R Z4646 u127 127),Z7599,Z294⟩,⟨(R u71 Z1167 71),(R (R Z5450 u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6024 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z6829,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z553 12),Z4967,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5551,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6264,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,(R Z6939 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),(R Z5214 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z5695 u120 120),Z1723,Z1723⟩,⟨(R Z2662 u116 116),Z6520,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3840,(R Z7100 u74 74),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4411 u120 120),(R Z7413 u80 80),(R u65 Z65 65)⟩,⟨Z1047,(R Z5381 u127 127),Z1047,Z1047⟩,⟨Z1931,(R (R Z5834 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6760,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4706 u127 127),(R Z7695 u116 116),(R u71 Z327 71)⟩,⟨Z1222,(R Z5475 u91 91),Z1222,Z1222⟩,⟨(R Z2183 u110 110),(R Z6096 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3437,Z6857,Z3437,Z3437⟩⟩,⟨⟨Z599,Z4994,Z599,Z599⟩,⟨(R Z1495 u94 94),(R (R Z5583 u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2427,(R Z6328 u80 80),Z2427,Z2427⟩,⟨Z3671,(R Z6999 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z851 65),(R Z5257 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5716 u127 127),Z1757,Z1757⟩,⟨(R u20 Z2679 20),Z6598,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨(R Z4064 u91 91),(R Z7152 u74 74),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4490,(R (R Z7486 u80 80) u116 116),(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5408 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5867 u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6782 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4730 u127 127),Z7769,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5499 u91 91) u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2225,(R Z6154 u74 74),Z2225,Z2225⟩,⟨Z3503,(R Z6884 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z635,Z5024,Z635,Z635⟩,⟨Z1582,(R Z5616 u127 127),Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R Z7050 u74 74),Z3733,Z3733⟩⟩,⟨⟨Z909,(R Z5300 u120 120),Z909,Z909⟩,⟨Z1794,Z5756,Z1794,Z1794⟩,⟨(R (R Z2821 u117 117) u120 120),Z6652,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4231,(R Z7192 u80 80),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4311 u127 127),(R Z7263 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z974 20),(R (R Z5324 u91 91) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1838,(R Z5786 u120 120),Z1838,Z1838⟩,⟨(R u57 Z2940 57),Z6724,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z262,Z4591,Z7572,Z262⟩,⟨(R u7 Z1137 7),(R (R Z5430 u91 91) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5990,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6810,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4951 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1395,Z5524,Z1395,Z1395⟩,⟨Z2270,Z6220,Z2270,Z2270⟩,⟨Z3566,Z6920,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5055 u120 120) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),(R Z5669 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2619,Z6468,Z2619,Z2619⟩,⟨Z3806,(R Z7083 u74 74),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4364 u91 91),Z7320,(R u65 Z33 65)⟩,⟨(R u20 Z992 20),Z5364,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1888,(R (R Z5811 u117 117) u120 120),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R Z6747 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z298,(R Z4679 u117 117),(R Z7610 u116 116),Z298⟩,⟨(R u71 Z1174 71),(R Z5456 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z6839,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z557 12),Z4973,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5558 u127 127),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2334,(R Z6288 u116 116),Z2334,Z2334⟩,⟨Z3620,Z6955,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5221 u91 91) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1734,(R Z5699 u120 120),Z1734,Z1734⟩,⟨Z2667,Z6532,Z2667,Z2667⟩,⟨Z3859,(R Z7107 u74 74),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4440,(R (R Z7442 u80 80) u116 116),Z88⟩,⟨Z1070,(R Z5386 u117 117),Z1070,Z1070⟩,⟨(R u104 Z1951 104),(R Z5853 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3031 57),(R Z6764 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4715 u117 117),(R Z7716 u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5479 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2189,(R Z6108 u74 74),Z2189,Z2189⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩,⟨⟨Z606,(R Z5001 u127 127),Z606,Z606⟩,⟨Z1499,Z5588,Z1499,Z1499⟩,⟨(R u112 Z2432 112),(R (R Z6344 u80 80) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3679,(R Z7037 u74 74),Z3679,Z3679⟩⟩,⟨⟨Z859,Z5271,Z859,Z859⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨Z2683,Z6608,Z2683,Z2683⟩,⟨Z4079,(R (R Z7161 u74 74) u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4503 u120 120),(R Z7499 u116 116),(R Z189 u76 76)⟩,⟨Z1106,(R Z5413 u117 117),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,Z4923,(R Z7780 u116 116),Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5504 u91 91) u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,(R (R Z6164 u74 74) u116 116),Z2237,Z2237⟩,⟨Z3512,(R Z6888 u74 74),Z3512,Z3512⟩⟩,⟨⟨Z649,Z5031,Z649,Z649⟩,⟨(R Z1603 u127 127),(R Z5629 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2560,Z6404,Z2560,Z2560⟩,⟨Z3750,(R Z7056 u74 74),Z3750,Z3750⟩⟩,⟨⟨(R Z913 u84 84),(R Z5304 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1805,(R Z5760 u127 127),Z1805,Z1805⟩,⟨Z2830,(R Z6668 u116 116),Z2830,Z2830⟩,⟨(R Z4251 u127 127),(R Z7198 u80 80),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4324 u91 91),(R Z7276 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),(R Z5336 u117 117),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 Z1849 104),Z5791,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2947 57),(R (R Z6733 u74 74) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4602,(R Z7586 u116 116),Z269⟩,⟨(R u7 Z1145 7),(R Z5434 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6000,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z6816 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4957 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u12 Z1400 12),Z5537,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2276,Z6232,Z2276,Z2276⟩,⟨Z3572,Z6926,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5677 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R Z6488 u116 116),Z2634,Z2634⟩,⟨Z3823,(R Z7087 u74 74),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4384,Z7326,(R u1 Z37 1)⟩,⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z1897,(R (R Z5815 u120 120) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6751,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4688,(R Z7628 u116 116),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R (R Z5463 u91 91) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨Z3386,Z6848,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z561 12),(R Z4978 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5572,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2345 u110 110),(R Z6300 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3645,Z6962,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R Z5231 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5703 u117 117),Z1744,Z1744⟩,⟨Z2671,(R Z6562 u116 116),Z2671,Z2671⟩,⟨Z3868,(R Z7129 u74 74),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4460 u120 120),(R Z7457 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),Z5391,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,(R Z5858 u117 117),Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z6770,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4720 u117 117) u127 127),Z7737,(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5484 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z6116 u74 74),Z2212,Z2212⟩,⟨Z3455,Z6868,Z3455,Z3455⟩⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1560,Z5596,Z1560,Z1560⟩,⟨(R Z2453 u127 127),Z6358,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3712,(R Z7041 u74 74),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z877 20),Z5277,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2735,(R Z6622 u116 116),Z2735,Z2735⟩,⟨Z4091,(R (R Z7172 u74 74) u116 116),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4519,Z7513,(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,(R Z5417 u127 127),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5960 u74 74),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6794,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4929,(R Z7801 u116 116),(R u65 Z427 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5508 u91 91) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2241,(R Z6176 u80 80),Z2241,Z2241⟩,⟨Z3522,(R Z6892 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z5035 u127 127),Z653,Z653⟩,⟨Z1614,Z5641,Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z6420,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3775,(R Z7064 u74 74),Z3775,Z3775⟩⟩,⟨⟨Z917,(R (R Z5309 u117 117) u127 127),Z917,Z917⟩,⟨Z1816,Z5766,Z1816,Z1816⟩,⟨Z2850,Z6700,Z2850,Z2850⟩,⟨Z4266,Z7207,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4334 u91 91),(R Z7293 u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z983 20),Z5346,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1859,(R Z5795 u127 127),Z1859,Z1859⟩,⟨(R u121 Z2951 121),(R Z6738 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z288,(R Z4633 u117 117),Z7593,Z288⟩,⟨(R u71 Z1158 71),(R (R Z5439 u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z6014,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3325,Z6822,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4963 u91 91) u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1406 12),Z5542,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u112 Z2285 112),Z6248,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3589,(R Z6932 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R Z5207 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5684 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6500,Z2657,Z2657⟩,⟨Z3830,(R Z7095 u74 74),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4402,(R Z7398 u80 80),(R u1 Z41 1)⟩,⟨Z1038,Z5376,Z1038,Z1038⟩,⟨(R Z1921 u117 117),(R Z5829 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6755,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4698 u120 120),(R Z7665 u116 116),(R u71 Z322 71)⟩,⟨(R u20 Z1200 20),(R (R Z5470 u91 91) u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2160 u58 58),Z6072,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z6853,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z566 12),Z4989,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5578 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R Z6312 u80 80),Z2413,Z2413⟩,⟨Z3653,Z6976,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R Z5707 u127 127),Z1753,Z1753⟩,⟨(R u20 Z2675 20),Z6580,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3966,(R Z7141 u74 74),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4467 u127 127),(R (R Z7466 u80 80) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5396 u127 127),Z1082,Z1082⟩,⟨Z1969,(R Z5862 u127 127),Z1969,Z1969⟩,⟨(R u64 Z3088 64),Z6776,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4726 u120 120) u127 127),Z7753,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5495 u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z6130 u74 74),Z2220,Z2220⟩,⟨Z3470,(R Z6879 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z628,Z5019,Z628,Z628⟩,⟨Z1574,(R Z5607 u127 127),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6368,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,(R Z7045 u74 74),Z3718,Z3718⟩⟩,⟨⟨Z897,(R Z5284 u127 127),Z897,Z897⟩,⟨Z1788,(R Z5750 u120 120),Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z6640,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4111 u120 120),Z7185,(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4548,Z7531,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5421 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5970 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3221 64),Z6798,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4936 u127 127),(R Z7817 u116 116),(R Z436 u74 74)⟩,⟨Z1349,Z5512,Z1349,Z1349⟩,⟨(R u12 Z2246 12),Z6192,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3528,(R Z6897 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5046 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5647 u117 117) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3782,(R (R Z7071 u74 74) u80 80),Z3782,Z3782⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5314 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6713 u74 74),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4278,(R Z7225 u116 116),Z4278,Z4278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4296,(R Z7255 u116 116),(R u1 Z11 1)⟩,⟨(R u20 Z971 20),(R Z5321 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1832,(R (R Z5783 u117 117) u120 120),Z1832,Z1832⟩,⟨(R u64 Z2887 64),Z6720,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4579 u120 120),(R Z7566 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5427 u91 91) u117 117),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5984,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6807,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z465,Z4947,(R Z7832 u116 116),Z465⟩,⟨Z1364,(R Z5518 u120 120),Z1364,Z1364⟩,⟨(R u12 Z2258 12),Z6208,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3550,(R Z6915 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R Z5051 u117 117) u120 120),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5660 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6456,Z2611,Z2611⟩,⟨Z3801,(R (R Z7078 u74 74) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4354 u91 91) u117 117),(R Z7300 u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z988 20),(R Z5351 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1876,(R Z5806 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R Z6744 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4648 u127 127),Z7601,Z295⟩,⟨(R u71 Z1169 71),(R (R Z5451 u91 91) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,Z6830,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z554 12),Z4968,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u20 Z1412 20),Z5554,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6268,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,(R Z6942 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R Z5216 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5696,Z1724,Z1724⟩,⟨(R Z2663 u116 116),Z6524,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3841,(R Z7101 u74 74),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R Z7414 u80 80),(R u65 Z67 65)⟩,⟨Z1049,Z5382,Z1049,Z1049⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5835 u120 120),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6761,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4707 u127 127),(R Z7703 u116 116),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R Z5476 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6100,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3439,Z6859,Z3439,Z3439⟩⟩,⟨⟨Z602,Z4997,Z602,Z602⟩,⟨(R Z1496 u94 94),(R Z5584 u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2428 112),(R Z6336 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3674,Z7003,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z853 65),(R Z5265 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5717,Z1758,Z1758⟩,⟨Z2680,Z6600,Z2680,Z2680⟩,⟨Z4068,(R Z7154 u74 74),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4494,Z7490,(R u12 Z159 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5409 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5868 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6783 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4731 u127 127),Z7772,(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5500 u91 91) u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,(R Z6156 u74 74),Z2226,Z2226⟩,⟨Z3505,(R Z6885 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z641,(R Z5026 u120 120),Z641,Z641⟩,⟨(R Z1600 u91 91),Z5617,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),(R Z6394 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R (R Z7051 u74 74) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z910,Z5301,Z910,Z910⟩,⟨Z1797,(R Z5757 u117 117),Z1797,Z1797⟩,⟨Z2825,Z6658,Z2825,Z2825⟩,⟨(R Z4239 u117 117),(R Z7193 u80 80),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4313 u91 91),Z7265,(R u1 Z18 1)⟩,⟨(R u20 Z975 20),(R Z5325 u91 91),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1844 u40 40),(R (R Z5787 u120 120) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2941 57),(R Z6729 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z265,Z4592,Z7575,Z265⟩,⟨(R u7 Z1139 7),(R Z5431 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5992,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3318,Z6811,Z3318,Z3318⟩⟩,⟨⟨Z519,(R Z4952 u91 91),Z519,Z519⟩,⟨(R u20 Z1396 20),Z5527,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2271,Z6224,Z2271,Z2271⟩,⟨Z3568,Z6923,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z5056 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6472,Z2620,Z2620⟩,⟨Z3808,(R Z7084 u74 74),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4366 u91 91) u127 127),Z7322,(R u65 Z34 65)⟩,⟨(R u20 Z994 20),Z5365,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1893,(R Z5812 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6748,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4682 u120 120),Z7612,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5459 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z6844,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z558 12),(R Z4975 u117 117),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1442 u84 84) u91 91),Z5561,(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2336,Z6292,Z2336,Z2336⟩,⟨Z3632,Z6959,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z775 12),Z5222,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨Z2668,Z6534,Z2668,Z2668⟩,⟨Z3861,(R Z7119 u74 74),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4452,(R Z7444 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5387 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1953 104),(R Z5854 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3032 57),Z6765,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R Z7728 u116 116),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5480 u91 91) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R (R Z6110 u74 74) u80 80),Z2198,Z2198⟩,⟨Z3447,Z6865,Z3447,Z3447⟩⟩,⟨⟨Z609,Z5010,Z609,Z609⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u112 Z2434 112),(R Z6348 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3707,(R (R Z7038 u74 74) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z864,(R Z5274 u120 120),Z864,Z864⟩,⟨Z1762,(R Z5724 u127 127),Z1762,Z1762⟩,⟨(R u20 Z2684 20),Z6614,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z4083,(R Z7162 u74 74),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4504 u120 120),Z7500,(R Z190 u84 84)⟩,⟨Z1108,(R (R Z5414 u117 117) u127 127),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5872 u120 120) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6789 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4925,Z7793,(R u1 Z392 1)⟩,⟨Z1316,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1316,Z1316⟩,⟨Z2238,(R Z6168 u74 74),Z2238,Z2238⟩,⟨Z3515,(R Z6889 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z650,(R Z5032 u117 117),Z650,Z650⟩,⟨(R (R Z1604 u91 91) u127 127),Z5630,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2563,Z6408,Z2563,Z2563⟩,⟨Z3754,(R Z7059 u74 74),Z3754,Z3754⟩⟩,⟨⟨(R Z914 u84 84),(R Z5306 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1813,Z5762,Z1813,Z1813⟩,⟨Z2836,Z6672,Z2836,Z2836⟩,⟨(R Z4254 u91 91),(R (R Z7200 u80 80) u116 116),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4330 u91 91),(R Z7288 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z979 20),(R Z5339 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z1851 104),(R Z5792 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6734 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z270,Z4604,Z7588,Z270⟩,⟨(R u7 Z1146 7),(R Z5435 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6817,Z3322,Z3322⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4958 u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5538 u117 117),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u112 Z2279 112),(R Z6236 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3574,Z6928,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),Z5199,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5678,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,⟨Z3824,(R Z7088 u74 74),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4388,Z7329,(R u1 Z38 1)⟩,⟨Z1024,(R Z5372 u127 127),Z1024,Z1024⟩,⟨Z1899,(R Z5816 u127 127),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6752,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4691 u127 127),(R Z7632 u116 116),(R u71 Z319 71)⟩,⟨(R u20 Z1194 20),(R Z5464 u91 91),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2138,Z6056,Z2138,Z2138⟩,⟨Z3388,Z6849,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z563 12),Z4979,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5575,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2346 u110 110),(R Z6304 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z5233,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R (R Z5704 u117 117) u127 127),Z1746,Z1746⟩,⟨Z2672,Z6568,Z2672,Z2672⟩,⟨Z3875,(R Z7131 u74 74),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4464,(R Z7458 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5392,Z1076,Z1076⟩,⟨(R u104 Z1962 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3047 121),Z6772,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4722 u120 120),(R Z7739 u116 116),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5485 u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R Z6120 u74 74),Z2213,Z2213⟩,⟨Z3456,Z6871,Z3456,Z3456⟩⟩,⟨⟨Z623,Z5015,Z623,Z623⟩,⟨Z1564,(R Z5597 u127 127),Z1564,Z1564⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6360,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3713,(R Z7042 u74 74),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z879 20),Z5279,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1770,(R Z5742 u127 127),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),Z6628,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4100,Z7174,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z194,Z4531,Z7518,Z194⟩,⟨Z1115,(R Z5418 u91 91),Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z5962,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z3217 64),Z6795,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4931,(R Z7806 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5509,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3524,(R Z6893 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z5043 u117 117),Z654,Z654⟩,⟨(R u64 Z1615 64),(R Z5642 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6424,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R (R Z7066 u74 74) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z922 20),(R Z5310 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1817,(R Z5767 u127 127),Z1817,Z1817⟩,⟨Z2851,Z6708,Z2851,Z2851⟩,⟨Z4268,(R Z7213 u116 116),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4336 u91 91),(R Z7294 u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z984 20),Z5347,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z1862 104),Z5802,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2952 121),(R Z6739 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z4636 u117 117),(R Z7595 u116 116),Z290⟩,⟨(R u71 Z1161 71),(R (R Z5440 u91 91) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z6016,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z6823,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z550 12),(R Z4964 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5547 u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2292 u76 76),Z6252,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3591,(R Z6933 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R Z5208 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5685,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6504,Z2658,Z2658⟩,⟨Z3833,(R Z7096 u74 74),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R Z7403 u80 80),(R u1 Z42 1)⟩,⟨Z1041,Z5377,Z1041,Z1041⟩,⟨(R Z1922 u117 117),(R Z5831 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6756,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4699 u120 120),(R Z7671 u116 116),(R u71 Z324 71)⟩,⟨(R u20 Z1201 20),(R Z5471 u91 91),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6076,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,(R Z6854 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z569 12),(R Z4990 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5580 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u48 48),(R Z6316 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3663,Z6978,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨(R u20 Z2676 20),Z6588,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4055,(R Z7142 u74 74),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z141,Z4474,(R (R Z7472 u80 80) u116 116),Z141⟩,⟨Z1088,(R Z5405 u120 120),Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R (R Z5863 u117 117) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z3089 64),(R Z6777 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4727 u120 120) u127 127),(R Z7757 u116 116),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5496 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z6132 u74 74),Z2222,Z2222⟩,⟨Z3471,Z6880,Z3471,Z3471⟩⟩,⟨⟨Z629,(R Z5020 u127 127),Z629,Z629⟩,⟨Z1577,Z5608,Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6372,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,(R Z7046 u74 74),Z3719,Z3719⟩⟩,⟨⟨Z899,(R Z5288 u117 117),Z899,Z899⟩,⟨Z1790,(R (R Z5751 u120 120) u127 127),Z1790,Z1790⟩,⟨(R u126 Z2815 126),Z6644,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4116,(R Z7188 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4551 u127 127),(R Z7537 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5422 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5972 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z6800,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z452 12),(R Z4937 u91 91),(R Z7821 u116 116),(R u12 Z452 12)⟩,⟨Z1352,Z5513,Z1352,Z1352⟩,⟨(R u12 Z2251 12),Z6194,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3530,(R Z6898 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5047 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5649 u117 117) u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2605,(R Z6442 u116 116),Z2605,Z2605⟩,⟨Z3783,(R (R Z7072 u74 74) u80 80),Z3783,Z3783⟩⟩,⟨⟨(R Z966 u84 84),(R Z5315 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5778 u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6714,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4279,Z7244,Z4279,Z4279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4303 u120 120),Z7261,(R u1 Z15 1)⟩,⟨(R u20 Z972 20),(R Z5322 u91 91),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1833,(R Z5784 u117 117),Z1833,Z1833⟩,⟨(R (R Z2901 u40 40) u54 54),Z6721,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨Z247,Z4584,Z7568,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5428 u91 91) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5986,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6808,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z493,(R Z4949 u120 120),(R Z7842 u116 116),Z493⟩,⟨Z1365,Z5519,Z1365,Z1365⟩,⟨(R u12 Z2262 12),Z6212,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3563,Z6918,Z3563,Z3563⟩⟩,⟨⟨Z705,(R (R Z5053 u117 117) u127 127),Z705,Z705⟩,⟨(R u1 Z1666 1),Z5663,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),Z6460,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3803,(R (R (R Z7080 u74 74) u80 80) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4356 u91 91) u117 117),(R Z7303 u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z989 20),(R Z5360 u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1879,(R Z5808 u120 120),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z6745 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,Z4674,Z7602,Z296⟩,⟨(R u71 Z1171 71),(R (R Z5453 u91 91) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z6030 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z555 12),Z4970,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5555 u117 117),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6272,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3611,Z6950,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5219 u91 91) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5697 u127 127),Z1726,Z1726⟩,⟨(R Z2664 u116 116),(R Z6526 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3854,(R Z7103 u74 74),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4418 u127 127),(R (R Z7421 u80 80) u116 116),(R u65 Z68 65)⟩,⟨Z1051,Z5384,Z1051,Z1051⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5836 u120 120) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z6762 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4708 u127 127),Z7704,(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5477 u91 91) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6102 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3443,(R Z6861 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z603,(R Z4999 u120 120),Z603,Z603⟩,⟨(R Z1497 u94 94),(R (R Z5585 u120 120) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2429 112),(R Z6340 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3675,Z7024,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R Z5267 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z5720,Z1759,Z1759⟩,⟨(R u20 Z2681 20),Z6602,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4069,(R Z7155 u74 74),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4496,Z7491,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1103,(R Z5411 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z5869 u117 117) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R Z6784 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4732 u127 127),(R Z7774 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1312 u58 58),(R (R Z5502 u91 91) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2233,(R Z6160 u74 74),Z2233,Z2233⟩,⟨Z3508,(R (R Z6886 u74 74) u80 80),Z3508,Z3508⟩⟩,⟨⟨Z646,Z5027,Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5622 u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6396 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,(R Z7054 u74 74),Z3738,Z3738⟩⟩,⟨⟨(R Z911 u84 84),(R Z5302 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1799,(R Z5758 u120 120),Z1799,Z1799⟩,⟨Z2826,Z6660,Z2826,Z2826⟩,⟨(R Z4243 u120 120),(R Z7194 u80 80),(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4316 u91 91),(R Z7270 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R (R Z5326 u91 91) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z1845 104),(R Z5788 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2945 57),(R Z6731 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z267,Z4598,Z7578,Z267⟩,⟨(R u7 Z1141 7),(R Z5432 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5996,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4953 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u12 Z1397 12),(R Z5529 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u112 Z2273 112),(R Z6226 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3569,Z6924,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R Z5193 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5671 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6480,Z2623,Z2623⟩,⟨Z3809,(R Z7085 u74 74),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,Z4369,Z7323,Z35⟩,⟨(R u20 Z995 20),Z5367,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1894,(R (R Z5813 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6749 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4683 u120 120),(R Z7621 u116 116),(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5461 u91 91) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z6044 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z6846 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z559 12),(R Z4976 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5562 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2342 u110 110),(R Z6294 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3642,Z6960,Z3642,Z3642⟩⟩,⟨⟨(R Z782 u48 48),Z5223,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1741,(R Z5701 u127 127),Z1741,Z1741⟩,⟨Z2669,Z6536,Z2669,Z2669⟩,⟨Z3864,(R (R Z7126 u74 74) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4458 u120 120),(R Z7449 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),Z5388,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1954 104),Z5855,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3033 57),Z6767,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4718 u117 117) u127 127),(R Z7732 u116 116),(R u71 Z333 71)⟩,⟨Z1235,(R Z5482 u91 91),Z1235,Z1235⟩,⟨Z2207,(R (R Z6112 u74 74) u80 80),Z2207,Z2207⟩,⟨Z3452,Z6866,Z3452,Z3452⟩⟩,⟨⟨Z615,(R Z5011 u127 127),Z615,Z615⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨Z2438,Z6352,Z2438,Z2438⟩,⟨Z3708,(R Z7039 u74 74),Z3708,Z3708⟩⟩,⟨⟨Z869,Z5275,Z869,Z869⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨(R u20 Z2685 20),Z6616,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4084,(R (R Z7168 u74 74) u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4506,Z7506,(R (R Z191 u76 76) u84 84)⟩,⟨Z1109,(R Z5415 u120 120),Z1109,Z1109⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5956,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3197 126),(R (R Z6791 u80 80) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4927,(R Z7796 u116 116),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R (R Z5506 u91 91) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨Z3519,(R Z6890 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z651,(R Z5033 u120 120),Z651,Z651⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5631 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2576,Z6412,Z2576,Z2576⟩,⟨Z3756,(R Z7060 u74 74),Z3756,Z3756⟩⟩,⟨⟨Z915,(R (R Z5307 u117 117) u120 120),Z915,Z915⟩,⟨Z1814,(R Z5764 u117 117),Z1814,Z1814⟩,⟨Z2839,(R Z6694 u116 116),Z2839,Z2839⟩,⟨(R Z4256 u91 91),Z7202,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4331 u91 91),Z7289,(R u65 Z23 65)⟩,⟨(R u20 Z980 20),Z5340,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1853,(R Z5793 u120 120),Z1853,Z1853⟩,⟨(R u121 Z2949 121),(R Z6735 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z271,Z4616,Z7590,Z271⟩,⟨(R u7 Z1148 7),(R Z5437 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z6004,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z6820,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z547 12),(R Z4961 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u20 Z1403 20),Z5540,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u112 Z2280 112),Z6240,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3575,(R Z6930 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z5205 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R Z5679 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6494,Z2651,Z2651⟩,⟨Z3825,(R Z7091 u74 74),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4390,Z7367,(R u1 Z39 1)⟩,⟨Z1025,Z5373,Z1025,Z1025⟩,⟨Z1919,(R Z5827 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6753,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4694 u117 117),Z7639,(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),(R Z5465 u91 91),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6060,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z6850,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z564 12),Z4983,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1447,(R Z5576 u127 127),Z1447,Z1447⟩,⟨Z2347,(R Z6308 u80 80),Z2347,Z2347⟩,⟨Z3649,Z6965,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R Z5234 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5705 u120 120),Z1750,Z1750⟩,⟨(R u20 Z2673 20),Z6572,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3881,(R (R Z7135 u74 74) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4465 u127 127),(R (R Z7459 u80 80) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5393 u117 117),Z1077,Z1077⟩,⟨(R u104 Z1963 104),(R Z5860 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3058 121),Z6773,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4723 u120 120),Z7747,(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5486 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R Z6124 u74 74),Z2217,Z2217⟩,⟨Z3458,(R Z6872 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z625,Z5016,Z625,Z625⟩,⟨Z1566,Z5600,Z1566,Z1566⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6362,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3715,(R Z7043 u74 74),Z3715,Z3715⟩⟩,⟨⟨Z882,(R Z5282 u120 120),Z882,Z882⟩,⟨Z1773,(R Z5744 u120 120),Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),Z6632,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4104,Z7175,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4539 u117 117),(R Z7520 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5419 u91 91),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z3219 64),Z6796,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4933 u117 117),(R Z7813 u116 116),(R u65 Z430 65)⟩,⟨Z1346,Z5510,Z1346,Z1346⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,⟨Z3525,(R Z6894 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z657,(R Z5044 u120 120),Z657,Z657⟩,⟨(R u64 Z1616 64),(R Z5644 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6428,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3778,(R (R Z7068 u74 74) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5311 u120 120) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6710 u116 116),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4275,Z7218,Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4340 u91 91),(R Z7295 u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z985 20),(R Z5348 u117 117),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1868 u116 116),(R Z5803 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2953 121),(R Z6740 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R Z4639 u120 120),Z7596,Z291⟩,⟨(R u71 Z1163 71),(R Z5441 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6020,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3328,Z6826,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4965 u91 91) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u20 Z1409 20),Z5549,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2295,Z6256,Z2295,Z2295⟩,⟨Z3593,(R Z6937 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R Z5209 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5686 u127 127),Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z6508,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3835,(R Z7097 u74 74),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4406 u117 117),(R (R Z7409 u80 80) u116 116),(R u65 Z62 65)⟩,⟨Z1044,(R Z5379 u120 120),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R (R Z5832 u117 117) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6757,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4700 u120 120),(R Z7676 u116 116),(R u71 Z325 71)⟩,⟨Z1206,(R (R Z5472 u91 91) u127 127),Z1206,Z1206⟩,⟨(R (R Z2162 u46 46) u58 58),Z6080,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,Z6855,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z570 12),Z4992,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5581 u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2425 u48 48),(R Z6320 u80 80),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3666,Z6988,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R Z5246 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z5714 u120 120),Z1755,Z1755⟩,⟨Z2677,Z6592,Z2677,Z2677⟩,⟨Z4060,(R (R Z7143 u74 74) u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4478,(R (R Z7477 u80 80) u116 116),(R u20 (R u12 Z155 12) 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5406,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R Z5864 u117 117),Z1977,Z1977⟩,⟨(R Z3095 u58 58),(R Z6779 u80 80),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4728 u120 120) u127 127),(R Z7764 u116 116),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5497 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6136 u74 74),Z2223,Z2223⟩,⟨Z3472,(R Z6881 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z631,Z5021,Z631,Z631⟩,⟨Z1579,Z5609,Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6376,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3721,(R Z7047 u74 74),Z3721,Z3721⟩⟩,⟨⟨Z907,Z5290,Z907,Z907⟩,⟨Z1791,(R Z5752 u127 127),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z6646 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4211,(R Z7189 u80 80),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4554,Z7538,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5423 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3237 u61 61),(R Z6804 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z453 12),Z4943,Z7822,(R u12 Z453 12)⟩,⟨Z1358,Z5515,Z1358,Z1358⟩,⟨(R u12 Z2252 12),Z6196,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3531,(R (R Z6899 u74 74) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R Z5048 u120 120),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5650 u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2607 u116 116),(R Z6444 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3784,(R (R Z7073 u74 74) u80 80),Z3784,Z3784⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5317 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1826,(R Z5779 u117 117),Z1826,Z1826⟩,⟨(R (R Z2876 u120 120) u127 127),Z6715,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4280,(R Z7246 u116 116),Z4280,Z4280⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4308,Z7262,(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R (R Z5323 u91 91) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1834,(R (R Z5785 u117 117) u127 127),Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6722,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z259,(R Z4586 u127 127),Z7569,Z259⟩,⟨(R u7 Z1135 7),(R Z5429 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2069 104),Z5988,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6809,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4950,(R Z7851 u116 116),(R u12 Z499 12)⟩,⟨Z1394,(R Z5520 u127 127),Z1394,Z1394⟩,⟨(R u112 Z2269 112),Z6218,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3564,Z6919,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z5054 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5668 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6464,Z2613,Z2613⟩,⟨Z3805,(R Z7082 u74 74),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4358 u91 91) u120 120),(R (R Z7305 u80 80) u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),(R Z5362 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1885,(R Z5810 u127 127),Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R (R Z6746 u74 74) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z297,Z4676,(R Z7603 u116 116),Z297⟩,⟨(R u71 Z1172 71),(R Z5455 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z6032 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,(R Z6837 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z556 12),Z4971,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1433,Z5557,Z1433,Z1433⟩,⟨(R (R Z2320 u46 46) u61 61),Z6284,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z6953,Z3613,Z3613⟩⟩,⟨⟨(R Z754 u80 80),(R Z5220 u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,(R Z5698 u117 117),Z1729,Z1729⟩,⟨Z2665,(R Z6528 u116 116),Z2665,Z2665⟩,⟨Z3858,(R (R Z7105 u74 74) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4420 u127 127),(R Z7435 u80 80),(R u65 Z71 65)⟩,⟨Z1060,Z5385,Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5837 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z6763,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4711 u117 117) u120 120),(R Z7710 u116 116),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5478 u91 91) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6104 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3445,Z6862,Z3445,Z3445⟩⟩,⟨⟨Z605,Z5000,Z605,Z605⟩,⟨(R Z1498 u94 94),(R Z5586 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2431 112),(R (R Z6342 u80 80) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3677,(R Z7025 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z856 65),Z5268,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,(R Z5722 u120 120),Z1760,Z1760⟩,⟨(R u20 Z2682 20),Z6604,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4076,(R (R Z7156 u74 74) u116 116),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4502 u120 120),Z7492,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5412 u117 117) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6785 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4921,Z7778,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5503 u91 91) u117 117) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,(R (R Z6162 u74 74) u116 116),Z2236,Z2236⟩,⟨Z3509,(R Z6887 u74 74),Z3509,Z3509⟩⟩,⟨⟨Z647,(R Z5028 u127 127),Z647,Z647⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5624 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,(R Z7055 u74 74),Z3739,Z3739⟩⟩,⟨⟨(R Z912 u84 84),(R Z5303 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1803,Z5759,Z1803,Z1803⟩,⟨Z2827,Z6664,Z2827,Z2827⟩,⟨Z4248,(R Z7195 u80 80),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u91 91),Z7274,(R u65 Z20 65)⟩,⟨(R u20 Z977 20),Z5331,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1846,Z5790,Z1846,Z1846⟩,⟨(R u57 Z2946 57),(R Z6732 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,Z4599,Z7579,Z268⟩,⟨(R u7 Z1143 7),(R Z5433 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨Z3320,Z6814,Z3320,Z3320⟩⟩,⟨⟨(R Z541 u76 76),(R Z4956 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1398,(R Z5531 u127 127),Z1398,Z1398⟩,⟨(R u112 Z2274 112),(R Z6228 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3570,Z6925,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),Z5195,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5676 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,⟨Z3820,(R Z7086 u74 74),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4372,Z7325,(R u1 Z36 1)⟩,⟨(R u20 Z996 20),(R Z5370 u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1895,(R Z5814 u120 120),Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6750,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4686,Z7622,(R u7 Z317 7)⟩,⟨Z1182,(R Z5462 u91 91),Z1182,Z1182⟩,⟨Z2131,Z6048,Z2131,Z2131⟩,⟨Z3385,Z6847,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z560 12),Z4977,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5565 u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2344 u110 110),(R Z6296 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3644,Z6961,Z3644,Z3644⟩⟩,⟨⟨Z811,Z5227,Z811,Z811⟩,⟨Z1743,(R (R Z5702 u117 117) u120 120),Z1743,Z1743⟩,⟨(R u20 Z2670 20),Z6560,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3866,(R Z7128 u74 74),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4459 u120 120),(R (R Z7451 u80 80) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5389 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,(R Z5856 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6768,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R (R Z4719 u117 117) u127 127),Z7734,Z334⟩,⟨(R u57 Z1239 57),(R Z5483 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z6114 u74 74),Z2210,Z2210⟩,⟨Z3454,(R Z6867 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z620,Z5012,Z620,Z620⟩,⟨Z1557,(R Z5595 u120 120),Z1557,Z1557⟩,⟨Z2440,Z6356,Z2440,Z2440⟩,⟨Z3710,(R Z7040 u74 74),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z875 20),(R Z5276 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1764,(R Z5740 u120 120),Z1764,Z1764⟩,⟨(R u20 Z2686 20),Z6620,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4088,(R (R Z7170 u74 74) u116 116),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4510 u127 127),Z7508,(R (R Z192 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5416 u120 120) u127 127),Z1112,Z1112⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5958 u74 74),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3204 126),Z6793,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4928,Z7799,(R u65 Z424 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R (R Z5507 u91 91) u120 120) u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2240,(R Z6174 u80 80),Z2240,Z2240⟩,⟨Z3521,(R Z6891 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z652,Z5034,Z652,Z652⟩,⟨Z1606,(R Z5639 u117 117),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6416,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3763,(R Z7061 u74 74),Z3763,Z3763⟩⟩,⟨⟨(R Z916 u84 84),(R Z5308 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,(R Z5765 u120 120),Z1815,Z1815⟩,⟨Z2848,(R Z6696 u116 116),Z2848,Z2848⟩,⟨Z4260,Z7206,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u91 91),(R Z7292 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z982 20),Z5344,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1857 104),Z5794,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),(R Z6737 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z287,(R Z4620 u127 127),Z7591,Z287⟩,⟨(R u7 Z1149 7),(R Z5438 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,Z6821,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4962 u91 91) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1404 12),(R Z5541 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2282,Z6244,Z2282,Z2282⟩,⟨Z3579,Z6931,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z5683 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6496,Z2656,Z2656⟩,⟨Z3829,(R (R Z7093 u74 74) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4392,(R Z7375 u116 116),(R u1 Z40 1)⟩,⟨Z1032,Z5374,Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R Z5828 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6754,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4696 u117 117),(R Z7650 u116 116),(R u71 Z321 71)⟩,⟨Z1197,(R (R Z5469 u91 91) u117 117),Z1197,Z1197⟩,⟨(R (R Z2159 u46 46) u58 58),Z6068,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3415,Z6852,Z3415,Z3415⟩⟩,⟨⟨(R u12 Z565 12),(R Z4987 u117 117),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1461,(R Z5577 u117 117),Z1461,Z1461⟩,⟨Z2401,(R Z6310 u80 80),Z2401,Z2401⟩,⟨Z3651,(R Z6969 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),Z5239,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,(R (R Z5706 u120 120) u127 127),Z1752,Z1752⟩,⟨Z2674,Z6576,Z2674,Z2674⟩,⟨Z3886,(R Z7138 u74 74),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4466 u127 127),(R Z7461 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5394 u120 120),Z1079,Z1079⟩,⟨(R u104 Z1966 104),(R (R Z5861 u120 120) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3071,Z6775,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4724 u120 120),(R Z7752 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R (R Z5487 u91 91) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z6128 u74 74),Z2219,Z2219⟩,⟨Z3469,Z6878,Z3469,Z3469⟩⟩,⟨⟨Z626,(R Z5018 u120 120),Z626,Z626⟩,⟨Z1568,Z5606,Z1568,Z1568⟩,⟨Z2507,Z6364,Z2507,Z2507⟩,⟨Z3716,(R Z7044 u74 74),Z3716,Z3716⟩⟩,⟨⟨Z895,Z5283,Z895,Z895⟩,⟨Z1787,(R (R Z5749 u117 117) u127 127),Z1787,Z1787⟩,⟨(R (R Z2743 u54 54) u61 61),Z6638,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4105 u117 117),Z7179,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4543 u120 120),(R Z7529 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5420 u91 91),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3220 64),Z6797,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4934 u120 120),(R Z7815 u116 116),(R u65 Z431 65)⟩,⟨Z1347,Z5511,Z1347,Z1347⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨Z3527,(R Z6895 u74 74),Z3527,Z3527⟩⟩,⟨⟨Z663,Z5045,Z663,Z663⟩,⟨Z1637,(R Z5646 u127 127),Z1637,Z1637⟩,⟨Z2593,Z6436,Z2593,Z2593⟩,⟨Z3780,(R (R Z7069 u74 74) u80 80),Z3780,Z3780⟩⟩,⟨⟨Z943,(R Z5312 u127 127),Z943,Z943⟩,⟨Z1820,(R Z5776 u120 120),Z1820,Z1820⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6712 u116 116),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4276,Z7223,Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4350 u91 91),(R Z7298 u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),(R Z5349 u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1871,(R Z5804 u120 120),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z6741 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z293,Z4644,Z7598,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5442 u91 91) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z6022 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3335,(R Z6827 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z552 12),Z4966,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1410 12),(R Z5550 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2310,Z6260,Z2310,Z2310⟩,⟨Z3594,(R Z6938 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R Z5213 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R Z2661 u116 116),Z6512,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3837,(R Z7098 u74 74),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4408 u117 117),(R Z7412 u80 80),(R u65 Z64 65)⟩,⟨Z1046,Z5380,Z1046,Z1046⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z6758,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4704,Z7688,(R u71 Z326 71)⟩,⟨Z1210,(R Z5473 u91 91),Z1210,Z1210⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨Z3433,Z6856,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z572 12),Z4993,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1487,(R Z5582 u117 117),Z1487,Z1487⟩,⟨(R Z2426 u48 48),(R Z6324 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3670,(R Z6990 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R Z5255 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5715,Z1756,Z1756⟩,⟨Z2678,(R Z6596 u116 116),Z2678,Z2678⟩,⟨(R Z4063 u91 91),(R (R Z7150 u74 74) u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4484,(R (R Z7484 u80 80) u116 116),(R u20 Z157 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5866 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,(R Z6780 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),(R Z4729 u127 127),(R Z7768 u116 116),(R u71 Z363 71)⟩,⟨Z1288,(R (R Z5498 u91 91) u127 127),Z1288,Z1288⟩,⟨Z2224,(R Z6144 u74 74),Z2224,Z2224⟩,⟨Z3501,(R Z6883 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z632,Z5023,Z632,Z632⟩,⟨Z1581,(R Z5614 u120 120),Z1581,Z1581⟩,⟨(R u121 Z2535 121),Z6380,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z7049 u74 74),Z3722,Z3722⟩⟩,⟨⟨Z908,(R Z5291 u127 127),Z908,Z908⟩,⟨Z1793,Z5753,Z1793,Z1793⟩,⟨(R u126 Z2818 126),(R Z6648 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4219,(R Z7191 u80 80),Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4556,(R Z7544 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5425 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2057 104),Z5976,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6805,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4944,(R Z7828 u116 116),(R u12 Z456 12)⟩,⟨Z1359,Z5516,Z1359,Z1359⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨Z3533,(R Z6900 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5049,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5651 u120 120) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z6448,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3786,(R (R Z7074 u74 74) u80 80),Z3786,Z3786⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5318 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1827,(R Z5780 u120 120),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6716 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4284,Z7248,Z4284,Z4284⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31088 ok31088)
