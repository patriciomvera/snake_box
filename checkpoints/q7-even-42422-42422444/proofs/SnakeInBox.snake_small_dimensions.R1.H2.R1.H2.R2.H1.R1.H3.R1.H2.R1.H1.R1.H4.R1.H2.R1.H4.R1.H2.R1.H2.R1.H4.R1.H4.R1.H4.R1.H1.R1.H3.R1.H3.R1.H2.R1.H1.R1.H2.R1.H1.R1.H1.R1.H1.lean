import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s13435 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 81369229738004) (lf 90117) (lf 90117)) (lf 46734143692867) (lf 2023603) (lf 8412679184486756958292)) (node (lf 253969) (lf 1695823) (lf 3424565) (lf 134699301601288)) (node (lf 1279038238836817932) (lf 123709622509781) (lf 1080981567373705302) (lf 138002265882656)) (node (lf 90067113590792198824411146) (lf 57731273482311) (lf 14227767348) (lf 134705073422430))) (node (node (node (lf 1597603) (lf 91266445082662) (lf 1597603) (lf 1597603)) (lf 8412670172895966150788) (lf 1693419988264484952) (lf 131955623329876)) (node (lf 2214731789) (lf 62127843418185) (lf 3440973) (lf 1130488178260787212)) (node (lf 1826975) (lf 122610245001371) (lf 10469408796) (lf 134701180911652)) (node (lf 130303739076749) (lf 7584161893) (lf 13422362678) (lf 693629116385280008))) (node (node (lf 188423) (lf 57729259986953) (lf 3318163) (lf 14630715482)) (node (lf 10537312403) (lf 48933972369429) (lf 3375461) (lf 1103500665894404116)) (node (lf 1351717) (lf 53332690018337) (lf 11543150636) (lf 1130525563401519142)) (node (lf 1958063) (lf 15906480301) (lf 123157785346106) (lf 74772159971336))) (node (node (lf 1663115) (lf 113813212455107) (lf 3326231) (lf 1080990362460094566)) (node (lf 1777801) (lf 103367511432038939215151174) (lf 3252619) (lf 137999044313114)) (node (lf 30239724199971) (lf 15369789603) (lf 125355869110316) (lf 138003608223792)) (node (lf 11437512780695877238806) (lf 1974508) (lf 126457259802696) (lf 6125057699778824273932)))) (node (node (node (node (lf 1106053) (lf 882795691481792544) (lf 1106053) (lf 1106053)) (lf 55531042086981) (lf 1728691) (lf 981901275053113428)) (node (lf 1302673) (lf 7449747535) (lf 3359031) (lf 134699301781512)) (node (lf 10537304204) (lf 15101272279) (lf 15301959780) (lf 134705073340448)) (node (lf 783720904639398026) (lf 1108016365720846502) (lf 119854821228596) (lf 630578719320277000))) (node (node (node (lf 1409392645) (lf 107757508804676) (lf 1409392645) (lf 1409392645)) (lf 98530627489893313900199942) (lf 2007277) (lf 8855446079352376918102)) (node (lf 3288604689) (lf 101553901350691461298454544) (lf 3178833) (lf 1130496974353940492)) (node (lf 1297089471455674384) (lf 1826911) (lf 8412670146501176623132) (lf 137999715991588)) (node (lf 129753983254668) (lf 8121098345) (lf 14227767350) (lf 999873890375434248))) (node (node (lf 1237127) (lf 57730333810761) (lf 3244301) (lf 1035951067651424352)) (node (lf 14295474325) (lf 1531270608053633044) (lf 3506533) (lf 1130488178931875862)) (node (lf 55528894341157) (lf 6510288929) (lf 102266124582956) (lf 138000118186026)) (node (lf 3691421747) (lf 131957436235982) (lf 131953878499386) (lf 909801896888844296))) (node (node (lf 81000833945388945089052676) (lf 981896882577490058) (lf 3522845) (lf 983146)) (node (lf 50031738740763) (lf 1108007568621101206) (lf 3449251) (lf 137999044444186)) (node (lf 126455515504774) (lf 1603338648727339076) (lf 1080958476622889004) (lf 138001863475268)) (node (lf 1414162721943142426) (lf 811091) (lf 13422755912) (lf 8191093036038052151308)))) (node (node (node (node (lf 1597573) (lf 882795692287361060) (lf 1597573) (lf 1597573)) (lf 125907840344261) (lf 8121147495) (lf 1008922872817385556)) (node (lf 1433739) (lf 6375989319) (lf 3391803) (lf 137997836746760)) (node (lf 2080595991) (lf 14564368585) (lf 1106040) (lf 138004682096672)) (node (lf 26941055131685) (lf 1108016365720846502) (lf 125352379449396) (lf 666607514862911496))) (node (node (node (lf 10000375941) (lf 6979977286) (lf 10000375941) (lf 10000375941)) (lf 44535120453701) (lf 925793) (lf 131955757547606)) (node (lf 1204243) (lf 6107619411) (lf 3424597) (lf 1130534357749841932)) (node (lf 6644097059) (lf 122610245099727) (lf 1008892086491807772) (lf 137999849750566)) (node (lf 7449485359) (lf 1630363545429098570) (lf 123153356161078) (lf 747672309632122888))) (node (node (lf 1138699) (lf 99135754527523827993837576) (lf 3260687) (lf 131956428636256)) (node (lf 10256632915856606773254) (lf 9002984002601856041108) (lf 3457387) (lf 1130496975025029142)) (node (lf 125355869642914) (lf 1843422) (lf 116559775957036) (lf 134703328297008)) (node (lf 169328347856916) (lf 1974385) (lf 954873080219074632) (lf 74773770665992))) (node (node (lf 112710479093893) (lf 1495237412451287052) (lf 3277089) (lf 1130488177992351752)) (node (lf 8043492070650799079562) (lf 66526426882133) (lf 3219847) (lf 1130534358689366042)) (node (lf 7046832167) (lf 1603338648727093284) (lf 442420) (lf 138004682096710)) (node (lf 1532063) (lf 2023669) (lf 123158993305676) (lf 76972793921548)))) (node (node (node (node (lf 1335435) (lf 8191264186018032074788) (lf 1335435) (lf 1335435)) (lf 8412670172896167502018) (lf 7986667575) (lf 125358553464916)) (node (lf 1433759) (lf 16040714443) (lf 3342663) (lf 137997836943368)) (node (lf 1302683) (lf 52232909840411) (lf 774704905868115996) (lf 137999715532836)) (node (lf 1351106279510458404) (lf 7584161895) (lf 131949449314356) (lf 675614715594063880))) (node (node (lf 13221666949) (lf 57729796874311) (lf 3219847) (lf 126458467762266)) (node (lf 10403111059) (lf 14295916691) (lf 3408215) (lf 1130493676355878932)) (node (lf 15235063971) (lf 1008928926440472734) (lf 10469851164) (lf 137999849930790)) (node (lf 11745452199) (lf 16175177933) (lf 15435874358) (lf 74771488702472))) (node (node (lf 614411) (lf 1663051) (lf 3162391) (lf 15301689444)) (node (lf 1237129) (lf 52232775720983) (lf 3391859) (lf 134700241584150)) (node (lf 1368103) (lf 7181475939) (lf 119858310889516) (lf 16442327088)) (node (lf 30239992635415) (lf 16175186156) (lf 123158724870216) (lf 6124985642184786214924))) (node (node (lf 7526974222789667537028) (lf 129756131049668) (lf 3457325) (lf 1130493675550572552)) (node (lf 18143888236565) (lf 53332287332425) (lf 131950455947275) (lf 137999849668640)) (node (lf 7046733833) (lf 1099004218327990436) (lf 13690830900) (lf 16442523728)) (node (lf 13624713411) (lf 2007219) (lf 13691076684) (lf 738671709728833556))))) (node (node (node (node (node (lf 155653) (lf 81370840350740) (lf 155653) (lf 155653)) (lf 46734412161093) (lf 2056419) (lf 8855401042256591503444)) (node (lf 647215) (lf 5436465227) (lf 3473717) (lf 137997836484616)) (node (lf 10537353364) (lf 119311441764553) (lf 123154362990688) (lf 16442327072)) (node (lf 90068884478223274941366282) (lf 57731273252903) (lf 1008923970718318644) (lf 1130534363252768862))) (node (node (node (lf 7158066364012550996100) (lf 107759119401008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8412670172896167501956) (lf 2056411) (lf 14228062292)) (node (lf 2214731785) (lf 62128917192777) (lf 3457357) (lf 134699569905676)) (node (lf 1297054836638056464) (lf 1126021967331868874) (lf 85769960472604) (lf 1103500666968145956)) (node (lf 129753983303844) (lf 66527500738633) (lf 13690830902) (lf 747672307484590088))) (node (node (lf 319495) (lf 57729796874309) (lf 3547567) (lf 8855464099248444571744)) (node (lf 14295408787) (lf 48933972254741) (lf 3391845) (lf 134700107366420)) (node (lf 3557138469) (lf 6510338129) (lf 94566053494828) (lf 134701315325990)) (node (lf 7583703085) (lf 1957999) (lf 125356808634426) (lf 972852292208869384))) (node (node (lf 1155085) (lf 120410416455883) (lf 3195163) (lf 131956831289446)) (node (lf 118757323341960) (lf 1108007568621101266) (lf 3375481) (lf 1130493676758532122)) (node (lf 88859811120685952352403462) (lf 1876069) (lf 126455380754476) (lf 16442523696)) (node (lf 1531963) (lf 974947) (lf 13422641224) (lf 7231862344203410636812)))) (node (node (node (node (lf 1138821) (lf 107759119400992) (lf 1138821) (lf 1138821)) (lf 125907840311491) (lf 9224480056518695862450) (lf 119860995244116)) (node (lf 1433745) (lf 5302214727) (lf 3408183) (lf 137997836664840)) (node (lf 1302559) (lf 14564384969) (lf 131950456012912) (lf 138003608223776)) (node (lf 837765199746654346) (lf 130857387704486) (lf 14630469684) (lf 630578719991365640))) (node (node (node (lf 4630683653) (lf 107759119417412) (lf 4630683653) (lf 4630683653)) (lf 98531217785703672605851654) (lf 16779215084) (lf 123159664394326)) (node (lf 5436088337) (lf 1728595) (lf 3342673) (lf 137998104920076)) (node (lf 1297089471455658000) (lf 53332690034775) (lf 954848890963263516) (lf 1130534359360454692)) (node (lf 1433647) (lf 7584161865) (lf 1008923970718318646) (lf 74773770272776))) (node (node (lf 1368199) (lf 48933703852041) (lf 3162383) (lf 126458870415456)) (node (lf 14295408773) (lf 1531272257522401300) (lf 3539301) (lf 1103472078725873686)) (node (lf 125905692565667) (lf 6510223393) (lf 109962706092076) (lf 1130514568553513002)) (node (lf 3959857203) (lf 131957436235950) (lf 12483231802) (lf 909801898499457032))) (node (node (lf 95118293082253) (lf 981897982089117834) (lf 3178785) (lf 16107110512)) (node (lf 85232590831888008332066826) (lf 1777753) (lf 3506553) (lf 1130514567479771162)) (node (lf 3288653861) (lf 1603338648727339044) (lf 131952938975276) (lf 16844980294)) (node (lf 12550758555) (lf 811059) (lf 954875279242330188) (lf 7453232280287582666764)))) (node (node (node (node (lf 1204359) (lf 7969876235535350530084) (lf 1204359) (lf 1204359)) (lf 125908377215173) (lf 8121147479) (lf 123159530176596)) (node (lf 1302663) (lf 7449731143) (lf 3350935) (lf 1130522262853320712)) (node (lf 6375596059) (lf 15101272265) (lf 1138808) (lf 1130494776941264932)) (node (lf 26941055131661) (lf 62129454243941) (lf 15301640244) (lf 666607516339306504))) (node (node (node (lf 11074117765) (lf 118754235842630) (lf 11074117765) (lf 11074117765)) (lf 57729259987013) (lf 3162371) (lf 14362280022)) (node (lf 1543675923) (lf 14430150867) (lf 3473749) (lf 1130488178797658132)) (node (lf 11208532131) (lf 1008928926708973774) (lf 123155772080156) (lf 1103489671985922086)) (node (lf 3154468903) (lf 1630363545429098538) (lf 15033172022) (lf 747672310303211528))) (node (node (lf 106507) (lf 14497161412) (lf 3293455) (lf 15033368672)) (node (lf 10256777031044682629126) (lf 1098995421161226388) (lf 3285391) (lf 137998776008726)) (node (lf 125355399856260) (lf 15101313240) (lf 963864886311043116) (lf 138001863180336)) (node (lf 1387137825643986964) (lf 62129856913457) (lf 116561655005256) (lf 972852293282758664))) (node (node (lf 112711552835717) (lf 1495239061920055308) (lf 3260711) (lf 134699301470216)) (node (lf 8043618172539944263818) (lf 53332287348809) (lf 3416479) (lf 134701180551200)) (node (lf 7046750217) (lf 130307497435301) (lf 109959216431156) (lf 1130525565817438282)) (node (lf 12483674270) (lf 2056437) (lf 1026932873280389196) (lf 6125057704176870785044)))) (node (node (node (node (lf 1597579) (lf 90166933454884) (lf 1597579) (lf 1597579)) (lf 7822338331541218279556) (lf 16577781975) (lf 116556286476372)) (node (lf 1695903) (lf 16040845519) (lf 3490121) (lf 1130534357481406472)) (node (lf 14966579355) (lf 1558297154224275530) (lf 94568469331996) (lf 1103489671851704356)) (node (lf 1351104630041640972) (lf 8121032807) (lf 16107044916) (lf 675614716265152520))) (node (node (lf 13221798021) (lf 44535120453641) (lf 3227907) (lf 119854821359706)) (node (lf 1220629) (lf 14698602707) (lf 3359067) (lf 1130494775867523092)) (node (lf 11476983971) (lf 1004422578034032798) (lf 131951865233436) (lf 1130514568285077542)) (node (lf 1433771) (lf 16175177901) (lf 868406) (lf 882780298453483528))) (node (node (lf 1155211) (lf 58829979623499) (lf 3211543) (lf 1080989262948466788)) (node (lf 1220745) (lf 48934106488855) (lf 3424627) (lf 137998776467478)) (node (lf 3691307043) (lf 7181492323) (lf 8855446056262632734764) (lf 16844980272)) (node (lf 65424633159703) (lf 16175186156) (lf 8855464086054305038408) (lf 666609713886167052))) (node (node (lf 7527046280383705464964) (lf 129756131049612) (lf 3309873) (lf 1103473177297993736)) (node (lf 18143888236557) (lf 66526963769429) (lf 9060679691) (lf 138000118136864)) (node (lf 7046832137) (lf 9003074083391570215076) (lf 963886874261880884) (lf 1103503968992739416)) (node (lf 14161633475) (lf 2056439) (lf 131955086458956) (lf 747678905225494548))))) (node (node (node (node (node (lf 548871) (lf 81370840432660) (lf 548871) (lf 548871)) (lf 55530505183301) (lf 1859795) (lf 963886876543598676)) (node (lf 81605370723245044590002182) (lf 5436465223) (lf 3506485) (lf 1103489669972656136)) (node (lf 10537353356) (lf 14564384981) (lf 15033491552) (lf 16844980256)) (node (lf 102816082649251) (lf 61029808136231) (lf 117655797940276) (lf 134706147213416))) (node (node (node (lf 872488965) (lf 5369282608) (lf 872488965) (lf 872488965)) (lf 47833655337027) (lf 2056379) (lf 119861129461846)) (node (lf 3288473609) (lf 53331750363153) (lf 3490125) (lf 137998104789004)) (node (lf 10625756950164884652048) (lf 1126021967331868826) (lf 10469425180) (lf 1130525563267301412)) (node (lf 129753983303820) (lf 8121032805) (lf 1008922871206674486) (lf 74771488571400))) (node (node (lf 581639) (lf 44535120437257) (lf 3178765) (lf 1026943868396666976)) (node (lf 117108525670547) (lf 1531272257522516036) (lf 3424613) (lf 137998642249748)) (node (lf 6778363941) (lf 53332689952801) (lf 11543167020) (lf 137999850209318)) (node (lf 11216124826914795126800) (lf 62129856929895) (lf 126456320278586) (lf 999873890375745544))) (node (node (lf 42334217805837) (lf 927853687049044106) (lf 3244315) (lf 15436021862)) (node (lf 1269787) (lf 999917878962176150) (lf 3408249) (lf 1130494776270176282)) (node (lf 95668720124038) (lf 57731139264581) (lf 94566053920812) (lf 138004682096688)) (node (lf 172627285393450) (lf 974931) (lf 1080973869785677896) (lf 738667310071709708)))) (node (node (node (node (lf 1204357) (lf 6979977248) (lf 1204357) (lf 1204357)) (lf 125908377182403) (lf 2007269) (lf 8412724220483030745172)) (node (lf 1695889) (lf 6375989323) (lf 3522871) (lf 1130514566271811592)) (node (lf 2214846491) (lf 123709622493385) (lf 16107233392) (lf 16442523680)) (node (lf 837765199679471754) (lf 135255434215590) (lf 123153356161076) (lf 6051198663690790535176))) (node (node (node (lf 9463472261) (lf 107759119499332) (lf 9463472261) (lf 9463472261)) (lf 98531217821735768159698950) (lf 991345) (lf 1026938370838528086)) (node (lf 5436219409) (lf 5839167571) (lf 3375445) (lf 1130514566540247052)) (node (lf 1335331) (lf 123710025195735) (lf 8265105201110486532124) (lf 1130496976098770982)) (node (lf 3288719403) (lf 8121032777) (lf 14362001462) (lf 7231862342004387381256))) (node (node (lf 13490069641) (lf 57729796874249) (lf 3211535) (lf 15033253984)) (node (lf 954848892909928580) (lf 1098997070630109380) (lf 3391851) (lf 1130493676490096662)) (node (lf 125905692565637) (lf 15101313240) (lf 112161729380396) (lf 1130525563669954602)) (node (lf 3959873587) (lf 131957436039342) (lf 918844283200045128) (lf 972852292208951304))) (node (node (lf 112710479126669) (lf 1679437) (lf 3211553) (lf 1130480481410842632)) (node (lf 120409073885339) (lf 53332287348821) (lf 3539321) (lf 1130525562596212762)) (node (lf 2617548809) (lf 13134550210374361710628) (lf 11543707692) (lf 134704670638150)) (node (lf 1126002723126591642) (lf 679987) (lf 116561923440716) (lf 882782499758440460)))) (node (node (node (node (lf 1335431) (lf 8191237164420267802660) (lf 1335431) (lf 1335431)) (lf 125908377247941) (lf 8121147447) (lf 8855464092651374805076)) (node (lf 1433735) (lf 7449862223) (lf 3547567) (lf 1130525561388253192)) (node (lf 6375596055) (lf 1008925627905638600) (lf 8043555121041219354652) (lf 1130496975964553252)) (node (lf 24741897609229) (lf 66527500755045) (lf 8053932084) (lf 666607517010395144))) (node (node (node (lf 13221601413) (lf 122052770775110) (lf 13221601413) (lf 13221601413)) (lf 40136939708425) (lf 3187075) (lf 123159932829786)) (node (lf 1812127763) (lf 14698586323) (lf 3490133) (lf 137998641659924)) (node (lf 11476967587) (lf 1008928926708973726) (lf 1026906485001322524) (lf 1130511269750145062)) (node (lf 7449468971) (lf 1630361895557480490) (lf 125352379449398) (lf 765686706665242632))) (node (node (lf 221195) (lf 13490487432) (lf 3178773) (lf 8855473108646722584676)) (node (lf 14429708439) (lf 1098997070629994644) (lf 3482023) (lf 1130514567211335702)) (node (lf 1026915284114751620) (lf 1843416) (lf 981879283881033772) (lf 16844898352)) (node (lf 1387137825643986964) (lf 62129856716849) (lf 117661166649416) (lf 999873891047030792))) (node (node (lf 112711552966797) (lf 130305886871749) (lf 3195179) (lf 137997836353544)) (node (lf 8043618172539877081226) (lf 66526963769431) (lf 3383707) (lf 137999715434528)) (node (lf 3288637449) (lf 1099008066820260036) (lf 13422362676) (lf 134704670638160)) (node (lf 1597507) (lf 2007267) (lf 125358016593996) (lf 738671705970737172)))) (node (node (node (node (lf 1335443) (lf 91264834388006) (lf 1335443) (lf 1335443)) (lf 8412634141899923931268) (lf 8121147481) (lf 14227947604)) (node (lf 1695919) (lf 53331750412361) (lf 3195211) (lf 1130484879725854732)) (node (lf 1302679) (lf 1558297154224275482) (lf 1008892084880834588) (lf 134701180829732)) (node (lf 1351106279510409228) (lf 7047274569) (lf 983092) (lf 675614717875765256))) (node (node (lf 1105927) (lf 57730333745223) (lf 3252619) (lf 14630600794)) (node (lf 46732801187861) (lf 1744981) (lf 3440987) (lf 134700106907668)) (node (lf 15235113123) (lf 1843297) (lf 10469965852) (lf 137999850012710)) (node (lf 1433767) (lf 15906676941) (lf 16107044918) (lf 882780299124572168))) (node (node (lf 1269899) (lf 99739700883462732043010058) (lf 3227927) (lf 131956697071716)) (node (lf 14563844233) (lf 52232641372183) (lf 3506547) (lf 1130534358420930582)) (node (lf 3691372583) (lf 15504023779) (lf 123156845821996) (lf 134704670638128)) (node (lf 1396180759362289702) (lf 16175186156) (lf 1026930674257133640) (lf 666609717644263436))) (node (node (lf 7527046286980976582794) (lf 1062962225558880396) (lf 3375413) (lf 1130494775062216712)) (node (lf 15944730714125) (lf 66526426865737) (lf 13422878792) (lf 16442064928)) (node (lf 1400875) (lf 1099008066820014244) (lf 1008922871206674484) (lf 134704670769240)) (node (lf 15235375299) (lf 2023651) (lf 13691191372) (lf 7231889370199221420052))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 82470352060438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 55531042054213) (lf 1859763) (lf 117661971955796)) (node (lf 1187975) (lf 6376005711) (lf 3522869) (lf 1130511267736879112)) (node (lf 86321998758028) (lf 123709622509769) (lf 15033524320) (lf 134704670638112)) (node (lf 6862972516324592599178) (lf 135255904018658) (lf 14362001460) (lf 138004682096744))) (node (node (node (lf 1409359877) (lf 6979895344) (lf 1409359877) (lf 1409359877)) (lf 47834058006599) (lf 2056429) (lf 8412724221582542372950)) (node (lf 5435957257) (lf 101553901350691461298487312) (lf 3539277) (lf 1130493675819008012)) (node (lf 1297089471455674396) (lf 1126020317460381850) (lf 112160655638556) (lf 134701181108260)) (node (lf 1062944631225090188) (lf 7047258185) (lf 116556286296118) (lf 74772159660040))) (node (node (lf 1122439) (lf 57729259970569) (lf 3195149) (lf 125359358771296)) (node (lf 10537312389) (lf 1531272257522515988) (lf 3457381) (lf 1130534358286712852)) (node (lf 6778429477) (lf 53332287299617) (lf 837764095804915756) (lf 1130534359494672422)) (node (lf 1466419) (lf 132507192058063) (lf 12483117114) (lf 74773770584072))) (node (node (lf 80999653353768227677749252) (lf 981897982156300426) (lf 3277083) (lf 16107044970)) (node (lf 50031738724379) (lf 1108004270019068054) (lf 3424633) (lf 1130496975293464602)) (node (lf 126455045701766) (lf 57731139018789) (lf 11543593004) (lf 134703328395332)) (node (lf 172627285393434) (lf 974899) (lf 131954818023496) (lf 7969732107153134878732)))) (node (node (node (node (lf 1335429) (lf 7453367401470543560740) (lf 1335429) (lf 1335429)) (lf 117111747322053) (lf 2007253) (lf 8855446078252865290324)) (node (lf 1302667) (lf 7449731147) (lf 3359035) (lf 134699301863432)) (node (lf 2214846487) (lf 15101272277) (lf 16107266160) (lf 16845176864)) (node (lf 1417261) (lf 135255904018598) (lf 15033172020) (lf 6124985639985762959368))) (node (node (node (lf 11074084997) (lf 118753162035270) (lf 11074084997) (lf 11074084997)) (lf 1646665) (lf 991329) (lf 1080981566367072342)) (node (lf 9731940489) (lf 6107603027) (lf 3391829) (lf 137998105378828)) (node (lf 2886000675) (lf 123710025195727) (lf 8412724189696705167388) (lf 134701314867238)) (node (lf 3288719399) (lf 61030076604459) (lf 14630469686) (lf 738665110377365512))) (node (node (lf 900799099506311300) (lf 57730333745161) (lf 3244303) (lf 1080987063925211232)) (node (lf 1237015) (lf 1098997070630109332) (lf 3441003) (lf 1130494776001740822)) (node (lf 94569074278532) (lf 15101313240) (lf 954857687056285740) (lf 1130534359763107882)) (node (lf 169328347856932) (lf 131407076245678) (lf 112163608428616) (lf 999873890375827464))) (node (node (lf 95118293049477) (lf 42336231399437) (lf 3244321) (lf 1130485978969063432)) (node (lf 6862900449933387776138) (lf 48934106603593) (lf 3187075) (lf 137999044902938)) (node (lf 3288653833) (lf 1603336999258325028) (lf 8053506100) (lf 16442523718)) (node (lf 1532079) (lf 1666396739890462770) (lf 981896877006602316) (lf 909804097522712588)))) (node (node (node (node (lf 1597575) (lf 882795693897973796) (lf 1597575) (lf 1597575)) (lf 125907840311429) (lf 7986798647) (lf 1026937271326900308)) (node (lf 1695879) (lf 14966972619) (lf 3227975) (lf 134699302060040)) (node (lf 10671579287) (lf 1794139) (lf 8264916049926136627228) (lf 134701180649508)) (node (lf 26941055082509) (lf 7047274597) (lf 868404) (lf 666607518621007880))) (node (node (node (lf 11074183301) (lf 118754235842640) (lf 11074183301) (lf 11074183301)) (lf 48933703852103) (lf 3195139) (lf 125358956118106)) (node (lf 10403094675) (lf 14295916739) (lf 3539285) (lf 1103472078591655956)) (node (lf 12013838499) (lf 1008928926708908190) (lf 125354795368476) (lf 134701315047462)) (node (lf 7449468967) (lf 16175177957) (lf 15301640246) (lf 765686708141637640))) (node (node (lf 352267) (lf 14497161352) (lf 3227925) (lf 1035953266674679908)) (node (lf 1237141) (lf 1761367) (lf 3359091) (lf 1130525562327777302)) (node (lf 125355869642884) (lf 6913040483) (lf 981879284820557868) (lf 138002265882672)) (node (lf 169328347742228) (lf 62129454063665) (lf 119860189937736) (lf 6051198665889813790732))) (node (node (lf 6346382602072256233604) (lf 130305886822541) (lf 3391789) (lf 1103472077786349576)) (node (lf 1286173) (lf 66526426882121) (lf 112159246352395) (lf 134701314785312)) (node (lf 7046832165) (lf 1099008066820260004) (lf 112158239719476) (lf 134705073340496)) (node (lf 5033746499) (lf 2007251) (lf 112158239965260) (lf 7231862348601457147924)))) (node (node (node (node (lf 1597587) (lf 91266445000742) (lf 1597587) (lf 1597587)) (lf 8412670170696942895236) (lf 8121032793) (lf 1080980466855444564)) (node (lf 7600842271574581133446) (lf 53331750395977) (lf 3260747) (lf 1103466580496564236)) (node (lf 14966579351) (lf 1558295504352788506) (lf 85769960456220) (lf 1130514568150859812)) (node (lf 95119232770189) (lf 62129454227529) (lf 102262634922038) (lf 693629114103578632))) (node (node (lf 73735) (lf 48933166964745) (lf 3285391) (lf 131956025983066)) (node (lf 10182981046450943836164) (lf 48933972369477) (lf 3514795) (lf 137998641790996)) (node (lf 8338730055520019054755) (lf 53332690018385) (lf 94566053478444) (lf 1103500667102363686)) (node (lf 16040452263) (lf 15906676909) (lf 983094) (lf 882780300735184904))) (node (node (lf 1400971) (lf 99740291233317385855918090) (lf 3277079) (lf 15301804132)) (node (lf 1777813) (lf 65427317907479) (lf 3539315) (lf 134700509429786)) (node (lf 6912663591) (lf 15369789635) (lf 1026915281094344748) (lf 138003205521456)) (node (lf 1396180759362289686) (lf 1974510) (lf 125357748158536) (lf 738667307118886924))) (node (node (lf 7527046286980775231620) (lf 129756131000460) (lf 3391797) (lf 1130496974085505032)) (node (lf 18143888187405) (lf 66526963769417) (lf 1008923973335646294) (lf 16844718112)) (node (lf 58827831877675) (lf 1892455) (lf 116556286296116) (lf 1130534362850115672)) (node (lf 1613893) (lf 2023635) (lf 8265105231896812109908) (lf 882786895388868628))))))
set_option maxRecDepth 524288 in
private def p13435 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cc20e6c1cd07e6100c213859703ce123c27a847d039e05040a383770cb112be27484e688eb13cc257446b8396074221ec1cb03cd10d621686668513072c0e74197823207ca0b2c42f0c9902b608b80ac81f70f841e640c785360cda058c0b100a20704436811901f6040c06380db00a2065c0b281750d3105963a281c110da024c0b281330e51065e0bb817b0cfa19e4099814e81f7146c04d8089011e065c06d8289086a10f407d867502f61c3a21ec67102f61bba21ac66d02f61aba144c089011e21720cbc423084e065c03b807d002200d41358278832f065c144869d01f21a82144c0ff01f61aca0cbc6b50dc203f435240b1816207040cb80db10da0464081851b084610940b585490ab2150407381cb0aa9065e0b781710d31060e0c18085087e11d2058c15908060fec2a2815f0712158a054c16b02de19e2028c1ad0362001414480a900a202c408e80ad0dca1be408680d901ae19f435d803f01f21caa058c00500a202a436780b1021e1be2028c42500a2015402b86e50e5a04640cb40a981521be2058c0050d9e01040d6828903620214225844f086a10f4235845d0df202c4020842301a60b5c094833d06661d0416e873885130a2439e40b1816202d42604555839e21140f3451589ea123a260c8690dc911fe04d81f288f711fc0e7444789e2111a21cc3ef10ca130214ac4f108e90a4e21285c4838b10f42278084832f213c0dd801d031902e61498754815b017405c4005835a00140564195838a0212096c04101a102b624f8863037a012c212842303e60594047809b0216048408c8021025a04cc082826b08f602b437f86e90d561c643a487610eae03ec18c81950a2902b602080ad032e0a5421c819103261a9a14ac1b10e021ab43758773015203ec14a8554832f041421186a90e2a1b9c37d874b0e9a065c07d83190a2911ee08e808f10c61b1c3684005837a012c42a800488a7138422e444188ba138422741c588a60714220847a822b1ac437681150d911ac608881130dad02b602a80570dcd029605680a50d21116627784588aab01044384005800a145e0de825f80960592002c427037a016c28b81a3035a108c007801d004221a436980890136042c090807b00ee09ac081826d01ee001408e86b0800b0074434812d084e06f428b81a300ae06d43668041000a155437487610eae02d414a8319075e097c43380ea8aab05d40c8843901b61a3221cc1b500ae108c14783af0aaa060c23a8439089a021405486e106321c2a002c7190dc61bd4392871f016a02a400246d3837a21b2366c427037a145c0d1842503e61b1e00e88690042108c04d8121023a09ac36986cd0d921b5436b8191075e0c642aa46b18da21bec3a486e70e9a1d2c05481b100aa02d4002c2950632001228bc4250d6106b621384250a2e21ac02d81ad0efe06f40d186b1827606320d6c86b0a2e067c3a7876500ae06b4358810b0242047408c87830dba1bc43888771008202a404288570e8e02a40b7869b0d8e217a358c85101ee1ac4378876510ae1d1c0b7869b0d8f036c38880f90d8d2146388886d037a1d1c437869b0086027443585170eca02a4430819f0e9e06b402b842301b2048c36e846b10a210d42258459010a034c3b882d706761e0a437c86d037a1d1c0b7876490d7145c24fc427084a06940d4805f0376118a233c1a908c704d40c6443f89e21132002c0eb08c6119c21c843f089a127c042800504b9219e23384d3093d217e05a804110dd1cae091808510be11aa358c425084603ce02e80f28a2f1d94431874f0a2e064439581930d6200cc02d88670e2221ac34d887301ee216c03b4873807e02a443081ad00ae21b4090811d02321e0c36e86f10ee221c605a808510df112c226844f086a10e421e846b08c6117409280eb0656034a436c42503e521ae019805b015e053c03b801d01b6040c434c119109d219e28b88630e9e022c0488099037a1d1c3b2819103261cac358803300ee05bc34d814f01b60074427810290cb13d426b4863884a055e02f815690a302c405a8850907b018441e44cd89e6133205cc425084602e20abc1bb031505460a8800f02ad218608584250846043408786f10dba017405c4517812a145a05cc0b901e9217e277844a90bb00c403b477185221dc204ac425012602540f945178a2e06f43bfc7470eca05c43c34517884a07cc09081190a2e1a6c3b2816f02ea1d1c42a872a8a2f1c44378878301c2036c3bf834f0d8e040c1a080f90a2d216e21288598112022c0f94857809606f442ac13302c9214e0088021029d2146378884f884a108c246c05d01e9110e221848c908b2114247484d89ca212e279847e827304e4011448989ea1222424c0c90205211e20782b3060a0324167484589ea11f2421c2af058d136e26d83ee896313a425844ad895a12ee27a84ba890313a4240406d80da0412420c1b9031120fe1de821504f1102e15682c4826f04dc09a81ec849307b402f81350376062211ec23d0f9a08e43e1423d84921f4411e87c083db10940f64249849208dc3e34139826e04e4205483d852e09aa1ffc29b013d0cd621285ca85d310942e342e585d20ffc1724333866a026c19944c389e6130a41dc3c10855183e12d831e8c07180c30782f10c51180e17a82fb0c050ae615b82b9004520e619582b10635) (q (ReplayFast.packedGroup 6 0x19e61e08075034919d601a807e8ce30d64337c36b0cdb131c26546638032097a31cc20906ff0dfc2e2c44f0589158e1db842a8aab0dac2a4c3ef090513a602d805f09d1143e0e481d086030c04254450786b20daa27ac42f0a0d13ce1d0836a8637096c18d44f1858e0744277c45d096d13a61dd81a4812310b4287408f811e02440f944e180b6017408244df86820d1c3e744dd885a198a26dc42d0bcd0b9602482e489b30aec251408586b20dba020c0410109135e03a810889ab0d5c1b544d3855a0bb416344d1876e0f82111c36102960dda10cc2190022088a263c45d039d1316196834c897f0ad416744b588ea130c1b483e9058912ae15a82d289530acc16744a5842a0c1a251c0ed064912761b0802289370d841af8022892f0ad41914495861e0d32249c0c9059d040605e81008923037c08141e9839607a21dac35907690c7e157831e832f06ec0f58196891300340a74487822603a40fc827e88f310340a94477805a01e2239c33105760c8a08ec049023a027a238c1f1013d0ffe09083fe88d30ee4215418b8316019a1ffc1c107fd119e22b8448887f0d1c0924137826e053a02ac0d3087e0152221c37d08f90e162218384834300cc0d0827700f508b60d0842a81d7122423e40d1821e034204cc10f0131015602a80ea80cf014c0334045808a08b2069c04101a5097602c825c80d3014c034446589d2136a231c4e90989117e2798476800f1384003445789c2115a001c4ef00050dee277837a88bb12542434451892a11a2227c4bf0969112e25f84a4888312fc24d443b89aa1342219c4d509450fbe26a84c686fb13d41be43cd892612aa1c2c4df07dd0dfe26e83ee86fb135c1f740078876001a1bdc433000d0de602f884080ff016c03f407b80b601ea1bbc40d06ed0996030826484d3018413441678096059a0b4c04b02d1063602f818c830f017c0c3418980be0622167c40f059d0c962118324864f108c193432388460c8a03cc05b00f101de02d807680fb016c03e4375881a0dd2199c40d06f90c662068378860f10341bd42d5881e0b52168c40f05a10b3620782cc85a7103c169404f808e013a078c05d01e103be02e80ee8553000434d429380021a52148c0010d250a1e000869085070004346428180021a2a135c0010d0d099e00086828457000433f4229800219f20fac0010cf1079e0008674838b000433741bd800219b20d6c0010ce1066e00086988317063c0a741298336120c085c4d508f103ee1de842a81a302cc06840f5808e00bc02740a780be109c2128467031500fe1898354800b10b431f4001807e000407d8004800300fc03080010846109408580f5003e0714135403f807e0004369403f807e073409481bb0382029c0d681bd075e0a1a085c03f0dd205bc37240fb853203ea053c7570e920ebc3b2403f807e042c00280a6807f1d6c0858005007e029e0b781e6807f1d5401f842308060fec213810b07ba00143bf839103ea029c39841f587aa108c31f41c5813a04a20dac4f10939044e0308266814f0e1431c403f814e00fa042c0850882034a07dc42701f500fe2118113000200fc19b833b03630c241aa41ab860e0d5209ac42301d30184135403f82260a6c01f8755000a05bc39c403f82260a6c01f875b000a05bc39e403f82260a6c0028113053606b409a81b5052e0a0402a803f084a0f341d781ab010a03a42e341ab889e138424b844b09de12a411d803f084607dc1158229070a0b5c398833307aa071209ac11305360014089829b035a0a5c140840307f60e440de813501d20a4c1c281ab0e6104d60d88134838b0cf415440fb837e03ea09ac3cd00aa00fc042844f09c2125c000842303ee07143988135013a0cec16b822904761cf209ac05f084a063409a837e838b00fc042844f09c2125c1c2822b08b906f6396816f0e9106ae213842507aa0f742e441138226000421281ab037a1d020d5c11302de1d82089c10b000a029c0858283025206b40308423013a09ac0fc81f50356044c02a8451038a0e140f341bd837a07ca0d8c1b1036e1cc2141c319025206f41e6422b850600fc0fb823b0455071601f8291038a00fc24b822b046a1cd40b7875288bb05bc3ad44518e7205bc3aa43cd8eae0a1e0b7873a825300044364123832202c2085c001084a07040f94099807e034a000c0010136026405c83cd000902e621383e08007112c0424001823a000436781730db50006000800302de1bfa028c4f309b20fba001c6f90003000404d8099084e1cc407d80508003048405181190216026c047803f084602e4091846f08e21384269843b08ba1144000816f02ba056c374876100aa02d40428007051a07d42a440018146042c01f80010006034c0b7815d0ec2021416e82870ed5048e08580a3024604a4090811902de1ba43b080f906821afc06f875e817304640b786e9021605bc051803f00aa124422f84d308a211cc0b680b886ff05d4389416381be0d5205cc10b01360264231812f036602140b180b906fe0f3c3b240a78146029c382443f88a6119221bc007010a10fc21b4463884a1c643a4805f08c51526135875689cf04d40d2449989261262260c84d051111362268084892302d4068448f85620cac18e418180ae060223dc4f308f50fce279849085d3059433441cd85d207342dd41e780a2) (ReplayFast.packedGroup 6 0x274132409381da0c9420481ec810f022c046818900420992041c30d0699009e076802680d30d6402ac14709e5003600e800d02a5014e099816680a300dc066404b84120212022c23b005501062f083c50bc500f61d583a90bb900a60578476804f0ad4192401382760de2004c3c9013a0f2a001c0490006011c00486a50f3500260098003009208ec1208806800f0abc1624003845e028c0778003061e0bfc0518095045e092a001c013046e03bc01380a30082000c14280b3045e005c004800705ae0c1410d826d0d42043c055806901a6140c23083cd085a0a9a003c013046e03bc01380a30082000c04a822f08ce001c014805505460b7428081b5085500a60138013008e025c04984ff05ba0112003c237002603bc01380a30082000c0348504800702541178467008e005c0048003043a001c3c582770855001e004822f002e0874136821f057a02cc02580470052001c12e87a2800f00241178017043a09b4023803d000e1e9a022c3390f51000e059822f0096011c01e80170012011402980290f921ecc3d3828b03ee043c07f80a1000e09b410d82bd061e02fc001845508b20dec0b080d0800f00a402980b3021e02840038050808b08bc059804b008e1f243d987a70f160a2c0fb810f0106034c2308499008a0e0c3e84083812a0b5c0418467061e0e3a041c467010e002418a821508e601ea020c097002e099411780a3002e025c09a846704ea10aa003c449088e114c02080d3010608940034099829e0c1a020c45b024a1132001c0b30082000c16b84550131049611380d28147009c1724099830202fa013c013046e04c4013819f045e08d411d812504820004043882d034210aa013c23b0482067c3f882410476012c41080ff00a6028c013803d0012005404c845b088e062a04cc10f0146009c05980d1013205740ad8225044e10da0cfc2410476012c1e74181857a0c52098c23b04822032096c23510590496233876681df08dc05d8690800f00a402980b3021e01440508449088a114c003800302c204b2015c02b048a091c418402b862e20a2009c013009600ac152801280d30cf4034402b903a05bc4124013808e08dc01587a500261f0419e804700921e6408780b301a6114c23786890502021c00480ab024a03dc07f878900f220ec03b4013808e01243cc823700561e9408780b301a6114c23787c1015601a409280f701fe004c3c44069868a0152009c047010e002403b818f002601a43db40138156011c0248799021e02cc069845308de116c14a804b0f62024c0098057036604bc0208181053a078c09280ef01f21e7a034c04b008e1ec403487af02d61ee2028c0ff00a101a60438009033e01da028c0a100d100ae128835505d609441878237008e09443d282f30d120a04117808700120d44215832905fe1eec01580f701fe1e2403c83c100ed00ae11b802b008e1f0405580490f32043c128833d0166012c3d8803d024a11bc22b8453017e0344156820103b2076c17084b900a204c411e84fb000d0bce0238689050211a411780170012086c172425d8142097216fc40505a5094602387c100921e6417987a507160d1416f850304a207fc1724251875a09421c5c04705ae025c049869884a310841fe825085e70bcc17b850285cb011c17287bb0f82090c3e342e584661efc11887d0835f06bc1724233847208ca172c1b30f6908de1c58236849b12dc22e81d68497119c215423d885a143211bc24d06520d4c125804705ca08f434a82370fa10b9611f84f88497092c19482e50092011c3d287c309be1e6416c84fe8d2b011c11e87d289f308ec120883689ef15241b8424d87160d5412644eb877610aa233c0170012103c206821e871f0bfc2154123824608aa1c5c0df07150bfe00b8009043e0ef410d424d85fe1412125c38f04960934419438f905e093c418438b808e0e2c3c98801049a200a1c5c38b04760e3a1c5c0470d4e1e5217fc047067a01541c58795067a0bfc233423384661ef2233c38b00aa011c06f87cc88830d741bb43fd888213aa17fc2ff0a210e2e1c5805507fa20c406f824f105d0ff611f838b01be090402a8836871701541c5838f848220121c5c05510010cde1c783fd0715097607f846680ab097402a82a4862f093441542a5849a012c40f816f104d097602a804704ba0d1c3d2425d8d560a8c14f8055008e1f1412e829d054a025c04987c301be1e4c3d2831705ae0ce218bc04700921e6408780b300961ec402081af0f710976023868909ee11a427c4055853a0a7c04b80930d2a1a6c16b8055066d06d600b800907720edc10e4055847208ec02382370fa6037c3cb86a50d2a1a8408783170166015406987a108b60c840da87cb03ee0972355c0970126011c211833705251aa60a4837088cf01a423380be8d4f011c3cb82390f251a9602480470f3a08e43cc46a1808e1eac11c87a48d3b0edc1ba469b812e024c19c469986721f1234ac0470d2a20d412687c48d2b08ec11c87d488e70efc21544438886073a1e7c82102da206a131c35d07190446046808b079d02d6131847280ab044405a80f900a91a4e057804e86cb11f422e837d09da0d9421046918092011c071468d884a10aa345c2b704391a1e1ac836887cb0f941f384f08d0708141d183688cff081c25a467d86ba0dd2225c44b0991))) (q (ReplayFast.packedGroup 6 0xaec1988327002a01b413240b5849602d40e383f904da0ba410f8149043a0a9c2fe40b584da05242df80b50c82087c136824b062a07241bf80e502a2073c23e834b097606621bfc0b50c82087c174824b062a092404d800f00420d2c2fe826904420eaa1a5c21d0de60d2c39040b5843e092c18a80ed0492026c0078021016a17f4110820910220d2c40440b581da07b404d813d002607c412482f300da087400a83f7016a0e2a025c20900960804003423384660e3a1b3c1c906fa0dfc1b284e3039e0d9c21043cd8392110a1b4c36908f90f2e0a483908793113c00340858a9202121d9c20101090eae104825b101d0e560e4841908c90e4e07281028723051c2a0438f86b20eca1c5c0ed09460c9c09fc121027d0dee0a4867083c70524152409384b6082400381e30966039421d809303d90de60e482af09e1096612c81ff04f10da625d831c82bb12ec0ae4345839207ea18ac31504490cfe1ae8236864b0edc220431f876e0cca17fc4330965066618f85fd04b619a20aec2af0c1d01c61de807102b906160e18198827f0a5c19c4015802a04fc0c2809e85e7017400c809a852b105420885b884e3155c2478552846b104c20a85aa83fb10342b141fb8286073a0fbc3bd03ed062620683bd0d19055620a85ba81e30f9c3364087810e125400b82e881330eec34640838a921352013c0db04ad005e043849504da009c078811305320c1c01380f104d207e40fd80870106009c07882690022026401081550226023403d80170cbe17f416e856d00ca05243f482950fc903c61228086802f005c043849504d9026e0f681bb0311005e0138087092a0914134802102260a6418381f903f600441798017013608d416982eb017610bc16585f10c6a15742d98149039210540e7833f040a0d942ec82b1060618aa04dc24505e6044c14c830704d2008404e818903fa007c04d80f103da071c20082ff085e0b2c325855d06b20e540a4866e848b103c10ec3b90d19020e06482d2804f021c2078259056a009c34683bb076e0ee4041821d0b22147c2bb853f06b2019412281ff040a0b342b9830d04d909160a28270843b021c013824505ba103c34683b707720872122c0870106103c34683bb076e0ee4122424d8902118c0ea832506dd091615a82590ada17f432f814900ca0d6413881ff040a0b3418885e88107021c01382450a420914043840f0d1a0edc12c859306b20ee41dd85790a8201941268575010609b2126c205049a1a0a122c087081e1a341dc83b7048a0876041830f04390916207868d076e0eec12c82cb06b210bc2ae85b30292091210ec2b5059a12fc0fc803904390d0e1db867c867f0b94042432583fe02ec16943178aaa075a04cc3b701310c5620683b70d190bce1db8100810f021c179430787760f72170c6870b8a1322043c35105d20f841dd808707720edc17042ff84be0e42170c269004200440aa81f904da0b2c17086530bfa15b41048149102a0d0c40842e186b210bc2ae86350be216cc0a482af0412072420a843901090b2e32f82bd885e191a14ac3430ca509b6142859c83b3082425a410183b2044a043c0870c3a040404383e1076e0eec12c86190aa20d640a485a9048b072415e83b107860f7a080c0870b01024e0be83b4810f0f841dc83bb04b2021c04985390772165c122826d020217e2136c3b70cb109161dd856681270f841dd83b9010e024c122826d05960524104829505c10b2e1f083b70cbe0f841db842f059509b61f083bb0772021c2938093048a0f8405e83b9076e0eec2fa814904da17f214ac0bd04ba0212136c35904d909161f0809307760ee404383bb0a360ee41db83bb048a15b2049c25907c20eec1dc808701260bfc18382950a410c1e1dc857885ff0edc2c9409387c20eec2a04087810e024a10bc33306ee085c24e42f386a2092a172c54903ad0b861a882dd84ee14f2165c3510c8d09c6138844b06dd0406104806502010b16019807e857b133c24081ce854f19b402542a58392073a151c2ad058d040605e82710942129c25884510592040415580e5064909b6136848307de0e941b54245817a15842a68359041215142878483090a0fbc2278244853b0bc417d8626813300840088098852b082403282710942118c0a2804a851701941384285885e163a043c08701da041213bc42f0a6509d622e81d484db15342d181490392075204cc1fd03f202620eec03300f103ae0ee80eb0a1d097626484cb08ba113c0ea83ed059109461e183d8849b112c138424b8c26091e2178622848b0da420f82ca847b1914176862c846f106c1c3423580c20ae416682cf03f203140114233899e118c343422f891a0412113c621085a188a112c21f0ca210b4329421f886210bc33540978022054a00bc017012e03a2100c44f099107de108867c83a31394425847503a20fb416341e3855e078c18f41e9849a0b220f1c4ad0589076e1f8842a83b30a641ee41b5885e172a0d9c1e9108a0a220d0c217029a0c1a0cfc4350cd1062e216859a8303166c0b0c42d0b39057610b827e82b709341654135827606e40c640f381e60cfc1a38708826310542b8412585f60bb42c240f38e0e0d143bd40ef848208ca068c3b907c103361c984d4817f108c212811901e5028e0168692812b10940474087810e01ec00780110312) (q (ReplayFast.packedGroup 6 0x33e17580e30206050408b8429032e068c00981f303820f7411240b3848e0bac05581df01660d5405e814701a902ce05e80b305f614f2059c0bd05d602cc1aa853081670bac05d80e30392033c059424783be091c17d85be839f0fac0e7424785d60d542d941df85d602ec05580e30332077c207824683bf033c20786110afa07842d281c9016710540ef847b091502ae02482eb07e20fdc38680d90db20d543bc80b3021e0d1c229846f015603dc173838a83c31034207860d028e15f20b4c2eb01e61c0c1a083470eed035620680d50a69047e29880bd0c210356206840f0a520bec297409f87f2017404740498092027c31982eb081a0bec1d283550c4d027e207838f0c0901261758049074a0e9c1d0811f08520f8420683f507e20fdc285836505c20b9c1718387071a013406a829b037e027a08fc5e508520f82024c2eb072a103402482fd05f20d54322404985d60e5416080bb081a0fd41f883f7073216442ee80bd0a6a0b9c17180cf023e05a41c3838d053606fc0248109015e095a0b4c40d0b2216d40e4842906ca195c0b4815f082e1cdc0f0838107090e661ca82fb07520bac1cc40498092027a1ccc40d08520d541f08642872b10342078429072a185c1d483e10c290e562078429074a0e841f0861e871f103420783a50c010e2e207852d0b0602f42ff416982d20f6a1bfc40f08550d9e0a381c90ce100c6018807e86670efc1bb4123842a0b3207fc4270346048a03dc423085500b6016807a81fb0ef419940f981f21b7c07f869e81f303f407c86a286cb0d9c1b2437b828605142c8436787360e941d4865486cb0d9432d83990cad0d961cb83a10cc10d2e1d3865a813f198c04f41b9885a14ea05fc0bf035902ae055843e827704ec0dc825e86630eec0d14169837e05a2193c0bd0a1d03c61f180f0862b143c27784d28617084c34e41a187820682179c3bd0949088e1df82228167043c05942e18616095a167c30f059d0ade03581a884fb016c030827c856306fc1ed407b815e01ea155c35f041a0dd214bc6330bd20bbc3114279855e0b220dec36103c902c613380b1037907e622e84ed084107b610682b705a5017602e805f03d907961db8376822304441ef40d380c2034a091c267024607d20c9c17f03c902c643180b1032608aa08cc119091906ce0bf81b2803b007424440d383f2008a059c0b301a506360d1815783760632091c157024509c600e886884c309842b6426582860a22130c66902fe172a126c30f06a9092603a827a843f057c32441ef83de11c20e3c27b090e098441e41ab8026001c0ccc2eb06a9055627b81ce827b10b42de4093882a16f2025c3590761001e003801306aa0c3c009400784ca012c003861d02aa165c2b385bb0c7a05240e482af043d012e00980070332024c0e383f9043a0934155813d0a8a16bc2b8804b0b4504f615882af027a0922049c199000e004c13282ab052e15142d78571012605242d18271077207fc103835104f2168409081aa852f004c1588093055e04f4068857883570a5c0d5833a856315642c5813d0292072404282ad040e18940d585d685570d642c085a90aa2182c0a481c906f610541e683a30562174c0d58606854f13942104199800e10b42de8007044e10b4132859b033218fa124c2af06b215c41248578809705240254249882a18e210fc1cf090a0d941e44199855e04f61ac82aa800f004c10f81c707f204f410e8623049a16740cc85650bee18ec0a48209000e131c25b41998492066204dc209013509261248271029215b2124c209040e00fc2e641998aae17bc0a482a6827b0664113819f00260b840d582490c820abc2f48207027a09c40a48568849316542cc8589049215ca170c32d09b1087e10f82bb8362004a138c3b3000d0926157813c843f087c12482650cd2190404985fc84cb004c126c0ed0469092610f86050c3617ac1ac824901ca03b430480150c1e12f42d383950afd0926009823582c6040a10fc0d10333067c00986330c4619ac156813d007e17a209ec207073e0b8204dc2070b99005615782b10c09004e00983150c8e10bc00a406d85ea180200ac013062a197a009c2e9013601b41ac80150026071c204826d044a157412281490be202140ff8205059a1764181838b0469021604281ce81370054329406d84da005400983f9038e092c112855d043a052415385f0802b0ba4217806d108e01b41ac8013038e10241c5809b0a86154c2ab84190562119425e801504e1026e00981c706b201b4204838b0136052412684bd0c82087c3198839048a096c2fe409b8ade161420c85890562119425e848f002b0394424401385d2004c423809b0aba06640a4801506b2026c009813d046b08d431586350b660ac41e640f181e20daa009c2e900da066404d835904ca004c1258635083a15741578149079a16ca009c26500da026c009824884cb0d640368199013609941258635055e16cc155c41506cd09961ac806d0332026c009838b046a0aac12583670b65092630981f185e218aa09ec013027906662c7809b885e00560368847002a18cc2ce86690ada16fc15883590292072420c8442802b0664320801385e603b4124809b03da004c00a419980da190409ec2b5071502d618184a880db0c5432f8653016a15b200ac0ed03da04f401081f109b2) (ReplayFast.packedGroup 6 0x15142a68551082a049c17e803f0a9507e62c985b70ac206640fc422f8b4615e42f685cf05fa07e2106c209040a174a0f2c2fd044d071610682cc82d710b40c0822703a214ea06ec0dd038902de05b822e827b05ac0f2813c83db0b6c112416b83ca09640b583bf081a10ac201833282d705ac0f2822482d705ac0f2831f01de00ac1a281f908fa0bac25d834d085a0ca418d416b83ca0c7c07782df03da05ac0fc41ed85be079421681ec85bf079418f80ef065607e4175842d0c420bc416f431b8bf61884333831b0c7d0cae0f2802a82d710b40b5431f831607961db840d0856100c0f241d1817a074217dc1ff063d07461f281d108410b7e262863085ab0ddc24141f9882a07e41a24259849a089211ec0bd0a4908c621685c883db10bc2ad41ad847a185a001c33f0005026e0d6809a83bb153c2f580650a5507160168108835b06b430b8203040e17ca0d6c205040e17aa0b5c62105f61942087c2df0bf904363298641065618ca056c10d021e06b405681c481d300f40cd40cf805615b2065c78d02d61e3a064c49f10b60772054c0a9045100ae216856a803300ac00c40c5850e09ac1188280813b027423f407788460b0a019c241042a0312001c0d5048208541de81ed04fe00cc00180cf00ee0234074883e8097130c266868704b2012a061c0c905a9022612080d505e6030c06581d880bf0fa4164405b8776017c02d4079811201e214ec29d0af60bd42be433f842a12aa16ac10900de135c1b6830f0d160b5215fc2bf0d0d0cde0a382a48417104c1c940f981f201ce1af820a807301cc01c827e859f0b3c2ea82f10ba50b3e17b82fd0c0d02de08480b702090a661ae8113059e0a6419b424384860ecc19f426389020d12077c263007e03ba14ec2fb05e2160a131c263044907c61c782fb03e101b614e806c818b101406281d886370abc18d411180660442170c5b305f616a213ec3e906dd098e268827c8487106c13140ef875a136c26882e0805700ac07787bb04861f020adc20302b50ed621785b28417082c0714319806600dc08442cf90ae0c620f7c12b03de0b3a169c12d06a1031606282d2871f184c17a86068223044403b436186c207ba13ec27d007e0b8213ec42f04f901b6036860c854f068c15381a485c30eb41704353885a197215cc07502090a9e019815284af05fc1da400380060f1209cc003027107be001838e83b3000c24d40d38006034a0b6c00303dd03e600180f8825b000c1ff40238006008a095c0030571049e0ec82a68137174404d85dc81031fec3c8816d0fe9011e0958081024d0116032819c800714442178505008a000c27e40458626011c12b401980321f4409688308033011400c87c684270c44109434b86120d4a01ec34b074a00f41d685da86970f1c1a585e4878f0e8401e439988260e621e2c2b905a50ece0df825e876310b42fd42ed8c06193c31782ed0c3d0e462608420810f021c24b4145828a0e421d5c5e905de18ca091c123080a0bca1d1c4ef10850da607382af06d211aa168c1cb05a10e7e1968350873710b43144399882a16b21cac42f0c550e4e20c85be871f030c0658022803308e400c40ff884a03fa058c49f01610e2e1dd81a8870f0fec201838d001106361dd818c827300dc09c4385878e0f7a1c0c20108150c5e1dd831703510dde085819c86db0c3c249434781760e4a1a1c35d05e50d061e0868c867708541a142e58c7e039c29d41838cca19ac1e2866880af015c0c14051803a0142066c2e5019901560a382e500a9020e0a383970106075a0e7c1490986212c0e7836a862f05440a983bb09cd031e0848163038204840828317018d0ce619d831781da07ca0aac1cb02a903f610880fc82b702f40ad4107806e00cc083430d828e0e9418b42e1874a177a16fc42f0be10b660a382d903ad0b6e1dd83e085b315241b642d1828e19c2161c40d08e50b0618284a88427084c16884050d390a6e06084d684fb0e94323424982420ce211dc3c1049107863ed87dd02e205dc3ec88570fad069e125826d017a0b720c8c7f70ffa06443ff41178ada10bc2ae405d8e461b2c38e805d0d6d0246206813302a5017616d803480b7016c11081a68093103c024805d05da0bd42bf405d809201740f04049881a01240f082f1028e1912024c40d081e0bb417a8048811f0b6401a405d85e2163200cc23b04621efa005c09109d209f41db808f0016006408b805c84fb144c1d2850884e710541e640918122144a120c3bd0481091e18683548483085413e4221801600640a9421787720f620efc06504e500ae120802a822f053c203837681f30ef410b40e3877a0dd206ac21505be0bca067c36102960bca059c69701661de2055c0ab0afd02ce11d876e815708242bb4049828e185a01ac2eb06aa077c059803505f6163a01ac0b3015600d42c680e302ea1d641a386fc806b012420680d505d60d5405580b303be033c2c782c3085200d407c8197034900d620680e3006a1c6c0198220806b103401a83490de6054c37e813302de1bda071c673068e1a3a067c2c3019e147417d851e819f02ec0848117020502ce0ef82c305d602ec0558049016604240818355019e038c08bc4d700de103408b871b0d0a08860a98751026605bc3994117881a103c21482210042054c0cb81a281c7103406ac1510e4d)))) (q (q (ReplayFast.packedGroup 6 0x2e048800b0076013404f812c801703bc00580e3017200ec070877c81730bdc01a400b8076103c00580e301c2036c36083550289002e048803b009a02e4005812c817304cc2148060812300ec0708091017205a4079413381b600ea079c40f04960bc41f8842907ee0f84171839a81731034214875d0eea03cc1f0877d07ae001c32140b381c200ea048c0b9007700ec09980b302f60242099c03b0e5e051c3b140b38cf6051c34b409182de1d0a01dc0910d2e04cc04880b301c6095401d81750e4d04ce3b18091881a10a409981550d0205e438b403b807602420aac17b081a10a40bb8677026704cc0a8813b054d051e0b981710d01025e1c1866480db01b40d64049881a103c04b8049028e01b431640e381c6177c00385e881c7038c2f4414585fa092a09cc3b50b7d032642583f30191006e215810304e2006a09ac351025a085a07dc209028e03ec1f583ed06de080404c4131828606ca097c0bd07460752060c00706a501160a18044816f13440c540058c8200140038636800b0014320403380e200cc060400589a20012035c10500d602da095c143030904a62bb851f00ca14fa092c1430251048e00382bc816b139c0d44027816a0c0c0134121841618ca08ec1f903c503ee0a3805f8412074c241848507de017a078c2ef054501160e18044819703c412680ca81e3032c01f80fa819707c400382bd09ea0e5417a842d019603c432840cb872a0bdc07140818102032c0ba816f0fe503ae0e480ea82330d5c19b8147024901660a381d705b201642424115824604f207fc1f70531038e26884da81a7087c2d840c185e604f205cc0e1069d010e021856e809f013c16140b1828a15840a18592814f048419c4097853a025a02dc22100b5018636286c30855013e20181a1077e0dd4108804f01461344133828703360f5c2f382390501013e058804f0116029c0d240238046018411d40ad81460c6a052c1c3068a050c16a405f86de0166227805e80af0e2c18c83168087148c05e85a680830764071401f818214fa00dc319029d0046008837b028e14fa008c37b0abd0006008801f003600842128423000204ac020805707a204c4114804301720a0c42d809d02ae046402c8267035e03fc429818f015a0704096811d05260454052828d032902b621383da80af034c1c380110256034c11482a9036e010c02084250042099c05c828302ae0a3c11580ff03ce029409783af10a602b40c780568173004400f80210171034e01085168173034c0624041802204ac01080b90bce100c1fd819b026a0e1c1548389008104d612f8267037e0f4c1544131884e0ac412f412b884a2164027412589060fbc1cb836a81f70b3c14b4089811204f207cc1b90a7901ce20680fa804701cc14d82230046053407c411b861e07bc09581c481e30edc185821305560d82063c3d10449030e12d88188183153c05e8518812f1634092857e800f03bc003407982120414060811880b7025c09c400780f2016c0038075020a065c33c4007800e01e400980c304d9012e1fd81da800f01e402d800700ea0f041a881c700ea04141e0832104f5001e0cc80070096001c0c5404b81e213940e7802a800f01e402d835506a20bac063804b01e21394261884b039e001c1e585070512151a078c421082a03c42a240c780ea031c183404b80b60d541758131084213941dc859704a2012a04bc021012d016e02d823300b6062a064c46b068e10f2035c11b06a1016e11780c900f200a41b1805b06320c5c03582d3060d03261b180a982a200a203cc0ef015201e40648367076903261428079849a01e405480c90496055409a827681930a1403cc079019206ec0544079819202a403c83670a4901e603c8135839210541ac832703a2120c23e83ef057e0df2054c0a9026a0f040b2853902fa09140cf417d881e171c215807b039a039c31e41658b2e059430e8539033207420aac52505c207442d4413582ca093409a40f1829203c209ac165019216ec2b38415039e139416f40798b5201e401f85a0819304c40cc85810842139433f803f0ae902a61b180a900520ec416d81508153032401480a902a1032609a802902aa08cc0a883bb01920dfa0aac0290282063209ac02902a2049e16d818081330824164407985fa0742014c13d024e02a4014809900f1030e0a38155039619c41744099827a0af4217820c8053049c09e802901860264014817d00f2049c15b83b1026a08c204cc02902fa01e40938233066207ac11a402980f2049c0be81f30132051c0148231039619c40cf4099881e0264119c42d033e0d9c2de41f382fa01e40f985270bda17e405e8359061907ce0a3818d831a18740ddc3670b510636104837109961174152823d03ad05f6093813d085a0b6c32e4155885e170209ac14702aa082411340c3848e030a054c2db074a0b3203cc26d00f2049c15b818080f304f42c983a500f2049a014c3bb06620e2c1bf8135005202a41334079827a164c0c085970af20cc41c5817d037608cc0c681f3001e01e2119c3bb084a0dfc2c0830704120f0c119431b84b60a0a15bc4e107760d4415b812d060d0b7e0cc8420824f03bc09342cd87521972093c13d024e0af4117c42f0b1e08362d983670c9907e62a486a8824f093409e81f9028a049c01f813d043208bc1068816824f) (q (ReplayFast.packedGroup 6 0xbc13c84b3086601d4145400d8096027c013803b01060b6c11280830052012c01382b306020b6c00d841b01b603a4006408380960544014c2590096027c126808d00960b6c041824d060a027c01380a1021e0ee425480db03ea00a2050c0a10b6602a4050858f023a1572046c26d044a0524044c2db022d020e0138305058220dc41880b701b61f4203ac25b0041012e18284a904b2035c18283b70566012c173405d8412027a009c14303ae089c0ae847c80030004009405782320072015c02b000300040f6404380b600a2004c03f011e02d400d83bf00ea00243c380288037027c00d808f000a020c093401b800a027c047835706ca02c400d816106ae033400dc0570b3605242aa801a806f033c032804e802b002c05e8036800b00fc1268005008602f400a8226808700540c04005800a005407c401f815a0d2a00ac4d1013e00ec1aa82db09a202c418482eb000a093416d801f09a2027c021801500ba011200ac11d06e216041c08586800b0d4405d8005011a022c1aa81030612029a002c0bb06aa040c12680e50612000427083290112001400a800b0032007418e826309790226010816d00160064098804c805f15e4268809f005e022205bc23f01c502d61ce80e28167093c07140af85f2038a002c32f000902b61968004815703b4002405b88460012006c00d00b502a610280e28083072c0e480408147097413c836f096e0fac13a40a1853e038a043c04f001603ec022407b8652021c03d40038006047a04fc0030cbd027600181288137000c0ee40438006010a04ac0030241024e00180d2803f000c00f408f80061992044c003015501ee001810c80ef000c1d540758006060a038c00304c10056001801480df000c19a406b8006169a033c0030a9d015e001856880a7000c335404f800617f2026c0030b9501260018632808f000c32940458006188a020c0030b3d00de001853c8067000c29f402b800606ac0c4865e8043000c334401d800616fa00cc0030ad9002e001859c800f0ad40024003800e000c2688224800700fc00c8007000601c40d880030042006400383bd019600cc014800b01b6053c14882710921000e0108019000e00ac04482150006090401b801d008100ae0108019000e0ef426880ef085a00ac0cf807b0b9206040b5813105d6032c26282e48043006402780068033001c26883b10032001c21182c3027a050426880ef0042011c1cf80cb07321084272845f10960a942928545008a16f2023c019000e108c161813d028213440778047073e032c1cc83910461008605b80068033001c09e814109a2001400c814b009200840c5800709a210b40cf82270b7a0abc139824306b61372010c13d009203bc065800109a205aa00cc021003203741aa4019800e04f4077819b00520dcc1aa83130032038a010c005000e04f416284d1005610b41d8819f0a7616f412d806500421374029815f0fd6214c1344021800e1344077813d00560014216853b076201940cf825b058a013401082690fdd0136002800709a203bc21683b1033e14ec12d806500ae128414581ff00ce038c026807480cf03fc3f740578126001c07784af0842090c0654007824600fc003404781da041c09b403d8002089201cc3230009008e10180e28003093401f80010072008c012c0070135008e000803f049a00e410c833d031e03dc02b803d1016011c2368447004604243f680a100ce009406d87be80471da4051808f0f7e205c0ba8822800300fc071824d077e0b0c011807700f601ac03780a30002086c0624057812a015c051826a81331214227803f01e2038a04bc3c10051006e0a481d68017002c00d405b8016016a04ac00b09d502460058468811f002c116407b80161a3203cc20f0622094a026c04d04b100ce003813d00f200cc0038079009a038c09e80ef085a0604113818901260bf42e484210192139203cc007027a03bc0268079022a03541a182eb01760a5421084e5109610b40c0850f0b7901e6077804d01c601d60f2816a809b13440034029801610aa003c00701a20302003c0a9000e00a4165403980160f0426b883b00ea0ae401c827102a606a2014c029000e0d4c005865909c20eec03d84eb0d1a001442c8079013a04d408980ad0be900a6005808f000e038c32c8353077601ec002804d005217d4080814104b602441bf828310b603d2026c00b077601ec0028537009a11a42e180e7017e03841aa40918a6e18642fa82fd02b5023e0038592805f0814017406d80160872030c2a101c5017610380e2809b002c1a04049829a052c1df837f012a046a01dc3a701c500d6104827d013100be12380e280230edc07e81f70422044413f400b8076004417580db06aa002c21483dd081a0fd4207802f06ca08dc17683a100d900be005842907ba004420787850ec61de403083d5006a0b5c1764011801610a41ee80b30efa10341b2800b0eba1df41fa83f10712215c0bb87228017002c008803b0852036c07080d900c21df436c808f0f01002e214800b081a215c1fa83f107c20e341b24011807610a4005840d02a200bc23c80b5015e0884096400b80760384005840d085201243918091002204ec0d14049809a00d416b80bb00760d5402480d900b9024639f877d07ea0fc43b6838d012d013601d842901b61adc35e817700c1) (ReplayFast.packedGroup 4 0x24c3f04019804a09b2007c025034e003c008c0530022016c048401180a60094136824b05b604e40e4804700320c540088048801f003c00a805305b60094136802703c200b41628095027203ac0ac8080801f005402982db0006009402982db022e092c087802703c219d403f807d058a003c045818703220bec02e4027822e0b74032810e804b014c26882db02a202c40028027004a014c26882db02a202c40028163021200b43c687f9000a05ec3fa4025807e014c26882db02a202c40028025004f058c35c8090804b014c26882db02a202c404f8005004a08643fb803101b6037c3f187ad1026026c04e80b300b1007e002809908d5007602182af088219f40a081ff03d1006e092826480070aec001806d0006007400d801f009e0014268809f001a009c07d8066804f001404f800d0292009c0e4806b0412028a013c09f02920014006805f0089007600e800d084a006c001824b03fa027c058801503ae120c24283ef089e00d4087401d884a02440014019815e0de2008c00d0022027c058824b05ba028c09781ff05d6094a001c05300361094001801907a2007407c80210a1e120c1f783d1014a01a401b8073013d008e01181de8007006c00680050862000a00ac0150089006e212800d006614842c0818104da0014048801f0af2))) (q (ReplayFast.packedGroup 3 0x44000806f000a000c0278073013e00841ac8054800700041e8822700120044026800300920ab4067800f01f2001401f807700c20b1c17f802280130044000806f000a0f440048097010e089c04f83bf00390046000800f07a2011411280f9002a007c024834b06520da4056400f80020f4401e800107a2089406780050286070c0eb8483021604ac0ce8063020a01c4072800107a20894002802b01560084009804e80030064012800f0002010402982db022e07ec23e85150042000402081930099003e012805305b6003c05d80df00a2006408b824b002200c4087802702861f7c3f380fb0692027c0de832502ce) (q (ReplayFast.packedGroup 2 0xb6c001800d09a202c40a88007004201ec08780090016030c002400b870a0922004c13f002d001e16d84d10162027c044810f04da008402381b504ca072c0bf8483010a006c21d826f04ad000e00384d10005001e12c8000800b001c01c4003811e027c02b800a8003000c0b080008007000c06380008007) (ReplayFast.packedGroup 1 0x2093411280030002001419d8079048a008404f803b04da0b4402640058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13435 : (runProg 6 (evenMask 217) (s13435,get4 s13435 0) p13435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h88 h94 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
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
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s13435 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7153 u99 99) u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1714,(R u121 Z2957 121),Z5755⟩,⟨(R u7 Z304 7),Z1977,Z3566,(R Z5986 u88 88)⟩,⟨(R (R Z677 u30 30) u46 46),Z2269,Z4610,(R Z6328 u80 80)⟩,⟨Z1044,Z2616,(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z6702 u116 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7625 u104 104) u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1763,(R (R Z3095 u28 28) u58 58),(R (R Z5787 u63 63) u127 127)⟩,⟨(R u7 Z336 7),Z2042,Z3674,Z6040⟩,⟨(R u95 (R u71 Z751 71) 95),Z2336,(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z6382 u104 104)⟩,⟨Z1121,(R u20 Z2679 20),(R (R (R Z5453 u63 63) u91 91) u127 127),(R Z6777 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1828,Z3326,(R (R (R Z5837 u63 63) u124 124) u127 127)⟩,⟨(R u76 Z467 76),Z2140,Z3775,Z6154⟩,⟨Z864,Z2461,(R (R (R Z5207 u63 63) u90 90) u127 127),Z6440⟩,⟨(R u95 (R u71 Z1175 71) 95),(R u126 Z2818 126),(R (R Z5571 u63 63) u127 127),(R (R Z6864 u99 99) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1898,Z3430,(R Z5866 u124 124)⟩,⟨(R u92 (R u76 Z592 76) 92),Z2210,Z3854,(R Z6236 u80 80)⟩,⟨Z928,(R u121 Z2542 121),(R (R Z5302 u63 63) u127 127),(R Z6524 u88 88)⟩,⟨(R Z1365 u28 28),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128),(R (R Z5701 u63 63) u127 127),Z6946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7403 u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1729,(R u121 Z2963 121),(R Z5766 u124 124)⟩,⟨(R u71 Z320 71),(R u7 Z1987 7),Z3572,(R Z6002 u99 99)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u76 Z2275 76),(R (R Z4692 u63 63) u127 127),(R Z6338 u80 80)⟩,⟨(R Z1072 u117 117),(R Z2661 u116 116),(R (R Z5395 u90 90) u124 124),(R Z6724 u99 99)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7798 u99 99) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1787,(R u126 Z3204 126),Z5799⟩,⟨(R u7 Z342 7),Z2055,Z3689,Z6056⟩,⟨(R (R Z783 u12 12) u32 32),Z2401,Z5015,(R Z6396 u116 116)⟩,⟨(R (R Z1128 u88 88) u94 94),(R u20 Z2684 20),(R (R (R Z5472 u63 63) u91 91) u127 127),(R Z6790 u80 80)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1835,Z3375,(R Z5845 u124 124)⟩,⟨(R u76 Z479 76),(R (R Z2161 u46 46) u58 58),Z3782,Z6172⟩,⟨Z882,(R u64 Z2473 64),(R (R Z5234 u63 63) u127 127),(R Z6452 u88 88)⟩,⟨(R u57 Z1239 57),(R (R Z2872 u117 117) u127 127),(R (R Z5585 u63 63) u127 127),(R Z6869 u104 104)⟩⟩,⟨⟨Z269,(R Z1922 u117 117),Z3458,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127)⟩,⟨Z615,(R Z2240 u99 99),Z3861,(R Z6252 u88 88)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z2581 u54 54) u58 58),(R Z5310 u124 124),(R Z6624 u116 116)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u57 Z2945 57),(R (R (R Z5707 u63 63) u124 124) u127 127),Z6956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7541 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1750,(R u57 Z3020 57),(R Z5772 u124 124)⟩,⟨(R u71 Z325 71),(R u7 Z1995 7),Z3591,(R Z6012 u104 104)⟩,⟨(R u7 Z716 7),(R u76 Z2283 76),(R (R (R Z4730 u63 63) u124 124) u127 127),(R Z6348 u80 80)⟩,⟨Z1077,(R Z2665 u99 99),(R (R Z5406 u90 90) u124 124),(R Z6737 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1819,(R u64 (R u62 Z3278 62) 64),(R (R Z5815 u63 63) u127 127)⟩,⟨Z387,(R u57 Z2095 57),Z3710,Z6100⟩,⟨(R u1 Z827 1),Z2438,(R Z5040 u124 124),(R Z6408 u88 88)⟩,⟨(R u7 Z1139 7),(R (R Z2740 u54 54) u61 61),(R (R Z5492 u91 91) u124 124),(R Z6811 u99 99)⟩⟩,⟨⟨Z194,Z1842,Z3386,(R (R Z5851 u63 63) u127 127)⟩,⟨(R Z514 u12 12),Z2186,Z3806,Z6188⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z5276 u63 63) u127 127),(R Z6502 u88 88)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2878,(R Z5670 u124 124),(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨Z291,(R (R Z1949 u46 46) u54 54),Z3472,Z5968⟩,⟨Z647,Z2245,Z3868,Z6292⟩,⟨(R u20 Z977 20),(R (R Z2586 u54 54) u58 58),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R Z6652 u99 99)⟩,⟨(R u96 (R u95 Z1582 95) 96),(R u121 Z2949 121),(R (R Z5737 u63 63) u127 127),(R (R Z7029 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7554,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1759,(R u57 Z3034 57),(R (R Z5778 u63 63) u127 127)⟩,⟨(R u71 Z330 71),(R u71 Z2019 71),Z3651,(R Z6024 u116 116)⟩,⟨(R u95 (R u71 Z745 71) 95),Z2310,(R Z4935 u124 124),(R Z6360 u88 88)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u20 Z2673 20),(R (R Z5415 u90 90) u124 124),(R Z6757 u99 99)⟩⟩,⟨⟨(R u65 Z70 65),Z1824,Z3320,(R (R Z5831 u63 63) u127 127)⟩,⟨(R u65 Z424 65),(R u121 Z2119 121),Z3718,Z6116⟩,⟨(R u65 Z847 65),(R Z2452 u127 127),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z6424 u99 99)⟩,⟨(R u71 Z1167 71),(R u126 Z2812 126),(R (R (R Z5502 u63 63) u91 91) u127 127),(R (R Z6832 u88 88) u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1871,Z3422,(R (R (R Z5859 u63 63) u117 117) u127 127)⟩,⟨(R u92 (R u76 Z580 76) 92),Z2196,Z3835,(R Z6226 u116 116)⟩,⟨Z917,(R u57 Z2512 57),(R (R Z5291 u63 63) u127 127),(R (R Z6514 u88 88) u104 104)⟩,⟨Z1355,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z5692 u63 63) u127 127),Z6888⟩⟩,⟨⟨Z295,(R (R Z1971 u104 104) u110 110),Z3531,Z5976⟩,⟨Z653,Z2253,Z3963,(R Z6300 u80 80)⟩,⟨(R u20 Z986 20),(R Z2610 u116 116),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z6682 u104 104) u116 116)⟩,⟨(R u65 Z1692 65),(R u121 Z2953 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z7093 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7156 u99 99) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1723,(R u121 Z2958 121),Z5758⟩,⟨(R u7 Z316 7),(R u7 Z1981 7),Z3568,(R Z5988 u88 88)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z2270,(R Z4666 u124 124),(R (R Z6330 u80 80) u104 104)⟩,⟨Z1046,Z2623,(R Z5383 u90 90),Z6708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7710 u88 88) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1764,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5788 u63 63) u124 124) u127 127)⟩,⟨(R u7 Z339 7),Z2047,Z3675,(R Z6042 u80 80)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z2342 u110 110),(R (R Z4964 u91 91) u124 124),Z6386⟩,⟨(R (R Z1124 u88 88) u94 94),Z2680,(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z6780 u80 80)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1830,Z3339,Z5840⟩,⟨(R u76 Z470 76),Z2151,Z3776,(R Z6162 u116 116)⟩,⟨(R u20 Z875 20),(R u64 Z2462 64),(R (R Z5220 u91 91) u124 124),(R Z6442 u116 116)⟩,⟨(R u20 Z1195 20),Z2825,(R (R Z5576 u63 63) u127 127),(R Z6865 u99 99)⟩⟩,⟨⟨Z247,Z1899,Z3443,(R (R Z5867 u63 63) u127 127)⟩,⟨(R (R u76 Z594 76) u80 80),(R Z2236 u99 99),Z3858,Z6240⟩,⟨Z943,Z2560,(R (R Z5306 u63 63) u127 127),(R (R Z6526 u88 88) u116 116)⟩,⟨Z1447,(R u57 Z2939 57),(R (R (R Z5704 u63 63) u117 117) u127 127),Z6951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7466 u80 80) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1744,(R u121 Z2964 121),(R (R Z5767 u63 63) u127 127)⟩,⟨(R u71 Z321 71),(R u7 Z1990 7),Z3574,(R Z6004 u99 99)⟩,⟨Z705,(R u76 Z2277 76),(R Z4722 u124 124),(R Z6340 u80 80)⟩,⟨(R Z1073 u117 117),(R (R Z2662 u99 99) u116 116),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z6726 u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7801 u99 99) u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1788,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5801 u63 63) u127 127)⟩,⟨(R u7 Z343 7),Z2083,Z3696,(R Z6060 u88 88)⟩,⟨(R (R Z784 u12 12) u32 32),Z2402,(R Z5019 u124 124),Z6400⟩,⟨Z1129,(R u20 Z2685 20),(R Z5474 u91 91),(R (R Z6791 u80 80) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1836,Z3382,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u76 Z481 76),(R (R Z2162 u46 46) u58 58),Z3783,Z6178⟩,⟨Z897,(R u64 Z2474 64),(R (R Z5257 u63 63) u127 127),Z6472⟩,⟨(R u57 Z1242 57),(R (R Z2873 u117 117) u127 127),(R (R (R Z5586 u63 63) u124 124) u127 127),(R Z6872 u116 116)⟩⟩,⟨⟨Z287,(R Z1923 u117 117),Z3469,(R (R (R Z5872 u63 63) u124 124) u127 127)⟩,⟨Z621,Z2242,Z3863,Z6272⟩,⟨(R u20 Z971 20),(R (R Z2582 u54 54) u58 58),(R (R Z5311 u63 63) u127 127),(R (R Z6636 u99 99) u104 104)⟩,⟨(R u95 Z1487 95),(R u57 Z2946 57),(R Z5715 u124 124),Z6965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7542,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1752,(R u57 Z3021 57),(R (R Z5773 u63 63) u127 127)⟩,⟨(R u71 Z327 71),(R u7 Z1996 7),Z3613,Z6016⟩,⟨(R u7 Z720 7),(R u76 Z2286 76),(R (R (R Z4732 u63 63) u124 124) u127 127),Z6352⟩,⟨Z1079,Z2667,(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z6741 u99 99)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7828 u99 99) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1821,Z3317,(R (R (R Z5816 u63 63) u124 124) u127 127)⟩,⟨(R u1 Z389 1),(R u121 Z2112 121),Z3712,Z6108⟩,⟨(R u65 Z840 65),(R Z2448 u127 127),(R (R Z5041 u63 63) u127 127),Z6418⟩,⟨(R u7 Z1141 7),(R (R Z2741 u54 54) u61 61),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z6813 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z1865 u99 99) u104 104) u116 116),Z3388,(R (R (R Z5852 u63 63) u124 124) u127 127)⟩,⟨(R Z515 u12 12),(R Z2187 u110 110),Z3823,(R Z6192 u88 88)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z5283 u124 124),(R Z6504 u88 88)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2885,(R (R Z5671 u63 63) u127 127),(R Z6879 u116 116)⟩⟩,⟨⟨Z292,(R (R Z1950 u46 46) u54 54),Z3503,(R Z5970 u80 80)⟩,⟨Z649,Z2247,Z3875,(R Z6294 u80 80)⟩,⟨(R u20 Z980 20),Z2605,(R (R Z5361 u90 90) u124 124),Z6664⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),(R u121 Z2950 121),(R Z5741 u124 124),Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7559 u104 104) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1760,(R u121 Z3058 121),(R (R Z5784 u117 117) u124 124)⟩,⟨(R u71 Z331 71),(R u71 Z2023 71),Z3658,Z6028⟩,⟨(R u71 Z746 71),(R (R Z2316 u46 46) u61 61),(R (R Z4936 u63 63) u127 127),Z6370⟩,⟨(R (R Z1101 u30 30) u54 54),(R u20 Z2675 20),(R (R (R Z5416 u63 63) u90 90) u127 127),(R Z6759 u104 104)⟩⟩,⟨⟨(R u65 Z71 65),Z1825,Z3321,(R (R Z5833 u117 117) u124 124)⟩,⟨Z440,(R u121 Z2121 121),Z3733,Z6120⟩,⟨(R u65 Z849 65),(R Z2453 u127 127),(R (R Z5055 u63 63) u127 127),Z6428⟩,⟨(R u95 (R u71 Z1169 71) 95),(R u126 Z2813 126),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R Z6856 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1879,Z3424,(R Z5860 u124 124)⟩,⟨(R u92 (R u76 Z586 76) 92),Z2198,Z3837,(R Z6228 u116 116)⟩,⟨(R u20 Z919 20),(R u57 Z2518 57),Z5295,(R (R Z6516 u88 88) u104 104)⟩,⟨Z1361,(R (R (R Z2926 u88 88) u116 116) u128 128),Z5695,(R Z6890 u88 88)⟩⟩,⟨⟨Z296,(R (R Z1974 u104 104) u110 110),Z3550,Z5978⟩,⟨Z654,Z2254,(R Z3967 u124 124),(R Z6304 u80 80)⟩,⟨(R u20 Z989 20),Z2611,(R Z5373 u90 90),Z6690⟩,⟨(R u65 Z1703 65),(R u121 Z2954 121),(R (R Z5751 u63 63) u127 127),(R Z7096 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z7165 u104 104) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1724,(R u121 Z2961 121),(R Z5759 u124 124)⟩,⟨(R u7 Z317 7),(R u7 Z1984 7),Z3569,Z5998⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u76 Z2272 76),(R (R Z4670 u63 63) u127 127),(R (R Z6332 u80 80) u104 104)⟩,⟨Z1060,Z2632,(R (R Z5388 u90 90) u124 124),(R Z6710 u116 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z7713 u88 88) u99 99) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1767,(R u126 (R u121 Z3157 121) 126),(R (R Z5795 u63 63) u127 127)⟩,⟨(R u7 Z340 7),Z2048,Z3677,(R Z6044 u80 80)⟩,⟨(R Z780 u12 12),(R Z2344 u110 110),(R (R (R Z4965 u63 63) u91 91) u127 127),Z6392⟩,⟨(R (R Z1126 u88 88) u94 94),(R u20 Z2681 20),(R Z5466 u91 91),(R (R Z6786 u80 80) u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1831,Z3372,(R Z5841 u124 124)⟩,⟨Z473,(R (R Z2157 u46 46) u58 58),Z3778,(R Z6164 u116 116)⟩,⟨(R u20 Z877 20),Z2463,(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z6444 u116 116)⟩,⟨(R Z1206 u32 32),Z2826,(R (R Z5580 u63 63) u127 127),(R Z6866 u99 99)⟩⟩,⟨⟨Z267,(R Z1920 u117 117),Z3445,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨Z599,(R Z2237 u99 99),Z3859,Z6244⟩,⟨(R (R Z964 u84 84) u91 91),Z2563,(R (R Z5308 u117 117) u124 124),(R Z6532 u88 88)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R u57 Z2940 57),(R Z5705 u124 124),(R Z6954 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1746,(R u126 (R u121 Z2996 121) 126),Z5768⟩,⟨(R u71 Z322 71),(R u7 Z1992 7),Z3579,Z6008⟩,⟨(R u7 Z707 7),Z2279,(R (R Z4726 u63 63) u127 127),(R (R Z6342 u80 80) u116 116)⟩,⟨(R Z1075 u117 117),(R (R Z2663 u99 99) u116 116),(R (R Z5401 u90 90) u124 124),Z6734⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7810 u104 104) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1791,(R u64 (R u62 Z3275 62) 64),(R Z5805 u124 124)⟩,⟨(R u7 Z344 7),(R u57 Z2086 57),Z3707,Z6080⟩,⟨Z811,Z2428,Z5022,Z6404⟩,⟨(R u7 Z1132 7),(R u20 Z2686 20),(R (R (R Z5480 u63 63) u91 91) u127 127),Z6798⟩⟩,⟨⟨(R u76 Z185 76),Z1837,Z3384,(R (R (R Z5849 u63 63) u117 117) u127 127)⟩,⟨(R Z491 u90 90),(R Z2183 u110 110),Z3803,Z6180⟩,⟨Z909,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z5267 u63 63) u127 127),Z6484⟩,⟨(R u57 Z1248 57),(R (R Z2875 u117 117) u127 127),(R Z5661 u124 124),(R Z6874 u104 104)⟩⟩,⟨⟨Z288,Z1924,Z3470,Z5956⟩,⟨Z635,Z2243,Z3864,Z6284⟩,⟨(R u20 Z973 20),(R Z2584 u58 58),(R (R (R Z5312 u63 63) u124 124) u127 127),(R Z6638 u99 99)⟩,⟨(R Z1498 u94 94),(R u57 Z2947 57),(R (R Z5716 u63 63) u127 127),(R Z7014 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7543,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1755,(R u57 Z3022 57),Z5776⟩,⟨(R u71 Z328 71),(R u7 Z1997 7),Z3620,Z6020⟩,⟨(R u7 Z723 7),(R Z2289 u124 124),Z4929,Z6356⟩,⟨Z1082,Z2668,(R (R (R Z5413 u90 90) u117 117) u124 124),(R Z6743 u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7830 u99 99) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1822,Z3318,(R (R Z5822 u63 63) u127 127)⟩,⟨(R u1 Z398 1),(R u121 Z2115 121),Z3713,(R Z6112 u80 80)⟩,⟨(R u65 Z843 65),(R Z2450 u127 127),(R Z5045 u124 124),Z6420⟩,⟨(R u7 Z1145 7),(R (R Z2744 u54 54) u61 61),(R (R Z5497 u91 91) u124 124),(R Z6818 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z1867 u99 99) u104 104) u116 116),Z3412,Z5854⟩,⟨(R u76 Z526 76),(R Z2188 u110 110),Z3830,Z6212⟩,⟨(R Z915 u90 90),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z5288 u117 117),(R (R Z6508 u88 88) u99 99)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2888,(R (R Z5679 u63 63) u127 127),(R Z6881 u116 116)⟩⟩,⟨⟨Z293,Z1956,Z3519,(R Z5972 u80 80)⟩,⟨Z651,Z2248,Z3881,(R Z6296 u80 80)⟩,⟨(R u20 Z982 20),(R Z2607 u116 116),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z6674 u104 104)⟩,⟨Z1659,(R u121 Z2951 121),(R (R Z5742 u63 63) u127 127),(R Z7084 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7613 u99 99) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1761,(R u64 Z3077 64),(R (R (R Z5785 u63 63) u117 117) u127 127)⟩,⟨(R u71 Z332 71),Z2035,Z3663,Z6032⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R Z2318 u46 46) u61 61),(R Z4945 u90 90),(R Z6374 u99 99)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u20 Z2676 20),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R Z6762 u116 116)⟩⟩,⟨⟨Z88,Z1826,Z3322,(R (R (R Z5834 u63 63) u117 117) u127 127)⟩,⟨Z459,Z2136,Z3737,(R Z6126 u88 88)⟩,⟨(R u65 Z856 65),Z2454,(R (R (R Z5056 u63 63) u124 124) u127 127),(R Z6432 u104 104)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R u126 Z2815 126),(R (R (R Z5507 u63 63) u91 91) u127 127),(R Z6858 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1893,Z3425,(R (R Z5861 u63 63) u127 127)⟩,⟨(R u76 Z587 76),Z2207,Z3840,Z6232⟩,⟨(R u20 Z922 20),(R u121 Z2535 121),(R (R Z5297 u63 63) u127 127),(R Z6518 u88 88)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z2928 u88 88) u104 104) u128 128),(R Z5696 u124 124),(R Z6899 u116 116)⟩⟩,⟨⟨Z297,(R Z1975 u110 110),Z3563,Z5980⟩,⟨Z657,Z2256,(R (R Z4510 u63 63) u127 127),(R (R Z6306 u80 80) u88 88)⟩,⟨Z1023,(R Z2612 u116 116),(R Z5375 u90 90),(R Z6694 u116 116)⟩,⟨(R u65 Z1704 65),(R u121 Z2955 121),(R (R (R Z5752 u63 63) u124 124) u127 127),Z7110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7285 u104 104) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1726,(R u121 Z2962 121),(R (R Z5760 u63 63) u127 127)⟩,⟨(R u71 Z319 71),(R u7 Z1986 7),Z3570,Z6000⟩,⟨(R (R Z703 u94 94) u110 110),Z2273,(R (R Z4672 u63 63) u127 127),(R Z6334 u80 80)⟩,⟨Z1070,(R (R Z2660 u99 99) u116 116),(R (R (R Z5389 u63 63) u90 90) u127 127),(R Z6712 u116 116)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z7716 u88 88) u99 99) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1770,(R u126 Z3197 126),Z5796⟩,⟨(R u7 Z341 7),Z2054,Z3679,Z6048⟩,⟨(R (R Z781 u12 12) u32 32),(R Z2346 u110 110),(R (R Z5011 u63 63) u127 127),(R Z6394 u116 116)⟩,⟨(R Z1127 u94 94),(R u20 Z2682 20),(R (R Z5471 u91 91) u124 124),(R (R Z6788 u80 80) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1834,Z3373,(R (R Z5842 u63 63) u127 127)⟩,⟨(R u76 Z477 76),(R (R Z2159 u46 46) u58 58),Z3780,Z6168⟩,⟨(R u20 Z879 20),Z2472,(R Z5231 u117 117),Z6448⟩,⟨Z1235,Z2857,(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z6867 u99 99) u116 116)⟩⟩,⟨⟨Z268,(R Z1921 u117 117),Z3446,(R (R (R Z5870 u63 63) u117 117) u127 127)⟩,⟨Z609,(R Z2239 u99 99),Z3860,Z6248⟩,⟨(R (R Z967 u84 84) u91 91),Z2576,(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z6610 u104 104)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u57 Z2941 57),(R (R Z5706 u63 63) u127 127),Z6955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7540,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1749,(R u126 (R u121 Z2997 121) 126),Z5771⟩,⟨(R u71 Z324 71),(R u7 Z1993 7),Z3589,(R Z6010 u104 104)⟩,⟨(R u7 Z710 7),(R u76 Z2281 76),(R (R Z4728 u63 63) u127 127),(R (R Z6344 u80 80) u116 116)⟩,⟨Z1076,(R (R Z2664 u99 99) u116 116),(R (R (R Z5402 u63 63) u90 90) u127 127),Z6735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7823 u99 99) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1818,(R u64 (R u62 Z3276 62) 64),(R Z5814 u124 124)⟩,⟨(R u71 Z361 71),(R u57 Z2089 57),Z3708,(R Z6096 u116 116)⟩,⟨(R u1 Z823 1),Z2429,Z5036,(R Z6406 u88 88)⟩,⟨(R u7 Z1135 7),Z2735,(R (R (R Z5487 u63 63) u91 91) u127 127),(R Z6799 u99 99)⟩⟩,⟨⟨(R Z190 u84 84),Z1838,Z3385,(R Z5850 u124 124)⟩,⟨Z493,(R Z2185 u110 110),Z3805,Z6184⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5275 u124 124),Z6492⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2877 u117 117) u127 127),(R (R Z5662 u63 63) u127 127),(R Z6875 u104 104)⟩⟩,⟨⟨Z290,Z1931,Z3471,Z5964⟩,⟨Z646,Z2244,Z3866,(R Z6288 u116 116)⟩,⟨(R u20 Z976 20),(R (R Z2585 u54 54) u58 58),(R (R (R Z5325 u90 90) u91 91) u124 124),(R (R Z6646 u99 99) u116 116)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5730 u124 124),(R Z7025 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7544 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1757,(R u57 Z3033 57),(R Z5777 u124 124)⟩,⟨(R u71 Z329 71),(R u71 Z2018 71),Z3645,(R Z6022 u116 116)⟩,⟨(R u71 Z742 71),Z2295,Z4930,(R Z6358 u88 88)⟩,⟨Z1088,(R u20 Z2670 20),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7844 u104 104) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1823,Z3319,(R (R Z5827 u63 63) u127 127)⟩,⟨(R u65 Z418 65),(R u121 Z2117 121),Z3715,Z6114⟩,⟨(R u65 Z845 65),(R Z2451 u127 127),(R (R Z5046 u63 63) u127 127),(R Z6422 u99 99)⟩,⟨(R u7 Z1148 7),(R u126 Z2809 126),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z6822 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1869 u99 99) u104 104) u116 116),Z3415,(R Z5855 u124 124)⟩,⟨(R u92 (R u76 Z575 76) 92),Z2189,Z3833,Z6224⟩,⟨(R (R Z916 u84 84) u90 90),(R u57 Z2509 57),(R Z5290 u124 124),(R Z6512 u88 88)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2897,(R (R Z5686 u63 63) u127 127),Z6887⟩⟩,⟨⟨Z294,Z1969,Z3528,Z5974⟩,⟨Z652,Z2250,Z3931,(R Z6298 u80 80)⟩,⟨(R u20 Z983 20),(R Z2608 u116 116),(R (R Z5371 u90 90) u124 124),(R Z6678 u104 104)⟩,⟨(R u1 Z1672 1),(R u121 Z2952 121),(R (R Z5748 u117 117) u124 124),Z7087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7616 u99 99) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1762,(R u64 Z3088 64),(R Z5786 u124 124)⟩,⟨(R u71 Z333 71),Z2041,Z3666,Z6038⟩,⟨(R u71 Z749 71),(R (R Z2320 u46 46) u61 61),(R (R Z4950 u90 90) u124 124),Z6380⟩,⟨Z1108,Z2678,(R (R Z5429 u91 91) u124 124),(R Z6772 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1827,Z3324,(R (R Z5836 u63 63) u127 127)⟩,⟨(R Z462 u12 12),Z2138,Z3763,(R Z6128 u88 88)⟩,⟨Z859,Z2459,(R (R Z5206 u90 90) u124 124),Z6434⟩,⟨(R u71 Z1174 71),(R u126 Z2816 126),(R (R (R (R Z5508 u63 63) u91 91) u124 124) u127 127),(R Z6861 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1895,Z3427,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩,⟨(R u92 (R u76 Z588 76) 92),Z2208,Z3841,(R Z6234 u80 80)⟩,⟨(R u20 Z926 20),(R u121 Z2541 121),(R Z5301 u124 124),(R Z6520 u88 88)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128),(R (R Z5697 u63 63) u127 127),(R Z6932 u80 80)⟩⟩,⟨⟨Z298,(R (R Z1976 u104 104) u110 110),Z3564,Z5984⟩,⟨Z663,Z2259,Z4594,(R (R Z6308 u80 80) u88 88)⟩,⟨Z1032,Z2613,(R (R Z5380 u90 90) u124 124),Z6700⟩,⟨Z1712,(R u121 Z2956 121),Z5754,(R Z7120 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13435 ok13435)
