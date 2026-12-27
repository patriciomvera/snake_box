import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s42777 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309885) (lf 8191291225207982391364) (lf 90117)) (node (lf 3422904355) (lf 16107044888) (lf 3422904355) (lf 3422904355)) (node (lf 15772278987) (lf 9150666044325327929434) (lf 15772278987) (lf 15772278987)) (node (lf 13208400242012121219142) (lf 7969885233938512265236) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1269899) (lf 3441003) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 954857684640038952) (lf 3288703019) (lf 3288703019)) (node (lf 16175079633) (lf 1103490771363348516) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1044949472826228758) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 10470088732) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 105565330604086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287234073) (lf 6493920523659648335884) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007219) (lf 7969741127546529169444) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397517) (lf 105557948629003) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953518256) (lf 139654083887216) (lf 12953518256) (lf 12953518256)) (node (lf 1843297) (lf 6051225691885624573972) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 1044931881982099498) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3260743) (lf 1044953874765119568) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1144034160575987736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832771269) (lf 9372063008604333998182) (lf 14832771269) (lf 14832771269)) (node (lf 135805726941351) (lf 7305604289999667413014) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 17046683688) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 134702523826218) (lf 1728659) (lf 1728659)) (node (lf 140203907735787) (lf 1044949473094664218) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558232961156) (lf 125353386082344) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503578662) (lf 126456722931776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 6125012663782550487052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8523800631) (lf 936838887815757860) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 1026940568519524363) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 9371981917422762115126) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961617) (lf 7674566191972782178324) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 891809487940730928) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 1116978477548240924) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093924) (lf 8781388851895389683734) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1080987063388209192) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 134703462531134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8855513644349823500462) (lf 1044926383752790048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768341) (lf 12214919222) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 125358553464916) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810651) (lf 7305658327697637818380) (lf 1810651) (lf 1810651)) (node (lf 25233924184) (lf 7305703377987562766374) (lf 25233924184) (lf 25233924184))) (node (node (lf 1318945) (lf 1144046255204073483) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1008922871206674504) (lf 15369543813) (lf 15369543813)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (node (lf 3195163) (lf 972885284000301124) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4899151877) (lf 3408225) (lf 4899151877) (lf 4899151877)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1103500666028621846) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 999900282413105174) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 1138712) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 819749695013699628) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966907031) (lf 1103500669518282826) (lf 14966907031) (lf 14966907031)) (node (lf 132507057856721) (lf 7674728328156437577760) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698127515) (lf 15435874315) (lf 14698127515) (lf 14698127515)) (node (lf 173727132516380) (lf 131956428636256) (lf 173727132516380) (lf 173727132516380)) (node (lf 15101321435) (lf 8191246158425383026700) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884563509310) (lf 7674728331454972461094) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 106113677893777) (lf 864785690750451736) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 1080990361923141704) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108474425541) (lf 936849887495585812) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309863) (lf 127557845844056) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 8781623064364780814404) (lf 155659)) (node (lf 15235063971) (lf 1035933474257109016) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 9150612004428334268512) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608643271) (lf 7674755343157132083220) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 1080958476085461032) (lf 3288703013) (lf 3288703013)) (node (lf 1080987069898670224) (lf 134705745002532) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856897103) (lf 6051252716781923729434) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 1026906486007955484) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 7305577262904345001996) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1859795) (lf 792723698531827748) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 123151745351691) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 954863182198407222) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 7305604288900155785236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 127555698245674) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3457353) (lf 1044957173836922968) (lf 1335435)) (node (lf 125905692565637) (lf 1080987063388209176) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513037) (lf 1103463281961631756) (lf 15906513037) (lf 15906513037)) (node (lf 9076870068535266394278) (lf 7305631311597431685142) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593105864873607178) (lf 3252619) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1062946280693907620) (lf 1026926274868150312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522515988) (lf 1103496269726875696) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192058031) (lf 6493992592248802672672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238247673875) (lf 131950455947304) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957911) (lf 139650862661696) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 7969687071156861091852) (lf 121510733373595) (lf 121510733373595)) (node (lf 2040055) (lf 7969876235535350530084) (lf 2040055) (lf 2040055))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 954868679756546112) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764496) (lf 8781370836397368541204) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 1044942877501194288) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 105563585773596) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731147) (lf 1103496267847827476) (lf 7449731147) (lf 7449731147)) (node (lf 61030076801099) (lf 7674593214670058078230) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 14564352199) (lf 1103490773510832196) (lf 14564352199) (lf 14564352199)) (node (lf 1974385) (lf 7969786161343779700768) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233367) (lf 12886040640) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644513974) (lf 136353669906516) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 7305703363693911605260) (lf 15101304989) (lf 15101304989)) (node (lf 136904835801273) (lf 101166210334758) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53328528777241) (lf 85766739034136) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 1144030862041055304) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 7674593213570546450452) (lf 15504007363) (lf 15504007363)) (node (lf 3326235) (lf 936857586492899398) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4899282969) (lf 3514795) (lf 4899282969) (lf 4899282969)) (node (lf 10994736874783047434250) (lf 8633941003393546321948) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 1103490770692259866) (lf 53331750412361) (lf 53331750412361)) (node (lf 1062978719843958954) (lf 7453367393773962166294) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 9328721944) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 8043645201829859950636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568621060246) (lf 134705745363024) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1085498367919587536) (lf 8781532972581023940640) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8043492070650799079562) (lf 16107044875) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 128658162139236) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114603743) (lf 1044953870201716748) (lf 17114603743) (lf 17114603743)) (node (lf 17114775774) (lf 8781532975879558823974) (lf 17114775774) (lf 17114775774))) (node (node (lf 864779649745649808) (lf 1080958476085461016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436416069) (lf 1144042956669141064) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 891794094777942036) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244331) (lf 999906875724562494) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8191291226307494019142) (lf 548883)) (node (lf 12013887651) (lf 119852807815192) (lf 12013887651) (lf 12013887651)) (node (lf 14832771275) (lf 9371981940512506298464) (lf 14832771275) (lf 14832771275)) (node (lf 131407277777063) (lf 1044949472692011028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10537279629) (lf 3309935) (lf 10537279629) (lf 10537279629)) (node (lf 11068262641749675245580) (lf 14227767336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586627) (lf 134702523793446) (lf 6107586627) (lf 6107586627)) (node (lf 61030076833839) (lf 7305631313796454940698) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182728842672787832836) (lf 327691) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 8191020978444014092300) (lf 136904298930389) (lf 136904298930389)) (node (lf 2040053) (lf 7969786163542802956324) (lf 2040053) (lf 2040053))) (node (node (lf 121506572181645) (lf 131950455947336) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 1080963973643829302) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 8781343814799604269076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293449) (lf 1044953872214982698) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 1144040757645852696) (lf 125355399856260) (lf 125355399856260)) (node (lf 990906280788394124) (lf 1103500665357533196) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9076870067985174806694) (lf 6493992586751244533782) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 128649974579240) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 16443179070) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407411994831) (lf 1044925284241145888) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1252030384833749010) (lf 11543863340) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 100617327796375) (lf 15301640264) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7231844329804901122060) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114783927) (lf 7969930278730879074340) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858207) (lf 1080989263955099748) (lf 6375858207) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 8265096213702441074752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013430876934635680) (lf 738671706910261268) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277077) (lf 7969930285327948841008) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1103512760522489876) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545429098538) (lf 7231916392896497319958) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957261) (lf 100064618266635) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 119858310889516) (lf 16040452263) (lf 16040452263)) (node (lf 14967054487) (lf 134705745264708) (lf 14967054487) (lf 14967054487)) (node (lf 1657386792661942320) (lf 891813892027105312) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972893717) (lf 14227767307) (lf 5972893717) (lf 5972893717)) (node (lf 1458346) (lf 126458467762266) (lf 1458346) (lf 1458346)) (node (lf 1826911) (lf 127555697999884) (lf 1826911) (lf 1826911)) (node (lf 2007277) (lf 936849888703545382) (lf 2007277) (lf 2007277))) (node (node (lf 87045020344130017658339344) (lf 94560953106456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1468229558850879559) (lf 1117012562409111624) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8634112179769926238370) (lf 7231889370199221420052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277089) (lf 1071965575314260038) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188989886728962052) (lf 3457381) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 129204227498147) (lf 1008892084880998428) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396644407632502259728) (lf 1103490771094913056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941739) (lf 1044942875756363798) (lf 1941739) (lf 1941739))) (node (node (lf 1812111379) (lf 123154362794008) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1053936877918814252) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 134705745477726) (lf 1777753) (lf 1777753)) (node (lf 1085497268139327664) (lf 7969930276531855818784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214830107) (lf 16644137080) (lf 2214830107) (lf 2214830107)) (node (lf 11732696719070564040734) (lf 128658296356966) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967070927) (lf 6493929535256949604372) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 1044943976341749798) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079184) (lf 12885426200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 7453367392674450538516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391789) (lf 127557308121150) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1044953874094030918) (lf 1138821)) (node (lf 55528088969251) (lf 128649974579224) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906463941) (lf 8855473108646722584676) (lf 15906463941) (lf 15906463941)) (node (lf 131407143526599) (lf 8781623037976501747732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611119757) (lf 3441009) (lf 11611119757) (lf 11611119757)) (node (lf 95119232770189) (lf 15435874344) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103500667102363686) (lf 14295916739) (lf 14295916739)) (node (lf 110620845065368920025317422) (lf 1071957876719599642) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 9060286504) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 7231799293808627335180) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523817079) (lf 882806693040783396) (lf 8523817079) (lf 8523817079))) (node (node (lf 990878240020267148) (lf 1053958868151468043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 9150539923744552026166) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 828750302298767380) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244301) (lf 972878686393663536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 85766739132444) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472298741900) (lf 1103469879568367636) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136905372803301) (lf 7305649325995941199894) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 134704671424600) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773452495) (lf 7231871362397781671968) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 1026915282369413164) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675685277846) (lf 16643981384) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 990912328639266970) (lf 7674584201973245181964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2039929) (lf 1044957170347261988) (lf 2039929) (lf 2039929))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 8855446067257749012544) (lf 15369543875) (lf 15369543875)) (node (lf 6778806339) (lf 8191093040436098662420) (lf 6778806339) (lf 6778806339)) (node (lf 3277079) (lf 114361557975102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 131951865233436) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 134700241240086) (lf 13893198023) (lf 13893198023)) (node (lf 130307900137643) (lf 882806692101259286) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 2684551179) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 128654404042796) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967005383) (lf 1103503967784779846) (lf 14967005383) (lf 14967005383)) (node (lf 132507192107185) (lf 127555698163744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590831888008332066826) (lf 14630871130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11946770586) (lf 139652607492186) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701855) (lf 1044942875085275148) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 1071957877524906022) (lf 2089087) (lf 2089087))) (node (node (lf 87046201075363972785569808) (lf 123151745089560) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1035941177349128326) (lf 1053965465221333064) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603336999258325028) (lf 7674638249566820237332) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162407) (lf 972891881070067792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 15771984035) (lf 8634085118581622439964) (lf 15771984035) (lf 15771984035)) (node (lf 12396716473473078722576) (lf 1103473179177041956) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177901) (lf 8191246163922941165590) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570224147) (lf 131950455947288) (lf 5570224147) (lf 5570224147)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 5903624713299868942348) (lf 66526426865737) (lf 66526426865737)) (node (lf 1666396739890462770) (lf 6494001601647080685604) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214830101) (lf 1008906381149601846) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 131957099724906) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 7674521155976508391444) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260675) (lf 8781623047872106397734) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 15033171992) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 8855464092651374805076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 56631493189671) (lf 1044942875622146068) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244337) (lf 8191246189211708604484) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 1044949475913236548) (lf 155653)) (node (lf 11208532131) (lf 16643981336) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 9372063002007264231514) (lf 14698504387) (lf 14698504387)) (node (lf 13208400242012121219110) (lf 8191246162823429537812) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1026915279751708712) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1103496268921569316) (lf 15101206673) (lf 15101206673)) (node (lf 62129856929895) (lf 1044953870872805398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 10469212171) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 12214403126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 828743704692031500) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023651) (lf 1044926384021225508) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682651) (lf 1026926277485690944) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953518240) (lf 139654620758136) (lf 12953518240) (lf 12953518240)) (node (lf 53332690018385) (lf 6125012668180596998164) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 882806693443436586) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3293511) (lf 8781623070961850581072) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1026943867054456856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906513093) (lf 9150666053121420951658) (lf 15906513093) (lf 15906513093)) (node (lf 131407143297191) (lf 7674539171474529533974) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 954868679756480552) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 134705745051690) (lf 1744981) (lf 1744981)) (node (lf 132507192090831) (lf 1044953871141240858) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954848892909928580) (lf 126452897726504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 128655746220096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 693631312589963276) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7986798647) (lf 999889283538468900) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128799) (lf 1053962166686400523) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 9150639002936354357302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 7969714097152671875092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 7305793455477668479024) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012546469922) (lf 94568469331996) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7449747535) (lf 134700107022356) (lf 7449747535) (lf 7449747535)) (node (lf 136355549880550) (lf 828753600967917590) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1117015860944044072) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 134704133701694) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762365821102) (lf 7305676353091263610912) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910037) (lf 12214255627) (lf 1677910037) (lf 1677910037)) (node (lf 12886417590) (lf 126458065109076) (lf 12886417590) (lf 12886417590)) (node (lf 14832853149) (lf 7674593209172499939340) (lf 14832853149) (lf 14832853149)) (node (lf 136905775456473) (lf 7674638259462424887334) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 35736342749213) (lf 85764591550488) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 1026937269984591944) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7231871355800711905300) (lf 15369789635) (lf 15369789635)) (node (lf 3244315) (lf 127556503666756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2751668241) (lf 3440993) (lf 2751668241) (lf 2751668241)) (node (lf 10994466657705893576714) (lf 864776895194464284) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 134705744887830) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690250) (lf 127555698081814) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940557) (lf 100064618266648) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446953) (lf 7822239236948668891180) (lf 62126769446953) (lf 62126769446953)) (node (lf 16577716375) (lf 134705745313866) (lf 16577716375) (lf 16577716375)) (node (lf 132507057856689) (lf 7969876233336327274528) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579283) (lf 15704580202) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 1044943974596919308) (lf 123710025195727) (lf 123710025195727)) (node (lf 140204310388959) (lf 7969876236634862157862) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123705863938193) (lf 94562832187416) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416071) (lf 1144040757645852744) (lf 5436416071) (lf 5436416071)) (node (lf 128108474425509) (lf 972878684514615316) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326247) (lf 1071975470918910040) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3326271) (lf 1044957172494745668) (lf 286731)) (node (lf 11476983971) (lf 1053947873035026456) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 9371972933313251541088) (lf 129207314768067) (lf 129207314768067)) (node (lf 128108608643239) (lf 8191264177221939052564) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887580933094851559428) (lf 3244399) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 12214255656) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1103512761596231716) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 6125039693076896153626) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 1116978478555529244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 7453151215494289850380) (lf 15101272277) (lf 15101272277)) (node (lf 1859763) (lf 7231916400593078714404) (lf 1859763) (lf 1859763))) (node (node (lf 88521223348365) (lf 125353386082376) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1008906378532159542) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 7674539170375017906196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1071984269159415896) (lf 1597579)) (node (lf 94569074278532) (lf 1053967664244621336) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832672909) (lf 134702523580428) (lf 14832672909) (lf 14832672909)) (node (lf 8781695141208057757862) (lf 7674566193072293806102) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 3375481) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 1116998268757737512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544182333624451366932) (lf 1103500667773452336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203907735759) (lf 738678303980027936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 136348502523944) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 14227767368) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 6051252709085342334988) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130743) (lf 7674737337554715590692) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1008911876090298432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 6125057704176870785044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326223) (lf 7674737344151785357360) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 10469572636) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 1103500665894404116) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 7969741119849947774998) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139277) (lf 9059893259) (lf 139277) (lf 139277)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 14564352151) (lf 1103496271069052996) (lf 14564352151) (lf 14564352151)) (node (lf 62129856716849) (lf 1044931881311010848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893719) (lf 1105992) (lf 5972893719) (lf 5972893719)) (node (lf 136352328261814) (lf 139652204838996) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810645) (lf 1044931879968833548) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933528) (lf 882806693175001126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 53330676293661) (lf 1035913683047514136) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468216364308684866) (lf 1008926169741606984) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15504007331) (lf 7969741118750436147220) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188972293469110276) (lf 3375461) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 11745468587) (lf 8855301932278463594524) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192783) (lf 1103472079396962336) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071985919098699946) (lf 7674728322658879438870) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 936845490254913676) (lf 116557292929048) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 91882494649641645491191824) (lf 954857684640268332) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108004269683425430) (lf 1103503968992739416) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1085498367919587504) (lf 7674737335355692335136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286173) (lf 16107266160) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923899950) (lf 131956697071716) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15101321375) (lf 1071984264059142156) (lf 15101321375) (lf 15101321375)) (node (lf 17114710238) (lf 7453376409769309945894) (lf 17114710238) (lf 17114710238))) (node (node (lf 1008894837821505680) (lf 1116987273641295896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973286981) (lf 1117024657037197384) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 972858889278570516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260715) (lf 936857579513495614) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 1044949476047454278) (lf 548899)) (node (lf 15235113123) (lf 123151745351704) (lf 15235113123) (lf 15235113123)) (node (lf 15906513099) (lf 9150639026026098540640) (lf 15906513099) (lf 15906513099)) (node (lf 135805324288199) (lf 8781587009179482718228) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3342703) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 14630469672) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 134701314981926) (lf 6107586579) (lf 6107586579)) (node (lf 69826438324303) (lf 7969714100451206758426) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83418980732527781374738436) (lf 100064618266664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1044916486805815308) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007269) (lf 1044931881579446308) (lf 2007269) (lf 2007269))) (node (node (lf 720662262378037388) (lf 139646433034251) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1116992771199664182) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 6051252713483388846100) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 882806693846089776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1117021358502264856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963874826322060) (lf 1103503963892465676) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506789404901) (lf 828752501456273430) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 136347495497768) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 134703329247300) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407411994799) (lf 8781388857392947822624) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1252030385236410391) (lf 1008900880973791243) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 15435874376) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867210) (lf 7305631306099873546252) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2023655) (lf 8191291207615796346916) (lf 2023655) (lf 2023655))) (node (node (lf 10805829787) (lf 1080989262411497483) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 9150539929242110165056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 7305649324896429572116) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 1044949474571059248) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 125354795368476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 1103469879702585366) (lf 14027448519) (lf 14027448519)) (node (lf 1630363545428901930) (lf 7305703369191469744150) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 270353) (lf 9060286475) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 16577667271) (lf 1103492972668338246) (lf 16577667271) (lf 16577667271)) (node (lf 1657386792661942320) (lf 936849888300892192) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972959257) (lf 14228217940) (lf 5972959257) (lf 5972959257)) (node (lf 1458330) (lf 128657491050586) (lf 1458330) (lf 1458330)) (node (lf 53332690034767) (lf 7305793435686459179020) (lf 53332690034767) (lf 53332690034767)) (node (lf 2007261) (lf 972878685722574886) (lf 2007261) (lf 2007261))) (node (node (lf 87046200935750735069642768) (lf 327704) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468229558850871362) (lf 1144034160575987784) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1876069) (lf 7231916391796985692180) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 936859785516154954) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989886728962064) (lf 3506533) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 15772000427) (lf 1144000075715379228) (lf 15772000427) (lf 15772000427)) (node (lf 12396716465226540187664) (lf 1103496268653133856) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906726061) (lf 7453376400973216923670) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 125353386082328) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 1116987273641525292) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332425) (lf 134706148212846) (lf 53332287332425) (lf 53332287332425)) (node (lf 974947) (lf 1044949473497317408) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 17046757502) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 131956831289446) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 828744804740546580) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 7969930279830390702118) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453062800) (lf 589848) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 8634085149367948017748) (lf 58829979639883) (lf 58829979639883)) (node (lf 9003074085041038983332) (lf 7674728321559367811092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522861) (lf 127557845057598) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044957172628963398) (lf 1204357)) (node (lf 55528357404707) (lf 139646433034264) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713357) (lf 9371981942711529554020) (lf 13624713357) (lf 13624713357)) (node (lf 131407143526567) (lf 1044957169273520148) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 15704342568) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1103503965637296166) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567638062) (lf 7305793443383040573466) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85771907383428) (lf 9328721960) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307680295) (lf 119859653066816) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 7305586270103599759372) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 936849888569327652) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489035404) (lf 1080980466318344203) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 720657308400746516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260685) (lf 999900284157935664) (lf 3260685) (lf 3260685)))) (node (node (node (lf 303109) (lf 3293521) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 954848888546983964) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1103472078591655956) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 7674584207470803320854) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 1080983764853276712) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 134705074077790) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 7305658338692754096160) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159251) (lf 1053936877918584843) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 17046683720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 1044925282898968588) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 206716307161176) (lf 1071984265669754916) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14966579355) (lf 1080992562489983082) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 9150593972437638709312) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806307) (lf 1044925283435839508) (lf 6778806307) (lf 6778806307)) (node (lf 3293463) (lf 118759604551742) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 136349911810076) (lf 2751782949) (lf 2751782949)) (node (lf 14966972619) (lf 1103489670912180246) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 891813891356016662) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 94567060045848) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 131952938975276) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967005335) (lf 134705745281094) (lf 14967005335) (lf 14967005335)) (node (lf 132507192074449) (lf 1071957877122252832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368998033136959498) (lf 15033491552) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532525) (lf 125359358771296) (lf 532525) (lf 532525)) (node (lf 69825364451359) (lf 7453376395475658784780) (lf 69825364451359) (lf 69825364451359)) (node (lf 69826438225983) (lf 891803990382592038) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 106113677910173) (lf 131948911853592) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 1144037459110920264) (lf 44535120453701) (lf 44535120453701)) (node (lf 1603336999258325028) (lf 7969786154746709934100) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211559) (lf 999913478834339920) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206735) (lf 1103478676735262756) (lf 15101206735) (lf 15101206735)) (node (lf 1941733) (lf 1044943975268007958) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 136348502523928) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 9371900847131911159852) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972287513) (lf 6051198665889813790732) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669))) (node (node (lf 2214830093) (lf 1080963975187660854) (lf 2214830093) (lf 2214830093)) (node (lf 1441187619047604256) (lf 136355146301546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114587343) (lf 7969669061156398088212) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 1044957170481479718) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 15301640216) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 9150611997831264501844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 65428391780423) (lf 8781532965983954173972) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309873) (lf 1044943978355015748) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 8191327254005001420868) (lf 286725)) (node (lf 11476967587) (lf 17046683672) (lf 11476967587) (lf 11476967587)) (node (lf 15772246211) (lf 8634103170363527299168) (lf 15772246211) (lf 15772246211)) (node (lf 13208400238163494748198) (lf 1044943975133790228) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1663115) (lf 3506539) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 1035922479140667432) (lf 3020251173) (lf 3020251173)) (node (lf 16174948497) (lf 1103500666968145956) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574827) (lf 1044957169407737878) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 10470121500) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880016) (lf 116560447045686) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426767385) (lf 666609714825691148) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023635) (lf 1044928583044513828) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 116557292929096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953452704) (lf 864791188845625398) (lf 12953452704) (lf 12953452704)) (node (lf 53332690018337) (lf 693635710636474388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 891813892698193962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3342663) (lf 8781650092559614853200) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1035951066443415576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027366541) (lf 9372063010803357253738) (lf 14027366541) (lf 14027366541)) (node (lf 135805189808295) (lf 828750302432985110) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 981890277923356712) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1103489672657010736) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 1071984264998666266) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116558702747780) (lf 126453166161960) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512780695877238806) (lf 131954281152576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287405265141786) (lf 7231817308207136849932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17114800375) (lf 7305793448880598712356) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612447) (lf 1080983764853276683) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 9371999931821271629878) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 8191075026037589147668) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 7674728336952530599984) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 774704902646890524) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 136355549880548) (lf 7231871356900223533078) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1144042956669141032) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 134704670638142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762097385646) (lf 7231916398394055458848) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48929945346069) (lf 12886007872) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 128657088397396) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 1044928581433901068) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 7969786164642314584102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528793625) (lf 10469212184) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276495052932) (lf 1035944469373550664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789603) (lf 7305658332095684329492) (lf 15369789603) (lf 15369789603)) (node (lf 3277083) (lf 1071964475802632260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899151889) (lf 3473761) (lf 4899151889) (lf 4899151889)) (node (lf 90068884478223274941366282) (lf 8412580074508629049372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 1103512760656707606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071986469458690218) (lf 891795194289569814) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879587985) (lf 105562176487448) (lf 11879587985) (lf 11879587985)) (node (lf 62125695639569) (lf 864785691287486508) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568621060294) (lf 1103500669920936016) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 132507057660081) (lf 8191237162221244547104) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698143899) (lf 15704342539) (lf 14698143899) (lf 14698143899)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862875) (lf 1044949472155140108) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204243271902) (lf 8191237165519779430438) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 123708011454621) (lf 954857684640038936) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286983) (lf 1080992560946430024) (lf 5973286983) (lf 5973286983)) (node (lf 125909316706469) (lf 999900282278887444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162411) (lf 130857454469230) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 1071984267817238596) (lf 548875)) (node (lf 12013854883) (lf 1080969471201902616) (lf 12013854883) (lf 12013854883)) (node (lf 8634058124478159274122) (lf 8855473106447699329120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135805726957799) (lf 7969930269934786052116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9887652990688889487364) (lf 3260783) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702989) (lf 12885426216) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 1103475378334548006) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574799) (lf 720660606935629850) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 94567328481320) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (node (lf 16711885013) (lf 7674512144379207122956) (lf 16711885013) (lf 16711885013)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682645) (lf 126452897726536) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 1035927976699035702) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315872) (lf 7969687075554907602964) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227913) (lf 7969876238833885413418) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1071984269562069086) (lf 1335443)) (node (lf 125355869642914) (lf 1080989262411497496) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906414733) (lf 1103490769752735756) (lf 15906414733) (lf 15906414733)) (node (lf 9076843046387410583718) (lf 7969714098252183502870) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 119852807815208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 1103503966308384816) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203907735727) (lf 7305649331493499338784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256632915856673923090) (lf 11543830572) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135802102669479) (lf 14630469704) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 6125039685380314759180) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783975) (lf 7969885242734605287460) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 1144037459715145824) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 1116998268757803072) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 6493992585651732906004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195157) (lf 7969885249331675054128) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 1103503964429336596) (lf 7449731143) (lf 7449731143)) (node (lf 58830516477995) (lf 8191102048734865047574) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 85770966892555) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 11543314476) (lf 11745452199) (lf 11745452199)) (node (lf 14967054535) (lf 1103500669115629636) (lf 14967054535) (lf 14967054535)) (node (lf 202317723713616) (lf 101165807681568) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214797333) (lf 1138760) (lf 2214797333) (lf 2214797333)) (node (lf 16644571321) (lf 123159932829786) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 891813890684928012) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521933496) (lf 891813892429758502) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528744465) (lf 1053928081825431576) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106405347394) (lf 1053962166686400584) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15772442819) (lf 8191102047635353419796) (lf 15772442819) (lf 15772442819)) (node (lf 3211553) (lf 999907981276201030) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989885655154692) (lf 3391845) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 129204361732267) (lf 954848888547246108) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192777) (lf 1103473178908606496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177963) (lf 7969876227838769135638) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 119855827861528) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 981879282807144492) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568620961942) (lf 134705745428568) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1085498367919390896) (lf 7969885240535582031904) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888236565) (lf 16644104312) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 136354743648356) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862863) (lf 5903633724897170210836) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204243271902) (lf 7674737338654227218470) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1008911880453079196) (lf 1144008871808172056) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5973352521) (lf 1144046255204073544) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 127553281441812) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309867) (lf 972886377069330494) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 9518817198302440800260) (lf 3195205) (lf 8781587036667273412678) (lf 9518817198302440800260)) (node (lf 8338730055520019054755) (lf 125351037042712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027415693) (lf 9372026976508780085344) (lf 14027415693) (lf 14027415693)) (node (lf 135805324288167) (lf 8191327227616722354196) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10537246853) (lf 3375473) (lf 10537246853) (lf 10537246853)) (node (lf 97318390292621) (lf 15033172008) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 1103490771497566246) (lf 1745107) (lf 1745107)) (node (lf 69826438291535) (lf 6493992588950267789338) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981046450943836164) (lf 100059182333963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 8781316788803793485836) (lf 1794139) (lf 1794139)) (node (lf 2007253) (lf 8781442902787499622436) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489084564) (lf 1008922873824018516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 1144014369366540342) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 6125039689778361270292) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178765) (lf 891813893100847152) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 10469310492) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472298791052) (lf 134705744805900) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136904835916005) (lf 738672806421889046) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 139646433034280) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773485263) (lf 6494001599448057430048) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252030385236402194) (lf 1008900883859898412) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 828762948696850582) (lf 15704342600) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253867162) (lf 7969714092754625363980) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16577781943) (lf 1044949473765752868) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829783) (lf 1144039658134208523) (lf 10805829783) (lf 10805829783)) (node (lf 11953940565910847266820) (lf 8486511185782886891584) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6913040483) (lf 7674584206371291693076) (lf 6913040483) (lf 6913040483)) (node (lf 3211543) (lf 1044957171152568368) (lf 3211543) (lf 3211543)))) (node (node (node (lf 882795696851353733) (lf 3490139) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1035927981531652230) (lf 126454307012636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 1103473178237517846) (lf 14966989007) (lf 14966989007)) (node (lf 1630361895557480490) (lf 7674638250666331865110) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 401425) (lf 85770966892568) (lf 401425) (lf 401425)) (node (lf 26941189365801) (lf 125355869110316) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564253847) (lf 1103496271203270726) (lf 14564253847) (lf 14564253847)) (node (lf 202317723467824) (lf 972878685319921696) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (node (lf 1392794) (lf 131956025983066) (lf 1392794) (lf 1392794)) (node (lf 69825498701915) (lf 7674728317161321299980) (lf 69825498701915) (lf 69825498701915)) (node (lf 1941725) (lf 999900283486847014) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972919820304) (lf 105557411561496) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503777987) (lf 1026943867054456904) (lf 15503777987) (lf 15503777987)) (node (lf 195719848542276) (lf 7305703368091958116372) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227941) (lf 972888582535184458) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 8412670146501176623132) (lf 11745452195) (lf 11745452195)) (node (lf 12396716473473078771728) (lf 1103500666699710496) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 7674737329858134196246) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 126452897726488) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1144008871808401452) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (node (lf 974931) (lf 1044953871543894048) (lf 974931) (lf 974931))) (node (node (lf 1946378261) (lf 17046683659) (lf 1946378261) (lf 1946378261)) (node (lf 4362592305) (lf 136354877866086) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 7231799298206673846292) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 1044949473899970598) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 14227767320) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 9371954912317672259668) (lf 58829979607107) (lf 58829979607107)) (node (lf 1892455) (lf 7969876226739257507860) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 7674737355146901635140) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1071984267951456326) (lf 1335429)) (node (lf 55528357437477) (lf 1008922871206674456) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832722061) (lf 9150639029324633423974) (lf 14832722061) (lf 14832722061)) (node (lf 127008828350631) (lf 8781650059574266019860) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 16107044904) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 134705745018918) (lf 1794259) (lf 1794259)) (node (lf 110621361578709332299202606) (lf 7674728324857902694426) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954848892909928580) (lf 116557292929064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680279) (lf 123158187999296) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275530) (lf 7674521151578461880332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8121147447) (lf 127555698196516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 1117009264881107028) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 7231844334202947633172) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293453) (lf 127555698294832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 1103473178103300116) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 7969732112650693017622) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1144034160575987752) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 16443572408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372026984762366017742) (lf 7674593220167616217120) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282224791) (lf 1053936880133685292) (lf 12282224791) (lf 12282224791)) (node (lf 1107986675685179542) (lf 119860995244116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 8781388846397831544844) (lf 15101305051) (lf 15101305051)) (node (lf 25233924214) (lf 828755801064947750) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966579351) (lf 1080992560946429963) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 8634103152771341254720) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 8781388850795878055956) (lf 7181492323) (lf 7181492323)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2751602693) (lf 3342687) (lf 2751602693) (lf 2751602693)) (node (lf 3288670247) (lf 139648446742556) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 1103490770423824406) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 936849887629803542) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 94560952975371) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 136350985551916) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161600663) (lf 1103512763877933126) (lf 14161600663) (lf 14161600663)) (node (lf 132507192074417) (lf 891800691847708704) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671595675) (lf 15033524320) (lf 10671595675) (lf 10671595675)) (node (lf 532509) (lf 126458870415456) (lf 532509) (lf 532509)) (node (lf 12913153249393756454942) (lf 7674737324360576057356) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1720444884563640414) (lf 972868784883220518) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 123705863954589) (lf 11543085080) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 1117018059967332424) (lf 48933166964805) (lf 48933166964805)) (node (lf 195719848296484) (lf 882806691967041556) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227943) (lf 127557308973136) (lf 3227943) (lf 3227943)))) (node (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 11543085096) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 134702523777060) (lf 16174948559) (lf 16174948559)) (node (lf 15906676909) (lf 7674755344256643710998) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 139647037456408) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 9371954890327439704108) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 7305658340891777351716) (lf 2007267) (lf 2007267))) (node (node (lf 1946329101) (lf 1144014369366392843) (lf 1946329101) (lf 1946329101)) (node (lf 106115288670369) (lf 139653681234026) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587295) (lf 8191029990041315360788) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 1071984265803972646) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 15435874328) (lf 3422871587) (lf 3422871587)) (node (lf 13893198019) (lf 9150639019429028773972) (lf 13893198019) (lf 13893198019)) (node (lf 61029808136231) (lf 7453376399873705295892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 7969903274725300846660) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 1044953873959813188) (lf 548869)) (node (lf 12013838499) (lf 1026920777309929496) (lf 12013838499) (lf 12013838499)) (node (lf 15772377291) (lf 8855464099248444571744) (lf 15772377291) (lf 15772377291)) (node (lf 131407277777123) (lf 8781541973183208931348) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1053936877918584872) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 1103503965503078436) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574823) (lf 1071984264730230806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 954848891969896476) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564863632) (lf 119858981978166) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210304249880) (lf 7231790286609372577804) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023603) (lf 828759099465662500) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230805) (lf 123154362794056) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115221553312) (lf 9150449851752004452406) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332689952801) (lf 7231817312605183361044) (lf 53332689952801) (lf 53332689952801)) (node (lf 3383707) (lf 936849888971980842) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3408201) (lf 1071984268622544976) (lf 1204363)) (node (lf 125905692565667) (lf 1053965465221333016) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832771213) (lf 9372063014101892137072) (lf 14832771213) (lf 14832771213)) (node (lf 9076870068535266394310) (lf 7231844335302459260950) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1008911876090232872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 1103490772168654896) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203907735783) (lf 6125057710773940551712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 128652189450280) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 7305604284502109274124) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712130791) (lf 7674728330355460833316) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 1026943869671735392) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 9372062982216054931510) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709622460577) (lf 1044923084412551188) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 7969876242132420296752) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109426215) (lf 100066027552796) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6375989323) (lf 1103490770289606676) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 7305658333195195957270) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 3473791) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1144046255204073512) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 16443572286) (lf 14967054547) (lf 14967054547)) (node (lf 9372022478413690945710) (lf 7305703374689027883040) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797335) (lf 12885426187) (lf 2214797335) (lf 2214797335)) (node (lf 136352328261814) (lf 131955623329876) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 7231916387398939181068) (lf 1843421) (lf 1843421)) (node (lf 136905775325369) (lf 1044931881713664038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 35736342732825) (lf 819740897712504856) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 1053958868151468104) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 7453232284685629177876) (lf 15772475619) (lf 15772475619)) (node (lf 3293467) (lf 909835988728627270) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4899282961) (lf 3490145) (lf 4899282961) (lf 4899282961)) (node (lf 10994736874783114616842) (lf 8486367050803601473564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1712209) (lf 134702523695130) (lf 1712209) (lf 1712209)) (node (lf 1071986469458493610) (lf 7305793441184017317910) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14027071633) (lf 9060286488) (lf 14027071633) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 7822284272944942678060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999917878626533526) (lf 1103503968455868496) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 132506789224625) (lf 1044942876427452448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 15704612970) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 8781587004781436207116) (lf 15101321423) (lf 15101321423)) (node (lf 17114775790) (lf 1044942876830105638) (lf 17114775790) (lf 17114775790))) (node (node (lf 123708011454609) (lf 1053936877918584856) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 1117021358502264904) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307766132933) (lf 127555698065428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195179) (lf 891820483057057854) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 7969930297422576746566) (lf 286739)) (node (lf 15235080355) (lf 116553870278680) (lf 15235080355) (lf 15235080355)) (node (lf 14027415749) (lf 9150621011627589025888) (lf 14027415749) (lf 14027415749)) (node (lf 131407277777095) (lf 8191291198819703324692) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652997286160605194) (lf 3285391) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3020201997) (lf 589864) (lf 3020201997) (lf 3020201997)) (node (lf 5704933395) (lf 1103478676869480486) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324327) (lf 7231844337501482516506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46731190542357) (lf 1105960) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499315) (lf 128655075131446) (lf 1499315) (lf 1499315)) (node (lf 16711950553) (lf 7969660049559096819724) (lf 16711950553) (lf 16711950553)) (node (lf 1108019663920054450) (lf 7674638258362913259556) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 121506840682637) (lf 128652189450312) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1053942375476953142) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 8191048004439824875540) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260681) (lf 7674737340853250474026) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1144039658134208536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472298791108) (lf 1103496267310956556) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9076870068535266164902) (lf 1044923084546768918) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 123151745351720) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 134705745100848) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773485287) (lf 7969732118148251156512) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1252017190694215698) (lf 11543085067) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 135802102669463) (lf 15033172040) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 720652910354235404) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089207) (lf 1044943976207532068) (lf 2089207) (lf 2089207))) (node (node (lf 6375596055) (lf 1053967664244621323) (lf 6375596055) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 1144019866924679232) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1013431976446263456) (lf 828752501322055700) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227925) (lf 1044943977012838448) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 119857237147676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 134705744871444) (lf 7449862223) (lf 7449862223)) (node (lf 1630363545429098570) (lf 828759098526138390) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 9060024331) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 1103503967650562116) (lf 16577716441) (lf 16577716441)) (node (lf 202317723713584) (lf 882806692772347936) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 48930482233365) (lf 14228185172) (lf 48930482233365) (lf 48930482233365)) (node (lf 12013887643) (lf 125358956118106) (lf 12013887643) (lf 12013887643)) (node (lf 1810589) (lf 936849886958714892) (lf 1810589) (lf 1810589)) (node (lf 1121531563521802424) (lf 909828290939273254) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53330676293657) (lf 1080949679992307736) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468229558448218178) (lf 1080983764853276744) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 15772442787) (lf 1044926382947483668) (lf 15772442787) (lf 15772442787)) (node (lf 3244321) (lf 127556637884486) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989886728896516) (lf 3424613) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11611234467) (lf 981870486714122268) (lf 11611234467) (lf 11611234467)) (node (lf 53331750363153) (lf 134702523744288) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726117) (lf 8191237156723686408214) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 119856096296984) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1008900880974020652) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568218308758) (lf 1103512765085892696) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1085498367650955440) (lf 1044943975939096608) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888236557) (lf 16643981323) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251527134608588390430) (lf 139653278580836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 6124994653782087483412) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371))) (node (node (lf 8265006124671624773776) (lf 12214255640) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101460473106039095364) (lf 1144050653250650184) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9003074085041039229092) (lf 7305793440084505690132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326251) (lf 127556636950590) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 8191327255104513048646) (lf 1106053)) (node (lf 1351717) (lf 126450682888216) (lf 1351717) (lf 1351717)) (node (lf 14832722117) (lf 9372063005305799114848) (lf 14832722117) (lf 14832722117)) (node (lf 128108608413863) (lf 1044953870738587668) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 3408241) (lf 11610988677) (lf 11610988677)) (node (lf 130304007577771) (lf 15301640232) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698586323) (lf 1103496269055787046) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 828753601236353050) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 105562176487464) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 12885491776) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 828744804203675660) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023543) (lf 101166076117028) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084556) (lf 1026937269984591883) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 8265096208204882935862) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 6493974571253223391252) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195149) (lf 909828291610361904) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 864776894657396764) (lf 1368103) (lf 1368103)) (node (lf 1062970471896088716) (lf 1103464382010146836) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905372803303) (lf 7231862349700968775702) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433739) (lf 3539321) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1080980466318344232) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 134704134553680) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773485231) (lf 828753601639006240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488019) (lf 1026915279751708683) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986675685277862) (lf 16107044936) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 999920078253801626) (lf 6493992581253686394892) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2023607) (lf 1044953871812329508) (lf 2023607) (lf 2023607))) (node (node (lf 14966595743) (lf 1080990363466727526) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 8634085138372831739968) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 7969732111551181389844) (lf 7181475939) (lf 7181475939)) (node (lf 3227927) (lf 108863999754302) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 128653330300956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 134702523662358) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164155175485482) (lf 7969786155846221561878) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 663569) (lf 9060024344) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 126455380754476) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577667223) (lf 1103500669249847366) (lf 16577667223) (lf 16577667223)) (node (lf 132507192107241) (lf 999900283084193824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10404098780955983101962) (lf 14630469643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 136354072559706) (lf 11946770586) (lf 11946770586)) (node (lf 53332690034719) (lf 7969876222341210996748) (lf 53332690034719) (lf 53332690034719)) (node (lf 16376496348) (lf 127555698212902) (lf 16376496348) (lf 16376496348))) (node (node (lf 87046201075363972919787536) (lf 4832165912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503843527) (lf 1035951066443415624) (lf 15503843527) (lf 15503843527)) (node (lf 195719848542244) (lf 7453277320681902964756) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309861) (lf 127556906319946) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 15772016811) (lf 8486511165991677591580) (lf 15772016811) (lf 15772016811)) (node (lf 101553901350691461298454544) (lf 134705744969760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974509) (lf 7969885235038023893014) (lf 1974509) (lf 1974509))) (node (node (lf 3422740499) (lf 128651921014808) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607917) (lf 8855392013067104190508) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332377) (lf 5682263784414951669772) (lf 53332287332377) (lf 53332287332377)) (node (lf 811091) (lf 1071984265401319456) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 100064618414134) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 139653412798566) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612367) (lf 7305586274501646270484) (lf 140202699612367) (lf 140202699612367)) (node (lf 3252619) (lf 1044953871946547238) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 14630469656) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 8634103163766457532500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029808365639) (lf 8191237155624174780436) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211569) (lf 7969885260326791331908) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1044953874362466378) (lf 1597573)) (node (lf 55528088969221) (lf 1144030862041055256) (lf 55528088969221) (lf 55528088969221)) (node (lf 15906463885) (lf 9150666050922397696102) (lf 15906463885) (lf 15906463885)) (node (lf 135805726941383) (lf 7231817313704694988822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 3506545) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 16643981352) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 1103512761730449446) (lf 1728707) (lf 1728707)) (node (lf 132507192090855) (lf 1044943975536443418) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 116558702747794) (lf 123154362794024) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 6051225687487578062860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 8523800679) (lf 891802890870964260) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214846491) (lf 1144030862041055243) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 9371972910223507357750) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 7305631310497920057364) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 1071957878195994672) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199971) (lf 1080949679992406044) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436465223) (lf 1103478675661520916) (lf 5436465223) (lf 5436465223)) (node (lf 131957033582820) (lf 8191093041535610290198) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1695879) (lf 3359103) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1026943867054456872) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 134706147819630) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 7969741125347505913888) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 819742003734659206) (lf 1144008871808172043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986125593821334) (lf 123159530176596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853205) (lf 828753600296828940) (lf 14832853205) (lf 14832853205)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 999887088878043286) (lf 1117024658043895920) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14295801989) (lf 8855464081656258527296) (lf 14295801989) (lf 14295801989)) (node (lf 15504023779) (lf 6494001592850987663380) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 936856486981271620) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2751668229) (lf 3375457) (lf 2751668229) (lf 2751668229)) (node (lf 3288670245) (lf 8264961085922410414108) (lf 3288670245) (lf 3288670245)) (node (lf 14966972615) (lf 1103496267982045206) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 972878684648833046) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 1105944) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 139649520484396) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577716423) (lf 1103496271471706186) (lf 16577716423) (lf 16577716423)) (node (lf 132507191877809) (lf 7305793446681575456800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537361555) (lf 15301640203) (lf 10537361555) (lf 10537361555)) (node (lf 368669) (lf 128657893703776) (lf 368669) (lf 368669)) (node (lf 12913288357932668928030) (lf 7969885229540465754124) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1720444884563640382) (lf 7305793449980110340134) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 123708011454623) (lf 819749693805658136) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528773) (lf 1053968763756265544) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132963) (lf 891813891221798932) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260711) (lf 1071971072872398928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 94562832187432) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 134701180764196) (lf 132506252353743) (lf 132506252353743)) (node (lf 1941677) (lf 7969930271034297679894) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 85770966990876) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564880044) (lf 8855491092258906521644) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 6272559594774731063308) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007251) (lf 7674593222366639472676) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397525) (lf 105562176553024) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 136355548954736) (lf 106115221553312) (lf 106115221553312)) (node (lf 9371954918371161129118) (lf 1044917586854330388) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 828759099868315690) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 15704342552) (lf 6644097059) (lf 6644097059)) (node (lf 14698537163) (lf 9372062998708729348180) (lf 14698537163) (lf 14698537163)) (node (lf 65427854647335) (lf 7674737328758622568468) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522871) (lf 7969930296323065118788) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p42777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2440f91d780da475600383ca881b021420651d380b20b2406351d187d211c28e7c073239b45340eb51c9835201e48e451cb863e43fa8e4c0f5063e452a8e3c0b3060946e68dc840ca38b174c11751c3806e02328e0c78d0fd146fe21e838f237b0f8c1e651b7a36e02a28ddc83508e546e601280c6a36f1e948dac78d00dd1eae3d580a8a3671d6c1b851b18976144a8d7c147025d46b61b982fca3570c64127505b8b0e416a8d4c78d107145c60a39170a34f1e8405451698c6608b211ac2350489228e45e88a30df11f868b487e0a34b1b9c18251a3809e046a8d0c25b007601aa3fcc78d0ff1467e0a380d304ba0ad487f519d86f20bb28cdc58708ed46660ce80af01821d6c34e836f0d920dcc18250ffa25a216c3f08243001e001487f512d8f221eec896511da23a091a8cbc75b06dd201e4478806a32b1b9c1805105815244140eb5193a2421f0a884c015015244243b947ed90b61fb28c8c2cb0d8d461e0d48079230d205e4548816a31f0814155518d8dba41728c5c385069920964068824a313062c846518786d2055c3e3c80910b61f1a88cd1190151461602582992307081411551818f4602a2885c0a92216055a82dc0a908ee416c3d0517f85961ba28bed14d03a1455e0279156a2f71ce41a451798196022403691778f1a1e628bac0f5025943a602c90e8a2e71234253426380f6098a8b8c0d303420744096916fa2421f3a8b6c88f0fd545ae41e880d0f3d45a642d879ca28301fc070829f22811df63be883ca2cf27fc5a2810f14ad4596164824ea1b3123427e90d88f071e0c42350e9859243a28b1d0970b19458638c873ca2bf230c427c8bd109d42262c690970e7d22be45888ae8f531ea40544841917a21023f2c7e521120b9a8aec1e5070943ae06f90ea917f230445f90d08f5b1eb445d878aa2b7115c063515988c615fa8abc203045545563d387df01521a5412447e7815244243f3515391721f928a8c1fb0bfa09228a7c8a90fb945363e7878d91521e328a3c25d228d452e054911f0269452607385a703e1451e01c806a8f2f22ec3cb5145a1de0ba28a1d03510d54506025809aa27f01ec0fd913104ca1f6c89ec8bb0fcd447688e87dca277067c0b780a9011644663d088b90f291f66067828b05d11dfe412877d81521dfc3d547718fb21f843b8877d0f12208c88c51398f4a02a23bbc0a90f421e943b887770f12207c88cd11900dd44de05483cd0f4a44d6454881ea2671f8442d8822a26307ec122512f871e0f4a896c06b000604b2895c08905ce44a63cb88bb0fed449e042912588a2031a891d11f0151446e88d80a8a24322a43db511f8f6e447645487a4a2371e9c83f812c8ff71df43fd5119800e0f3288bc68f15ad43ae03f818b21d51ece45c87b2a22b00ec0698147222701ac876c0a921da1e22888c88f0f8943ee87d87d8a21f069c096510d91721f623e0c8bb0f81206e45c881aa2171f04884c8bb0f45441e3e581d2a20b43b43e55103815e0bf2880c0fb027d1ee63dc888f0fbd43fe096806b21fb1ecc87dc8b90f1143e645d87aca0ef021483b50f78efa1f8287ac8c310ff22f443f42358fc202a43be87a8845b08b400e8234a1e707ec12150f185ce43be05487f521db22e43d050eb8092026a874c203049d226e25d81208f031e0444d50e78e321e1c3af50e5803e00c411550e389d213ac22f9050a1c314144f650398e3240e286fc6a70ecd1ffe27f846d21351e163c287fea1bb1c54286874ea1b70834107870ea14f153c85350d98952211c39f87838f0622d23c3c787117d435e0e4858ca1ab024421c50d38e361cea868c7190ec11e1e3c388ab0e7d433e395871106821d3a85ac7112169433638c873ea197082401950c9908612a2863c7210ec143162c590c3908222f443050c1891a12a285fc5410ead229645286f8a17b121437648439162210a85dc7250ecd42e641f884d9182213285bc84d118222aa85ac6370e9542ce07282fca16307942d850af86a60d5418a827aa15b0e14855c2fb05e6031a36bc6d70ead42a610982cf04f5429e0f08091032d429637e9044a1470b3413d50a18a9619ec1de842ea13f19c42a08407085d42763ae86cd117e230444a509b8e7642662c59097915e22c443143218e420d8c19050959aae0a2c7d350938a8e0e040f6509181fe046a847c08508b20e64206508d81f6046a845c6090e1d422645c87f4a10f02bc059857f0e5e13aa401c8b91005421605980c303d5420e02d873307b14206410907f911e1ee283ec3d920f71824309870ea0f302e405f80328413081c104870ea0ef116c20650758e521d2a839c7490a2541c637486f10596118c063506f8a8e10d2836c7030e1213a2835c43d08e941a60da81ea90af22e442b41f38a8e10e20f6c1f3015e07b2833c67f0ead41962cf906388aa1222830c30520bf03040f7505d81ca0df4182505b917220d2276c2cb0d89139e276870509cd41662d28756a0af165c3ab4599836e07ac2cc8756a0ab13a4273873320a7114c828c05b07220f62827c453091141360db859f209711542bf50498e3a140c39f50478dfe41162a78756a0871cf42eb9041915a21b645e886ca07f1bfc81ec67f2077151c3ab50398e7a1d7c81bc8ab206b230445f5033821205a2818c71d0e7d126e24c849b006540be10582cd04ad) (q (ReplayFast.packedGroup 6 0xf34962d1e900d94b0e7d38fad07d63e8a7d3c3df07ca3e9a960c0810ada1594063802102d14afe33f8436a57b14b481952bb8e5e1d9a95cc1b9027d4ade1bc81a322f94ad60d6831f02594ace24e853d0ac214ca958c0d124b7010c04642258cde496a08ac7af0faa1dd41128114a55f19fc910c5a10ead187e2e792208c33186430f870ea55b43ac0c5804905460494955c54b25531c543ab52a78a9a1d5a1cdc39d07361c3a952c07b057a1f9c3d58013254720941e5510b80f60af488547e780f60af43f352a18a8e10ba94fc31f22ea1ee4121529d88a60f6294dc6ab0ec94a661658766a1f707dc8d090fb0485469607491a4a52f110443452958b3e07c2949c72f252315a43b4528f806e0fa4946c06d251745dc04552898f2620f423b5287809e4232942c1bd027d49d61659274a50719c433451078f66441a940c5c10bd949fe16586dd060149f622191baa3f7015c8fd527b8dca1d5a93cc2a10ead49de2cf81eea4eb0c0c939c6770ead49c62d39072a4df06a40ab526d861e0d5a935c677208949a636286c324cf171c334526587160f2a931c6a3018d498633982aca4bf074c3e6c08b0f2e1f3292ec3950789496e2e08668844b0ea411252598f5e1e6292bc66d0cd149568d48470a4a7448409752518d9218fa927c54b097d4936097907f0ef1466e92580df2335492e3708756a49317a43ab524786320d128eac8690f561e2441291d500dd49162168756a4871c443ab516f8b0a074c8b7812ea48321a488351bb90d246ea91fc4a5022548f6097919302b148ee42c869aa473008c11542a5854a1d5a91bc54b0ead48d62309050a38703541f691c2a33f467c3f4523387160f32918c72f0ec948be41a8470a45b19c43ab522b8bd60f12900c4270ead47de07a819f23e71e543df8156a3cf0e441e247e580f609fc0fc87e4a3a3039c0f551c9831e1d5a1cbc54703dd0e561cb83950e1d470e365844308e546f639785690ec90cf60b9833ca35f0ad412c912aa34f04842a68196a257033c020828b2255467e8a790f2a33b1d24321519ba43e12223e2c737066d0cf607887c4866b0cd4383833ca33344cc1e647eb8fd6201c1b447a580b21e928bcc44f23311f9615987e4a25701dc89547b780ee1eda8aac2c322a944ee066913aa0fb016c83e513f81ba47ca897c44523cd44560d091148f8b0af43e2509381ae474283ac4412335418615b919c91830b048e448bd888e44ba45dc07722f122e638890749163153c84948a981ca4182453c1a12401229602d91f6914306848d7489d8342467a449c43f2379224603b91c2911f0aec89f4889809e08aa0abc07902ad023603b808c84cb01ec132415980f205620adc07902b5022603b808887f301f41fc43f780fa0fda045c0770115023e03b808e84d301ec13443fb80fa0fea133c07b04cd220e45888a490f322c443c47fd91621ff2437c8b110dd1fc645e87f08eeb22a43ba47d591521f523d7c8a90f5d21a645c91a68edf22e43b7482b91722222408c8b91055203e408880e8fe720443f9486790d2219a42ac86910a9211e434884690fb2274441487b913a21ea414c89d105121c644e88708ef723043bd4875918221f242ec8c110e92036406889290b7203442e483d901a20f240cc80d10310d8642d836090b3216c44847d790b61f5a425c88f10b12056447884a8fa3223c3e8477391761dca400c8bb10291f4e45d87d28df3229c37c477b91421be21b0c80106c100563bd80148ef31de400a47758eea00523b9c77300291dbe3b78014a2fb034c8be510f81ea443a911c19f2445459602c9164a1bb1ca486e50a9810642a2851c083214548a60279090a0cb039c83245ef8e2617ba127c059049d095e02c825684a70164129425180b2094212ac05904a909ee041827a8e971c443a544bf8e2a12fa1ecc05b07b104fe02b813e813701fc04d45ed8e2617b22f9c7130be517c638985f0898b1c5426244c18e2a130225ec7150979130e38a84c28e9b1c443a6474f8e221d3a819c081206505a60408168a16b1c9c85a502f80b240ba3f2c7e504c9489e0a981d2a2fb45f40355225836a440602b9100a44701e4078816d02ad473e2c483ed239d48862e68032a28f03548a3521f8852416290ec67b0ead486e02b81b5027d486633f82a8a42f0adc06c837905cd1f1603d81a90f8a055a90ac67f085d45d60d4831f22e9484e010802f07b1484636d920f8b4e1222906c1b70b3a07aa905c4b902491f163e28268a41315fc903c49d0a7145b633982aa8f8b45b43e2480990b620223eec7dd1152201287fc1ad21fd20ce4068832a40b1e543dfc8b90f7d480e03b80cf05160104044520181de050409651ff810206ec8fa51fd80b206d4195813ea3f706d406351f9840608c23f3c7e704d11e9e16786c681531e9c05451f781d2114c06351f581d246ae22a80c68f6f446404647b1911e1ec23d2c0a90f4a22a43db91ab025947ce1f191f18d9611ca8f7c37903a147b63418ac6a3d701ec8a551e990361e228f3c07d0efe46fa8f2c8a310ed1e8e054882d0f45478e8b781d6a23b447405450f3857643ca8f0c0e923b9477e40e882d917620b28eec083058e031a510c06914411e8605487a111721e2403780050469476e17c80c6a3b303940f5511f8152447c097481f81521e843d288b91152) (ReplayFast.packedGroup 6 0x127c1d0870ea91f02b4055839300a200caa46c2bb0491522e0d68134a47b069c07a816d028248f2a44c3c3009e17c2a43c1e7090616b2a42c87d10a5520e4fd8a53021e2d02a40c901021e253aa3fc05904a200a4063547d915a21b42ea547b8d4e51e63968764a8ef1254a3ac7370e1d51ce395863f0e9551c61d5946f8b6e1752a36c5490b5951ae3988768a8d31274299936b09dd4e262aa93890dee1bd432790f50eb94e262aa938928bd519e279946587564d52a31c407086d518639b84e4a6c71a142db93630c9d517e2aa851ca8bb16dc43588750c9d516e34185bd0c9d516633f80990555499e042808324cd515e16986cea8ab3f141ef8fd0a8a73d2c1ef8f4ca8a33cf47a7864b1eb1513e4378898a89b08f47ab50df8e5a437aa25c21d0bb9479611e91e4a8931c9c3a654478db61222a22c029049d510e287874ea85b151ca16543b810a020c112807f00560064338943a8df31be4a20c847094d50fe03f8027003202040908198a87b153c21a542d8cee50b2a1dc3c5086d50e603f8019010600a411882aca86f01fc04182ab054e19f46974e8d80fe020c17b8e8ca86b1d54155542780fe0204a1354338a8a142c9a254318d3a21643d4542f9b2605bc67d542d810a01fc2408434a8570874a14c5b70bad509e2a481e5032d509627b90c0a8470214040853f2845254e48288e1021e254a6f5cdeb02960c7c6e54deb829637aa8d3c07f004e006404091a70325508e24b8538a8431d540cb541f803200a4115541d806e01aaa0dc6390e955066303870ea82701fc00c808300521d5c96982ac9d1b19e41554d9b855a34be00c80290461348e6978d2286471c741914d2fa826366c0b98d2e9a47348c746478585420c02191c3230e7e1e1445b5417891210d2a0ac5550a3d481e0428081240d361601b806d22ee22423a7c7290e9d348e6c281771a45504e0b6816f1a0934d60b98d34a8231dfc1e5540f859a082c128540da1fa04b2a05c2c92805502610882130e1d501e430858ca80b01ec15987a8a807080c128476f83ee1dbaa00c0e506fa0bf29ffc449071e17f41e953fd8bfa0f429fdc0f5223d4fe620693f78a824dca9fac07d088e21a29f9c2c1036244e29f8c25b03ee08829f7c14b02654fb62c1855ea7d74fac2c185891dc94fae80285871dc54fa6323827aa7cf1c7c3af53e58a8e4f8e20c8756a7c31b9c1be82fea7bf03949eec1b7018d4f6e7e083e91fb14f66163827b06024f5e3368662a38b204c3ca92b1076209f48e248bf917e22aa9eac48d0a3d4f4e820873ca787015c9e15325893a4c922edc5b70bb54f4697d8650a79f1b3c9e6c78111654b1696283caa797343c0a58cf4a793050c0a88e56a78f1ca428793c586861d3a9e1c05b09cd4f0607380df1a194efe13f8262a77b00dc04553bb87c60f429dcc51b07ed4ede40687eea74303c40a193a0a76b013c09053b3816207c29d8c1a701ea055a9d7d1a908e54eb68bb8088a4ef032c01b927702d6022a91fc045247d4eae325869aa753423c9d3c6710cc94e962078d0a8f5b0fac25287ad00d94e8e07780f519ed1eb63d68112a743069c0ab9193025d47068e08262a73f014c2f58230a73b014c019539b83f20a1c13153998b924e5e39a870ea72b19ec2f85393856607e413f8264a7231b2c176536b88b24daa9c7cd7b1afa13346bb51238342448c099538d8ca24e2e1308350a7132154464885310fa1a1432783078de61d7217fc30701620bfa9c3c383031a1d5a9c2c30f06a14e0e2a7809903354e0623184eca6ff40d43ae537d838216329bdc5b50bad4de642188c4a6ef151425e53758e3243629b9c49d0a69047e092801b023d4dc6342875ea6df125c25e536d8cda1d5a9b5c39907b14da633c863ea6cf19f43ab53658e22419a9b1c5d526c321bc440535f8cea1bc2984c63926114d762aa858ca6b714fc24b84bea6b3101c9595357915a43329aac84110da175437b84a6a6a7125c26153518e261d5a9a7c3bd09854d3639b84eea6971cdc19c5349892a13029a3c87d0ca94d1624a84bea6870ef42f8534184e60d5a99fc6850ca54cf62e08662a6770d4c99cc7010ead4cde0f28382a66b15042038532a66713d4866533190c2162a997c5c500654cb62aa8520a19301e403e92ef091a4324428532b8a824ca6389921ca64f150c992c1610a694c8e08c84c2a64317142e18032a63f119c2c5531d89ea12a4253810d074a066c21c81c108ce164a98dc4970a654c6603e807b0ca5476e17891daa62f1bec3ab53158d5a031a0f1c1e303ba031a989c8af20614c463378756a61f0bdc1c2530d84e61992985c5510ed14c262e085eea60f09cc1a8530585ee1bb2981c20504f54c0603e807b25e14bfe3b4876706a20b3c23186c0a5fb1cec97dc8af11014be616992f783820e1297ac851115e1cfa979c455090e031a978c5b70ca94bbe2468522a5db208c89a90f72272002c12252eb80fa112443452e980fe037c06352e7803608aa972c5410a7147968f28602a5c710341c981f2a5c3013c118527781ce49da96fc79710394b761e691e900dd46ae0db80e723554b6e45e908102694b663d98794a5af05dc04452d5856e0de41b452d38e2608c2968c5c70cc54b3e15b83790f524b364048368a4b7033c92d52cb819e010c3db52c98a92066a963c03d07be))) (q (ReplayFast.packedGroup 6 0x39649aa8147280d3bc602d8ec987c60fa47de490f921e24a448f4e3d91c6244c3a4805900ae008400b8e43028604846e04ded8f12206c1e54deba5be022a6ccc025002e179c1e249b78e560d043a6491391c60e1c4a594e907c6016c02c805700d23dc46f68e7a91c722e46cc8913219e238c4db838700b2015c010801711ce25dc3a78e3d0e8a243c725814329d637aa71ecd99122626dc02c801700461d3c1188e3d29963c041be825f1e8938f612d825d1c7a0df47884d9991c62462489c91306861d3a489c8e3136e1cac48c874b11ce02ec05681f1017a005c01194cb04b6097471e82310c7225fc1828ec891c726dc1c387290e963664867805b00b2015c1f18e771ede238c7f68069063e244a6ccc0bb015a016c02c8017004607c41f18eaf1ede235c730825b0c723662471ce61216a238a757c05b00ae0f8c73b81471dd93986478846d11f124a631c891908da24a26ccc2311e5926de39494cc92f71b8c3ab490f8c6a18e44878e6108da25ec11e89b6932b0e2c963492380b6016477e825f1e81248602c8eff04be3d0a487c63512450e1e46f80bb124202b40f88387121e265402b814b02a638ac6cc8e2e932b26547788d991de9265602b81471cfe3664741490f924202ec05681f10e520e1c00b80230462537c4ca8e3d04b6243a71ec0571c7a051c75754ef84ba05446d64995932a53b639494d0a9bf005c01094cb29d6537aa65c05900ae392c0a38ebe92431ca41c3805900ae008400b89212996392c46f81431b9653aea6881209b3302fc0568d98a997008400b94d10242532ca6fc05900ae052c0a88d6e92430e1c3948921299b5334a68c05b00ae125427554cd932a532e47888eb09e6239a4cac99509f613dc4c34995932a14044c24e6192f208f44d44d998c721222490c92106820e1c02d80570042005c6cc8e7f0e5213ac3a58495024238340a188e30c6a532a6ccc921070e36641a080bf015a016c02b8021002e1ca42758495024235ec73088e3216a1222730c057029a38b41be93c904ba243a6ccc341017e02ec056805b00ae008400b8917091242d44718143028e1ca42758495208e04840f58da291c7235ca6f88e292431d3c1c3c92111be39841c34d739b32051c0a68d729b3336640a18e249e0f09243dc81349d97008400b81209cc302fc05d857f0a1a133c38894d1299a1d2485f8e610a821d5c05f80bd00b6016433b86710d8618bc05e8677015a19fc181867b00ae008400b81211e0e538c76550bf922e42faa66c711017e02b43a694cd0912150492554d1817e02ec2bf850d099e1c440568021002e07c40f585430eae245c73094d102423782a68c0571f37050c72e4e618e920d04a68890e870f14341c34e4d89721d5a48bc0bf015a19dc24443878e221ca4730874d070e3f6c458c0ad017e122437388b124950e1e46f87291cc21d3402b805b09de01643848e4d017e02b4a66944709121b9c3188639070e245c12e8f9a9cc3237c3a48e609d0b050c0a38da49cc3008400b81211cc2050c70d4e6180ae3a126f2ce6102863792726c05900ae008400b8e4d028604846e6501b9ef6406c2fe902c90bf4dfc42f54e98e521d32a73c75729cb005c011867b0cfe08ca4bfc98711ce073c4bf54e3828e05346bc54c180b60164353862e924324844874fb3908212ba6f6c3411226235c3a48021002e050c18f850d024237b2490c9210e923ecc1a094c100d2252aa70c54f03d5534600b802329a208c4a64805900d225dc4c6823d1ee953063928059002e008c47194c129a208c4a648f7529bf08f447a54c191ce1c4405f80ad00b6016424494c10cee1bac35388f5047a3dc41ef8f6729bb10843ab4fb38e2202fc056890f29ba5384a6f88f103962354a7180bd015a0164a688f7504ba3ecc17e82a12089537e0e794dea9c749ac24454dd817602b40f880bf1de6537424454e192fe01a447254dda9ba3bcaa6fc069130d5376a608ecaa9b709747bd4ecb80b23b2aa6cc29305f95206a4088dea9af150c3ab54d580b2015ca69c30f067d534602c8f7504b63cd2490d0dd1241533e02d80571cb6051c768492180b2015ca6783351241533e392874d00b601640128017004618e41e28231299e3f247a88fbf1e360f7c12d8918a99f1c943a6944721753c1e05d80ad03e2245c46b4ee984ba096c783492392ee08f44c64921817e02b402c8057091239747a88fb9063e238c489806912ed247612e88d6922f009400b83c500b6016448f8919123a248449189170756073c7748eb90bfa3b7aa66c0571cba051c76954cb91ce23c4479933111d5532602d8059298f16fc31654c580b609747ca54c3802e008c1185331a8ce4cc2a23c0bf015a511aa60c6df2175475e3c7882107c6475a96ac1a325a952fe15a92eca97b0ad411a54bb8ee20912a5cc10701fe0652a51c30f06a5481606881ab02e6146c0459205294552de1c583dd079552d60fb94b385860912a58c1210236153425e54af88e246d68da8838a95b205c4175079a0f20f62a55c46107b152a630b94029d973b2c12e8ec0a94f030c05981f0a94b0b341058297214619b418054a381e205cc0ac54a18e621d9aa4fc2b9019e44e2a4ed0db049d526e1fc869910b220c2a4cd045013546ce0d882c52365525e0d380f5026952560d787a8a927037c0c0809aa923) (q (ReplayFast.packedGroup 6 0xdcc0b594071aa9492602f8513097202fc05e80bb015a016c02c924927f612247b68eeb04b6417485f81eb03163eac1b9816b1aba501e15a912aa7f7017c28984b90e2a49ca924c71527f6492c02d805900ae49229fdc0bf015a016c02c8057091249267b68e751be3096c0a388d69377262c495805f0a2612e438a899d0256008c4dd83df1be249249704df180be144c25c8715017e02b402d8fc31e5526ee4c5892b00be144c25c91b1133a04ac4dd898b1256017c6f385130e2a267401192e10bc60d24187947693771c5405f80ad1f863c9a495c12b13760f946e9892a93730b048e5492b93760f941ef899d131604ac02f80bf015a016401189b909123dcc7ff94811e62096c49549b993760f941ef899d131604ac02f80590046501c4dc8df120124feca40c5eb25c140267ff94472011501e02c80230c664b849fdc92b271f4e3c12d825f1ee61b9c7a2538f9e023cc412e86e71e2137c61f283df00b217f464c8f7324b23d8a4ddc05f13762674095805f017e02b402d8059201e3dbc24486e71be23eb2814c73329a1261e05f80ad07be0f948039021205212242078987203d4b1e48b8756933b262c095899d00be26ec02d9013122e336c02f90191bf73934289499d8256017c1ef83e5133a401c6689003122e48dc289499d87ca017c4c591b102564084210891719da1d5a4c5c12b133a37ec1ef8c451c2249646fc4987871e111405f80bb0bea262c2bf8515130e0f4a6fdc99d0c5f016c702462b8c5e1c0c315499d8256017c05f80ad00b637ec6ff8489258e13c427f84f3133a4d3e2a59344a5bf105468452c780b2016c6e28dff0dce37546f8c25d1be137ee09583df07ca31146e88df31bf64b1ca618db4a58f01646e4825b00be37c285fc0bb015a07c26fdc0591b92017c2f58db504b637c64958dd3a1321d02622c025002e1c5438983c51889374605f80ad09121b9ca2380592212370c6fd8dd301aa09746e88fe31be1374602c8dc30bfa0b0c22680571aea02fc05684890d92245c05e80bb0042008c03e838f2936191c3258dd104f609f48a28757217e069c2a781691b0d3f8e208924a9bcf04ac05f80ad00b63f8c6f08ddf188212241ef8ddd1bce4426210924a9fc704ac7f191090256016c9638cb91f963f641ef891729ba3f02963c05b02560f941f58fc9196a3ef492cc91729b948ae7f083e51f9d442602f805b0a2612ec38a8eff11623d0a7f1c05f00ae3f8c28094cf07be442428984bb1cb247160a38ecea213397c0a38ed49fc704ac02f80bf015a016c02c8057221223ec27f8fcb1cbe3d4c7ec8ed507be068424480d31f823f8436d86e7081e3f8c7cc8fd5089a17f412e838f297e0f4a884c12b00be02fc056805b0a261c5425d84b91dfe3d0c7e1d24b09113d0e7e183df1f9d3bfe7e48eaf87be3efa748c025002e48aa693d4bf001a0f4a4d8c05b00b23d34a6286e71f9d244e2f594c28e8705dc3a148d391a63a440b98d3291a705dc0b68d2688df1d5c994891282570fa41f683e308da017c02d805708de04ac4698eaf2362399c0a38ede91a7017c05d80ad03d6063499488d30e2a26c24dfcfe711823a6a095c46f07d20fb41f1846d00be02ec056805b00ae3bfc73081eb0256050c62e8e771cf626fc733412b87c611bc02b83ed1dfe398405d80ad03d60fa4236805f00b604ac7028c471c0226fe28989bf0a9a179c3ab4eff829a051c9c74e6180b6015c71481431b3d26fe38a805f017602b40f5854d13631d5c489c677122626fc4d885b728fa1d02469c05b004a005c28983c51fed11be469846e9c7b10ac3ab45d98a8224a2237c3e907da0f8c237846d00be016c47d8741115a22cc45588b510da21ec81a88670b1a17644798e611dea144c71e8ff69deb12542a5934e9cc340647fd83bd0a25176647c85d911ea398434086a711fa181638c875c8bb31c6c2da86050bb23bc612d88d69cc3016c02c87330c6216cc2ea4e4f880e198a469c3e907da017c47d88d30e8222b4420810d095e4aac4754e3d80ae016c73b81a100b23dbc2f58f2d23421e243d98133063e3fb24ddc4ff0a0223ea4c8c67f013210e23bfc77f07a526362fa864293171cb4a604987a3be0fda4bfc38f07ed25de0d393fa925302ec010904502d1246639794d091cf14fc3ab48e3916a0704433858c8e87022c92c811280bf0e1c471805f11ce1d243a189190a1a02f4056805b00b2009400b83e31e9a3b241e2863912520c14a6249198e9202ec05681f111e20f8ca67474391c6239c3a1874900b2015c48c830f0675246605d805f015a07c447188e70e92016402b897f12ee3adc712831f1d99239e02f838711ce02ec05681f11232252a4c2c013000a4b7248cc05b00ae0f8c73d81471ddd244e33b86711375239e471838711ce017c23380bb015a23c40f88e6111a61bc428688e5017a02b417e8021002e04849c18021002e048446a94810396369a46fc7250e99017e02f88de921f0fa473348d38cee398202fc8e300b2015c4898749066a017a095c05b07c60fa46f7405f91c614341c389131c7a243c471874909e2009400b83c51de2261c4c2898b12ee234c06b80bd015a016c02b80170046246411e823b0472017c12e825b131a18dc4c8846b1dea0ea40948e5b1c9e38cc1e8830110360a7c8e28d16825304ac09491089deb) (ReplayFast.packedGroup 6 0x51c6ca83c91b25365e02c94f71b56097c46b48bd80b236fc6cb8dd71b5a051c45e91e9234136d66da8dd89af3151ca75805729be35e2120cde9032611bc22589ad29d60e94a8180571d0a37446bc81af2a26343407bc42b2489018615a825d01aa53dc89c8061226a03dc1e9800f0482452aa89d4eb074a37443a48db51bb203e43ab84b720e536d6065803700b2372400b802304ba0ad41e487b71b6a09f4a86c5eb045d3a16a7594fd1c2137a61f1846e9b671df423a446f935a53ac1d2950309e2064c02d94811d0a37fc70287491b6616042369073096e11ba6d9c05b1c0a543c3a480571aee06bc22080d700b23714a8691390f56453c41e8db308ea1b243224db38bd636cc12d81f704860c7c6f4551183ee090aa87c05900b637141608de8aa1b016c03b807d1a12106c6fe4e859d0a540aa85c6870c014f9e343836327cd52062109480935b26b4a859480935b540c02d89ad0976377c1f18de0935b26b4a85d50300b612dca858ecb1bbd542e00b9503096e153c210802107c6048c6f055098e0e13baa83c3e507d63ef23c1c783094d541605d80ad031a07aaa81c1932a0315449e154f781aa097415a8869223e1e24001806aa9ab53ac3ab5481a9d6537a9fdc37d234940a61f18e0ca02f016c7ecd01707ca0f8c7ec50179f960fb47e44ffd9ff60fac80c4ff999ae0fac6644fed87be0f948034f8d99aa0fa46644ef18cee533a495c3e507c640820ffc67f0605064e05e81ff27f6064c1f183df07ca3b8c2a3892b1de23f642d8927320b93bc61ef83e50a8e3b8ca6f8ee3017a02b480386e729fd24ae0c981ff27f624aa6abc1fb046924ae1ef83e51dc6355c4954ee3a9d633326abc3e507be02f402c805700461d5c21190051cda3d8c7d3859f0826035415a8ee31ffa068433f86710852111413d8d5729aa3e32495c3e507be0f8c8108ce51ffe1d5c33b85e720524dfa0c9c19303fe4fec02d8057004624ac3178d7d1fda0fac1f68ff51cea52040a58ef11e553fb602d862f201e335c1f494f71fed24ae9fd805b202e24ac80c4eed857644c2495d3fb00ae016c80b8e7703fe064c7fc859f1dda051c0698cd700b23dbc2cb892b00463fb48d08f2d11124d9c9704fed80ae016c73b859f1dda06840a380d3017a1e3c3e881d706e646947d683791fd9405e1f581ff27f63fe42cb805b202e3fec66d94dea9e3096c87d501787d607fc9fd8ff90b2e405c02d94f11992492aa78d4eb2495405e1f581ff27f63fe42cf8597017a02b402d90171dbe3324a7892c329ff419c18054f180b6015c73380591ebe227418f8fe6a9ab00dca6a501783fe4feca788ff89dfb404406a805b00b23bf46a0803b051622448bb806aa0230b4c12e89229ff3016c80b8cd907d60fb47fc901129fb1084a6f54fb835a472aa7bc54729ed53e645f9160a9ef3b2c3ab86770bce40a2a7ac5fd11e953ce33c875687930ad40fb828b0f6e02341e48799229e0912a78c42329d6415aa76c7250e9540a681494ed0c7553ae01280170e2a1c4c1e254df88461d5aa6ac2830f6d533e05e80ad060953369bf8756a98b008400b94c4a997008400b92a90241531638a8120a9831d2433d94c0a9870584a5154c18cee1912a5fc73129a952f62098756a7f7064c70581fea6ff009400b867b0789496676f83e31dc13ece80085a71dc93a1625d8eca9c17142c7654e038cf619124d6c025002e26ae99483c48bff017c4d585ff0bfa1cec48c88ab26fe26b26c7cd8f1e61247e1ef83e3017e02b402c90071ffe3d8c24486e7123e3e9a6fbc73729a536662a5898a9b170c7c7f54d7d80b601647b783ed1ed918be80983ed2031064e0c981ff925637da0c9cd7d00b6064c6ff83ed07d2016c02b8d771c0638042ce8d9f028e38146ef874911f650cc475856911fa45847d988ac8327016c6be8e030c5e166c70083eb1bde016c02b8d770b3638040a5859f1b3e15846c584251b12064c0ff8d088c5f24ac6be862f00b601646e280bf015a1224373891f1ba935f61f183df07ca31146be8e171c2237e470d859b24b135f61ef892b1afa36646228dd0923f097448f4d9987be0f8c6cc8df29bef23c4034891e9b3336644898db49b3301646e48d8f84b6247a6bec3df07ca0f8c6be4d8b817600840b48425259135f6622805900ae50cc6c58e151c1e37346be8df70b4e3a446cc8da51d0a103c6dc80d32342232c9598e0b007607dc3c58929071e363c07a87729b1750cc622805900ae15849fd8d791b9237cc7068e911b3216746da89291b42362c06994e301ea4684a4dd0fd11414fee62280570b36167c6fa8d7b1b4636640a384251252343c0c98d8d03ff05bc46a41fd83fe07f43bd52498e761dec455492b8b0224aa8d8c821226a41fc89c8009025d37c63a088fa9bcf16fc2f749bb8e121c0c275499d8972492a4c5c495097917e607c87568253191432185bf0be103e605e80ad0dc6191433e830081ef0ad48c087a9297a1dcc87b85ff0bf203dc07c82430ef604a4455873b11f524ae095805f00b2015c6f3898b133a24ac8d88513097226ec92483df27f6526c7b08df11cd5526e38a9407817e02b47e153fb80be144c25c871523624fec9258d55817602b402c8ee11ec242fc0f5837d1aa94fee05f80bd017602b402c84891dc23d8482e90bf03d635560c5825b1f4a)))) (q (q (ReplayFast.packedGroup 6 0x16c7e48de911e1064e11c81a100ae016c0d28e79033e388462e8061029a04341d390570b2e064c214819b11a90e9e02b805b18ba02fc0568917091239ec2ec924a847301840a680d3007202fc05d80ad00b600846f78917091237cc66e87430eae152c2a78541084205a446988cd120e354c1d382390f3237546b186e71a92097447f4239829a034c01c805b00ae1e340359147047239ec3738e528473448407788a704721dd26a9c05b00ae354c7338e9b23ee3752484d177228d1d0e086805b00ae1c4c3a994eb18ba3324616819b01de05dc3a183ab1211337605f80ad0912245c0a6805b00ae1054213875718ba334c03e8cdb0dce1b6c6538cdd089253da6f9c0bf015a122402d806100b232546f98d41084e492c7b84df380ae016c02c8e4701de00e46ea879922422282491d01100b6248c12d8f0c9bdf01846f987cf1bf61e340a6805b00b2015c6f78e471bfb03bc9294def9bde0534069810d228e46846fe824111aa02f4056805b270612042128301258509062d082409bfb016c00b802325a632026fdc061029a0434964819311a937e600b92389be71604030814d01a6074c0c9c0bb02d6008402d80611bde234c0b4853d02ee35346f984231aa60fac6af8d630b361d240c94df380b630b43ab4def82da05ac02d80bb0042151c2128def02d237cc66482409be710542a3805b07d637cc37f8cd70b3614ca6f9c547048137be02d8c69048137a62c3812a9bab05dc6ea4dd9815a005c14c809a9baf01ec0fd87729bab03340454dd18e6e0cfa6dac54703d5365e02292049af3151c9394d7782ee497a6bac03f019a1d0a693c5ed188b1c24261499d8a2626362a588bd892a130a372c427249511be371905c848310a43ab41938eaa22f42d6411da79a1b32030d50300b60164120846f07d201847a68dc51eda32547b88749023a22f43ab40618482540c3728d2700c2168402d94cb188e1d5a030cd270dca0904030950300b6064c4c6899d19b638146228eee933b016c6ba899d1b3d35d605680bb03d641cc4ce90471aab153c261498d8482018402d8f43196a22c476841939a4e1b94237803d0482540c0c981a501a602fc056848900b6015c4c68d771c0a051ca8794470dce381c6ea844f04ba01ac3c493f510d237f403b92de931b53144c64d278dca11bc1f4824100c2540c02d8dff1f1a26324dfc31f113904760108017097204742a48512931b008400b8e4d02411e1639984ee8dcb1b94237803d07d209040309503032602f4056805b00ae008c77f8f431cb61b842098889035e3f1c768867f0ce210a422380d304f635347c282bb0f6e0a0c1808f948dcb11bc1f482412a06016c02b898d1cf6404c4448eef028e02f4056805b11ae097412d8faf1e5e1b943c2498da982540a45ec6e11c05226e145808c9113169c48b446f84820184a81819300b6015c7de8def1992399c0d7846f1fea035c2208ffb0e92226c45e8edf0b461d5c444805b00b23d7c07c8fa304ba0ad44df8677131a0912444c05b00b23d7c01181fb03ee3e2c792829b111126fe02d80591ebe0ad48a790f72272501403b8f8b1aa60a7487548bd80b63fd422080571cce051c45e489b80b63fd422080d700ae399c44d92590b0e051c478489b80b601647af80571cce02ec05681eb02fe26fa237c05b00c209047de95031bde11bc4ce8ffa905316fc2f6446f80c2090402d80571cce540c2d38edf028e119c7de84f11ff60fbc3a4882911f60f26459874084830184a81805b00ae0f7c1f1846f1136090477f83c91cb1090644d83e307be0184120889b08de0f7c030950300ae169c6938d75028e3672693d503113612042a383df00c2531469387572a060f7c030889b0b4e11bc0a38ee70e9212047014d2780ae39c43a48e03299526b615a913a913711bc1f183df00c2540c02b889b135a349c0a38e6b133a39c2693d4c51a4e35547708f272a0a539a693d4c5122e26747738c45aa0a1d5a4cec0bf015a2674244489b80b6015c77f8cb31e86396445891c488df0f8c1ef819308960184a8180bf015a016c02c846f035e226c77f8f431e96311424494470dce51547c985fd01aa097469394f6988b112c45e489b8326540c03083df07c611bc0d7844b113631142408241848237ca622c677135a531462290030e9237ea622c8cb00b601644ce8f6729ee3ea436f862b29ea40324ced4c50e92267428949ad988a37cc6e88df89137064ca81806107be0f8c237844b017e02b445e84891be601841ef83e3017e02b40c99503089611bc45e84892006154444d919c917b06bc27885810a1e142c47d88eb0e8222b442084ab091e1234097855d10b61ef244dc05b00ae1ccc27784b31d9511be05f80ad00b2015c01080171cb2316c7358d751c8a39c423784890b02151c2d38e2701a6069408d816b03a61f3c3c687572342539471b446f8e92015c62d84810a2612e4a0343c9828e169c76742419c16540a030d5030042005c44d94eb1bd209042a3806129be3842030d503135a1d240c9846f1bd209046bc81af0a8e112ca7584f100b217e41e488bd084a106c6e48dd91c1201f41c78060917b01646868cfd1a02103c2d38d0b19f201f40a394f6879353ac22585471af206bc3a485f91b6a103c24085a7019600dc03b81af0896016432286430bd617d445e8d9700d2) (q (ReplayFast.packedGroup 6 0x165c3ea8fc901ae04ac458cfcd035e110402b805b1cb601647a683351f6e0b0418f88d1223504ae0c9805b00c200e407980571cb6050c2cb87d51f9201647a68551025622c418f833512f122c602d8fb68fab015c02d8e5b017e02ec05685a7117a1224a238d4d081e1b244d886e71fa201dc0658fc700d63e5415c84490f121e2c3c888690f2e1fec0d782ed1f9a0dcc93b459780b6064c65a80f31fb248ac0ecc8ff1161064e079806100b6015c0ec81930faa23349e48fad07da3eac7d7805b117a3524065805b00ae394c02c8f411226248c786859721f60c7c7d048cd8faa064ca7580f300c203dc46680ef0286016c02c88d51ee2451c3c487b3256a3fba46ac8cd028603540ec803900b623946be91470f121e2c3d98797122623546ae83ed1abd2396472891312452396210840f02860354a75803900d61e243c587b30f2e244c77e82b511aa2394925906491ab226c46a48e580b635846ad81af27e9233606a803900b6016402b80170046391c73b825d07da054473a806b1cf61e2c3cb88bd1a36023413e828b2a1a38e245ed4eb017e109c8cd47d5832653ac03080f303b2016c02b8889117a1d244898923119a050c0328e751ca638e473287d51a36245c47b818101e238823eac05700b601640a18e47007202b403b828b11ca05ac90693f11cf21f5422093f291cb07dc15a912b11ca0dcc3cc914f248e090a47bc05700b6016472382b529d6222473a8917030223dc710911100f206a4054843d083639ca48bc0bb015a07ac2d1924491ef015c02d816b030249bc71048e585160222466c06101e6076402d819329d6222445e8913124600e402b88cd01ae01ac3c487b311ca247472980ef256a3e82472c05b29d6222445e891303b200e402c8f4100ae016c02c8e4701ae232c491806b0f123d6c15b81ad10d210f477e841b1ed5235602d80571c723c7c07792b4919b03cc02d819329d622240ec80591eda24747d548bd83b222f40a188bd00b601647b890131f5e3fbc15a80d704ba53ea45ec05b00ae39ea0c9c0f300b622f40c98ffd11120e9a45ec0f300c2043405d80ad00b623341cb88d520e607ac2a688bc91ab016c07988cd072e3e342d1875700b6018407988cd072e168c3a488d5028623ec0ec810d002e008c47281e5122e23ac94988fd11ae458449188ad0bd221b447b822e922f02ec01084c30e1a125c487c16906a52396079805b00c223341cb874911aa050c47d84f1021a2394487943311d5243e3a088ad10da23dc1ad88da91ef19f433988f328e223da46ac05b00ae243c73a48cd80b6235444488cd11ff167c9e148cd80b6235448b88cc911302ec05688890b4e41140f548d58e2a49c47fc48cd817602b43ab905929c1076605e805b06fa23340ec94eb032646947c648cd86fa3bc21d3cffb07d2404a0ffc67703fd0e5e1cb83ed07d63fd21cbcff707d2403a0ecc37d0eae070e05d80ad0a9e0e5a0c9c05b19b503ce030805b01e6064c76381c3074e0a8c02d8c710eae109c21581d8874f016c63880bd015a005c04d854f1dde08e63ab86e30601076676f83e91dd5070e02d8d330196015c71480ef00b23aec0868e61017a02b476e81ad05820c7c95a91cb0f76096c4048ead06d20dcc17e827d05263b0c02c805b1d7607ec15d80cb04c61fb43ce88908327018402d805701e638a407780591d76043473091470f121ecc95a8edc81e7018401c805b00b2015c069814d0326070c11c83a7014602940d081a31cb6391c73a8e5307d20fb447f914704ba399c73b8e7b0f121e2c3c787930e92443487c87d30fa220f40ec88cd0946044c00780f304860c8c47d48cd80ae016c02c8e47004a005c74883c51c72174c0fb847505c2088a1d3c061029a016c02c8057074e3db473a8fab0bb303bc46643a780c20534069803900b6016402b83e911fe074c3e7878d0f5e01ac49185d9228e391c7af83a71ee1176602d80571f463ebc72983a79d2203bc25181128473018402d810d074e23542ec8cb504723b242a49245259123fe2c08de88bb301840e188d507d2064c1d38c6907da337407788ff06e61762634c05b00b235f464a8c691ee1337602d805718ba39dc73d8c698e92153c2fc48ff829a034c01c805b034245c40e8917d063e1f3c12d8fe71fde1ebc78f811309463a4246ac3a70386064c030805b00b2015c7b68e7501de17641b98d8b22e1176608680bd015a4e0c17e43a7838601840a688d48387064c030814d01a602b402d805900ae005c0b5817703863db473a8d5d0342026c13e83a722820a547958f8f234207dc15d91c0874f015c02d8e7500b23db47d5859704ba472c7f541c380c205dc0b5814d01a6016c056805900ae005c1f483ed074e317472d8e471a36399c73b8e7b013610ac3a4841b04fa17e47398e530b2e01f421e914704ba1e243c888690ff6070c17343a7804205ac05d806107d20e9c0b4817700b601642ec8d411ebe10b402d80590a8232543ab45d980c203bc05d816b00420fa41d3816907da05dc0a6805b0bb235346b18c2d1abe1d242a085f91a922336a4d91468e87150421a45d9832617640568017013619fc05d802102d2150402d841b1f1a1d5a2ecc0ad002e026c33f80bb004205a42a094d5085d165e02d82b505823e821d3c16d00b631a446980f71d3508e60c98061029a) (ReplayFast.packedGroup 6 0x248c278805b00ae17fc47885131be212c445a88670b160d242a8934c8bff16040fe80d300c2064c09584b70e9205040d080ef025e44843e781d706e60d320fec193025612dc3a4892309e2018402d8059004a005c3b981fd028623ec2ff83c51d2216fc31987330c62235c47c87410d0222cc3c086d304ba097c75345ff80c20434a1980610256064c49184b702861d2427885fe83fb1dcc0958193096e1d2449194eb09e201844448913028607f44bc85ff8ec2425c6f841fd874a02f40128017078a18cc46b905d03fa17fc49047738ee6050c03047738256064ca7584b70e92248c2788061021a23ec47a871b0e7622d443387610a8e50cca66476189e2164c47844b780c2050c0c987610a1a04ac0c987610e8e12dc49183a509e2016c02b88eb0a1e23c402f855109de122c253884110c2164a3b0c761032653ac289937f20751d8625b8923032613c44c388f11be222c445a44b7874a064c278806101de04340a081a10ec216043b985131be212dc456812f10da41fc3c78ef511e600e4069806b2896236c33f92a88ee701840a094eb032614349bf8757084223323b0c0610282064c478850f00c2050447881a1074a064c27880ef01e6009400b88fb130e0f14475812f0f7a216c47e87610e7e112c3b9855c91fb1c5c38d94c911e91d860c98061028223ec4c388eb119606841d284f101de03cc39f88ad1156210481a89a911fa1d843ae844d058a26ae069911e9353016c02b872f0ad213bc24584a6930f01844bcc10d28651e1e3c3875c92470f8c079491f8e9219123b7c795071e1dba48cc52f02d1245e02d805712171bfc483c6fb09dd07660d081d891ff08ac2f848f784c61fb4a0248ed817e02b43a486e701f2122432288e58b424d42468c1a101de234489087cf03a6075c0bb83731ab246946a348d58b02068406980bd015a005c21288d1224241fc3e7878f03a6075c8d0816b06e6026c2408305194a0a9478548d18b2e4ad47f448cd81e60f8c0c9806101de233425b842b1142034c01c80590f6a41fc3cb878f1baa01ac6a18d6504b63a4469c48cd81e60f8c1ef819309e204ac03080bb0042400c3a4854f0a82152c0b48e9d247a05b448589070f071d043b9c48d0f0517fe12d8f0e88df53ac66541fd85a6016412e8f7512423a447b041c3817a070a0c9c19301e60f8c1f283df03fa151c4958ee300c204ac05e85b108de070c7d8446f80b23dcc0a1891c83fb064c030814301e60f7c01c83e501de043402c846f119654042ff94330ad2158447588fd11da1234253883f109a147428f8445071e069c09787b50f7a1f043b9882507a61c7c0fe92231d7d22f60bb816d1a5117fe07983e507be3b8c8028423207511be47f8193aa02064c030814300be23ea0c9c0f307ca0f7c77180bf015a11bc2448193123e108492580f30326540423783e5123e10841f18059004a005c7bb8987135217fc4d5419388de03cc1f2806102860f8c02c8741116a219c45e8fed1eee103c212901f1ad211141c781930b2522f605f80ad08de12243648061028603cc1f183df07ca03bc02c86e7117a3e9c7b19009228e0ad422685fd0f121ecc4158597256a53e434e48bd81e60f9405f80ad08de1224030814307c60434210934500b23a449c788d688df018407983e307be0f94086805b00ae24ac7ff84e70aa211bc6e988bc88df015c02d84e7017e02ec23748bd80b23dcc7488d8e9163219c2c9446fa6b624642bf423f8a8e16c20ecc0d9223d070e23787568257018409580f300ae070c62b83df07c63964a7e8f9a838701840a1812a832700fc03b80ef0342375406687990f2a44843ba8869047e04b2095c12b00ce235a095c0f307c6016c02c812b03263bfc7a88fdd2342244c78d419380c204ac07983df07ca02fc05e80ad00b60164a408f431f8232cc7a591a1228e3c647c991950dce0a849108488825703cc1f18061007202f402d805900ae008c3c4878b10221e5c0958f431eae398c7ee80ef081e10947eb8d51088a0e3c1fc808d1bae191c13e827b1f1104ae0958193038653ac20c84170ead070e03080f307c6015c72e80ef00b23d4480b878b21f21e2401c8fd300fa0e3c3b78dd71e363e1c74884a3096e044c0b58dd929ca10d20c9c12b032653ac05f80ad03b2169c884848883271e243d9878b00c200e407983e500b2015c46588b103863b5472f8f53081e229c0d080ef1faa11141c781929163018402b87890f6603cc1f18ed31cba1f560d0838781de04ba0c9c1930ee5070e030805729d61e2c3cb80f307c600e41f28423244223c421287d5038615441c390991be11f567128dd51a2d070e03087890f6603bc0e18ed70b2f06bc09741c380c203bca4d4193847e21a2095c7890f6603cc1f183df07ca018402b8fc11f7e3964077812b0b4e2284767412b81e60f7c02c8f4b07c63efc3c887fb0f1220ac88680bf017a02b402d80230912511c36486e728aa3e4c22685fd0572097417491310d3209f49f48f8281e7018405f80ad00b6016402b80f3032632d47a68e5b0286165c0958ec91e863f242d38489288e1b244d886e71fa23e5415c80d5228e1e443fd82ed06e6070c925412b80b6064c7e7819300c2015c02d8e5b028603bc01c80f30b2e1f547e480d702561674458412b8326018402b805b1cb6050c077803901e6))) (q (ReplayFast.packedGroup 6 0x4e42722c0d3244d38ee22093ec9c7306bc96d4e37857a0dc2715c1bb258138a6160929e9c4f110c89f4e2381ae44ba47ec46711f9168633985a09137010444d4e218d0a4e2270fc54128c5382e38a94769c1311349fe4e0781a2022a701c0e9232937fe01f92d69bf703449474df3857a098a6f8c0db20e937be06c90609bd30afc8a848bb806e22ea652c20d194923ae02988ea91a310f4468477383761dca6ecc1bb1231070e07081c29bab00fc6ea49918a9e26426e9c2cb2319363e2a3943a9b170d8c8634d7d8a864c926bbc1032571358633a93089123032c4484d5f8cde4cf21f3c60b07cd35760dd92bc8cbb19748544d5b8b7a19526acc5fd1245354e0b085350e1a0d5a6a8c463059e031a6a6c70706a124de6a689370cde24ea6a6c67d0ce626ba6a3c8af0e7935060f2946c9a6718d43a584cd0c4d34a6101824e910f0c3c19b47f38cee25a43f9867f125e0b7c48847f380ee01ec69489690cf219b433a892f12ca257c98088870fe60a4410e89109a5335346a088870fe6350443f88971a66258469489750d0a1b3a699cd4110fe225c34186ce9a5334a433f892e9a5334a44b7891100ee01ec699829111be087431a895e9a8334a44b7807d00f6516c99f930112c225d44af86350cfa237c699892e9a5324446a08d290d0235444a1871d0e7a22b43f88d4712ca1a14341897512c2352639687669a8f01dc03d8d489a5301f403b807b1a521b3c329892f112e25943f8866f1a8d35466a0807d00f652844ba933f1a9b19c44b24d498ce619bc4978d4792be08741484d41910222bc6a08d438e7a1c744a14d339a6625bc03e807b06923504329933f1a713506440887f115e225c8b086cf1a7325d469ac681294134ce488807700f634cc44387f30522087433d895e9a6701f403d865328b64cfc340896112ea1c9c3b34d298cfa19e4339895f12d22594980887f112e1b3a68ec21d26f5346e16482549a3300b400d8230903f207c000800d2589345e07d801b005e33769a783c4994b0c9c1294c958406094a634c86917bf00341e549b18b8219bc2f749ad8daa4f343a049a981aa248a2c8c1c10b21263687e806c930f0df435f497987160f3a495c27f242d24a622e82cf0cbe1b02491c985297524860fd948c923b013c091491386be2b7245ec8bd1a6a3a4a484c0e901ca16ba47ec3e3074d23ee47c8be30d062fa247cc6870d0a2f7a47ac7350b7e189a317c92b0c5d1e0e01b878291e7513c36748f187da162423b48ed83ee0b0412148eb852617ac46dc205045d235e387839511ab172c01947878e321e1a468c38d07ed233630794aa8fc3082c851429b8bd6014c117829b29b91e0e06593ad00d51dce22d852f0afd1dbe33885cd080a198a3b0ca351486087452946bf81ca07a40f882fd060a1af62a494f28bf3007c1c994b08bb31af406286be8b4309cc15443e78e061bf438490db059209420add19302b507f63e987da83870a540c9c04d013504ae1f3804301a210fc1c594b7103a44d44008839075e13dc2384115808a045207cc71b0b6a51f439e40f38bfa52ca030c05701e603e403083e507be0f8c73694811cfd018607c812b01e6070c03083df03fa0f8c02b80bf015a17e42ec83df07c617e42d081928bf302ec05680570a9e17e40f58e2a8bf307f402b88890842389a0c9c3df03fa015c05f80ad032617662448889249638ba0c9c3df03fa0f8c02b80bb015a01640c98e491c563a0468e8913217e07ac3a485f91c760dcc0b591af1ca901860e1805701f204ac079806100b200e41ef83e3029a07f42ec8761258e39247408d1d0e9217e46ea89091ca91d860fe805700b21d542a089290ec210842088e451ce2346470f8e6911da01dc22289ad1ca11d862a5805900ae064c7248e811a3a388c20b8e9100ee37540788e7d0ede38ea2ecc5d90856109c0c945d987be07f402b80bf015a17642448425249639c22ecc3df0b4307f4922819288df153c0cd41c381f203cc03081c307be07f401c85a10b36169c2c080570eae09042118e271cde3464069814d034a35da0fec05729d6316a0e1c0f301f2064c2a3805702560184086803907c63a043a481c31c56538c07c80f300ae0f8c740819329d607f42fc8e5483fb03e402b80f307c6016448e8e4883871d2402b80591c92151ca7589131c76096c0fb81c31caa035415a87570cee179c31d842d0bea347412287e11135064e02b83df07c639aa07cc0f300b6064c0fe83df07c61dcc3b080f924b216747d981af0f0503e63b08193025603cc1ef83e303fa1dcc801874908de01647b08061028606842ec87831f4a400407c85950ead1d860c9812b01e60f7c1f181fd0ee6400c3a48061028613c408685131be2125445a84c310ce23343b0477383261dcc44488cb8b4e1c54458c7110a251dce0308143119603cc1ef81fd032603bc095810d017e02b402c877309122634289874900be3b9c7b381af0896034c2ec911f1f520b0c36f900c8ee701840a188cb01e60f7c0fe819301de04ac05e80590b02166c2d087730342034c3c18f650bb2235446847838b0201840a180f307be064c27880ef021a112c2cb94330f7a143c475885b11f61e0c2ae477380b23b9475c8ee7035e112c47694f71d891b4e2a584c28bff19ec25bc713207507f60c9812b096e1d2403081fd0282) (q (ReplayFast.packedGroup 6 0x1d1473b8ebe8e8b1c443a28e131c3a0d3c394870e9c3b3b6c0b68e988e8b1d143a484e49c1f39f43618e0e864b1034017801f02460e4c1d0839f004a39f4361826f211e098404283f11e160a4c17a85f123ba3e3c31f832503663afa192c9b70649384e7098da897c31a143478be09c2738742c38e12864b383c1928ef7965e2d6c7728b3e864b359c78d865311021ff47d087110e5213bc387812706120c940e48ef6864b27f44f789d30e3e08f41924fa1949e388452c4f8f8e221c9c318870f061e4592606c6850d1e30327c4cb3d1c422d1a7c3c0af1ecf0e7c01787110e5213bca48830f027d3c6e342868f16e5359e5c08a5d16ee2cec341846d1ace05f47094f0b881a00bc78583a1073e009484780851e3602bc75f83849e371ca4388870f061e3b2e09f84ee9c1f2de45be8b7116a62d7c59a86870aaa11b481241bf87fe423c13083f11e3606fc23e83fd08ba3b2c3a98547083a105c37686e905263e1c7c48f8d1c1e17c438487031ecd383e7c78e9b1c1e3e845a78b6f1e822db27d0c5b70caa3b1c1ae8885149e21547cdc48d28bd3e3e58d8b19163a2c9c7a08b289f1b2d147c5cb5316be2dec5be8f41891a517c38c8f409f131cbc94d4f87852602fc13780850c6e18e42e88729023e01547c2c033062e3c66250870e9d9711741fe847d01863b2a772c5b71dca51c2765c6ed1e323b2a7b3c51309c93c6614a843926a2006c1e24ecb82d24cea73cc4a102764d3238bc3ab06474d5445641bf87fe3c6c042840d004a0e841c987171cf20a5417c829323b63d942f88ecb08223c64206802f003e048c1c9839f004a423c130808507e20d4ca5183090e0e1da475f81bf024e0c8a78cc40d074239f41c982930be2423c1f88e9b1d2609bc135826106a6528c1848707049e3c64374862d0f4d3c6631b8f85152e2d3c5b78b67161612342de871f0d1e4792765c40d07260a5421c8f0d24f539e638b83ff081a0e4c1d08ecb0e2617b42f882991e32104473c8f278ed23c9638383529e33492c21c4ecb84de0ffc206801f04623b2a75fc26b1d7e031a765c7171e320aba75fc1b52a120d4a6d0c0dd2375241e2aa94f886473a6c48383231b42383e1ae8a5086473b1c1ae8a5b0646291a483cb1d1b42383a191c36306451c5e1ff840d005e0e4c1d08f1b04c205541a78169037206cc792829505263d942f88ecb005e007c091839307420e7c84783f10e2e10443738e71120e2d1475f8b5e8e2f10e43a9870f0e2e3e1c793835d149e29345288f6714b53e1e5a28b5316be2dec7b3d2ef1b424bd2765c40d005e007c09183a1073e09841f887111cfa490c38784110e4e1e9c37487451d363b2c7b38f858b6e195476188811f0721bca384f2587fe10341a7839307420e7c1378f25055e3e0c38985ed0e1e3f8c3978e789f073dac20649079e4e241c925835d149e29445298a5d1496155480583ab14993db608790d89ed7007c1184f679ae627ea793cf2716313d9624092e29e4b0ffc206815507260e8478d83f105324e547924f5ba5de3d0685b873c9e4b09847498e9b1e4e0d745278f2514a53c9e58d8b1f1e4b4bbc78fc5b7268e214a78dc2f71dfa1034017801f1e163c64157933b08220bdc13783530e0e1da473c82309e33107499d4f0d8e020d4a785c1691dff06cc1c24efd88fa11743764ef1a3ba0e12773d0970e813b969b08654917f22fc39f4ee38b7a1a3c32b4ee18d0a1e1a5f2c2050be10ffe1ff8ee091f323e45f24ee18a823b7e29a8edd8dfe1d5a76bc68521cd3b4e52c835d16493b2e6b989fe9d8f29741ae8b289cdf0f0448bc2290be10ffe1ff8916989b22bc8b04c43989a310c3ad8c509cdb06cc0f445318366031a1ffc5310a820ffc201808502ce09bc3ab8e6f1cda00cc24180930b5a10e40728053055d39ce528835d163939c698b8768922f15043ab86fb0ed21c4c388826f02ce39c448b83ff0806021413e8ec712b639b401980c901d2039c24280351ce53b1e389826f02ce39c448b854107fe100c04283f108720e944ad8e6d0066014c15782f916b62d7c5b2936316c1252e030894a9d8b220443785d697bb13cc27a8bdc9d87292c1ae8b169d7f295c5918b69166a072c1d58ee69d770b1c1824eb9908221fc25386f70ca93ab658f835d14a53a7611882ae9d3729341ae8b189d27295c1ae8b229d23073c4e24e858ed61da439689289cff0d241c14e7d8e4a1da273cc6ed0de20b3c31986c69cef06cc0f74e75840a08c2738c9170a6215041ff8403010a09f40b3826f0eae1c4437d87130ed239bc7368033019200d473880e901ce1214739c6c30c8a31dc6638cf1186a32bc67981a5056e113c3db4e718e261c4421c8053055e039417c864518ee33c42c38ce89cdf1bec02b805b09dd245e2a08403012e245a736c26b02ca031a70acda31c1a161c70a491782ce1d5c04289168d870b3c361491784de245c0194da594b24cfc52e4da189e236842c1858927d612946d24da19b4240042c28ee09cd71c6438e8b149cd343348188b149ccf0d1465c4e0f964e2c8c58f8b29219a16dc97d86549b43129470785851b41399627a84f71405398e0d981ea920324041ae89449cc3035ca574e5b834a45ba72cc1a922151f9e0d487e69cab035c8e748f181ae23c2729c71f2a15394606b91d69c9301dca4f4e4781ba) (ReplayFast.packedGroup 6 0x42fe3b286810c9d42e638d873ca16f119c34086ec9aa7150c6a950a98c721ba247ac633201618ac37788f521d10e86018801f0741428e2de868f0c9d42669218912a12f03a417e507586be2b5247fc35d11fd41ce1af8acea0c322bc999502586be2b6280bc35b15b123fe1af8aca87430e841c988fea023211c257500fa6aa4d5a6c8cd911b5205bc68a500b8b7e18cc2f74f259ce21da42948f24a0130c3c9cc50058a863b7e0b08edea00311743634ffd804a3fdc847835106aa1c3418b8ffd02d135366a687689ffb0d441aa8707037213ba7fdc169062e0d427fbc0251fed3fe604b82aa9fef15043ab8ff58e020d427f6c4110ead3fae20e87569fd316fc7f3c7330e1d3f8e397870e9fb31ccc3184fd7810a126c25e84bf0726045c0194fd5940a412458a4fd3881a114421c4a23942a2f542828a22942b13fc2818a14939b072c4e64f0b8a960efc99143ff910221bca374129825217ca0dfc48d01323c2a012c1bf07fe00927e3c4f509f22f6a7dec4810b513d6e2468fc69e1713d47de87409d33163425481c1021a4e0a6c5c34d18f900967d9826107e200946c58e991fa63f5443f8f5b112e2d045a38f0b16953f5632a85b716de4cfc5b54fd3969e2d545ac933f1e163ede43a88949f43153c9214f5b891a02642a783f111022214421885525de05540cc810d095a0e944c884511fa53c2e34293630d9a0e9423389909d731c841b1875e9d3302642a783f116a62d145be924316f61c6474c81551eb53a660cc810d26ea27fa6c5ce85004b09ac2a7826107e239c47d180251d322d0459e8b4b129e16dc7d0865516322204442887d10de21544638d8b167e12044c883a528dd362e2aa932d1b160554a518b049d33153c92183f11e1612044c885a9074a13c475c8e99115a43345b68ee516713c2e2a7924301320fc4785848d1c3a3edc7d38b5b0b6e1954442885525de05540cc810d26ea27e27dbc54f16de2d942db8655110222144218fb69c3b2db45c18e1d16c53c2e2a7924307e22d3c5ab8b4d16b216dc27a871925fa1952012c54f010a1174206802507263c2c4c84fd3881a06647e6c02f003e04827e3c73f115a210442784a925de04340aa81989f7f0e842064fbd8a9e22b445a88411f6f219c98e4fb38a9e4d427d3c48d0a9e3e6c428884f1086218498e4fa393fe2cd40348a9a9f43153c04282f7260a3bf4785c485267605740634edb8a8e490a6d2c72909c91db6398876c864b211c43941bf87fe09841f881bf064a36943898e851e1640ec59e8edb16893c2e7d387131e163e8c81d8fa09f6329541ae8b209f433e8499f8719110222bc7d88e21165e13e439d4fb1a6662d327d0cb5914ba2d9424684f51e3e19543798fa09f471c4c81d8fa29e172dec785903b16c53e9e3898b7f20763e9a7d7ce9d189b31344624fad89ea13e45ec4fab8e121c0c2724fa797022d847a08b549f4b06e408181689f472df438c8b5316f22d7c2aa8f898ffe2cd27c3c0e709113c7e2468881110a210c42a8f1e9b4b0c940df83ff211e0fc47428da49ce7296c1ae8b269b4b098473985470eae1c0437d8e73207e3e8c6d28b4b168e3e3c5a44da5a07e3e9c7c38a5b14ba3e246d24f87a07e3e947c38e99267e221442a8fa996e24bba7c3cb4f1f1a3e1a7d2cb57170612347d2933e9f4f2d5452c8b6b091a16dc32a8fa591022214421885525de05d47c684a89f472df45bd8b5314ae2d1438c848d1f1a3e8639d88ad1082213c78f4f8d89e21392739cf8d1ce62cf476dcedb169539ce7398b6516c62d847c7d33f1f131c646a3cd47110139ce7398f0b09ea3e247c38fa114b93e265a78e2116dd3e1e2db865511022214457884310aa433439d8b590dea3c7e977817509513c2e5ab8e21170539ce5aa8b8116d6387678f8f9a9c1f52442064b7182aa0d4a3a2c6350b7e1d12255d0b909590c961ff8e7d0e2206fc1f887570a8e0c9425548298c6a20a2255ce0f1d250c9638887570a8e0c9422e83ff1cfa06fc137826b211e0fc470e8e7309562dc277bd4851f353b8e43f8b73912e1b32255c2611e163bdc78d8b73165e2d745b08a51169a16f4771848d1102221443f884310f2215444b8e530a461b341f0817507b612aa5b9cf1b16e64cfc710887f165a225c75fc46d0d992dce5aa8ebf16e53c2e5c08b5914ba2d945a58b77091a1a0ca2d8881110a21fc4218855112e148c28e86cd02ea160c2544b7196be2de45be8b4516a62dc42aa8f9b22be3a72739c6351ce53a7638f86870eb9387638887570a8e39f413083f11d3a3872739c9b71ce53bde59e8edb968e388459f4ebf9f3652147714e9d9d323bdc7c48e9d1c422d3c7728b2c9d3b2cdc7728b6a9d332dbc5a58ee5167539de9bd86cf04b2180a70ec3f11cfa1c443ab8547083a2da45af8b7916fa2d145a9848d28be2144429886f0f023872739c24f0c55387670e82d3055e085c2ee83ab1669387636a846d1669384e07483049c1f39cc7638ed31f4238841ae8b1a864b0ffc0df87110eae151c20e84110649359e2368e108e8b1c9c3134325864a103400f8393074209bc135908f0e8a17b411882af1f0e0c123a2c40d07420e7c00f8e7d0d8609bc84787450c6a3e3c74e4745864a10348478f871c1e39cc206801f010a0094017812307420e7c73e86c3211e0fc46b38f1b1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc50c50618dea194428f826120c14d1e0f08384a67b19d49215333a79e4582997c4950a1a12f2992c6870d994c8e33a9350a63b0304857530984c20d52982c20904554bf60aa8522a5f71c4c33d9044a5bf00cc18a88d6a27744ec9c24da5892a3692742ce851a992e9638c871d17494b6e33d92aaa5af09ec9c252c78092026a812c6772485295e8128a569b4b14346d252c385921baa91ed23d164d4b0639a85cb0e1d473e8e78ad6a57b2b7c94fc35f14b94a3e3f08350a40b152c902524786b62b7a902c095077e10e286ac4ff1ffa175a012c025215319dc95550a3861e382a84cc70b06a1244e4898a5aa0e708745504ffda0821cea7c5c6750b7e18cc2f64efd843a2a5274cc7150cf2239a24bc53f092e014c02784c29c3b21445b8932c804b38740128b44874319d41d040258cee009438890451c3a29347fe90729aa719d485448f58e220c3c395870e804b38746a983f11f16009438986750eae3bf42a388f51d312f965f2827a9d332cf45a58b3f1d322d0a78fc27b06a1009633b80251f1638746a983f116922d2c5a090991e3e2b3c59f8b2b09fe4a3a84cc67721313c3633c93049dfb19d43898fec91eb19d484785bf0c6623d42f6845d0772103274cc55521a9351e38c8d47214539c69e9946e804b387458c80251c3a39c487d40259d3238740128b41096f19d425b40259c3a2d245a587191aa63a6424085b70cee151c2d68efd004a3c3277ec6770e3203140598efd004a0bf274cce1d16920fc474c947b168616f485c88ad10fe193c8a8c68124613a666a98e1d167a2cfc84783f1169615548a886751d320e84206847d08ba23d486a8b42a2a338745a58b490e322c645a085b7004a43ee1ad8ace804b19e47fe802501320ab410b9042a1ab428c87a8f8ca00b401456c4f8b9aa63e2a7d4cfa928dd411e1d594711f535104439435782d20d5a47fc8ff21f538766a98e1d1f1739c43b58d4d08ba1ab4902840c9eb7153c86a4e718cee3ea4738418983120ab270ec6771c393bde590835b15ad3b9612786309c3b387477b87111dca411452b4ef79dca387477b8f5b0902295c56c8d4120093d6e6a98e1d1dee2df45a98b7b09020fc438c85471ffa16a427880991eb53bde70e8d531ded2f962e28be49def0fc47c54e1d9c3a3b946a9904722a23b6c77b51518742103423e845d21513bde38890451dee10449214ef787e2294c2db8a5114ba293c77b9150a08f387438887571f53153c7fe4f1f8902350478f4e1d9c3a12dc8238e1d1dca354c1f88547090216b42d484f11e1a03140598efd1f52296c0f282fc9f53491c7d4929e9e1b1034971801f01be5264a498f0c9f5343344568757109e1c047d4529f95a2293c0f2927786b62c6a923cadf14ba079490b523987263eca823ce1d090200947fe899101320e4c1568fb380a60f1270ecee51aa60fc470e87130eae153c52e8a4f14b63d045284fa7a4722c727c6c68f0e3e1d7274ccfb31ff938767728d531d32491c1f88f8d16da2d5c5b18e1d0b6e12347cd826110a24e1458987211f4e220a7c6d08f07e249dc94f92b914a22b4c823854f0eae1bec7c6928ea57312342db87191f362144429888310fa0c249c592f0a53f2d3456884f5251f16dc86688ad10da21fc2eb927b850a4bc293bc3f1169e3d045ad5271843a410a923ca5d16de153c3ab8701248e214443794711675491e5ac83f11f5148f61ad8adca4730d6c569522b96360d6c568522795be485e1ad8b28a1330bdc7fe802528b13e9e18483509d3342646a983f11ffa3e9c5ab8b63091a3e6c2aa8851109e210c4308e651d313e9e38c8d5307e23ff40128099055a085c9138fa7242e2d6a913cb4f242f16dc82150999dca354c52e8b59170606fc5b24ee5a1323b948125205806209ea84cc16b1ff941860aa83549e3f02142a38f1f0eae03140618701215e0d440b4900f805a09ea800c0df01353d960878a049e3f103400f85471eca521c04d4ee582d6354c1f8900f1ffa40042db835f2132244c56f84111e3e428c3278ee515ad4006807816b1ffa0d7c84c891315aa104420b8639215220a48bf9000a01f05ac7fe906106be2b7c56683ab09f2403a78fc35f15a2221478f885509e248147dec5471f7941860b58d531ffa0fc41af8ad515be1c4c3ab8547240a2b4c8308850a40b2b447cd8ad29aa719dc6a951f7959e0d7c52651e584c24e12808d01110e5475e18793850e560d043f08336a39f0d7c52a51c58e560d0419b4ff786be294a792c1650a6a1c143b44d539e4a354a76fc5b50e36410a586c71b1619354e7fb8d530a823b7c52651af8be617bc1e0932ea33708745484ff79fee354c839517fa2fe1bc28c8d1910de14656394941a9aa715049a88d52a31b1274a30516f81ca0bf406081e8a2a3428c3278a551dcb1a0431b86e89aa7354c77285411dbe15049218a5a9aa73b942a08d531dbe295a802c35b1645354e77285411fee45bc24085a909e240148a883f11aa545be2a08edf22a20fc452884f51aa716dc6a987610bad45468028a52a28f0d6c566513f86b62b526a9c86b10e221d445992f104c2354c8668a5ca2771f844434ee59fee3b9283ac4810b593b9681290750a820d7c3ab870107e22b349c58ee4a2632e0c3478b74a25f12043745117a22e2b7a885c7250ec943ee521835b1491) (q (ReplayFast.packedGroup 6 0x305200ac93123ae163c97d8419002a2dbc5a7855516d22c2caa686852a02231c3c08ebf166108662799330802b1a3420c92fb1262163c2a790251a6e017c00a89ff12ce153c81287290e22086410f8b4484332de427b9331166900562a790251a6e1c4482287f323ae0dcc0b580151d2a08643428ef915362a2a10cc54f204a1ca4388896b04322d1c10fc4950a1a4cbc78584bf0e960edc08b954684331234a938b36802b16dc568836115922b6c53e87211c4254048a183f51186086410f801509260c344514ef98d0a5404463878105013a565838b551c632a4c390821d228534de2aa948d15a22d543428a9315370874a14944f05011a362c7868c910b14349a2468d940a2a840348b3a88334bec49891d70b1e1c440b08543240e35f424e87570aa215c42ba853906a6017c1f88317027e409485384190826107c0638ec5032e06649da81c106aa09843f082cf23ba54fc3468b6916162dac99f90f52a011a364428ad916f22a6c16f821d1e2a34dc77c8f0f1e1238c474a868d01a22302442d2f11102221443e886f10ce231c2c694292a9e0874564950115b5553e4e984f7152154fe5b78a050e221d5c812841917023b145a584f72a7d55369d98b6aaa870c5c1a951438d0a1d748a19428aa7f2d2c9988b3aa7a741cc56f53b38a9e4092183c3070ca14e3637a851e9d8b15349974931a5f654a42a7902512622c942a7902506b62b6a498d54d15b255349e993b30aaa017c7628931271a16dc2aa954313ba2b240e784f7061e16341a9886102aa54fa9c6c6850a9e2b3c286932f268a04649c69146a0c315542db868520c21d729d9d3b315a255361ad8ec4aa970b8c3674ec59d8a2b2a9c6c3b71d7e4fac9c64ec596464ecc9e993fd1636155402f8ec50b6e1a14aa18b01061e4e341405543891a155439095011186213c45194152a830c245b84ec59646153c3428b190a1a4cbc9a28119076e4fac9c68ebf162d0a062db86cf05020a24762951eaa7f213c9ea4e578286395a42fc85f0b194f4e2c79226a63b4c749e9551f8b6e19425bbcf1b0d062dda9d9c54302c2481c6be849d0aea1544972805f08060d4c9f58095215e4ecc0cb458fa5f61c94a8f93950ed202040aa816102be42ec2a8805f2a921c4482286770b1e2dac59b8a0116aa2d1c280953e8b1f1a04aa08b31169e2d04236858f27a95506aa19541159d552638890450cee153c39284950a1a4cbc78594ed076e551e96f863eaa871a04aa1846d0d9a225c44f886d10ce162c28089ff2852551610e89d2aa871a0459a8b2d2a86153c38893d50a3e2cac245932f27123c2c1db93eaaa872144429886f0f0250a4a9dc2890d9d547e38890450cee153c97d953b2896550c89f954306b62b64566951f13b9550e58b8b23163e2c944f8951f88da1404a8f946f074a4cbaa8fc87310da219c44b951eaa77535497d953b21f60d6caa0cad915a22b34246952715a94cc62369330aa7f0eaca97553da8ce2dcaa9dcb1716462c6c58f8b192a7313cca9bc3ab091a3ea2a9ac5bd0e461a0ca99c23d0c0554c685d84631cf90c96256832528dd54bea8593d4aa5b4beca94552ba28e2c5aa94d13f163d549e2799046954b2ba410e8aa4aa3f1b34a8f858aaa4b06540cb952380920482a90c2d129394be62f6805304551b4627d8b2e8b1f214c427878110c21b4497c858e9a6716fc699551f8d021544885551d90a2214c457887d0e7a1bcc328551b859e4aea4d6c2e313592a8e17082df15454c7e433931eaa330b7c3675517893e1c3aa8ac6852665544e1f8950f874a10baa86c84d0a3d542e428884322e554260268198aa0b1a1475c55038d0630429c6c897112a21fc81a875d0de64e32a80c6850e421d72a7dc8b310f6180aa7bc35b160153d623385510b1553ae3408764a9cf0b4412747e983f21dd43f48262a01719d480554e58e5e1da2a0dc51d2836148aa71c8670e5e4c2c2c554e182ae44443bc54df8d0a1b329cbc7130b7e4e5aa0ac48d282953562b98d7ca99b0ee42f854cb89ea13e427e8a12a7a34f4439e54c98a9e19ec00f809507823f4a5facbf50a06287aa62c2df26651f763ee8368a9832e742798b92a0ab1a1481c4bb1a44a41525d4cba9176152ee56794b386b62c62a57d4af16722d8c2798b48a95f52bc73284ff165552be59784f9167d2ea627f8ba8972f2e5c27c8b8aa93f02d498e541780fe021405580b9282d526e9f58350a933008c10a8275018d5156a2a93f0a1ff02041a94fbb81ce3d6a6f1ce5f1ea63e646f18fbb05820c7c0a180d521fd2e8638c871d0e362e82a49c503292313fc4f9548d96fa15545a9548793f252162828b2ea9030d6c564541b82aa506aa3ec5bd0d061942a3dc35b162d51de34287212139518e546835b14f9515605e827aa8972b6c1ad8b24a88f0d441c29441858e0384180543b86a60d5404193eaa837154479354078102020c1aa53fd815602d40f891a6a7e34fac01993ed82be0d4a9f5c315062e00ca9cac35506a6020c3839394a7d303140598300a7a706540cc80df03e13f4e7e98436a79310dc0718488a75b0b1c13d5395a15e0d549c8c2cf0ecd4e3e1878731251e0cfa9c5c4630ecd1db6187876d0e624e261a8865d0e1d4dfe2018032a6eb1a1430253618e260c542e2870e823b0474866535b8b7a1a3c9c6534d8a06) (ReplayFast.packedGroup 6 0x24c662693748cbb154428b90be838b256ca4981c489233c2454843678d0a0a020e2c93112b60d9c32e81c513fd073624688d6838b155438c8965219a22ac45a88af11ae40d44338e1d092243443ae858d0b1610f416281cd038a1eac41983f891af22b44278b710a3d19761b3865d1faa2df21b3c36711ae24c44ad8015208215547708adb2152155438c8acf1dee3034a5150418cba2b7c7eac715092a214a78ad26b15b50d9e1b3893112b63c5438c85551dc20fcc8548a9c9e2b0d9c2db895b1e2a1db4550821d07913c561b3871512b612544298b151faa1c7445688b310fe1e0478a90a917013c5624a854d0b6e0f24738828505120e9497886d509860d4c1f88467030a10c21b3c93112b6197438c855507e63c541b38a8a9e2b528c6068a9087e708744b543678aaa3b8438c8f091522244495c83f306ce1cfa784c5b724e10d9e45688ab116a21b4427903510ce51c4a0a90d10b1a162c0cf836701b646ea77bc5551ccb1c6439d8c9b916a219c2c681c11cfd235e4ad88d70a0627744ad88d70a060d6c4f8494589ea52ca46bd0051262256c64d88d7159627740e789450eda2b7c38c85552111251656589dd039e1c545649031116a219c2c98acd08da49aca2548d7993624c44ad93ed21fe005473285551dc20d6c59288d70e6e0d3489d48d793e225142aa84950a9a1c545809049115a22d4457887f10ce38749ad858b07e23bdc23387330cee3c2c46b842e9ccb326c4ad8e650eda489a732d2171cca15441ad8e958e2a2c0438e926b162e1ffca254e6586b61cbc2db89f116022c5c824871d21aa22b4142887f29d6194264dc93112b6197438c8555164e0d6c5678c5586a630360aa8f14917f1c6445f4b27a6ae2c644368b13a8e22c5a088cacb02220d8c56443c98792175a498c95512b62b445a989f70a062a4c10e89308ef342a45aa476da97e382c24a854d0e2a1cdc87f9385271e1de43b6821309a2046425e839527e12a6e9cc92c127e1256e00a831b0e2a1254429895b16f62b7442aca9f116e21524adc015170521568548b7e90a71cbc9c492ba8f631cc489d47798a9a4e3c24a934509a21db232ec31b061619745be8adf09ea41cc498465d86162d2a18dc779002a2d8c606830b06360c3c38083090e1a00545c1801516f62c4c2db87210cba2d5c246888310a22204462906124d62dfa32ec01516f616dc0b093270aa249ac5bf93090cb90c6e6068015061625545bd8015170616dc18d93850fc2528c0aa938504c22d5c2aa941510a621f432886810d0a44c45bf873524d60cfc37e8fd909c213547328cea863700545c185b7002a2c4c5ab8721091a15541a98155282a1ec4428885310aa220c43e88c906a20c6c18e935b2a021d743f08b7516fe1a0493586fd18aa326c2708fd892ab05841a9494f802a2c9c56e43f58a8605843868317264e481c2ba90af01620fd24a0c677087122de3428a9a901f127c9cc47b18aaa50548af90c68cbb1a14a8090f50ca10c2e97d830b16b61ec418592fb272a05540b088b71282197440749418e5e1da42a889410e3a2c2a4a0c4f51e2a2d3a45bd2fb06162d02407c30b25f62b5497d830b06b62c7a3d8c30b0ef300543bad2fb16d9154e397930b27a90c2e397830b0aa64e543b492bb010205742bd8ad316be155e340828116c2256c2ae455386163e9a1bdd16b08e10c2ea6a894f1e12250439784f515a22b64246830b214e2b22185c5b70e3a40c445688a306120d4c1a8815504c23a52088c4f515a22b644978acb159212342db871d206222b445a88b710da21044518867101e51c48b984a906160c341d483ad0eea1de441c87b10222073c1bd858d0b26155c2a980dd08e60b6c89c4941929e3c244a0835b208125064a78f0929aa1cbc3b4865d257615442bd939502ba055404084f512aa12349ea8851109e22bc42188610952163408681c1070a11bc16580910e7e031c38e894092ab1a044aa8b530aba0a045aa5041a9aa13d458d848d0e5e2c8c82090a7a9464e140aa82611d2a22b43a050419646535427a8b1b091a1cbc580871d0b6e1cec4b588ad050a228caa08e949e1300547848adc964f0d6c5934f09929e410424680150e5e4e543b492bb02aa154428f885110a621bc43e8f0892db25b42ae8b7e9e131a047848b7a964f00545935041802a53545ab4fe390221e521e4c87107913c5697a93d49e1f09fca8f494f8e5e52ec9ca8769010205743b3857b129e2b3a32ec72f0ed215ec3b3939502ba057c0409385297e0c3c9c7951b0cba157426d827b018e3f8c00e81e10ea60484a23819a929f1a044a78b4505030a0444b886d10fe3c26a148ef9850a547a4a7c94f0aba2d1a1ffc3ff2a3d24c649887409d2b213c43f851f2a3e38862a894ea91ef0acc47b4d3781ba1b2c15c9144982b3bf44b54c0d802a2d224b5c73b12634104a14455d8d5a42ac02fd347018d005697d801516b6005402f8b5e883302a4425855c80bf00542a7902500be2b4c5b08b650d0a2a6c54a405f8e52106400a92fb272a1da4040815f0aa2017caa48b4d167e27e4597848d075613ec7d448f385c623cca14468d812a11ba2c7c0852371106600a81610a8653546be83530aa215c42ba9209061e0fc4812835504c24bc443e88c716122d94a808b6087eb07c4a9243618686237a10fcc0d2a06))) (q (ReplayFast.packedGroup 6 0x255414090fb200a0d6c568848d10a50a064aa8b191646203c00a82810d0246f2431c7350c510fd634293cf219907760ee83f5002a1de45a48b7b16ae54dc59c464d86861d321facfa3002a0c3c949850f0ef21c04935854924860c5c43181e507ea16c42d5815508ce10a42a892c9021a238c32688f396b22d545688e31160d238e5a38b0528ee2d2a431d4bb245612344298fa9075651ea429d04715991de62b08d7c83bb176c0ee8b7b247a25542ed801516921de42408853091a411c42acbef15e62fac45b8ab290a7300c3248bd118024e141d5868507ff09841ff4779802a25540f293ed0a9235042a8952502aa2d5c246851f10a2210c8b983ab167119266018c0117361a14324846717a251c432ec86d16e519266a085512a022f44461886d28e107769f680150a92490c28781dd03ca0fd42d585b102ba159c241842908de048400b8ef106a107764aa94bb0eda401400a822d0a92409417f87290a1e490c38887790852108c0ee85ab032e11bc2a88155021a1924568848d0cb9203e574953715c919263268b1b101e0eac324480fa12a3ca2324cbd3179e1924556464d891a19320eec0150b3e07723bcc0150a9216c42d485671c1e0d4c0c08431074a51bc439884722e648aa3b6d3c7002919767d484a9075620fca868aec8c9b3ea425483ab107e213428f8b2c83bb00540ee822d0a1e152492190250e2243fc2d493c328e6044490f842306a60d440bf827500aa203ca2a46498d0a087447945dba52600522ddd19b159d16e600a84810cee15240f285ad0aae49ac37d90a5012a024483883c50c8200c496b8ee48aaf0574a4f4491905a20da1fac01503ca1524a9243f382ba0d4a1d6c6ad0ecd0c6e2b6876a8617079473f43078d060a020e2d39106a10446241847b018d0056088801525f62d6a00ad2fb02222da40e2811125f6285418392fb06360fd418781c5022200545a783ad16de155418543ad822207141fa830f25f60c6c38380150ed2154473f81c10b1a2c2c9898862860f0c1c2a692fb06360fd418783150e0e1c340e28111002a05846be94d50a72154460a8119128a0c2e7328b6e860f4bec1fa8309038a04441858b6f07e60eb45a78b410aaa123418343f3a5f6071408883ad25f604440e2830b07ea0fcc5b743078e321cfc7a088ad115621fc45190350c9a192418343f5a5f60fd418d8955038a044424893850eda382c109827b058e28545a78b6f0e32155439f88b510ce4bdc2c64491a5f607140888a1525f604440e2831b07ea25545a78715092a214c5b780151ded0fd64aa830b038a044497d8b6f075a2d3c2aa871918aa2d021d6c4f516810c6e088952c838b4bec088801516d904460888b5f038a0c6c0889486838b071418d811115a630345b241c5838a0444569895d0e0e3e9c9ca8769257605742bd8556863700545b18111802a044418d934d146614045f3431b82220714187801516f62b641d68b7d063652341ad8e6516450c6e0e2811112c6259c18d854d062e0c5438681610a72305408c937e875b04440e28ad9002a2dec1878b0f0e3a258c4b3870706b62c8c9ca87690ece05742a8857b0aba3e245bc431b82220c6c1d684f516890eb60e2830f063604441858ba5061205ac4b28b7d168a0fd45a9948d091a39a445688ab1082213c4519355206a12a4a0a85b90b760eb486880f1035253821fac1c502220c6c1858b7d07e71c340b08543264e154418b952511c64332088c85529260714187885502220fd4248801507e62b4456f85550ef10fce24883f307ea044442a81c5061e0c2400a85db1cca19723bccc9b1cd1176e2ed865d0aaa1de22edc5b706ce39a45ac8b15115a1c7443f88a312d6145c93d449187e6044442a81c5061e1c1c3868015272a1da495d808102ba15442bd9493092224b4564855d0e3a2b6c3ff8acc89231a0473f854d0b6e07040bf858d098621841d2886d10fe176c142865087e7215418583f309ea124456743f386160fd442a81c5061e1c0418483f315a22b7c2aa8ee11e290fce2db865d0e320fcc5498a91091a228c9ab494f858a03c48c3465d962a1c747848aa087eb21540e283f50cb9251627894d11fad0fd638681610a8614e460a811907e2535418b831529260fd42a1920712e64dfa32ec1c51afa154442a865d09fe140c27a8a0e8cbb05842a1870d0a720fc418b865c87eb1c641fa873e89232d2c38c849087eb0fd4456465daa4a4df443083f590fe4c24978411190aa07141fa8111061e524c32e922b128a2b2c56f8ac906c6155445f4945a42e1c641f9835b151919762db830f0e0e0c244a28acb15a22b244ee90310e3a073c45688b510fe228c433865d0b192516915830f29ee16dc18783090e3a0d6c4f89049115a21fc4518e950b6e1c1c32e4111861607141fa8855061e05ac4a28adf02222b3a4a2c1c507ea0c2c42a830924ee25142db92270e320d6c58c848d0df20eac58b43f59faa0fd242ac01515ba253c18d896d10aa2e0a4b6c1c5002a2b744b88707272a1da495d815d0af61a04140896c9fab4ff42a68317062a1c340b08539263a42bc08c80bd26fd30562a684c3083606624adc7330e1e23562e488d4838b07144ad8b5e981b1c6460a495b838a2b4c4ad8c0d0e323c2454a4c0d838a303438a849510a62d92606c1c506162d925b8c3b70985) (q (ReplayFast.packedGroup 6 0x23da76bc62313c9394621f8e509c8f0ae47234e37835238da3eac1410fa92e263368b888957026425549458a862512737c67f1cdd226e33d9342819f033c44d4e1f8ce2387a6ffc0cd1bfd2e6629e8b98979f19f45e74e958a7e4dba2fcc39f0bf105160a292529cff06a49524e69858a45e2732c1a3259d34ce12d94ee88671c9c699443188661d542184e318bfa4ffc89982469c5b17f48cc80f29c0f0fa401e806c8fbf1f7c3c7806b000a09126bec1471ca20f8c83f88a10022000c962497780f225da6bdc2f505de031a35dc72d0d761d9a64dc0e722b531563b382cf038a0d540838168989b1aac98a4c1785964f7a60ac1e707092fce8c886e8978f15847d68bc709fe2fca607c07f010a10da606d36b253a10ba601c13b09d6300657a84e897ff111c28d897e95c7279c5714bf58b860eec2f64bef8e161c0c19c4beb8f821e2a5e8c6210e1d2ae639a862c90ab2ae442a4bcf8b8a089c2f74bbb8336065c07e93b49767127c1d14bad8e6e545a5d5cf3704b63dda5d4cb3f22e62d325d2d50b1f352e662b09372972f19d41b34b93877612642614b898d3e19925c1c7331e312c9e0428b2696fb279c5bdc49d28e92de6904853696bf03145af4b73858e0b2c3324ad98b8217bc56c8b6980a617b25b2c0c122052d7e05982fc96a7010c7034b458e16081c97c4b35805a4b9a593c39300652c5658a8da3028e35ea34dc69b101a202a591c2f7055d2c560a1814d1c592c3e325826495732e5c27f8ab895f73e6412e8f528f8f03c493787c71c6d2bd622f83d88807100c2174af38942042a55ccb89171613d45c94ab395662ae42798ac295e31cd44f3870e95db00e40364aeb872241e2407c80f1dd23bea4b3c9671fb5133e26384cf04112ba62a7932295c71cdc78c4ad98b8219a48c185ee93cf0c444f34aad86521c3a54dc0c307b128ce26b8a1589961c3a4ffc0b101661b1a407c25f101d279e189803293cb0b4412849e393c6283c2818bc093c713f427a8a1292cf3f7c3ad8fb892cb3e744aac25d1ead23ce39b84a106261c3a25fc54d093600cc08b84be91c71544109485190a23f1c5fa48d7813250f2441d4610e6e1c3419b4855a9822e62429c853175a2ecc2798bba90a72ea427c84f5175521465f78bff09e6305a407cee91e7d1db602881208c93152492145db81fe040438745d18c6a5122255c54f257d120e1a68336864308f4190447b820a13aa1fecac3047a303a1b3c71303b90c9616583048427313430241dd8a921d5a00bc02309e200542a481dd03ca259c2d884810426008c27881dd12ce005c1928b3509f22d12192c0150a9213c40f285ab0ad21de42ab85510b6211ec241848108ce259c1b383090e024114214819725920554086832486cf0e141a882c710a6477200bc02303ba005c2788967166a2d1427d89fe802f00542a4802309e207740f285ab0ad21de42d884810aa2259c00b83670e022d248228649085212340cb92c910aa055408683ab0956147a1b3c0150ef20d4c5a481550c92123442a851f1f06214200bc0150a9213c40f285ab0ad21de42ab85510b6211ec241848108ce259c9218429032e4b240aa815f021a048400b838523ba0d4418483258b6e23cc471848d0a3e0c9442883ab11062c0c3908b3a83bb008c27880150a92077418794c307fa19dc24085b106ce16a21fec02309e207741fe8715061e00542a49433092a1cdc7058119097a534446b83b70ba10ff61fe900486eb0dd481c43fd80460ff4a5d89dd09f62b321fec02303ba13c41fe835b16522a3445b8b2487fb0c3c87f8015270a52841f982cf101d077601184f1002a15240ee8677090249ac2d885a90e0225541b3c353030210d497183fd20ed077601180150eda176c0ee836713c62594578850513cd259638c84f10a92259473849e3a1c22bd24efcb3b0a0a28120eec76d0046176c1b3900503ba13f44f689df13d227841b1905483bb2bec0ee8ae713c62b8a1b3c3672009278e1b1903886cf176c91383672895262e4fa89738a0a2caa4b8c97109f213f44f1497195d614144f2476d8eda48f24b6c7330c51077657d868515ed008e00a802303ba142c4b3c0150a921c543ab81e50b62108c4c5495d89d64a1427245d18ba250241a841dd802a008c0ee895d0a9240143a088ad10da51bc4b2c3a51315258e3228fe092bb008c2858014925b0984496494582c214e20eed23d03ba2514383830f2789251600a854924860774011835328664cbc0bf84230b6124b61f8865491af43fc54d480f90a6152408885a90b6215b40f145b98b6e193a140c45d0b1d077600a80230a2248f2011c1dd0e720a0440785b9061e008a407c281042616e60ee82810e720c2c00a4213861e203a011d3ed002a509c0f28549270a528c3f0815d070a0bcc17d827b045a007401182132932048423f819b1a82116c231845f0cee16e42174853804609ea407d3ed002a07949c28385058e09eca2383f5803a04849644281a00a52ec140830f061207741fa88530b6e0d6c5688ac9091a203a429c7790029203e38e9248850340142ed828103ba52ec407801512aa2b442a48481244e1c6439f8677091a22b446b88410aa245cc012950e901f0d6c1fac1dd0bb62c9c9134281a8960a040ee880f202e0d6c56f8ed706ea0fd2407cb2315960d9c5944281a896) (ReplayFast.packedGroup 6 0x3a7e00c802b2a9a14341e24469a0260e9c317866d0dd21a7c8bf86f10e2206f40db81bb1cf63a7c7e78fef08d23dc27f7c7112a1e12c4952446981ae06747f78eef028e03d403c82c1063e556c8ba911b1ac64484234816f2685556e3368e3ca2670f140189132aa1f502c4d8955b04ae0074a87555b8e221cac3a68251194a007492e54398cda490a7f3c4951fcd50be33c9438a4cf02dc055807f01060c141555257810a020c92b4e898cf63a226c6c48d021e12a245ec8bd1b193a262a583bd181d2de605c80b5010a02045bc4d938e4e1d2a6c4c67324cd189e383870b0c4d3606a178d809a5734ac74481731b2534b60b98d2c91a7234c6c45559810649b6040926caaaf05bc0e9555589760f128d7c67b235d531634294c4aaa719ec2f64c458a960ef4622889a9ffb3ff4a3755518cfe41129b1c439086a0e941f89362aa9f553c137949aaa9f00cc0b3943aaa9b020c0428224922f19f41e18916aa931714113889aa6cf1c4c9b35547869e1c3aa8bc7132a2d54cea998ce8aa8345dc44854e187c60fa4a70553f87c63202a9ec4010cc554de38987110c895386a708cdaaa670f8c66d552d81de165aa93c16b293d2db606b80d519512b765b68a9f043a2b72a8dca9516b608745695517853e08b2a86c1512a1a1c44501550f80620f12a86c7152a1727d4a81c4f913e554063a981e50329017e6bd805ea9ef0fac50754efa3d241caa75c1e50b5553866688053294953461f583ed199553060fb94bf856a0912a59c013048952b604982ae9027206c409549f81a237ac8395499835a0e1a94dc0d71c0d438638090fe981315ec94d4bfba93e526437d86ff21c2031a5f8c7110e2a52ba5eecbfb17ba30225eac4f917e12f0e5ea8bdd17852fc627f8bf0a94b1c4c38a91e6a93f1bec37f81b7036a13a2a4cc6fb0dfe015c02d84eaa91b1d4c3a89487810a10d2a3dcc170dd1391e06e8e46a8eb1cd419f54738ce651862e38664a8b7152c78c54558e4654caa27c6a1217551268a68d1b0dd54f462de868327a1511e0d991d89e4f06dc0d98f26a88b0d3c6ae9388a8130b4c2eb53ed8e2a4a9a9ead38504c234d432853cd8d5e42ea1cfc39f0a561032795c3e51e554f1e35794a0a78b19f415753c38cfa17ba219c43322154e662a583bd09792b8e5718032982f118c60b53918e5e15f43b4538f88c6116c968538d83760d4a7a3c72d0d5e18a2781c5410a652bde57b825d04b63c4a57bcf0304be3d1a540ca8105c62bda9bfc58703a94df606a82b3015144ae1bc82b722554dbe265949ca6af475c12f920891cf1c54473534d8aaa18129a1c7cf03a54cce1c683f9295a0ec2998c495268a12f4993c05121194c76a3884f91ff94c56a1985450a16014425e53138d0a1942986c67304e60d541a8870b020e37643344b898b8e2e22985c6dd12514c263ed87d304414be633d85f2a543120495052f78d3e4b4297ac083059e326a973c753032934860bb816d1a41091e16082469ab311346ac4e8f819601ba6cfc5d90d82118c3b4484d8aaa40d4426938d0eb934c6288874a9a4b34940b9816d1a61349669281771d1d36266c48d089b3b4b9c67e4d8d9a1e36340b78da29b0f361c0b78d9c9b13367c0b78d88a5cf360c0b78d94a5af0f741c581fb089a38b27c1cf830da94b3e585821d1591263e325898ea58b511406351d78076475a960c03b00d9397e0a981471cbd4ae659a811aa55309743ef52a584aa094419690daa4f700b408d527781ea04ba938c5db0235494e2a292a8a4931e5c045521f87ca385a90bc051023548263fc82e6a40f1ce43225105856e44128f8c5eb123d478ea528756a3af097c03550ef806e01b2723c2b921de391a3f2cd0119f61f9467f4d3788860a2c69b51b98342478c096519b80f60acc13f90f0a33320643cf4a778cfa17b2533ca771396073c5334a6f94e629c42aa8a6ea09706f48254a5f94be28f411e8a76a32316fc31a85eea30f082c166824ea2f300340098234a2c7125427450418cde41028afc679055145361688254a28b10f4239513380a608ca898c50d0e95449608784ae8b9317241ea862ca0731c3438384e89e3319c49214ee38d0a1974a144ee18d9a513c2ea4e779cee4cca43ec4a109d51fae1aa83850366326a131c68522c240e410994c5115a22cc0d8887f10f61e04770420184021fac13145d78b6e21c443e8f190bad193e771864ea207014c59350fb80ae50ec0818032a1eb17f47e749a9856a26a2870d1ab08a6139286ac27704d60052868c1b30102039c89250c781ba47c285fc65f0049429e86d8252921b020c03f82a71219425630b9050a113020c16680c6a0e711141c783caa0c303c40cf8158a0ab16140d28e44a093040c6ec47ad80721eb2823c1af0269229e6ea92d9114d1b0e32f86c2a083170433250178d421992802c46d2a793f6e06a806e9faf171c7724fd585820da27e3c3f10cc50db6403836c9f7317f43c34fad81a607448a6806c9f370f7c8014f9989fe458c8694f8989ea42220e6c55503993e0e9e6873c9e830c3c9834f2990da21fc9bd8f19aa3e085c13082a89e2b19e417b86ea9def1c2c19f4e7785a60e0243cc5b511862314463886d10f21e0473b4ef19dca3ba613990989dc31a1c38d945b0b7a19449929333088e180c0fd8ee09dcb19cc9864ee181ba)))) (q (q (ReplayFast.packedGroup 6 0x486a446cd7719ee06a4682484b858a110c1ec84e109aa17d46888d0f0eb606c434e8e3b10962232750d49723264ec2740c60d283139ee1ef83e31ffd278e4f18a1da996141427f8a1c957f3bf455f4e6d89a613243874e2989b2137c86d4d9b9daa052c7124b9fa0622e7a6b6c14b02a2054c6b64055887201542a7811e994304f439b84e898cf2774521810f159d30ae2a7842e97b7035c8da9144954f051c09948bb8e2647e214fc71105ee0d3445d829500fe0a7c714871505f20bc417b8aa717b63a7c6508c57185607b40b581812742319a615c6c91b3612042c0814300761d4c65b80d7185632e42d48e8127be10fc02d8cb49b3716040a1803b0d9210ec23f8cb701ae3a046158cb89943328403f91fb036a10eca5381e908fe05ac0c08cb718ce035c0788f64985716042ce8cbb088230ac41a8474985732ec0d787b3070d2f6e0c59170954f1c5471488bb2a460bdc6378e9f029a0a7c7ee8aa70b021d4c7978cb70b5a06ec5ed80610ace366a5edc14d01a61b249608793107a11e2553c8bb1c521c4438a82f72a463a7ca868a738a2632e245dc2f718562a9c53982f905ee09f445d816b0e221c541a6811f17b63a7a539ce6d01ae119c5538679053e085c156803b0e220be417b827d069a30ac53980890f3244d43c6806f04b632f464886dd1ac6082c7508cbf0bea32d422183d094e71c441a6871502d629cc08f8e9f02ee050c63781b518ad39b638882f7069a3bdc65b4cb3889e21a25edc17702e631bc7368c66954f1c4417b8bdb0dce45d43888bdb053e38a438a82f701ae0fa41f683e3185632cc73d834d154e32e465a876d1d3e13540a18c569cf71c443898641234239ec30b834d196939ee3888e7a996709f4aa04aa78e2232ca14fcfcf053e19e45ed86e7154d36160658d8498571c441a68c2a99670d346595175869a32da8b8c049024544c68a2864b106e3fc641683f8954f1d4c55384389fdf01440914fcf85ee362a14fc2f7053e362e3888d8a9ee31c4438a8bc49b371c4c17c867923b6477403f8d9a9c531c4417b834d0e26346463e803b1ee203ec62b802d0df61c0438a82f104fa38a40a3811f18de05ac0c58339196230ac12780cb011232443cc825b063e453c4764e299ee203ec07e8c670e26346463e802d05e2315c37d8701067232c41278c9104b607dc7144f71805a1bec380871105e20bdc1a68fcf1ee2315c19c8cb1049e27bc18f8c909ee33f3c38882f7069a3a7c0818fdd036a3dc27eecc6718de4b9c0b689c49ee3008401391db08760bdc388834d18ce3cbc65b80d701da1d4c17c8f709f9f0bdc388834d1d3e3cbc65b80d701da009c3a982f905e2050c0a68c5718de040c8fd81b518ce10ec7b8c1e902d6066414a8ca11ecb39646584f2f85ee1c441a68ef78dce32f2750ced70c2e1ba2733c7111ccd3a7e388834d18813a0606b83ed08ee46a40364e7b869a3242702d16b08e535963888bd69ac7503ca0582ac97b71c4417b8bd7869a32f25e5c711068a32f25e2c4810a252f066688baf809a5292553c7530e261c54029843507260f12539c715023e07a41a68c6f029a3102536c2bf2755285e88f91b113b300441e549c99e3a096c7ab48b99eca2972234c66d0e5222e437589c90e96131c2688baf08d2193245cc4690cda513c147871120ae1ca43a5875709a2131c3a684550dbe1504208857f25ee198c06088b9142d270e4ec89c288d3513c147866d0e221d5c22a894b14da1bac23484110cc61c2c9c64a6d8cda1c443ab86df0a8241341c24a37842e16824ecc9d9039e072451b49d9954e071c51e49c393b227540e589c2942f1c2c19f8342942315fc5bc80c693931d2c3a686a50d3e131c45cc7112549147e3949130851f22e4336828f0b2a490a234d40721550a3e278828f0aa21434234944f0a3e2f6c5e48bd314364ecc539810f21ae430ca12451f8cda1ba434f868114da147c5098bd717961c7c246875d11862104254810f276629c228fc66d0dd21a7c3408bc1142e284438f848d0eba230c4648841109e219c254851f0b1a05b49d989c897832f043ae871f16652f06464886721ae4ecc5254a6d978a2f04507871f0eba232443390d7276629b2234c469213d29161ad835d14892ebe77b88f488d311a42ca943888d319b4374917f0de20e94278828f0d3e1a042a8944f08d21ca48ac81bd0a1a543c6b18baf16761d746b28b2a975f38145ed8bc917a62f8c8b9872310822e5443089b70b1a073c5d74e058e3e1c84a698b8c9acb230c42091731659358e50b8a0f1436284438f875d26f245ca234c66d074f1504921428f874e0a3c1f1894b0cda1ba4351917f0de21a7c1d3862f08d23a7c9ef87111de6358c838819d037a06ec7f88e811d4239ec702955b1ac9381607a80d3006e05bc702808904fa46b48b84e7b86320c7ca248f749c0b03d48f94d638cda1bc4374869f074e18bc7ee894b0d4645fc2348e9f27be3bcc069944f0e2202bc17c80e10a1a3fbc6b291751eea00dc02980511e6a384412d814d02ee4a2c0354469874e0a3c1f18f9a874f133426f874a851f252c33686e90d4645fc378862f074e3a7c34f944f08d2476c7e7850d1d3e031c0708d630e223fbc7b8917500a601442688f2f1c0a39ec12d8143051e27428bad1751362133c1155175878a0e4c83787430afd) (q (ReplayFast.packedGroup 6 0xcc409b939c86b3019c67a83591a2a1e9403291150ed53b5e30b82508f4b0d6468a8cf500ce067406080650ed6034c76b8d0f27de41fc3c7807300d60f9401d8d131a1252a467d4359aa1e0d6467a81472af11dae67c8d05036e34440d98cf701820d64128824f2a1e17d418c8d15221e113c16287bb0f4a202442c80d50ed50d6667c81b3041a082c1ac4ed780ce034c0a38ed71a2a543c101820b19f633fc01d806b0f221fec9308d049daf051c7348ed7007655d467d4ed7828e019c88a80d3033a3b5c035800928193b5e0328067033a034cabe911280cf019c76b8cf50182019468a8d0329660cac6944ed78182557c18c806700ca051c0348d1519f252cc0d981b70406500c9d18d111dae17d4684904708961ef441283d0aabf0304127820300ce0194a598d14a363113468a4067833a0304689806728060944a07825519f652cc67f831904be4eac68a807b057e340467a957f234a46c46868cf92abe035c0d993a32235019e689819d015e03042fa86110c2e185468a8d09089a019c67a81b9037a06d46828cf71a2233e4162875b00f2034c4ca91810f52341c89e88590d3a1b24ac0824f230e07d467f8df304fa0b7c1808d00ab0302ec05a8c29049a4eac1988137273a33ea033cd130c22345430b8d09089a019c68980af0182093c1018cfb04be3404681957f060a18dc1a2557f9a06097c680837d236233e2033cd091a2a17d40ce831902661ef441283d107a6019c0068011223655f61628d04aa1f0304a878250aaf725e468355799a0a082c106957919f206cc1ac5579841633fc10194b319f600ec069806b0f221fec930c92b24c152ce67d825f24c3344c9308d0080cb01949fdcd0f27962ad60a981b519f1019655a806519f12ad668980c11852051c67a8d03156a33f41958255049e185426590da956b55e40a38cf509aa3424069819d1a0a0b140dc8cf700f244e48a79135156a38241e9806929652ad62fe8ab480cb55e468980c1036a06cc67a8cf71a0a01946818cfd1182035406b8d0127f63432abcc44f1cd234440de93ca9cd311342278d091c6f13346884ab589aa34223b5ce691a0101960a38cf91a0a06dc688875b1a06049c9e586811c6e01943b58063156938de68282c5036e34443ad844f036633dc03c819d018202a43d58807101a55e434e85f504aa503c18c8e3719fd55e606180af01821b2482e8d010d96483c68651158632461c67f82bf00f60304127820319f6095488a8d13089a185c68451b19a26034c682819d018602bc0608c2923620c64694824f230e095467d820f041a33fc30b86150c22097c3878d091a2a340422693b70f1a4b041f18d0d0dce0c0481f8488a363344c0698d05018230a4aba8cfb04be34049308d15058a46c4684861704a2503c67f8e2900f634442279122a4c3030c05780c10dba184493f86c1281e49828d8c19d058a11348d8912300f655de0068cff07a617d4a0755759a26034c06082032952500c68485f50c2234542268995273e341aab9c7890f662a9aab8c80925a955be8eb8cfaaadb461c03d8cfeaad70a4c18047a581ea01e40ce80c10f4955a606b91b6a7530adc1628d011a2a03a422b91d2a74f116c688508f8592502c12a93ab19f53c1e21e838d07f13686004812c97cf0f641c88d0690973454365844301ba17d415880c5109633d40d68c1319fa0b3430e8cff280a216434c869d0c961d6c6858d11275213345f34c13835a0c7c5fe91392296453c007824897fb00240058f0690970f544254be784c21a4c68a84e119ea17d42978cf717fa34042938d0f00f60ac46148be7297a34325fec2b1059233f468281fb063e2f1a5f3c1a70d9603744288db30a0225da5e3c2490f72525a428c6cb1b411a4e68a80b10886113422784491a1a34246888d0b099a343c34985c7274d1a4e266908f269e15842b99063216a21443498bc717ce304c2798bfcaacf41f46895565854e09fc12f8a7eaac71ea4404831925a955860d18d049def03a4686843f08823bdc684555f985210fc2208d091c523442aaec1472ab704fc67a53bf85664efaa87c6111a25416e220905aa9a73d94685544f801e0912a0cc3e307ca34342cd8d0ea7c7068c15b8868a76f01ec15e9138a3c30ad415d8d0123c233fa9d5c25b2743340c1958cfca73b0e549ce537980b230a48eb806b19f600d4101803d00660e546835343835a4b9e681832b19e947e689a9072a3e7340412f80dd05721b2ca0782e9239709fc67f51b5a7820f8c12f803b22e946b610582030cfe0ab28d0c20b041a0d428c9d05d1a0545fe1be8d02a2eb035c037488b9fba33f410180dd111644d442c844d0fee17d4a078cff280a34140d68cf504a629b61958d028fef0f8c3f7c44d07a10d9632582b300f64e4c13f87ef227a20343fb918114da0d9417551459a5233ea132c2bf04ca4edc34c439f858e0c1417e8273004a116c1cf4d5780f6355a7ffc4d119e93f7606e82c304ba3f3e1f18d589ecb103c6834f2f8a5e423a77eccf51def13846884e3b99ea4f2c8e54e2d98521d5a415c43f1c5a20ac41a90c69c5b0ae4365843f0d32191c71683cd226a20e48634e2d98520e241c590771a0e15049f14dd784be33ea02ec44d0bfa07ec03d82c31c5a0f3440e8823226a43dc6f4831900ba223489c405d81a6017467c8dd701da) (ReplayFast.packedGroup 6 0xfb45ec91bd256623ec5f48bcd08ee156c3be53e1834a416a9d5c443089a11246868d091a160214452536f8596031c231946aa5af1d6467c81a1063203240558d0105a201940a380eb1a0a4ea41bc836f1a262014308878d280655ba957c1ad028e4abcab992b581ae30a403683e307da34246898d0f07ce39b2957c1ad01ae00040038003007604b467d87bd2242502c41285f5112634243118d1524c3110c1629138a42333fc03d878910d246ee681915b9a0a06b467a888d06520d426f9c2c71be53f6e12e8fdaa11f10fc06b8995028e3ffa4c3d19319f118ae165915a87bb0e2c22683dd0bea0f344128793007a368467c898719fa18ac6e9c25d1a01261e01e838b089a0f742fa83cd104a1e4c89a84f1130e340406a806d27960cac6829187111a4edc67f498787ba00f46d08cf900ca30a416489869b43034c0a9806c8c570f1c34080e900ca30a467e862b1b42096c6818cfb27c20df4150905903e1368634083c70c561b9c67e85f51a0641749f082c704fa33fc44792d70c96534a4ecc9d9161f06c468249d987c6035c22682bf00f602a443487ab20fe1e244128b0f1b4217f467e940b1a3633ec18c803b00de423c67a89d9208d368603d82bf089a035c3d5882527752c3e06b87ab104a0f8c2fa83d084cf0b24180827d08b61f9c68591bf103a44f45878cff057e192c1334b0f88b6342c8df88250f260f8c06b8293230e33ec01d806f1a0a4eac1628cf5035a388a4c6ccff03ea247e15f8b0e8fcf17d43f38cfd0592346c18283011ac619f431e83411a051f9e2fa843f01ae01942fe8d1508c60b2c36084ed0c8e1d6468288c123ba031c67f808103f61f9c67b48c18582015c67a81ad063e340c6e994cf19f20dcc0a3836f100a201c8908da1015105c6a078cfc80cf43dc490406580ca05c468680d7118234240338cfd01860fb41f48d0f1a0e344c82884cd0bea183c26a8d111a2a33d41ac82c30c43304c6824479919a344a032c1711a1a01942208d111182342423c84cd1a1d11e60338cfd02e2343403284411a2234140de8cf5063e06dc67c81bb2746035c2c48149256a46e43de8621107a1b2423c4621815e03041b98379060a3402032c91f19f205c468680d700ce33f403280790002002467b81b919ea34140a3898d25690196689806719fa2ad406188c11a12019468a860f20a2341c0b88d0d01ae18840338cfd033a44e43d0878d04ba381c6808d0327f61b748ce406582e2343406b8621118234240338cfd033a019416191390f421e3412d8e0700da33ec6838035000617ac8f3934f223e1daa48fc1711a1a035c310806719fa06740da81b319ea33dc9d18d0500f20b0418f87a12236097468180651a02344c6e98d148c4317d44608d0902e234340ce80c324220f649b583890722342c683807d007a188489c91bb102e1b241d88d031a26174c48f521180ce47c667e8ab585823412310d3fb02e234340338cfd033a00f470386210f1208f43d9886900f2002467b812d037233d2460c06719fa230467a8d05058206740dc8cf700f205c468681b519f2036c0de8d1107c6416c364843f227244d455a91f10bfa484468a51f192460f3412d838b19f6340c68991f11a0d48460b88d0d118233d40da8cf901b606e467b8079033a019c67e8d05058206f468883e320b61b2406180c10bea1b146898e7d0c8545561ed9264956b05c468688c119ea06d467c81bd1a22161c68785af156a0f845094ab59a1e230455a8cf4918305c468688c119f2445621f80db1af923060b88d0d087e019c67e81b319ee341406b88c0a21f0c04701d03d09110d6622583591a1105c60b88d04937341fc4504359889e111c68a910f1a1505c6689806719fa067406180af01820b044dc8cf5037206f40da8cf71a2233e403c80d302e20d6468086e71c0644543e581d70b02122288ac19d27ea21a4685844f08963454684910f87322332701c37323490d660b889b919ea06d467c80d3037233dc03c81bd1a22344c0338cfd033a030c057825d06f20d640eb85810912019c67e82c1033a1b2436d8def1a2a32cc3fa435982e226e467a81b519f2034c0dc8cf700f206f4688806719fa0b040ce87cb0fa221a43ef844b0bea0d646844171937233d40da8cf901a606e467b8079037a34440338cfd0582344c0ce80c3015e30a403293fb1a2a1b6c244858109aa342422580a90fa2380c680837902e20752701c6db018602bc24492af24fd26e668980c3015e26e403293fb028e34549088cf89373019c67e831f033a04cc0338cfd063e0b04689819d018603043dd907f101243dc4dc825b04ba33ec6808d031c061b9c8d2905d05260dcc67c8cff06de034c03d81fb12421d648aa85f509da34524dcc06719fa0c7c689819d018226e447690f301aa33ec67f8d011be70a4c701492b8dbe12223d2d0fd00e51dae26a8cf48c434fec0338cfd033a444c03c8cf7037238ec6824359888e4dac685413781aa475a05dcd0720a63422033c359018230a4033806527f63454681832b04aa18849b7406781760d640da8cf901a606f46888d0500ce067405780c100d61e243c8878d22a61fec09b824f230e07d41018cff19f624ac9db8df31a02113c220827d0602345436f8d0c826f29b41ac40bb86b2030405d80b5185200ec01e8cfb1a0e080c128824f0e6a))) (q (q (ReplayFast.packedGroup 6 0xfac1f28d071a12183c828462b800a44348798319243618ac67a406181ce1b6c22b80651852020c16792f523f6016c0308d0911124f2c03991e920e6342c49485f5081e55ea4bbc06500b2184484494030d8233fc67d864727251ee61c888cc8f0b344c36d8457185203a4165910e8ec703a4a7f465b8a8e1222310c3190dce384c6828373232d04d61c7838b29a502f60d293f481430de40eb402199f2051c09a80211a021b7c682805b1a12111468580a1014e016467e80bd015a30a418f94f119f60c041508fec826b095c0328135059647d212bc0050052006401580851a16344c2228d090c1e41e2010c059004104d667c8d0100ce051c05080a508760194063813519fa34141bc862106324b5c12b85810b364bcc8dc81d71a1e1b1400187cf0c4618443c68d09243e368212bc31919f2019c052843b00ca15fc12b8515274633dc0ad8aa68c4b0c9c68146219a0a0de403381470142029c6948d1319f618449ab902f2395095e61487731a16111468486231c520942033c2d1004304d467e400580ca30a40138021005e189467a80051a122bcc67b81070212019c21d844d0896111421f8d151a22342c686852f081a196c3878763209a1dcc67c811105a20b2c67e8d01026b26fc682406795e633dc3128cf517a203b4010802700ca095c6888067026a3454ab98463018e188468693c123fe33e4680814703b118860028d0907c604d468a82571a2218843128cf517a2019c3c2957323aa1a4e0d68d048c4304d468a87b919fa095c6888021004e188467c8c171ba5188603382571a221e140028d090c4a35f467a413580ce095c688862519ea1ee467e878517a2001409a8d0880cf1ee467e80051a12189467a8bd100ce25dc68a81358bfa1882033c0c50f7233f40028d090c4a33d4076809d01ae03546868d010d260b2c16381351a2a33fc3dd85fd00cd25de3dc8cfd0c4a33d45e880ed059e341467f81ad063e47aa3dcc7b915e633dc084810723c11ee63dc82c91a0203543128cf51a0a06b41668cff00f6557a3dcc7b9000a34243128cf501da00b41f18bd90bea0f44410907f049e0c64a458d048f73095c68887850c4a33d401080271a1a46ac67c81a1028e0014684862519ea2f44076911f103e01f41ef94d28f0b008401380650192035c06384551a19095e3dc8cfd005a1e1412b80d51a020b244bb85f504a1095e6828bfd000a3424076862519ea1e1482387bd104a44843dc8cfd035e2bcc67b810717a200b48a593b7001a33fc1e982cd0bea4d2c12b4bfd800a3424076862519ea1e1482387bd104a44843dc8cfd035e2f445fe914b276e55da5fecaf319ee042461480d51a020b2495285f512ed1e163dc8cfd06321894002855115e633dc084802d0f0a094a3dcc62519ea18acab38d01000a34249768d150bfa1ee43128cf5035e2f44076897717fa452a3dcc62519ea03b41638cff1a0a0c7c3dc9046a5db559c680862519ea06bc5e880ed05964fbc976957395e633dc0179572aaeb17f412e9178aacf03543128cf5035e00146848af319ee2f44017825d22f217f468a95672ae701ec03e8cff1a16117432f81670819559e3128cf517a206bc07692ed8c56452a8bcd2ed22f20f4a579c027004218940aa802f00364fac5794e39a37e342a4bbc0051a12189467a80ed0042009c03280c901ae031c686845508a2344471c8d0a8c27041c084861c800b344c00286130c1200bc00d8021004e00b46148f848d27189467a802700ca1a4a002c02f000a0f62349c0e91a0a474c18f8cfc800b001418c862519ea00b4062825719fa18ae18f8d04800b189467a8bd101da001421d845f08b2114c6888d0b1a1a06bc03e80d7229500163158d01000a343401784a107b2189467a80ed00ca30a434984cd1a2206bc09a907f12ee051c67c93c10b4e122493581ea92ef03542fa862519ea2f4461492a919fa187431181071a2a33dc22789768d2718ac68080d5005e0f642fa84a1210618945e884e9279655d483f92a92ade33f2315c0051a1a00bc1ec8021004e0194ab380e9114a18ac8ee8692800b00bc1ec85f50c4a2f4406b95851a22133468795872aea4f2c1f68d010f7641fcab990f70f1e33f403680050491561eac28d11099a343c3128bd12aea1eec83f93cb21ee0fb43c795832afe33f2ac2c0d7005e0f642fa84a10c4a33d45e880ed185206bc220914b00f22ff467b8cfd020e1872ac1c0d51c0e341cac0d0951a2555ce01680652ace0b24ab95579aaf201baabfc25d1fb655e60028242aaeb189467a80ed099a4f2c09855678c4a33d4076802f2ace0b241638cfd1a0a33fc1ec85f529161ee63dc8920aacf189467a8bd101da00bc010802700ca30a406380c901ca33e40a381a1223601e467b81070212559aab9d3ab1a2a188c128556f8c2e344aaafcbd101da00b48a5831904a52f9e0f88cf88f431e848db85f5007a2f9aa87c45b1a1552ce2a08534a7f71864a5553ef8042009c03280c901ae031c22b8d0c8c4b040c08283528c3b1874312870ea3c330a4399870f0c16344a5ecc02d04a12f465e8957d1a292f4601382b1004247c4017801b005a30a49f584a104a2186e30d8bd0979b0b0c68a806508ae4782107cc291c523444106820f1cda343c105803107b2345467f82bf00f6035c22c8d0b0cd6192c3bec5830886) (ReplayFast.packedGroup 6 0x8e65568cf8844707fc0628d1324fe0c0468a86e71a1a0f8c06b86c916be10ec0028065047233f41118cfb1a060df467c8d05154e068c8c3955d19fe4b043c693b684730f8c21d82c31a060df467c8d050346388c685845b1a2237c43ad883b10b21a72111d169281503ce0628d13185203cc11c80c51a2638b43718297054233fc67d825b19fa340c82e8cf91a0a095c8d6916483fb0994688864b2a1d03ce0ff8d091a2630a40fe8d0d01e649fc22e8d0b237e20943c9836d007649e467d40f3887634240ff81fd1a1a035c1f18771130a30a468a80f319fa088c685845b1a2227648f18cfe844710ec68481ff03fa34341f180d7130a1dc468a80f319fa344c61483f108ca25ec13341fd83fe10ec06280bf0172344c03280610dce47d42288d150602344468581fd007a00ec6838cfb0bd60a84921864483fb09f4373862119fa07f467d8df319fe192c44741fda96a07f41114621871e0f4c40e8821227a201c3109165230e2632310cb0f2afa1882111c27d296a07dc3ed8223227a174c322891f24860a5c67f436d87c645d20ffce3b19fa17d4689836d064a34542fe8d0926d607fc68686e720a6114c17f865b257d07fe689836d064a345471d8cfd0bfa34242fa936b1a16112403e805b058600140328c2901ae1dac16391dd03fe0bf4182845f05261b246888cfb0eae096c0fb803b0efa343c3eb91392226453c12186bf06321f9eaae8cf88faf069467c85a3294d1df61f68583251245d23b5c0d71a260db41928d151c7633f42fe8d090bea4dac685844900fa0b0c67f81fb0c960dbc683839120a22bd40628b5f1a2207fc13e8667123e1df43f68d0f292a1daa1b7c64b089200f41f4838d266644c42e99250864b1b74192436d9c7633f42fa8d1306de1b7437382f31a2a343416185fd1a12035c03293ab06e63fb49b5845f1a16344403e8d050eb606c41b680a886df38ec67e85f51a260dbc93f83011a2a031416385fd19fe34248288d070c8618fc1ec936b217608941c48d0b0fae343432d867b086d1f5e22480d707d223ec898436f9c7633f417788a51a1a09f42fa8d130c8618fc2e9836f1a1217f41f187e71a2a1f5c67d82931cfa13b42ec845d04491f5e12d81f7007645d411187d70f210dbe68985f50c7e190c71d8cfd114a3434032936b1fda117c1b784611a290dbe6888d0b087a01f406b83730d020b0c6af910b1a0a1d6c0d887a910120dbc11e91ed15893fb602d8fed018d22962fa806500c234542fe8d0908a622947f6c02b07b138ee2fa8d1b281e4e1271bd13507a138a641c84709ba74e9c6854d7d887e0f6c91948899a1233f415a80d708763f7468a845d08c6342c688807d071e0f8c444941099ef44d41e54889800a01940d78cf520e6208c41290f70f262224abc4bfd834a33e2593cd1508c634440fa80d70876080c1058cfb19fe09fc58788f686b30d642308d13041f083c76b435995e60194a3f433380ca117c19982c915e651fa199c4cd08be30a468084e11c5233d49e595830f121ecc12983190d2604ca12bcd030666340415e807b17b2034c18c832b154e33d4686912301d20b24032843b2756474c12b8d1486670af4130807b17b25584069831900b20014169833304be344c67d9563040610ec5fe8cf700da0d646838053164d33de21d8059000a00d401e8d07164f2c9c84a8d0b088a34225fec78910064b521acc3df07d60d646848e371a1d0cce6808d0524da2f64ab0831901aa001418792d5100a20243c6912d26f20ccc67a4bd9828e4b9a579caf31a352f469428d1095e7039467c80e91a1a2ab66818aa786320cac1938cf5255e341250bc03b019236840378cf904be039468049bf84ba0ad406a800500ca1e348a780732afe4f2c444c319027d1e1667a81ad1c7505c62268d0f057203541f2817119fe01ec3158cfd04ba3562315cd0f07ca3254682832b19ea4f2c0d68a1682e30ae406a8171281e26fa05dc3e507d602ea306c5c10be1095601d82b901aa35640378cfd0f1201648a9806505724e4c6ac8cff211233f20b8c3e51ab205c2050c13f0996135c556406181421e146808d1308ae1b6c681806104aa33f412e82b519f203540028065185218ac2fa860f0c0e183468488891a1e1d243228aa712460f7c68385eb19f607dc122910d0f12475c0a3955d19ea0ca450a4aa786b234440108ffe9113344c3078d090bea02843c28d0108ae1b6c681806104aa33f412e82b519f203540a9888900e61f7c4d487910fa202943fd8aa712ef0de4682462b81421e146808d1308ae1b6c681806104aa33f412e8cf90c564674687815313ad18ae44486430e92343a12ac0b10c220954362832b25ae33d2050c4571a26019431587851a020ad468989771a06018467c80d50db6115c0508d0f0e921224321859b0bea183c6888d0906b206948bc40a19a26340c3c28d0112ee018467c80d50db6115c0a9888900e61e3c3e880a0954f0b9c1af81d08143035422b84890b0234140d180a092ef115c0328976937f097467e406188ae0194073806112ef0974315ccfd065f0b44308947e80c324a468780e701aa1b6c22b8061065e33fc3c491530c5633f416889769253039c36d8457241d0cbe07386db08ae001461484f1111201cc03793cb006a00f401d921b1a0e33ec19783290bd64974a1984889113)) (q (ReplayFast.packedGroup 6 0x1ec681862b0e92190432186750dd907f60798d0d017e0b3467f82d11a2a031402e80d51a26425430b8d0726d60dbc68541718076097c13f81f9238201ba079cd13017e0b3467f82d11a2a017461480f31a12185c94e936b073a342c335864b02e232545d68ca51a0505c667f82d319f60a9c12f81fc81e703cc9d280bf059a33fc1688d150c9603cc2268d05018a017406a82d303fe05c467d87e506ca09541bc86c9044633e20ffc25f19f605c6101939e81e7341c1ef80f3017e0b3467f805d05a605c464a956519f505c668383df007a03cc05f82d11a2a11341668cff00f63414158805d04ae33e40ff825f19f6340c0b887490b4e26720ffc0d5268646da079c0bf05a2345422682cd19fe01ec68282b100ba03542fa860b049607fc685840f1a0e00f41c583df01e64b720ffcd1519fe01ec16983f10c960e3c33580f315620f7c683939f19f60a9c0fec27f150d03ce2fa844d01aa00140328c2904be33ec681939f1a0e0f7c1ee83cd1a1e44d40509139035a33d205fc05900ba035403280bf1a1a449c685807d03fa34240798445071e097c0308cfb1a063454a018d2906560ae42fa8d0519ea06b43bf41fd817e343402c806508a6031c0158d130c2e4a72079c0bf1a1a016403283f101e6344422a9089018e33fc0308d150c9607f422a84892832246a0fec0611a261b84333892681e702fc686805d01e60f940308d0f1a2a2c3c15c838f088a01f406a9139226a0f4c15c80d500fa1eac41992eb0fea1e2400280650bea500c67d91d7026a33e45ec955c826b0ae48a4837305da1a0c1fc40f3888a01f405f8d0d00ba03540308d1505722c3c3bb91b70bea00eca018cfa817f344c02e8065185202fc684843f01e617d430886150c16345415c86cb026a07f412f8cfb1a06222c694832b0d3a1a64682832719ea191c3ad870f035a34447118d0b08b614ac2c741fd81aa0db401a8007007a00ec4498d0719f6208c2f582030ff608bc13e82e8826b1e2440d87f681e702fc684805d05a60194a018cfb0076097c1b687910ff647cc1288b2728fd02fe30b820f0c2e0194230947e80bb3404689805d017e34340798cfd0592185c1ac40f3817e3434680805d00b6019409a80f3088610f468a8d0b0596021406340f39a0207fc0798cff057602fc68680d703fa01ec89c914f12420c64002806504d33414133c31f2ab508d6325826883fb03cc8dd413581e633fc0fd82bb017e343406b8d0100ba07fc062843b08be11642308d111a163454587864b00f61eac3d4880d0fda1a6448f86c904fa0c02079c1351a06096c67d80bf1a1a035c680805d00b6344c03291dd03fa03cc475845f08b21184364837d1a0e34446858d1519f234141f4807d0586068c82d4135817e343406b8d0100ba016c0ff806504ce477409a843b08be11642308cfb1a22342c68a81f700fa0b0c587823484cf340c05f8d0d01ae340402e805b03fe344c0328cff00f60aec776914f21ee0a8413380c70876117c3d48b0f1a21099e67f8085124a099c68542a199fe01ec06b82cb1a2a34148ad926084cf1824307866b1a2a192c4934135817e3434680805d00b6344c03291dd03fa23ac22c86c91a0e342c01e83e917b502fe68080651a2601742298135017e33f209ac2c90c2e51fa05fcd130dce017422980611a2a019402d91dd19fe0afc32d81fb1c5a104c2118d0b1a0e1124325838d07f220c43f6826880bb07fc6898c291a1202fc02e80610dce345432d81350ec611341638cff1c5a104c2118d0b1a0e192c1ef83f923be0f32111c3e50912169c687405d817e34240ff80651a1a0174685822319fe020c8ee91d319fa015c67a8693156a388a132c319111a33d2111c26100ba342c6848d0d07c602fc6898065044633f41f3832f23a619ac4c78d14844709840ff82bb2376388a02ecd091a1a10fc1f180d7017e07fc02e822304ca33fc6818d0522b638dc9db426580ca533c8ee4223817e019404291d319fa342421f80d703fe344c1118d150596031c02b8cf504ca33fc361875911823412132c43f01ae09846818d0522b60c7c9db914f1241088e21f83e301ae07fc00280650586119412d8cfb1a060df467c8d05034607f467f9211276e44d48a783cd1bd2001c18c955d00d907f6163956a80bb02fc032808523a633f46868d091a261b7468a82c308ca096c67d805d05ee37e4855405d9a261b7468a8d0d0dc630a43ab82c308ca096c67d80f319fe2764688843f07c6035c0ff8065082e341c1c5899500ba4f2c2ca908f17cd03ce16394d8817f34240ff8d131852031421d80f30eaa088c05f8325234a0c1468a8d0d0d9207f467e83e71ac60a8430a82651a16116c68889d919fe0e7c312870e84cb0f8c06b91bf226a20e423941fd84fa10ec161846504b633ec1498cff13b207ec0fe40bf844610ec0ff826519fa45fc67c80d3017e34343108d1508c611741338d111a1644d403e93f31a091886161846504b633ec681829319fe456c4ec8e231ba502fe8bf8cf901a610ec06280bf0172019403091f508a22f3468a8d111a16069403e9139226a4ffa232c0d71f9d099e030845d1c723432132c22305ee1d540ff843b018a344c6b186111a2a099468682a104ce261a150d18721d20ab2133c0d317b226542108d0684cb031468982671a22276467f91872326) (ReplayFast.packedGroup 6 0x44d4079805d01763404683813504be344c67d94a9280607f668485f51af903ce02b80c91a1a4f040748cf91cca340205dc00d19ea06b402b80c910d21e2405980ad01560014614846700ba34040758d03064e0cb40308cfb00cf46d4ac08d0880c3080c9ce405d80ae039411c405b80b621a489c911b0f12453c001800f1c0e01b41248d0707c617d48288d0880b7015c0748d0d001a33d4064807b001233fc09688eb20fe341c3c78e068027003411b8df6801b015c064800500ca003407480e51a1a33e402e881b00b6004caae815317b2343c67e84d51a0a34240d182c107c631a2009c06719fa016c02e8057001a039467c80c91a0a068c160886900f633fc00983730175016e02b8ef70019004e0338cfd0026096c67d8d1300ae00340728cf901d2343406480b100ca23ac1498d0705fe381c36486dd0f26345441e93ab00b623c4687401380ce33f4030831900ba44344018057001a039467c80e91a1a032400988d921e61e3467f8d050346091c160926106e217d44348d150eb227fc21e865f1a1502fe2c3855e8177019c67e8061063201744018057001a039467c8d0503463f52033ca6d00c3003402b806719fa2bcc399806080cf015c00680e519f2019c68484e11a2206940748d0d08821354687858907da242402e80c9155e2e2c4c4823b10d1019e02e881b00ae00340728cf901d23434064800507c610fc704907307a2345468585f51a264c2c67f82bb103e06945e8406180ba206c02b800d01d234340588c2915e617d4a4e84dd1a123bdc9dd405d80ae0034614805d19fa2bcc39980611a1e132c86d916500ba4e82030c057001a017467e8af30e661e240728cf901d2343406480ad0156001461483ed02a6285c7038cfb1a0e43a410183312739017642488350f12015c00680e519f203a468680c90026096c6898cfb1a06016c68783ed02a616246d08e070a0e00d468384a311d617ac67f91e70576342421f915b103d016e02b800d01ca33e40748d0d019213542688d091a220f8c21f858708e1004e02b800d01ca33e40748d0d0192004c68784d509a23424688843f034a2ad402d401387da054c039400d801a342426a8d0f1a02017467e82b504ba015c064806107da34349e0801319f202ec3e881530bea1f7a030c00d1a12138468884d51a1e340402e8cfd00ae03244df87cf1072004c68684410b0611c2009c00d1a12138468884d51a1e340402b80c901ce33e40a981a50b0a25dc0eb400d9a02017467e82b504ba01843c4881b221a0034033820f048a004c1e7406780c21e2440d800d1a02017467e82b500ae097488680051a1a03ac21f83cb0026090c18c921a801b01843c48d0100ba33f415a83e307ca3434687820f09a200346884061800a019409f8d0100ba33f412e8057019202b4055800518520c6439b80611a22136c2688d0f07ca285c0378cfb007a03cc104939d1a0d018615a825d00ae112c02d81a519f24f041f1836d2afe001c95187e280b7015c0649179041e34341f1805a80bb00140328a6d027d016e8ea800106d90036225881b00ae03241e883d307c600349e08bfd10d1015e682805b00ae07fc684405b80c23434033805d017e33f415a825d01aa0014032805b1a0e00f41f48135236e1e24005910d04860c64134405b80ae34241c881fd19fe020c0308d0d00ae342402d805d00ca088c1ec80c71a0a0b3c42542239a0a017405f8cfd056a035403380571a121164685807d0f56216c12e845f1a224fd43fa80611a1a118468a86cb05da0dcc3ad8def0abe33e42c094a683fb0184686806700ae342402e80bf19fa0ad412e80d500f607ec6ab9405227217d43f6878d026a341c1c8936b2956342c11a8d14826b00f41f4917480c3018402b8d09044607f4685807d026a092c682413580ba02fc67e82b501aa07f4685807d00ce1eac4198d1525d61fd402b8d0908a609743d080650bea414c1ec80bb1a0e0e24687803d09aa444c67a8147026a33e2125c06700ba02fc67e82b504ba03540028065223a0c6413342239a0a07fe0d681b11df907f602b8d0926d617d46898d0500ae3424033805d01aa02fc67e82b5182633d426e839908a630a483e80f3800a019409f83291a05019e02e80bf19fa0ad406a825d01e6019c0b8c7851a09019e0798cf50876015c684805b00ba01947348d1502e2344422084471a1a342c893936b00ce1aa49078cf882e3015c2668d0881e7015c68484e11a22110422781fd1a19015e0ff817100ae03cc682405780ae343402e80d5017e33f415a825d041e018468a892307be341c71893a4841f17f40fe41ff888a342c02b8d0d03fe0f7c7b241ff80ae343402e80bf19fa0ad412e80d51ab207f60308d1482e3017405f8cfd056a03540b88d15089a55d20b8c05700c2343202bc3c700ba02fc67e82b504ba03540328fdd11120f8c21f8d1502e233fc04182cf018e015c67a8693119e47520b8cd05017e33f40fd807b087e0f8c02e82b504ba03548ea843f07c6017405f8cfd056a097407982430fc644343c48fdb000e4a8a079c1ad04c902fe02e80d5017e0ac416882cd1a2a33fc68280f31a1a110c36581fd1a120f8c0b88cfb111607fc2fa869d0d321d6c3258d111056342a0ffc05d01aa02fc15882d11a2a0b3467f80f31a1a07f468483e302e233ec68982d30886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3438287690a5a0d4a425c67f069e3fe49f548498c7226da419c6a7294120c633c82f70c422c8a3a2c7270e8a531c6f382d11a5120ae6ae84ea8b233c3498784670b2116360e784f70b19208e126821490071a1c43c8e9c86730ce43fbcfa506a51fb633f93ec8fcf4f3c39e47e58a9242c23f1c5bf11351f862a494ea8fbf16d4a2a46bf8d7e4dda3ebcedd0a651f262a390748f7718d44db428f851e2fca3d6c3c5009a41ba3d0c7a1183e1a3c61147a18d0a1a1c60e47859842309c3418c248eff115c495477d84b207dc145804126111dde39984ea8ee31f1409f476b8b7a1a3c301465d8d0a1974a3746698cd2198c16786c48ecb1a1c1114763a8f61bc2371c54b09791b8625d852a8db30144aaa46bf8b522ec42d541f181ca07c235cc4eb01f62572354c6390d5108d61a0830f04691aa633a85ee8d3b3adc0a38e428d270b8c7ce466b842e3b7a333c6712089157e2af87688c1b19bc306465b8ae61da2315c49d2669189621f84728c4308b41188679231d18560d081d281e71b643ab40eb8b8203cc33d860d1c3e0814025829901d516569c88c4c8b1f18448a6456d8e5a15b435c87648abf0e0c1c08c170ecd14ae0288fcd078911e606880371bd646fa232ca551686043c4fe445b88721504206843088271a14a8f43f78d4252821f3c72d0ed10f7612f92b6879f03c43d643cd888e4ee21cfc36d087e37b21b8c04f009606621b7c7a706a10d9607e816886b303f40d9816886671a8495d43318aaa217a197c66908360ab2196c6711c9d0c96192825f04b63ad2192cea904ba3a9a181c67304e60ab2174c54b20490b3631c866d1ac2014c94042c39efa096c79d42a7854e3ac479c85871e690a9e153825b1d82161c7bd42a784b63dd2150c6a10ecd0a1ea5193850206503c19f42698d3e3f5a133c67905ee1bc2132c6a524c5095e1df86d284ab16fc851424f8cfe0aba125c7e128e90926017801f0235091e5a3810f14b1091659e810f149d090e042845b27b9016e02d8d4b1a7609fc6a2423b9cba050c6f0423985ee0e0211ac7110e5626dc86791c506720e041f38a14844716d4770406180b20182107ce5f1b35083624a939883ff19f42f841fda30e25b20b8c3a507e212aa099c67328e60aa43409456825b19cc139866881e7101c94140eb813602c4071909f04f502ee338867f002902b6071809a814f19fc46b4067888206c44344065a08a450202ec44101a2146c0ac87c9222220cc3cd83f7000e022a02dc05b1f020a1c789405b85160a0c782405785961b7c181402181b64a5a009c5d90d8a1174334400d80fe02549f8400b8802002633892d0800b00148f8800919f2001405380570156019468282b7275234046868aad00150026002805701ca340415b8d04800b003402b80c9000a0174684801300124f0422080671a2233f42668170802702ec680825d00b633f2004c0050176015c07580211a1633e402e8d09001a33d40048cfd00261e243d9910d26d617d4a2788a08043003467a8449088e0082009ccf9001233f40068cf5028e02ec02b80eb1a0202b4002805d1a12032403580130006341c82985f513724aa2004c0ad00ae02c48a2800d19ea051c05d8d0100ae03248eb878922a603cc0048cfe81e702b4002805d1a1255bc817405b81763404002805b1bad02ee002805d1a12015c058806501d24eac0798d0c815b001402e8d09063202b467e80bb088603ce21e8d151a160e6423c40bb801a33d402b8d0d278203a467c889d1a0102b618c80a5001a33d402b80c900b633ec0338d0d278203a467c8d01028e475c3c487b30265019e02e8d090882110c6888d150c460cca02ec00d19ea015c21f844d089634349e080219a2a0084688405b8406015c05882511a2652a430891b11a1100260fc93be800b003467a8057019202cc68281ad000a340407480e51a1a33e40a3800919fa0c7ca788d1300b633ea004c0051a020024682800ba1d233ec01d8057001a33d40728cf9028e03a468681ad019245948c3820d19fe4edc3c692b4800b0024002825f04ba02ec67d820319f9001602b80c9001a33d468281ad001644e48a79121000a33f418f80f3001e522a002c009000a00ec67d820300ae02c412740058012003467a8d05035a015c064800b10d21e240098d070162001403291132aba33e4694806719f5004e01e805c80170024682800d19ea015c05880ad000a01ec03e8001001633fc685801319f608148818d07017601743c4910d01e634a467e40f3863e090a05dc057016209741278cfc80bb015c064800500ca04d403593c10fcd004e004800d19ea341412f801319fa0c7c48a4013aada00260068cf51a0a06b402b80c9015a001418c801319fa02ec03d807d001233fc685820b01e6341c8818cfb00ba34349e080e919f234040a3812c80bb001403d8cff041601f46858057015a440c67d80090632003467a846700ba340407580670f121ecca45406780ae02cc033412d825a43f48eb40f3817600240008319001a33d40d68057019203cc68080e901ca343467c83e9028e503403640f3817601ec67f80090632003467a81ad00ae03cc9e08cf9028e04b4ab887ba81e703cc40d8d130416015c058940f1dae07f2079c3e9106a344ca078611218e345205dc319001a33d40d68057019202c443491390f12) (q (ReplayFast.packedGroup 6 0x526a72ac94b258935ee4a58d7a9937252c64d4e4f92964342626c94b1899305e4a58c168fd7252c3f54e4792964fc25bec94b16f912fe4a584be8223252c08849e79296279a2aec94b0ab938ee4a593ea9c73252ca1d4e3792964b7a718c94b235d38be4a591dc9c5b252c9ef4e099296476a703c94b25d1078e4a581e29bf3252c8d54df7929647d26f9c94b215537ae4a59070818f252c0634033929600ca24dc94b093537a643b9454837f06fc5954de38e2229a20dfcb17037e374a6ebc10f13e52b963929290837f06fc3888a69037e1c442a48a639b7e2cc20dfcb171ba62c5c59c9293017653545978b2d037e451a522ca4514c60d7c5724dd386ba292a6dfd0670cce005a6d6c671080e15049e4909e83330264255819907e24bf26cdc54f1e31360633f8099055935f63c094090d9d35c633686a10cc61c0c1504d638bc21c3a6b0c70f0c3f252c30f4d59877e12f26abc6af1fad35462a0922c9a974dcc6bb94689a8b1abca3c4d3b8c7e53b2695c1b302fe07a2694c3b70dc5349e13990990259347e0728eba90c709344314d1587160eba29ec53d2645344e991822c9a234db400a4d0f8ce61992686cdbf04b636b2685c2d31f0534261ef8eea9a0f1c4c988453f8a7e4d4a682ce571bb5340e0a8814b1ae1093e04c824e9a0302740364cff89761db267ec5b529f533ee34186cc99f30cb4384933499eb16d42ea4ca180a25422634c67326724d0256acff715a930a6a03855e91fb23f47cd90128c4f1c2c383870d0c5a54843134c25a81e221a60fc67b077a152c6934b0f8e264d847c24ae78b8a080c2f745958b2a4aea571cad309ea2b3a529ca531b012a063258f968a6302042984a539a5605dc0b68d1e946f110c7234a2995022b9a4bdc587183d24763258f06920b10f4238916b011923162a284c49133126c261475f87161d7a3fecbad15c51d7e22691368767129402283b288ef110c36584768d4b42d4514440b923a3fbc2f8427f8e7a22b443f87e704fe1942190c71b27a10c2618483210b8e102c76986a111310c8618488ff04e63b944bd86af146d0c2647f8a4904e63b1c4808a4706c61c844828ee50d021d7c46287fd06a20c24352826914aa0c8451a46a591fe09cc4828ee50d4a19cc7698b0f00251a9635986a5146f102c76949059dd223fa480cf4111fd230e025823091333bc447f440b91fe09cc3649099081522561698a368817292447f812d1dca11743408a5504e619cc769890512022254529840b0d9e225c44c886d115e4dec10b85a106062dcc0709385018e291c1a890b906aa39cc0b288c2881723fc096890105a6308c2d0804b042e3b7c7399307184a102c9f54b0f949223fc7eb86af1d8e1a04614830f148e3ae4463878114922c3c3674c29a60e23fa44ac8ff149209cc7698bb70d0228d417186cf112a30a481a86af1d8e3ae49c28a469853292476988ff18d228d41718bb70d021704042890114aa30a42058c251ce61c6c3f34c698606106c3064c2984e608a4a4d4c2591fe4c1c1ae8f41148e3b94340812d04e60d54461c35d149e0c5c383870d07e205546ec8fa51cfa3b1c75c88c3109e13a4996850f14a1121e24386ec97d726145f58bd88b9f19cc2e782710cc91e960a587a5025d308e139916c9843020c6a84c1f887a036c05e922e93530f8c4d44c1d815e030c2444c09a13e53d499a4c01a06240dc75c4ab5956a41b25fec38511fd2f9e24e84e897b73f9487a8f56848f091c5004851888621425ecc03901a605340354bd180f60acc89c47a181d212223c2c7a10f092f364bf91df20e52ede1399040976310d40c9842e97174e64384889a842b09c42e782148da32ec45c586d1167d2ec64f989f909e627d25c5c50109ee2caa514c729092a14349978a2926620edc6004b718a1a08323ecc0cf22521f625afc4f521812d2635792d09687279c01985cf1c152c9e2de9454964715ac65048b991722d2a587c2e314692bce017801f02452ad657a89ba9563014c2f591e6955b01e428d844708312a9e065941c848b09144fb4a87892a4dda52dca0314b6043c5a44a799b4e050c71748c9a63e2322514c729266213aa513c2c1057a3cf2446c88d176e29e40e38a26939f28a450681cb139d29b6a0390ae91b3067c46c476b8e3e1daa534c66710b10a1e1898286942f1c547f34a1580f64df2505c1b72529276622190c6802f174c00b40238ba6008a4bfc44512fd1dfe074877e939b10fc8aa49bf852a510202bc0e900ad26e62a58b70932b19dc950498f8b8e3d1a4c6c0cb21dd262617b915e930f00dc74745c98e661722361c45d0d8526160b6906092f719b480b405980b242224bbc679164525b629f931a86b305fc1ac492b8cde4a02493c72f1811249633692f69247125498a491f80fe523248dcafb1bc50a6e102829a828b03bc0a2491587323d9a3e3c1a90f8d24260a98e548807150420145798af23c92475c04f21952366066955691af069c93b408f8506023a467c52f20ed2306167865f260505260a48e5a914b06c43ad9430872f0e5c1f28e7a913b3b247e448938a8a14442d4488f8232045c46a488d911a07240e78a68911b2734505488b8a063b9c86b48898b2615442338025014d21e62c5851d08ce0fc4615432386461d0242fc2d308ce1b5242dc67927d92166aa880148e0b) (ReplayFast.packedGroup 6 0x1d1631a8744873f0f8c1cf43dd80760f721e7c151079d41e606c93e28043069401040bf834a02fa609c2c1182501760d5805ca0eb06949bf4bfb81ce2fea100c2bd040141c6a0390fa95b319bc56c4e65a80e3992836d4071cad24b601195288957360449684aa9d230d747488a50a0c32dbc5858b6b18022c7a82fd1611afa22ca50fc4f90a0a287a7f6c02f07aa3fb282ec4ff0a0a27e20ccc3a50331416e6bb835498031a14600504d836a0e0a23dc47b0e1d411e2a0867f0872025c7324ae395c60d7c52684f514a140de0e48592a0632d8427a8b4698371a1460d4e8b853e49aa6cec1bd0ed114de0b285390a6e1c349c6453982ca14e20b1c02f0036395c71c826b02c6031a696c317094204e40b1810a8c4f1c043134d219b3a34846968e8a961b1c74586501782ce550a7ffca351ff30d7c53e4ff7805e3fb624f895c914b113c4524fe786be28d27eec7132aa13f561a48c289f9f00547534fc98cfe4aaa543c5bf0e6612542858923150e0eec5874e9d83763a7235fc56b0d7d3e6e8b98b549f2f2b6c1af8a589f0b2ba447f4f8183ca00527bdc3b92aa51726a0785c8982b35ec60a4bad8066397c5d64c038942300a7b3c6ad29413d9633e81dc9eb70c3c9ad4a5595ae0d7c00a8a549e0b030405783008b933c141284327864e17227a3c67b0bdd3cee33a854526a13ce6601811a964712542858b229e6b0d343e24f258e2617044794f1384a227949614f0585920aa2601c7371805289653381c70396289277ec3c31cbd2d163858b450bdd3bde33a92aa9ddb0b249524eeb890a11f406341ef8166030c0f74ee984ce10849914ee78afe456422a86e89dcb3824378422f8062007c1174ee1815e02cc2bf424b861e00541254ed7861e092ea5193851f4a092a760c71509362bc275dc66d0d3e1ba275ac7510de1230e15488c305553ac633b912e9b1313f4a814d3b8e32155484d4ab98e12137455c4d11a8d6118ca504339861e0ce23fbc7f7067d342e1268ab89813118c02f4b9586ba2c7a5c8c0fb067526462a5842e92b7279c3fe48958902093c3bcc0a724722642359c49f12b50dd63598b3115c20dd459b87791d4e005401184f117211de605d8ae11a221acc59883750ef23a9c2a6871524591de675388b510ce22b43bc8b2f109e278c3388b2b26aa0e946048b2d091a34ea3bcc8ad109e22543408671208a429433183f10e321de459589f3165a4364977810d02aa54025c8c1e50a921c642d884671a16457244ac7190fce0b4c8ae46b3966e2b8459880bb1a2222cc359867f1afa3e8a359cb3101762b8468888b30f02225459982730ce63f5c6c486810d621acc93486cf080a0b4c1a8884b06a922564598781115a21b4343937b112a1b3a5c7cfa30d0a39da5c6c3491fc10dd65708375162e2cdc8b088ab206a3ae434083630e3a4f9c9b8914716663f5c7d14ae181762cea1bacb9101762e5438c8b8506b62b845c683750fcd2e3634086870d0a2e347eb8b8e8d7f12542a286be9d0b142c54346bfa866142c35f45618ac22f9a740c0990a9e065a6d6d3591f4535f63428d7c9813427c6048dad0e12115c1964d3b8aaa21e20ccc54f0331344639e91610e3a2e52566c6b10d66031a53fc30f27190e6e1cd907c8a3f1cc4a35851f2941219617d90bc8a3f51149c240bb8a3e42a405d476390b61c542a68d108c771a84374451f817618ec3b183190e4a1c5485d850d0a3e125469d860f1d020c5c4ae47638176219431d8b030a1a433a31dca7f13e62ce456680bb0e2a18ec1f3855111162cbc2a290668c7721943b1863b1d0a1cc4a35830f038a4c346264e85951e2ccc58183490702346ca264c4d9b3e1d9a53fc763149521d643588752a3d298e33892aa90cb2c5c3b18dd284af042c12b803290bf02c482f47638176153438a8a628af715ec06346138a362f322abc85f1321116e2a687151b7d06fe1458a7e817706fc30990bb1cfa02eca9887250542155c388845b272a15760dd85731d39116ea038e7d2a621c9415083ad0cf24c3c0db8df91c0e25dc418801f00a6116a18dc56f063630546264557a80e15740ed930f0aad02ee3098e7d0aa242ec340929301761d8c9e68b311d4e2cbc59b86d1149627cc7d190d710ca19fc6be47638176184c73e90bb2a621c949c8857318aa1b049868ea681774a4c05d81be8c2706fca03861321be3a1439789270666539495d93910b2a37cc2b9838501ce1904a03876304ce1d4474e939486370bec18d4e85a80e3a14754c2fb0b293a16a0393470b290c6e6f98c4d0635184e94994af037e4a4c28980bb0e5e53949c885730af6501c62a80c7185219141a48ced061e528c7d281691aba0cfc8438613050d1c163828e850a6502ee53480bb0e021bec1a883f30ed21d9c61081e1268e03a40488f5b0a5611ba753ca4b159b0d7c5664e9d9aba05a418b93889297005447f489992962262610c94b184114c64a585309853252c61447fd92961ff2587c94b161d2d0e4a58b4291d7252c475488f9296223a2afc94b0abd1d8e4a587629097252c42542439296090a46ac94b11a9256e4a5895a9d1f252c8564265929609922cac94b0b2900364a5800c9cf7252c9ce4e6992964dba02fc94b00bd39964a5954e95e3252c5784e5f92964c82508c94b142139764a58f849cb7252c97a4e579296))) (q (ReplayFast.packedGroup 6 0x3dfe056842e9e3f0d4c76883649a1349641f48d089da3030478f4ecf9aee0d4a579c4bb15e6347a5eeced11d9d18be289862e97ab02c405986c497872f0c5ea8bdc9ef70fb41f290149da30f7c7684a09944a28227b9c4052505306e3418c1a9edf1b3c5fc4f6597421cf25f6c6750be127ae5f689ea9e77191479d42ed85da514279dc513295e3f82764cf3b09d123561ea86268c631ccc46a863095033b245404bed97da0f12325d01f0c963e427b1c1bb09cd3d862b585671be53bce3048e6c9ddf1ccc84586b89aff3bcc1f18eee94f329e40a681471afd3d16736862c939708f44e546b397061acc0194f1ba6d652ac6af4af98b8e285a4f5cf1b07d60fb4801497192e22be427d89ea9e77030c8804f31885e4dac47e4f2d805e0f1278dd00707d240820fec69f03fa2e22529ca5304b63482788d1870b1e410247dd3650c89226647d88989e03152c21b4ed99ea6052c7214acbaa0e2b2a6a7d569236e032c6a74ec987da0fac7b04eaf9e9a0f8c7a840138026199274dc2f31e3d392e725825b04ba3c42725cf4504be3c026c6cf3107c63cb268fc0510789341668f825d1a09347e6e581431c95311682c91d095033d8c1f48f728ff317ac89942ed84ba3dfc5408f9e80d7035412e82ed0ff201aa600cf9507be3e4a5f6c3910c5d192e325902a97d33d8c1ef8f6e97c302c406081ea8f43114c3d04b9383d603041804b25a8ba50a2585c039006e001247dc8fb16152c8606981d6913b22747648eae95972b2c7e04b11821e0eac808947096172f845f64b09810a10c2577c2cb0d812b2e1ef8fca950f42147c348f9a00a388410c489991f22fa237bce5f13ce382a206cc451d120ef42a5867b17263f4c02588992a92026c05980e3081a42822eac86d10fe51bca8985b8895b21b442085d50dee12b22c9c4f50b2529ee62283bd2a9208a444c4199a18245cc0868198935b19dc4d68a45810601fc15649ad8cee1cbc4939391075a3824a5680c6925b0e9449648e78b7a1a3ca2a47e98cfa239a15fd3010b724bc415f87e88a7f0ef429f49918cf604a2496c2170aad008e7d18023125a27ba011c023125a1414581492d932224b401189ad06b625c24d6c9f1004613f44c8892d297526464c8892d0a7a27c24c8c92d0e3a008c2828503135a29ec39e88ab206a2b2c522929315d2253459d8a8713212b2e1ad8aee94f7008c2828b16935b1c7439e88ad10da008c28289ad1d0a0e94a378b30935b252c496c9ad125a2aa24d6c0230a0a3b0c496c023125a542c38e871512e626b47b289fa935b1cf4456887f0b6e39c453d904292e752444fc492d804624b427e8972925b008c49687150cfa07744b549919e363ae24b5c503290924b6011854d0e2a1414a7983748047008c7d144038cf60ee42014023925a008ca408b00925b24b44b58023211125ae4c8896b0cfa1c4c496802303ba2a2c5848b11135a11b4581499195d225ae0118b0b0e8222b443f886d0b6e3dec1e4492d9602008e4968023155124b684d80231b1916362df8a168acb071c535453d86b62772011c71d0e7622cc3c085650b1a14f4011892d05c61b3c3408c01237a491a496c02328c514f629e8023289516362b2853d0e3a1cec459887b00462c94546953515962c84a628b290ad20f9a011c0230e2619f40ee856580463f744a540a7849e347c6c0402380463ab405380230a7a1c7439d88ad10da3a6ca388374814f25ac38e873b115a21b4a3783a51d09008e011858d12d614f438e873b116621ec4c88a97135a54d4233892d20c22d9c33f8099014e15b42b292e29323008c29e8b6a8acb15941f3496b92d62644554cb1313e1264629e896b15521ce41a581ed1d222642554c1ed0e720d2c5248b1d039226463228ed892d714f44b5837500d226424b5c71d0e7622b443f894b12d627ea4c8c71d0e7622b443f894b12d62a5a2c6c53d0b1a27c403483748b1b1c7439d88ad10da426443f896b155114f64c8853d0b19393683b80248a7b393429e8b131b1b2e5c1ae8069149514f638e873b115a210452489f11e762c646c6853d163539360f686750e261ce41a5909b1d223b542898e4d1de9426e54689f100d22c5a5cbc35d146926462c68b97132141d608c81171cbd26462c688958e2629a2444c3d50c811af62898fe08b1b426c756909b132241d489f89fb168216345ad8895053e1af22c6c71d0e7622d443381cf1112163284dc991004642a438e873b115a21b41ae8e9b28e2292a83ac85b12592c4e1ae89c480471c7439d80231159264638e873b115a21b483a8b1f13222c4c58c49918e3a1cec456886d21322c7ca3783a50cf222d44339253149227c458e81c91116164c2a88467004a264283acb1f0e3a1cec456886d213221fc2db9074a1332c7ca14908f951a08745654e679cce55422abc557049d42261ae8a46a10f11b467d457b8afa15ea7fecdd7149525ae4b585b714f63ff2011c87f12d616dc7fe8217074a12ac0115075a8523deea378a7b842e0e942554a6b94d6073c53d4163804e058a432c67710c936fe2a78dbe88ef037423b48038e3e200a047c0cb011d02fe22080be9c63036c83a4b23937238c235fcb230d7d218e2e588629417039c50549b98b863dea25cc499137106360c684b9023d1faea0387ea8bf300bc2fc48518572214262ac0c118a9) (q (ReplayFast.packedGroup 6 0xafe023873906150a260188f6a8387174c8744115822a391a023c0470046070c47f8d57051219ac7d8428984e60c0c04b821b9a5241b20e1c0470046070c10d8ec70e3a1cf4459878111fe3b4c1398d2905121b3c169930710960d52144c8ff0d021a1c7eb8fb08437011c8448b008387011c01181c31a9a070c10d804700461c542a582731a523bc4983835501e6212a10dc289008e086c0e1802304d22e8439e88ad116a219c4278841008e3b1c0118309163a2c6458d912714910a260238023225a070a10dc0470046070c2a382731fea53ca0e1c04711fd045613c906c808f011c33f92ab022903e62369036808f045438a80f90c8e011c95e855d2729045608a81338e7243da08ac04701f22d2c735931d167503e607c867f255603e47d18d4d008e29747358b4b225a2d647b68a0481f303e45318a5681f304cc07c80471f4604545218adf159e2b4c27a8741064622b41d28841109e070c5688b5f02ea154a08ac13315c6011c07c81331f464af43388741115a22cc4368841109e1e041af90771f2e47dc4818a4726aa1c741d281c3149e12345af941b07e22d248e785b51dbe3474451821b05120c3436a8115105e3c1a0e1d4070a8215e4382909f1c3e35442bb80e30e021bec0e280c68267011c7d18d8f257a151c91686fb0e0219c41a98351038a1da43b381bb1c56197c08881e71f7e10bc0e1838481f3011c7d183332579011e0998fc922c222cc09980f9115a21b4a1482170bae177438c8e71008e19fc6be827d116a219c43f884f10821b4c5b08b4722520ea42a08b4709ea2804123888b09521544245848f057e14ca369d161115a03e409985470cfe1d5c4598d7d10da50a410b85d70e72443a2eec0f922c222b44369429042e04cc459867f1afa29642ebc67f04ff0bdc4c489770bae09ac04986811e1a3c5423e842724961c0498781f98a620d4a07cc0f91f4504ce87e9161115640d44598781115a21fc4368719026609fc2db94291f2e1a14498951526e24c4c36680dd036207e422088f684ff03e452b413381f243f48b088ad10da1c647d185b728523c2454e87190d0a09fa07ccba92116448c84d867122c222ac81a87190ba60dd4897854b282e03e409985550ffe43d2099c71522c222b4436813304e6085c69485dd074a4c1c3868707062e23ac36940f9a2c222cc3c08b55169a03e42368b510d9a44c63408fd6a25f458445688410e72394ca57912f28ca42f459f4ba9a116448c84d867105ee4aac5d450b7869208e25d4d161115640d445688410e7252bc89790b717522cbc1d58b3ea25f2cb4a328b3ca117448c84d90ad21fa422a7e3d34d1f8e517a845cf970ba60dd484590bd20ed43f62e990a921f94186830817926b944b62038d26a13719c49558547245a1c04983909aa1eb2d5487a8b60a25329645aa8b4716c2449e27a911b96be446ca0a51239aa21bfc37e88e2a23705b49ae510f8692047c1238c409ca72d544868b4691c70cb499a868111c524361d5890c86130dcc1ae8308857f0fc415f4af18b8e2bc26c4c5f50c8103e68b088b30f0221ec2da80f9264a0f6c729498b9b12262a7b9cd1d13b9300e0178c02935309744d448238b96208a694c5cd1ee5126624c8d2884af12e412b4c1581563052352c50d0d492ab60d58aac914b0b14452510b81b64f82881c0151f2d28961b98a248a3f147ca5149a9887e26a2425c08110950196a8b8064a1fb426c56a50ab87be3332776ceed067d351661093848c373444a3594a10e623d04aac9385061e528c53f826b1aba35ec8558d9f055e1d4430d90c70fed15a62b48d449a9b09cc9868d4ca1f71ce432050f78e5e3f52794d3ed1e524e1285bd34d216e34ea87ad34d16bb1a0477841338b420b4c139916111661e0438c8b610fce04cc3438b5ca1e7191465e509ba2c222b484d91f728ca3a9a877c349070143a61a48f3a98cf0d7c63350db9912096c64e44098812009286ccdf30701435e1a68c24920b03444824fc78d023f1a83ad54d0c1a3c941dd4c258e6230949c244af895e45cc1224f5b915a21fc7498ec71eb63ec237bc70920ea355219ad3852946503c19a43bb87860eec37b50d1a75a4e12734d4a128d629fc73443359f4a0cd2865c5450a1616c2411c31110453ce624a93451ab2092479c50c78ae651aa2afc7310abd42f62368d3a86cf19bc1b34f9b9f362d1a858c4570f4d42be3428e77869239da856cad106be293a855c385210a3c9c703455d8e5e53942ae92baa137426427e91f6a13327741af89c4a1173a9c27f907794a241861af8ad28cb71cbc32d5043880e04b2197c273065d40862b780c6a03f550455350158376031a808c7331cb9401e203832d0cd22f5422b8bb08ddf0dbc70486ee943f287c5e484fd1435400e9d68350921b13e48b9405b816a020c05580b7017251fc02d4487890e031a02dc07f00b62bdc48640a181420cfa7e9d0331f4a13a2794c29722b937a620080c685230b7c148487590ea50a235bc3b913211ad635b86b5018d14fe2db8f291bd1103629f840c84a719bc1298f1115cd3f2e16f87e69f832f841c24fbf822241ba7cfceeb0de1361e1e085f09a4b34946c380049f2b144ca578b14815b3f4c02480ad013610bc0598fbe86db00ec1b64f5d857a0aec7ae466584ca1992607c02b078a303a7c9c4630cd1) (ReplayFast.packedGroup 6 0x1bf437f8671270a09dca51837306320da41b581b103461d644718cf118ee3e9413681e104851b8602a8f41046a394c389863d03e708b456e8c8883371cdc4434055850e4e1413b830f21fe3d04a5180551ca61d449688e2b0d622b340cd8e350709066e4df80e9086901569c28277061e43fc7a094a300aa38ac37080c680ab4e149e386591c8e0a1c13b8f41016602bc9c286c3061e43fca5187570e2a1c4c116805502d2310c2bf81e702222d641c289bf03e501560af934703c226fc074819b02421db402a4c438e2608b438a80af06ca310c6458c8718fe30ec3ad88b898871c4c38a87611cce319c6214e67a7a62dba723c4071c8e1bfc729c2872459391ea5181650e6a0c3c2e38287270a09dc87f85330e1e1d44968938f1c6a0e144df8df7086938d63a88e5b1c0e10d2143c7531aa21d4c33394a31e8238ac3a9830f21fe05a4819801b005e2bc439b82869c573c1477f4e1f808e2b7235bc7390d6d235601588d50d65384e2ff94a3270a530c0af8e1f1c2609e41378014975b1c4c5d64e1f87821834a644e138cf6397ca668e4692e71c446df432f8cfa1704197860c89ef13dc4b94de98e4a54c43b487110cfa37746efc4cd0e8937766c7867d0ece1da42af8aef01620b3c1c282ab239216626d8c0c515dd157e6c78c4c86830d042af4d8fa5f635326c6c66d04e60bdc4618315260d36066c683ed1e5535b68148e0097df08a4113803297730d7c4ee4b0b961601b25dac7030e163bb45f74b1f81a601ca147c6750c720a3a3bec70f0bc634620e3c0d90516480c0e382e684b303ec1ca88ea83ef07dc3be8259297d29ae8478b1e94cf13ac273849d1dc105066d881411c6928965338a2503922ed22b2ca6b039215945dc43b78386008a1d1c3b707aa0e8a699c07f290d34a6a55929d0dd134762a78d12994315043389043200d30969a0870b0259086e2e082731cde086a26fc4df09b20822248c62509222342607c2930459302645688ab109e40d47e34ba98bb64ed2107c20f13ad189621e909287b70f6c31249e9807a01b494d80d31d79278620894bc9397272c4f489e0962b0544699814b1add28366b68b1493d30b8c16e89e893970b7c16e8a0c818b03148e349c79396271a5a6c1f101822d325c8d4db1f692d6600d8f2c969b03941824b49a94e3e1a487ced1121d2c766ef83df1bb92c06124811b13ce2e42571c4570d892b7e1de92f895b73d342258f5493ab091c45c868708c927462cf81ea85c3276c4e882e113a9208e137882295a7503c1a84ad18e260ee41e085e112b52a965e7803304522c8a551c67d04520f0c094420b844e082a539c67d0b8a089c2f8449b8e12245c24d4a638aaa43148604a438a824d924b9c97326b928a63678fb728f927ae2a8909c92e7430c860496b8e2255424b1c11f1c2e40647bb88b91f7211924a0c40715b1246e04d801b00962c8a486c015257923de2e0801290f30e9443c48a3877a2642425c05300650cb62e0832c8def3bf437b48138bda17bc02987fc8ef33bac4a0476387720f044f34705a1be309219ac3350e6a0ce20b8c65d02e2193a369cadb043a2a7235ed54513b912e612484b8897f144486744999e16391a1dfc499097e0efc08c84c48d3f1cc444346938a963dfc78046658cee199413282771bd2198a346c96b12e515de2bd946a88ff03a4063847f060107360e6922a880b204c68a4311810601fc15542158cfe4e447b389271dd63b92105c8230622082c10a434b8032303a053c0c101861b1a006c1c30046011c2a780a7001a0264611829f29e5003602381c3001a2f2c6df400d808e1ce40e180a7001a12042a787630696278c20241fd8b8e07f2202c481249642a4539400d8386008c33880470e72174c0068345045a07743808d8b1d9e0d4462b9187192232c418f8271a59e2a2a006c1c30e72011c01180a70ce2174c1a284050c821a7c3b7800d13c64814138400d924a100434f876f171209e486a9187280e153c08a800d1c8e144c4a08ca100a2065c6bb891b01ca14c2202c73903860d140238023280e04544c586bc822b19c490281150ce20edc2028c2a84e3501c08a4197878a347c34640a78aee262c0e1804704e2399c02381c3004609c405381970ce2174c34985a714c61de2349c0990a9e2eec38a92210da509c60cb81c30e720d2c138850b0e72174c4b142718e72070c1a581970046174c1ba864526b21d04456884105fe3e742e9822d04e23c74349890d154628a2370cacd00151b4e2a784390dc24b2235ac67120de198c9418091184109c63a088ad1082394a136cf930cc5093e2028032832f070c0118671008e1ce42e9834727da3cea053c0990ce2153c0538d81049e4e0c0cb826d04e2384c07e8305287a523c21c469385fe2a94549869316a9123e338854f1dba123a335c3a50645177628994af1971175e2a78671262e30a22bcc6710802115c61541c3838615de38a8dbf008d15762a7867f28264c5c833870109530fcc0e2876918121d9a15fc51313d5070e0e182bf0e72174c1a482391e7510be14488ea8387070c15f8015008d070e39c82bf085e070a247c407128910be33880470e72429492b842f03b607841a482652a7a4362217c54f26da1c04877835305f6057433890a524ae0994a9e8e8e875342ac66b430d8d6a4aea184c3491979)))) (q (q (ReplayFast.packedGroup 6 0x2c40558c91089a11247a68f4f07323cbc29781111baa3b849b590831b8213644c786090bb623aa318c78b0f2e3cfc0678efa883303a479f80e31a7e00dc03b80e71d6e10647a6844d0c623d4c1f28da1111b1e2426fd0791e9108be01b89550bd6137c117827d0119071e03b88690fea46043cb80371e7e203c77d81c7222518c60738eb70c62212e0d281a11eaa210e2688e428c6310647a6844d01d23cfc15c868101c634fc01b807701ce3adc06480af1c9246043c687970c62444c5ec869d0f4e370409d8cfe8c63038c69f80e71d6e03a479f80ab12aa203c2f5805309be00bc31884850c7d137e36c8dd51b8110660748f3f0572038c69f803700ee039c75b80c9016602ac64883912106106426684d509923d54721869d089e069488981d9101e03b4104884a883302cc1c8908301d23cfc15c80e31a7e00dc03b80e71d6e32447a981530832138472184df089220362078f4e89bf06841c880c90156444c0ec880f01da137c425441981ce3adc7a9815301d23cfc15c80e31a7e01dc06480af1eaa161422781a5248210640b5816f0a2a3f4c74b480b9ea23abc1f490511e951e9e75b869d029a44046e044f395ce539a161c8350f9603542c481d705c623c20b8cc4f0ead02662db809926c6119c0b8417b9dd61d0a0b0c5d91fc904c60b08c688217123c00a40c58cfa1c4c3ab8fdd021a307c4a980c51dd23e2c1338f1508fa121417b8427286a16543d340c58e263f740868c1f137203141148bcf021616fc4a990108217043460f8fdd048e459c33e87130eae15042ff84b11372254c55284650d0605ec2f6810b084e23f4a55900d07d2409a085c7030e16091c8b384650d0609f408592ff0bb1042e381870908ca03b41618d6b201a1d2c4db8891214e1e647be91210216040c7438143026208f480f410b821a042c75284d109aa05cc918902d203a0f7c537417b9fba043460f867d0e261d5c4dc80c504522f3c2f2842b02f50b0ea578513205505ee4a98e5d02f60a4c836417ba86a0984394880c818b19f45e78fdd0e2626c49e18de725f22b7c38183a5018a11948b387570bfe202c2e4854108560ab4130826b02f60bdc62682470bb22754a3e82c311022a444218ffd095e13cc54a417b936219f45e792f90e261d5c2108de70b92202c2ff8fdd15be03144a98b23023e4f0c381870b0e1226e4696817b1a520be46f58e790acb3b3c277417b83da459c232824711c61a0c0bd89c3152235fc7fe417b858636c457b40c58cfa379c5e780c51e264be47748fdd15be047c9e187030e161c4c3ab85ff0a8207b46d389c313921fdc1a140c59fba2b7c08f93c30e064be433e8de713622f3c38980c50eae17fc522880b0b921504210842b16460bd41778005189a159444688a71b4e05ec51c8d671479229e8428162911b2b1c55b8a3f13b62b0427b8aba8acb36ec12d8dce818b3f7456f811f27861c2c97c867d1bce26c43898ad30bfe202c45488a7018a369c57789c3111a159434182c291c70f64062880a8acb15944e748a7823e07b42328da7144a2822432c143203d20361238a5b08ca0c848b3480b8eae10ac15747c593ce1f12402c673260e09cc385801289ef072427b47c9802a4c3c0c194f28dc3034c92046a3940e28b45159477145d1a6ea41800d14b51a6627284e70942486a330c7230e3e2e9a294c61105a2500a258ca4b1bae2caa243c38d079a3f8c045410b8e121c2c08544118a82352a204c9fb140a1d9450043a189620f121c1c71b19fa42e21b5c01d24f50cd67ef83e31fa109960a0801482cb49941e88fc50bfa3d2a0a0d4a3270a09dc18790ff1e820dcc02a86c90cda0fdc143826507e2197c19a8383090e102417d8df30a6205940dc836b21521f240a0951b1cce45844578e1d2159050608f822d063210441d08eab02824262208cc8b1d6639046de8757114e107469e436b80aa0e0c9c28277294619b4132865f08120c3c1fb8487066a19847a08287045a1b2411a837315ba0dac1d08e0b023e296c6de436b98fe3c5c3ab837d1af210441b544098dda393c1c243a18c8e0c6420483a0890f43fc9c687731be6121a204c2c5089e46cc3ad869a87430b143238319190e1d5c2948fa51c7e06b41b4880b101a0e8422184111e650e86162830f0d3217d45698dd0870710041324335a70a099402a8277061e43fca51815d08020cd21b5ceab1e463c842c38b62866b3a3c0f080c684cb015418790ff29460cd40ae836b0d4609946f9934686d7015419a866d214a198a19ac30f00aa249456994a3066a1bf4381833f1aa23e9219ad385061e0154336827721fe528c33186a3066a05946f980c7070a039c7038742866b015449294a3061e2b4c7d28dd0850f01543368f4129461c4c2e0932315d20a1c3318ad90dba0e140d9854111e605a2143c055270a197ca518865061e43fc19a81bb00aa4c8c7a083a1270a197c143866d082e10447c58f1b0dda42a408f8411082e528c2948fa5046a0df43e485131f2a0e5c4f943358b821992143c055264617049c2827704f20c3c87f8f4129460e041c182fb0366060c13290d927b2090c204833480ab0a1c6838055050e3d0411a863d045a0dac644922c86d73d04116823500aa18f4143922d0dc20c3c02a8ad306321bec6638c9d067e0b041b58805229e436ca88436b998e) (q (ReplayFast.packedGroup 6 0x1a2c6f88839106a186442b8697017d1a2e0078f510882038c064868b1c52186607191350fdd05960b28eb6845f01dc0078f5101c6032415c822f08ed008626f8f4d1eaa038c0078f5101c2037c79f8eb700423d3c03e86191eb20ae4365910a8c333d3c1c780df1d6e038479f800f1ea23d5407186810d8218647a546c1888200f43128e61107220dc4bd825f102e20b415983b110ea3c1a30ccf4f00fa037c75b81a501c23cfc0078f5101c602cc05886191e7a0acc711910b0bea1b245ea86c1044a02ea30cc04d1e9e03840078f51016218641b682992606236c2f58ad886db203c1b68efa8c330e3c0078f510882038c6f6402180421e4c41e86188043003c7a8844101c6032401084708c33038c0078f5108821862010c0df1d6e003c7a8844101c620e441a9135111a2f7c010488d81c23cfc1598f3d05723d6400789531ea1137e0078f511eaa110426f88f11e9e223469f80e11e7e0ae4159880b1eb23cf441c878d12a7024c20d88c11e96203c09a488d9eaa003c7a88441111a1e7c41e880a911b3d5426f800f1ea211044a98f3f01ca22324a9c0e3101620e43c6898705aa2242446c00f1ea2110407180c924aa3adc01b80e3111923c60078f510882038c4058839106e1e3440b882d11e23cfc07080e51a7e3adc01b888d931a368444648f185720acc478491992aa261a478cf571eb2038c0078f510f723d2c01e8135071a3c1c1d8825f10e9137e0078f511eaa110414d8d3f01be202c75b800f1ea2038c06484df02a6223634e884b89aa3d4a405c0e3001e3d4430cc0c908e1137e41c88350f1a0084000806c853701dc0078f5105363d5220cc077001e3d4414dc44101c60324238822f906a083e0338f4882cb069403b800f1ea2110407180c910d248ba071c00f1ea2038c1f68f52826f083c7a740e39eae038c00780b3026e183c405413781c6003c7a880c90166324409b8f5502ca3d2c82883910bea3bcc26a8e43035e08bc79f80e101ca34fc75b869d0b0e10646e08051053510660bb91070fa90a6e0558e3a845f02ac1178d3f009a38ea117c00f1ea23d643658f55019201dc4528f4882cb003c1f48f50826f1334071ceaf001f032464880e901c6039c79f8d3f1d6e01dc01b81651eb21064007813700da2a9c77d8619101a255457d84df1e9a514c117829b0f2e3cf420782b31e9e11148c044df82ca3d640748f3f01c634fc20c800f154e255436d8037019201b44068afb01ce3adc30c81371df602cc0588c911096183c4668f5509aa134c9b586c10c860e241ce8e431e9e191c286844717520fe46e08dfd105d003e0b28f5901ce3adc0718d3f01d23cfc06480b301621e243c588110f2e003c4468dc111e23d5426f8f570db6183c466936b0d820e247a78647088e0fe226fc07715b6137a478c0371096514c0288f57019e023477d827d050617ac46d8f3c909720342668f52901b0fac1f28f4b0fa73d5c3dc8f4c8c3306940d0884b1eaa390c7a983e509ad003e0738eb7001e068c7a444d789c23d32007c78f0fa210640738eb701c634fc0748f3f0192003c6e08177101908861bc8f48841f05ac0b78e9701fa2462007c0e91e7e038c69f81651eb210643c58797001e071e6c280cf04fa0a0c77d80bd91823cf2007cf4f29de3d340b28f591922003c01780ff02024fea007c00f1ea61e3c3e8878b0f2e10640b28f5901ce3adc0718d3f01d23cfc05781c7017a160446c8e451d2e05ac9598168838f25543dc86db1e96071c59b40bd81ce3d4c75b820f155e13842c28f54801f039c75b884b09ae003c7a780bd05b9003e0748f3f01c634fc0738eb702ca3d6420c884b111a370426b84d51c861e2c3e987890f6600dc05980ab19220e649b588cd2106132430c8965025e03fc00788eb1df60a2c11040bd81ce3adc06480e91e7e1e2405e88a9856e3d22446c78b0f2e0a346ff44d79e9a1e3c3e887890f6610640738eb701d23cfc06484d7088a2b6c7a784d11c86235c0978e9701da37640b5880da3de3d2226bc78910364994839880d1e9510660b28f5901c634fc01b807701ce3adc0748f3f1922054c34e814d1ea6370407d84d509a2132c26b8f4d15b63d540d288a9111a1062454c0e71d6e054c7a9869d029a3704453c4d501f618c667f9452883303a406480ab00de255440786db11d62cdc1c482d9282105960718d3f006e039c0648419114e3d4c0b28f551152514c318806d11c7134434e463191523d3422681651eaa03a479f82b901c634fc03b80e71d6e03243c4863110d2067c74b48a9914e3d4c0b282dd899a3d520e3c2df24b505964538f53083203a479f82b90d02038c69f803700ee039c75b80c9089e0694724918110d244d43c687970f960594a2988a92226071c6e081771bfe0b740e841c781ce3adc0d280e31a7e01dc22780c901d23cfc15c88a71ea610647a58e490f1a1a0489a816528a622a40e380ab1922013c26a8e430992134c0ec820901da00cc965827d21c922a607384d50d3905964c6869d09aa05947a648a788323d2c0748f3f0572038c69f803700ee039c75b80c907d636843c488a71eaa113c0d28868914f03240718d3f01ce3adc20c8f4b006e0fac6d0878b0f2e18c474b816f011518c63c480e91e7e038c69f807701ce3adc26f80e901c634fc0738eb70c621e2c3cb80b3015e) (ReplayFast.packedGroup 6 0x4dc057816b02de095a046c00f1ea200047aa80211d6e161c22080e3019200fc0bb837b011500860008f55016602bc0588e0701ca34fc79f81a11b8202f43e1808d00423a5c0d5817301e2055a046c0bd0f3202bc05880b31c0e34fc01b80c9011902f60d08dc1015e02c40598e071a7e00047aa80e3226a1e344c6814302a2390c7a984d51e9a02fc83980bc834302bc05880b31c0e34fc01b80e5026e00047aa80030e0e1c34071800f1ea202ac64880ff06b23a5c0d581a103b2081c4758389045e2594118822b0ba617ac13e8f4b256246641d8422f815e02c40598e071a7e01dc01b80e51e7e003c7a880011eaa110407188a91a9d076605780b10166381c69f803701ca3cfc07180c9101e3bec4c3828b0f161e5c04641a181ca3cfc05780b10166381c69f80e3001e3d440278051101e3bec7a58987051645dc95841378002000c38694b3001e3d440008f550882000c0578f49069e0c3c0d88f3d026e34fc07080df1e7e3adc50a858706f21f443d38b20826f000c7a4834f144e00047aa800f1ea204dc79f80e51d6e161c14d413780060d3c79e8f49144e00047aa81b10506003c7a880011eaa110406480370f6d041e0d784d51c8502f605e8f4e8043000c38587070e1a324414181368003000c0078f5100423d2c000929b0f121e3c3c9881b0f6620443e8883d139a3d3426684e11ea6390c46b8f491d2e52640d681071b82068475b83590a2a14bc4688f4e83431624722862502d637647a7400180423d2c0078f5103423d3421f81d909a23d4c0958f49000234fa0ecc0211e96003c7a881a11e9a273440e8797007a0e2c1cf80b3015e02c434e8e0707b634fa0d0c4cd09c23b62010c00f1ea20084221843f0fa63d6209bd5471e79008600180b3016202ac7a480011a7e008475b8e2d1e7e0adc09b81a9035a3a5c721830f1aed04de01b8f3f00ee000c07180c9236e25544078207273d00867a481a3000234fc03b800301c6003c7a880c9006e04dc7a9858902a636843c4878f10d21f4451388d9069e3a5a000c0e3001e3d4406480e101be3cfc75b8379034604dc7a98909004200041614137899a0f447a640218b12054c8e68da08007003c7a881371a7e0d947a58003087a0e6a001c1371a7e08bc7a980df1d6e003c7a8858901c6032400192551b41000e1b28f4b026e34fc06f8eb70042003c7a880ab1922000c01c803b1b823bec0ec8f5903423d3488a8e4309c6136c12c41a186ca3d2c09b8d3f01be3adc070822f1ea6008407180c909c21ee4721896503421e920ecc003000e00041178f53026e34fc06f8eb702a6003c7a8858901c23cfc01080e3057211dc0ec88391c8644d427083cb1e990b0e0a981a320f20b0a1b2c22f1ea604dc69f80df1d6e054c0078f510b12038479f80e313d21e3c3c987d1107a202c0528221164104de1178f530042003c7a883651e9604dc76c812b09ad04de1b28f4b015602cc01080b1026e3adc7168f3f045e3d4c071800f1ea226346c287890f2609f41458283102220f477d8f3d23864c0c7ac86470cbe3c1c7a74365815602cc01080b1026e3adc7168f3f01c60d946c2827d05160a0c77d8f3d00a6236c2f58f5686ff10f47a74365815602cc01080b1026e3adc716822f1ea6003c7a88c911db205446e080fb09c6138426d839511d60e847a642d599221d5a09bc037045e3d4c01080e3001e3d442c48da10f161e4c3cb883d01c6003c7a880c9015e375404584711b8210f409b428d89c2390a12bc3651d2d08be16a8d3f001e3d441178f4d0042038c05980af016202ac648837f1d6e16747168f5707420a347a582570bd63d3c05d857f0a2a2f32146c0ab016602c475b8e2d1e7e003c7a880e3051a261c1ed84190f310f6e05580b3016238b479f800f1ea2032444882df07b620e420cd13513990a363c58797051a22421d0cf3f1df60db48bb80ce84af0e4c2ce80530bd63ecc36c80bb07421dcc26884cf04ad0dfe00783d11ea10b561178f4d0042038c0078f510192038406f88e305aa3d2c026837f06da01b401c8f571b8212ec04987f886ff0dfc3c443d189a24454721437f845e037c75b80e11e7e003c7a88f4d087e038c1bf8f488737106c7a7437f86f241e41bf898085ab3d3407180c9007a01b43c4800f1ea2206c4e6422f899a00860078f51016632447aa80210b063d4c05f8f4d1eae134c264839a817f3d5405f8f4f015e02c4059800f1ea2161c75b8e071a7e01dc0728f3f0882038c117827d05160a0c77d8f3d11824c0c7ac864705721b2c4288e270ab248ec41d422f815e02c4059800f1ea2161c75b8e071a7e039479f844101c6032444887990f3e44d43c6883d12320db423986c9139a0f447a585f50bd618fa05fc00f1ea2161c75b80e51e7e02bc05880b31c0e34fc22080e3071e02fc44891f90f3102fe0078f5101c60324058827d05160a0c77d8f3d2606191c1fc882f10221e3441a898705be11ca010c00f1ea23d5422080e309be3d340108d3f045e3adc0728f3f006e02f47a78419120a0b5473040bd806e039479f80bf001e3d4422080e3019211c47308837101e1e5c448827d050602f2117c00f1ea2110407180c91c5200dc0e080e3001e3d4489a878d131a368434e814d1ea6370407d89cd02cb33fc7a540bf9eb208bc79f80e51d6e038c0078f5102ca))) (q (q (ReplayFast.packedGroup 6 0xc75b8c91011a02d46e090eb0cfe038c024c0492311038e76c8feb21d601240c5920b242902d60a181511096390a046c02100bb324407b4021992200847a580e31c8601740618ed90286370425d808d0722347c84183d90b7e176c67f408d80423d2c0718ed91c86050c6e084bb0296000c75b805d03663a5c07a8f49036e3d5404680b5001e06740618d3f01a201dc2338f4d1d5e184c7a783931eae347c2f093f727f2191c73f8f3d0cbe3d649188fd9058a1d6c5f1914b17a62f242fd85f7063a146437c405d81c63b640108f4b011a038c7218d3f00063adc00081431b82014407981e903e234ac0b5859d1d2e3d5407a805d1e9e0e4c71c40f380423d2c0718e430286370425d805101e64cdc09240f3811a000c75b80e31c86324400081431b823d240d68d3f01a207ac0b5817f270e3a5c07a80f31eaa110402e8e591e9e3cf432c8297002903ce0688077000213347a6843f1cb23cf46108f59058a44649de40e38336000c75b81b51aee550c09f40c9803638e2055c03700a2119c1c983911e9e3d3475795272119023e02887c4811b00847a58d3f006e02ac0b5808d1ea60fb40a88dc1017a023c7ab40bd8bf20e447a7949f1e99023e0018eb7015600847a5808d1ea605446e08ed9244a1cdc07d83ed1a7e03440b58d3f006e324405e8d1f096a022c3cc878d130e203c697842e811b119c0468e43011e1354757408f815605ac69f80371e7e023c77d880f240645dc8ba408f815605ac69f80211e9600dc79f80d100a6038c48c878b0f2e023c064808881c7014c2f5822d1cea5162046c0ab02d600847a580031d6e050c6e0817f1d2e069c0468f5681933cf413e9182811b12ec69f803708ce038c7a68eaf019210fc364808c81c73cfc03b87b915623d6477d880f1a6d032669f84671e9a3abc05e86d90c7e0e4c2fa84791e9d02f679f8d3f0bd6179c77d880f055e06fa055c0211e963cfc69f846701561b2c7ac8f570f723d3475780bd0192390c0a18dc115e617ac1d040c980063adc00081b503d602fc6e0850b096102fe07d8cfe815700847a580ab017b3d4c76c8151264e3702055cf57000200847a580031d6e32440558069101e2cdc2f58af31b82050c72181b503d6168ca79822c8157000c75b8001241a3d542208f5700423d2c79f8d3f01a201dc23380ab1d5e1ee47ac82b9017a16040838db2817b07ac0f6819d06e628da055c03701a24ebc8ba408d81a23814045402187d234fc010940700063adc00780d100ee32447a4808d04fa4ac43cf8797107a424c23985810d922d3405591d9033a06d48c08e431db2289c0a182971b8206343ab40ab80063adc13e92b10f2a3d240078c9103b635ec0558a27058a0a5c7ac8757270e305c22e81831b823d547a78d971d2d02ae7a480d100ee21a40d681a91c863a5c0818d77061e1dc2046c0031d6e3d2400780d100ee0004046816b16a61e543cf883d08e61b2418082b1058e21a40d681a91c863a5c9c28d76811b000c75b8f49001e034403b800122de023441b8835107a20b43cb8b53015602f418082b1058e0b2c43480671e7a3d640d681a91eaa24747218e9720923d3a05ec1df001e034403b8c911be602f47ac82c510d2019c0d681a91eaa390c74b85631f4902f660b80f30b463ef2055c0031d6e32447a4807723b2511c0ce81b51e0a3a5c3d58ed902e60b146e08f59031a03ca046d09308e616043648b92804334fc79f808d102e3cfc69f808d074a119c5848020811b1e6441788391122033c4ec827d05063bec7ac8f3d040a2304167827b1e9e191c78340219e7e010c1d28077226a1e344c38919101e00846e0804f011a27347a680ab09ba1354a5840ab9922390c76c80ab10a23d644668389093e134c1d885d3085d02ae0d782dc811b370401780fb01fa390c74b81a710a23d6446689cd1e9900860a881431ea6390c4e684d51e99003e22184411eb2305c7aa400380060d4c0e08003029a370434e80fb03721dc2001c30f000634fc0e081531ea6238c7aa81a5029a370434e80fb01a61e9c6bb84d501823a5c7a68adb02de18c40b28e971e9200dc03b8f550002121c9328f4f103a44d43cb93b72272022479e82b7058a09f479f8f59217e0c02001c1c102a63d4c4718f55034a05346e0869d01f6034c02480bf03723a5c26a909115b63d3403c8f4901860304024807f0e161c340008c9102d60644007821100660e2400183cb226a44e415b82c51e7e3d6414a80f324ea09ec6cd933729ca197c28983a30d89003e7a68f3d1cb24edc00891350796000e757842528a5000605580af00061c1c0108eb7011a34fc05e816b000205343d38dc100922c02000c08d1a7e038479f80011eaa008475b800f1ea2038c06481a1026e3cf20d0c1a50b0e110403d82b3142a2f4488587d10f1a075c1718b1e826f023469f80e11e7e00047aa80211d6e06940078f510b0e1104001870b0e0e1c340648c912a8e3a5c7a4807906f2441205ec08d1a7e038479f80011eaa008475b81a5001e3d4422080e3019202f43e787d10f1a285479e8f57026e27a4960806d1e963bec01a85eb0532236a09bc003004202bc05fc30f0f4d02f60468d3f01c23cfc0008f5500423adc0078f51044238c2046c0011eaa008475b800f1ea2161c22080e3019211c441b8797277a02346e080211d6e) (ReplayFast.packedGroup 6 0x108c04590570f363d543e89054824b15242d8946d099a3aba071c03700863d2c0b58021000605fc74b81251c862e6407180a3026f3d441f6884b1d5d038e06585810006167c2d3840f1eaa3d4c7a780e3155a146c7a682b111de114c0f14125824a00dc06587950115041e7ac82b91e7d010e0658021026e3d4c0a88e43008605ac2c080031bf63d442d3810682a304dc7a9802102d6160400184d11eaa37ec7a885a71d6e06940e987cf0f1a229c4c6413782d6010c00183eb014504963df93b0820f3adc3e6861481472634065928a811f0ac40634071800601c44c689651392450469f406581b6000c01b928c809b4b6446b4049939210b40324021800600040248f4b011e04dc75b80211ea24a6c3c4881b0f6627347a684d51c86235c74b817f1cc5008601081371d6e01247a58001007a04940018c91020e3d340518789103641cc02640a38006028a083c453091253a44eb86370c721b9c407828925390086010812500923d2c1f49453020e3d5c7a886371f9a4a7209bc1370042047a09bc12500923d2c001816b026e3d440a88dfb1a7d05461f4816b030a064474b902500f2067c59b80db0006000401e929b1f5a1e243c783730fa2074c235886905620b6c1828f3e826f0704092800101a6054474b8159032204dc3c48811204a418c24484151eaa114c7a78bff1e9904de0248f4b007a000c648813700d905660a880491e9600f40b58125000634fca10808b0f321e344c68f5728a6041c31b936b0a9e10da0a8c0491e9600f40b580031922061c0c28d3f01161e643c6898d026f3d5c9258106824b023c0108512820f01247a5800107d2514c8278f50820719147ab408f9ea600843a794ae80930124010876c809301247a6800301f603f47218e9711ae41fc0478f530f1e000c1f28e51131a3d4405ec4251a7d023e0108b590a26324439485db0bc23d5a024c051004232448f3808f1d2e01247f780ed01fe03ec72180bd0b7e2e0a05ec1a70722000c9b58af51e9e3d5446b851b02b502aea288a18811f008402891e70cf6020407e8e5f08160126010805123ce19ec64890448043000c0108f5102063d4c1f68a1300923d340558391096a00847a881031ea6023c72183ed0006000464885890b063adc7aa845f036e2bd484180bd1d2e235c83f878f131a34fc0c581ea817b014404080fd1c6d02ae0108f5102063d4c0478e4307da128c0018f4b1d2a4a6c3c487b3015616240a840ab80064a6c3c788150a0d023e0818f5300423d441f681031ea600847a880491e9a13847aa8583024901260818f5300423d44251800300020f8405581370b12160c75b8f55036e01249128d3f11d207ac083803702d63d2c05e808e815702ac0108f511c86000c728911520fe054675b88d706b23a5a055c1031ea600847a883e1087e0f1c0018001284602ac72184e70aea15c406382b101ae207c0d68f488157040c74a805128463d4c0108f51026e162475b8049244a34fc05587c4826f040c7a980211ea20f84092c0031425041e4e680430809040e0108f5109763d2c1f484a30006284c01e929b0f121e2c3d988011a2a0ebc1da8f4d0022174c05d84cd143613547aa8559025e390a07bcefb00063d5c3738f3f101e03ce145901e81c70f9404e40b591ae3a5a010c0211b32108c955409da9de2632010c54b0946000c25d8f4b007a02740108f4d28a6345440c8793014726340368d3f01aa4ab479f402188a6008204ecf4b0002324475b809d28a63d5c2298fc2813b034c01e800300da1e243c587b3100234541d78f4d002213544508e42804342a47c3400380063adc0108ed91ea605446e0819b244901364f08f4e8043000c75b800100423d442d3804d03d632440da8e43028637040c69273183901360018eb700423d442d3804d1a7e00dc065800102d60274244843b08a611442a78f4d1e9e022c1c7879510220fe47ab8647002a3f7447d409d82d6013469f8037019601dc0108f5100063adc3648f5712521b9c7ac8f3f0572027404487950f3a1fec17583732292282c0ce8cb31ea9027613e828b1a3a3bea046c11f0236040425e404d80423d4421480031d6e01340c782d4809b00847a880031d6e000402681eb0b4e3d4c76c815100923702026c0211ea210947a580031d6e06740d981b7036a3a5c7aa8f491c8601e40a18dc1255a3cfc20a80d5056e3d3c1c684470f460f32010c04d01c6000c75b80011b6a038c01080031d6e06d407b8e4303da050c1c092ad1b810136071808d1e9a10fc010846700063adc00080f30b0203dc0f480b51d5e0274026800101c6000c75b80f301ee07a405a809d01460dcc6488021011a3d3413e8757054a0a8c79f880f24120db207bc0031d6e06d472180e31db2050c6e0850b023d02d6079858101c602347a6843f0042119c0018eb71d5e035c05a804da00201342388f4b10720e2c67b40b59922008406b8373011a3d3421f82a50eae3bec14e82a3016903ce0018eb70002038c0f581b51c86008464881431b82419c87540e3811a3d3421f802108ce000c75b816b031606040c78dc11d2e03c475780d7028605447218f53036a03cc0718f4b071613447aa8f49079601e440e91350f8244e4930815905623d6428d8e0708ba3d3a079c1ab09a23d52071cc91248902d679f880f23363cf2046c02108ce)) (q (ReplayFast.packedGroup 6 0xf474b804900223d3c069800f088e069403e9181105a25fa024c1b90087020400082b1018e115c7ac82c51e9100f606980071b8200e401b80111e9e003c22381a500fa000c28d8beb130a44443df879b01521f2c15881d106e60b5c79f91a5212e012413e80891a7d00de0038dc102ee02f2007c0111e9e001c6e08f5500863d4c007844508923d347ac8037007236843c487b309c21f547214037901a3d4a007c0431ea6003c7ac880d001e3d647a481a300863d4c7aa80111e9e01f40038dc1000200e40698da100ca1e2c3c78a270f2e1f44610803d006e06ec69f85891d2e3d440b683cf084a3d2a01ec1a3000e37040018177009a37fc01e81d104fa3cfc1b98056801f3d240d180431ea600447a7807d000e3704162800f1a7e00fc0668065000e37040078d3f019a3d2416281a300863d4c7aa80111e9e01f41f291391e9a0514146400f801e3d2c0218f53010e0fb42128f50810f3d2416281a300863d4c0088f4f00fa001c6e0803901a601968768da0801f3d2416281a300863d4c0088f4f00fa0fac06990ed001d010e7aa84cd0086019475740739bde41e43fa406580863d5426694531eaa11542cd800109121084648924b1ead010e0218f54809b001c6e0817701a1010e2668f4d00223d3c0038dc109a241cc0438e428023010c008807305b900460268d3f00ca3adc0038dc102ee00447a580450006028a039c0651d6e013469f80071b8205dc068804301b21ed43cb8072810f42043ea406580ca021c03b8043000e37040018001019602d40b98e97014a11641cc84cd09aa14c47aa8e43056203bc0d7911f089e3d644668f56814b00447a58043000e37040018f4d28a62c2c3c4881b0f6649940528adb070e210a05ac0cb000e37040088f4b008a000c05a80a3a8a6028a05ac0071b8200447a5804501c6010a008c0430836004469f40438086019669f804d883e107416a40439ea6001c6e08003010e013475b8177024603447aa80431d2e103c7a584a500ca390c0778d7480cb14bc05a4043809a3adc0038dc102ee034403287af008501360018f53009a3d341f2898d0f1e20543c588010f12206c0038dc1024a103c7a584a5071652dc4bc8509076611341c1404d87e2040c7aa81b70002090c7a980850732013474b852f1e5e03b4068816b02d2006c13b8e5681db3cbc0db80850b3e0c343b9404d8196001c6e08173079e03b40268f4a824b001c6e0817d01a1048e0038dc1007e3d4c00180cd034a05dc2c2925e8207032c7a78f5302063d442c183ed0882000c0038dc100724954036410399222782080c0071b8200e4001845108a63d3c7a683e501fb53bc03640d181a2000c0038dc1007e3d447a983ed014503467a880d1000e370401f8003277a028c3cc8eaf2242133406c8f5481db001c6e0803f0006028a071c4cd1eaa036492487b481b3001c6e0800309aa54b47214011800e37040018011009a133426a8f551c8606bc1c3907f0f1e2632008c0d901a2038c7a6843f000e370401f80031ca201b4888878910360f2c00880ed1c8613447aa80fd1d2e06ac0b9815681fb3d3407180d10006001c6e0803f00da1e240768e43037213447aa8077010a000407e845d018e0ac410740fd8006001c6e0803f01a201b43c480771eb23d24162806681db000c728907f000e3704a4c8f4881c7119c757404d81c63d540268459081e106c7a88d3f01a2110404581371c85022e03b80071b82000c00080ef035e447c1c382b10f6a14c43cb8dd51d6d01360038dc10072000c74b840f08363d4409b8d3f01a2390c0b9804d0115038e2668f5307da03662078f50816b11bc7d24043800e37040b680f100063d4c91f804280e7001c6e084151baa34fa032c0071b821f0c9114043881e3d2a01ec0d923dd00de0038dc1000606f40db81bb1c863adc74b816d0c29008694d91a90c49001e003803700423a1408f400f807a3682003c0071e9a01947a983e5001e3d4401b84251a7e0144001898d0f121e3c3d988150086128c09180fb01fa02d4721404380ca3d4c01085810006141a007c0071e9a01947a9800307c2010c41c878d001e3d3c20d898d1a7d010e0038f4d00ca3d4c1f0843f0042160406b8470801f01947a983e123f1001e0718065006e00840038f5128863fbc25a84812732040a003c0071a7e038c00180651ea60fb44c68793107a1e3c3e8878b0f2e032c01b80210b0211c42208443087a3d547ac8f4f1bb202140e38e971e7e23640078eb6800f01947a9803700060004963842508363d447a7843d01ae0fb40218839106e1e3441692c100da01cc77d800722820a641fc89650f720bb2071c00301da03ec07e8e431d2e069c0718d3f025e1ef441e8043884a3d440328f530042160406b83ed0085038e1c880fb1c8603f474b81a7020203fc07680651ea6000c648812f20fe1e3c4c683ed1ea23d5c229907c80cb0084285811f006f00842c0800302d600dc69f818b030a3adc74b819f00ca3d2c0718f5101b6074c3e7878d2535038e0328f4b006e34fc0c58eb7030a3a5c0cf802102d616040018c91007a034c0e987cf0f1a01b41f582411ea5019601b8d3f0042324421681dc8087106c1bf8470806f00840b580e31d6e00dc7a8812500c900de0718eb700863d2c0108c91006e3d4c2119220806f05ac01b80cb1922) (ReplayFast.packedGroup 6 0x31a051c10f1609022605a8b55014602245a392fb14b202f45c08719019502f606880a3017a363c7d140d181464bec7cb40bd817a2d8405a8b5501122d1c81886470e8222b44208b5f116a219c42780a322063f7452c912902ea154c5c040cb9eda280205ec5ff014502d62a09329014502ae2a0921c81472dac0518b61166e02245a384f907561d04456886d108251c46d68f9a814702245a38b6b01460eac59b40a5891a3022051c089168e13d41918b6a813f39c47d1409d8b6e4f52047c141038502260478b6b08b60222047d2fb0113152c38a90671f2d021e8c1904080e3008450040658d0a047202ecfa313f60084502868f0e3e01740458a030426351c98e855107e225b44fa405d93f63e8c2de8021140a1a3c38f867713ee0174038806510ee22b43009161078e280c3748f7b066a1d241f1902280e30084502848113f21554a9c821313ea0ba4501405d93ee17d40108a0511c2029c02e86df09021b6c77589f922b20b442aa8b9080bb00842fa89ff014e3e8c4fd80870b7a2814347871f0cee019443b88ad0ed618048b08237078e280c388805d0dba0b2c79882811c7a10d202ec71113f619dc37894f3045a1af440787491b01008633b805d00421cc41508fa300e227cc04486f10c7227ec045d025010f152c2a0854713ea27dca9c89f880e30084a5086a713fa1a04501871b00421cc41508fa30b7a280c038873d116621ec3018237069a1a7a038c02111c251aca50831b004201744f989f9106627f4a3585511ece23842bb9347138a3e641af81c1261e2772010c05d010e43bc0438a03001a27ec86f89fd13de01c41a380230d421dbc78d8f1113a608f4010408780ba19dc04386f1011312144708594810f27bc33b90df13fa1c8c4f9863913a627ec11e85b521761a0436d86a10c063e8c43b806590da1754a38854b13e9017603286dd217601744f790df13a6346c1a489fd00db08f4000406580ba0194038806d140501c633b800d004627ec31d8d71081e24aa036c36100cb2384754405d91c2017417d8e6880bb27c45898e8b0a79015e31c94e8809b36fc5894049a52627cc4fc86d1009227ec21990df0d0228042368ebf29c6227a024c9f50e4a23e450086a7217501168f28650808736e412d8dcc807b12340cc40378b7e089c4798813064e2fba008c5430261003e007822d0c8a0d3478e400fa89629ac00782e328c5003e17f8645069a3e72004d2990601001e38d866080073dd481385fd20250006010800f1d6e00447a7807d000e3704001800100123d2c01b8f55088e010c1f583e91eae3d4c7a884d508a6169c721848901de06bc01e86e7223e035479f4043806e3d540048f4b000e370401c8021001e3adc00180011922010c06c907f0f1e4a6c576898d1ea2035469f84530b4e3cfc214848923921b9c038404380123d2c0038dc100063d4c9a484a5141d00de0048f4b0042001c6e08003099a13647a984c1094a53da004c0371ea2035c0088f4f00423d5c3dc8f5908920e440038dc10072003c75b80030002010c7a983ed00da1e4c41e89d908e23cfc2c18f55036e117c57a8e2f001202aa021cf5101ae00447a7802100fa133426a8f551c8603640d7912124c23d2201bcc91000200842128d3f08a63d5c0078eb7000e108c01b8e4309aa4d3c55880f720b2122201bc021084a34fc22980111e9e3d5c3dc8f59089200dc0218f54806f032c0038dc10072000c0d7808b070e3a5c3da81732491008601b8c91004253f4a294021806e00840088f4f1e9a003c75b80031922027469f8429239100de7578f5101ae00447a78f4d20e620943c980071b82000c57640219e9a00447a780071b82000c0108f511d5e00e406b80fc804300840078eb7006e169c2cf85a51eaa01140088f4f000e37046bb934525663a5c28d8244808b003c75b80370b3e169c4414037801e3adc01081b5000207aa010ce431e9a00447a780071b82000c01c8037004241ca01bc037000e370401c8e4301de00447a78f4d071e11140078eb700fa000c75783e51ea63d5c4948f5900863d540d78597249a1ed43de81f5105a20941fc83d30c8e5144348911f01aa032c79f8d3f052a4eb2021c00f1d6e32448849064806f001c6e08e4300223d3c7a6844500063d2ca29804524ca0086410882520fe1e4c6808386801f00dc0268d3f001e01747a5400f806e003c7a8858700223d3c0018020806f001c6e080431a7e37543cb8036808732442149200806f00dc0088f4f001e111c0d2807d01a6460201bc09f000e370401b8f4b008a00447a780030086390c02484d51e9a514c07e40499e96003c0038dc100063d4c2c284a507d6284c4628a0e8087001c6e087d520fe1e3c89087cf013e0ac40038dc1006e3d2c022800f034a000c000806d17b2514c7ab8453007a12242c081d706e60b5c8d28f3e807b1b9c36d8106806f003c0d280071b82000c01b803d1c8603bc3ea87b5224241fc87c87cf0f1e010c158809f029218540e88f530b020dcc01c8bd902260b5c2518f3f0a264694a744043801e00f472180071b8203bc0088f4f088e069403e8003135500f601b80111e9e003c22381a500fa000c648803d1d2e02040dc80571ea6012428a8fa500861b842c08a6880af034c0088f4f001e111c0d2807d000600042c28101011e1b82024c4d51e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x8401b80ef0da22b945014021806e008402489f3006e4bec4e2871313ea01c45018741115a22d4420886700ba27dc860835f13ba419c2a389f908da05e42c94021a5f62714389802100bb150402e402193fa00dc04f8a0321a622b4420804d25f627144fa802113ee12bc86083a506be2774321892b0189027e01b8725009a4bec38980212a62377484c405da0ce2ee2026c04513f64bec5544045813e00de022805d0e2a281407e89f9020227ec05080370e4227bc25f804c81433a1438a93e4806f017407e89f9020228144fd80371402274c05a84671126154440189fd0d7e248ca1980a11f462be42e386b52121028602e80fd13f2040450289fb006e280405a846711261544050410196e2017207ec05d0a1a00dc5008a05041a27cc4fd846d016902868a18fc900b1022e3f287e108ce27aa02ec05d0da2022c2ff89fa8117011402e86d10a8e1c444e9808b1e323e8a045ca05006e280445b906713b9017602289f5140a00dc500805d13f627cc04589f90a8e3c644e98fa3116e4d944ee408b806e2804502900504321a0434285510aaa3e8c67c89f680bb27cc022805d0436366c84c405d8cf601147d08a05006e28047d186850cf6011438889f5138a01744fc846d06ba27c411a875713de150439089f714c605e4198405d8cf63b6a022ca03008a27ec389867b207601144fd8037140203bc4f98a050e3227e423687ff00ca15442aa8fa30c5627da01bca05014227d433b80fd13f612dc4fc805d13e600dc50181070e321cfc2e080a513ee022c196403781fa27ec25b89f50c7200dca7482cd0b8224ac4d889b900ba12dc4fc871311c204041138ee912b60d0a080c92b074a2b644a083f1174a27da07ec045140627cc07e8103006d03f60228a030e22174c2a3850f01f9028617480a1140503f685a89fd0202274a050c0451dee27ea045c681140603f424e808b1f461e1c2a893348117280c02289fb096e191c08340379f46008450280371f46028404589fa81433e8c050811313ed02864fc86d113e6155433b808b13f618e47c589b913fa34a47c688c911f900de394808b13f618e43a6919513ea1c4c0108a0500ba27e433b88e1074a04444fb855522e620fc420903510c23e342c589fd08ce16fc8058d5326be1a043ae872113de1eec4798763006e2d9403080a08223022c08989fa820f27e47d1808b13f6041c4fa8021140a0174501851315d21c6439f88ad116622ac420887b206a04441d284af0227150499141118e323e2c4fe89d30b7a1a3c3b58f8d047a18049a6855113de0f1c8c689f6820f00845028fa3077a2dc47c58a0315d227f44e2868f04260d7c2aa89dd1d3227da045c0451406022c4f94103808a280c388810313fa18dc75d89e11249040e4fc805d13e6040c2a0854b0a9e27dc4fa8555075612bca9789d3174a21140aa83f110e230947b94103808a50e4501405d93e613c407e8a03232a42d44fe89d302061b442a5805d1b361a92081c9f301fa280c27889d3216a27f48ca87110a8e04069b6805c81fb011427f89fb096e27e207bc6351b2502d62e984950a1a1d64364854b269e1b8c6ac83a5081219744fe8fa315f203fc6cd811a813f011450180b5013d013602689f0813f2aa402289731405011639c80fd076e027c02280f7140903f60068f4101f902d64f9871111c204044fe804913a601c42a5906713ba0b7c05a89f908da1b5444b886d28564f347d140b58a961aec28880b51cfa16c42b78110820301c439287110202277481e8fc913f223e44fa410180e21c9457289f911f227d4a2d83071f4503de07b8711046a27c442c8b1281ef0c3c3988fa30ba6238408089fd21be03dca5093850d02098443a821700b212a430d40f7820227f46a4868113e2437c5008fa312962c4c9c280f704c20e9443a951f042e21fc44b8556813f01149498a04808b280c7d185b7076e1c648b0809f115a21fc0228685140227cc1d590a913e904065018fa30b6e0edc85c88ad10fe04049ea8a048203280c85c88ad10fe3e8c2db83b70d1e011207ec53d011e27c207bcf41270a0ffc7d140ef89e208344c540eda8d6008a071c04f2571035e5b485ee81970c3c3fb40bda12e1ba205cc0b921ca4a7205cd29d20a60e742f84093816e02e4363402581261504689802480d71c4c7f440258a824c8c2a086772672009202cc6bd13f500961a885410cee0164203933b0a5e009202cc6770a821d5c04180930cee1b242a086ff0e2a1c4437e853925ca25142998167017a1d0c21b848108fa12147758fef00b238bc3328c2105621bac320806b1fb200d48f3406b8aa21bf437d87010e2219047ec84e1099a0cfc06b80cb00d6036661d950d190901ae3b08add2a36008c445837300d5032e388871501b102f637f92e502ce150429989450a721c548b880bd090211f424280591c5e30840f580ca81b331ec6558e1f1785035e61e950d1931032e33b86eb070a1bf437d87010e221c543208fd909c20cfc34d8e9e817b1bfc4a280930a8219dc5d880e101be2ff2049c6770a8202f4065853726461d5ca17829f01ae0abc154809304d6308477586ec81af032c33b85410eae4c8ca1785371fea09ac14c817a81a3008c73940cb817a19dc2a0852f267502f689680250a8219dc3eb40998d0a153c33f8098816b079c0ef86bb0ada) (q (ReplayFast.packedGroup 6 0x25dc31f414b81f604340a581b9213105ee0dc80208297433c0cb90cf03a504e6250924e82571254871934881f71d3c86781a880131d3c86781a90011010e90c809a80131ca43a580b1219e1c4407d812b0012010c0e3813912ba13ac082817a8273450425090cf032e433c39481950e22139c0108a0d01be1662021c009219e1ca40ca819900862574386813909ce35741a94139a19e3b3a021c0e10e9e0df403f90cf0e5206543a587110036128443e809b09ca04e433f82f705de0a542bd8df71c7a18fc47b9381072e008444c8da902a63862004d0cf0e9e1ca40ca8ff70e96052c1be9407033e002431f86e705f61654021802d003641c443e404392ba06ac24e849500850026867874f0e5206540a5819f06fa1c448ca800905ea075c4ae81ab093a125406193911c06010e0218a531f4a3d8a021c9c7141a06f402185af14de297c0c28e1483af21f40e9c1051d9d00268ca90cf0e9e1ca40ca814b033e0df43a5871127d23c140d584a110fa074c2728d770b82177c004875703ae149c97241d78bfe15fa0d5c95d027e12748198a0d14a6271a0cfd0cf0e9e501c1be8729032a3fdc3a58711033e46542f181d317de3c1409f81aa83a7128423d419f845a0bdc31f414ba19e1ca40ca874b0e2206640a581c703a2074c27384e50e1a067a0e9c729219e06540e981d7166a4a140d541d78e521d2c2f185eb219e3fdc388943714e608a472e41d38e521d2c116930f0c7d074639490cf0e22166434c41c78bd24da411641ab941a00820cfc7110e521d2c867817b0942065e90d838482f71df44ae414b832a0664057814b027e1284082877c8297052c010412b8e5202c4867812b0492047c1ec8af5092a3b22095c0b1025603ec394817b033e065c010419fa19e1d2c0d580b3036a4dac0cf90cf0e2204fc90d80c3261e380c21841ab816606d46bb936b033e04fc90d80c101860f641ce838514da06ac93f93d6833f00b40179070816702bc0599213027d065e867874f036a065c0cf809b01c20e120dac01b003e2a6c09f419fa19e1d3c0cb84e10e521d2c1c2914105ee0bbc15182951cfa18fc47b8d9f04b601a444c8dbc832f0df40da921b01be06640f58d19166a151c9b3417b81f61d3c0108a0d06fa052e12e819e82571ca43a590cf0e224144061845f025604fc274903917ce40cc1a9412b894213a40828d631a2d03ee39480b10e2204ac0bd8391029603ec90b414b8e9e1ca43a590cf029505ee3a787290e96433c0ca814b9b9600840a9814b1b2a35bc1be921b033217ac68b412b8e5202c4867817b004206546e5812b02a6052c6ca8d6f036a1a6407389d0832b064408f412b8e521d2c3a790cf0e22370c6e58dc91b8a054c0a5812b1b2a35bc002837d0d32486c06f81990b3217a468c417ba6d600840bd929d07b22bd40618195023e44048b141959b86372c6e48dc71b9a052c2c18d6f092235dc28d8d8282f700bc1248dcb02a6052c6ca921b1add02c69d980b11b3625ac7c087290e96366c4b590cf280e3fb42a78711070a06540bd801d032e3b14090846f137e395a0cbc7291fda1d2c31a8711032e125471b417b8e523fb478287110e96153c0ca813f0c6a05ec9d680332a4a065c04a8351038e4a4c53441c7a072154446781491b7e10c423380690d450656016801b094252e477786b320f606546bb89ba8383486c0dfc105170506e658a8e4a83573c141c241a780d22cc207dc0fb156a176a058c729034e1d2a004c009016231320d4d02f194a0d420d3d2fb0c7d06865f483eb07ca3d7a045c685011503fe016811701fe3c7a0cfcd031a09066e0738a0c8333343412f825d1b55064624a86b88313203c3a48af682e71d540c440f5a8523e8a078c6171929024e4dc828881033f8418c8081010601fc0428ea31f2235a407a8e8306563ddc7f981fb0352064470b80f102e60cf40ab87c70c8e192c3e18759229e024c2fa892083233f8407a8e830652020c7c8832b1eba01fc6b4802700520c640c89287276a153424a8e0b097a179497041919eee3cdc5d5919f273503d603f8d6901063e440408ea3004e0c64a4b80f50f6a44f43e081911c2e3fcc93782bd273605ac8d18f3683230c640408ea300fe35a40b98ea0811b0ef42068b8b009e02320c7c92727223d9c06340ad804a152c25c840d077a00dc05694890d25023604684c4831b1c4481e418b8c6a0542097c639025d061e1719514830b140427d8b3e83072a440878a3483031c747e5417f8b1e13ca0bec10f09ed05ee2a683be82f3050489d41758b96342a02ece8900b905be336863a82db02245bf400b8d62002a0b2c2f71d35058e27d8b1082c302bc60a415d82823b5a0adc141049505660f2938529460504794915d275a09d40ae847f219505462df87130cfa2f3c06b90110d660c3c46a41499b7e4bec59841459a3205a209bc2930dd642c4378413187fa2e72097cf1504ce115c74684851372058c5524125aa0a3ae4091d1311f4500f6420884f0079047631981fc822708f41a1800082232a54597810780d20082081c8df02c104064758ef481fb0d0c2e840ef8e5a1d9c1f386af0ae6092a062cd5d2a8d02d62d38b488143272c170409f93722a92038cde10e92383202ec54b14f501265bb86ce808b336c1ef8cd0806f00947264021808a27ec33d8713246e) (ReplayFast.packedGroup 6 0x22b443f807d00f601dc99f947d2632258434081811a9226d20c0c92f06be4bec48140779f4624bc08681c3115a257c4a189110b821fcc42787f1021a01e403e818100ee1a0410b86631136101c0cbc95125de255a0c9c947115a064c0cac1411f45064e43f81831a724c6203bc07700f60a420c1c10d00fa01ec7c7417b9fba0052087d2ef1f922662086c10f128e04344b78de30fe61922087c17b12de255c08780050a1a2542087c7f3000a13c48648021021e3e84481417b92de1fcc1d3414f8306008204ac27d001a0254132817a812b053c04a929e829f053c0bd835f011e4584456886d04fa174c0cb417b82f6053e0a7827d002a064c2e690a30019064e0a7940704fa005424a800d1e1612640168b42829f064c0a7809506be09f42e9819514ba4584456886d0282065e3b080f4832b053c13e82650327053c1ad809502220d7c13e8a4916522c640c7d1611296123c18781cc829f1ce404a81c304fa0d6c4299227297654ac38c87170e7502560c781110d1a053c13e894b06b6252413e8741116a219c45987810e72003439883f7270a528c0b6827902be06442338115012a19aca5d41918d9a38842c540958a9e19c46158439012a03120c7c14f02f709f447f414f8222053ca498740829f1ce40e1814f02da528434088ad116621b443f87812a321b3c0bd93c7031e3b7c54c418f838652843408739029e05b445987812a7505ee7d18f0f01e9053e0e1811129421a041fb8fa30b6e524c3a083c9115a21fc77c414b989230fc3658c5082731c542ee412b8a8e3c62086c35d120503ee8c782ae81f339cc059c0471d59009e01480270165038617b864481931cdc09d833e805f00bc08d40c5810a093a059c03327fa046a026c111009a3a440e48a4881632aac52081cb158500be01780b11a3e1b6438a813b0e6e21f42a58f3909420c4c30e833e81630ef408f40af8e261d8c2f287fc81472f9439893c514e608a4187946b175a0cfc2688c0281373d9caac90df013619d49c88eeb031e028c07086ed0c72249c7038731061e0e1424191a113c9028e97d809b2ab23d9c9c88eeb07ee249c3988713061e51ac0128e0f0862528c9c285e10189026eaac8f6727223bac493816f042a4d7c6f9894a811731043ab4071840e08141a84043823e406c2328e1a806b461c68d82a88013140407c4005800a00248678a8b1b364ecc7d18a9d006a4a4c5508721011500d63888a690013002408f8fc91ffd00263a78a8f0e521d2c0108009006a4d3c548818309f601c46b687b907222ac470c8db700862a7485a86391e1a19dc3768af526d629f43d6837d1c2a2afa021c74f08da1b2c0888ddb06fa08fa01ac021006a4d3c0c14035801210945478a350e521d2c01090cf006a010c04d8a9109f622f4073869903a219dc832409b892a04e44ae403588ce0e9454783c720a618d454b8035269e2a4201ac4fb095a209c1f74009951e1ca43a58021219e1c449a48a91030613ec6fa83ab07d20f7c54b8e0d1c0218d48ca867b08a602e470180b3033500160588009004201a47538711219e1d3c393874b0c6a03ec05180c9216a2cdca1984b1000a2534010810d006a283404d8561015e077c8c3870d09420d5a086c6090c163eac0cc85670ad635ea057c09b0c2e1dda01ad0b5219e1c440e081bf027e4a1405780c31c0616ba002cae10b0208b468c903f12ba183c116827d042e0824118803500963f5c0028fa31dc61a144828b248193028c01087270e9618d40648069269e08b408880211486037e525810d15c1032686787271fda1d2c06f87090c12257402180c881bf04440518021219e1c9c3a586350e22037c03480bb14962b840958699036e070453381ea825700843938711141a06fc942895d1b4a1274086cb2b02fa2cb206fc02100d21d3c05180210e4e1d2c30b809b219e04443888a4b03924d3c36884b101be368a051d0cf0e4e3fb43a58711023e06441b584950c12041c4a680a3202103ee01087270e9618d40d340df86fa0704305819881470144371409b941a0df40dc40439aee20ac273401b98aa3132004c0b1219e1c44394874b0012043407d801b0136028c9a484650962010c11e8a810342114c9b5929d21ca0a24693919522ce091c7018ddd0d062f547bc83eb1ed1028e2f58053045a20c431f409b80360434394874b0096026c2f5828919b9026e394874b0036071c07d810d219e4d2423284b1008608f454084272485010e4f780a3148d006e08687290e9604ac04d801b05a60bdc17782a30c7e010c232824701be07fc3069167189a1a0c45c86cf112e21fc385935a81bf10ac9214043910a10ac9a4401b829604ac04d90cf070a037c90d90690036010c14e8eda829703ec086817a813704ac07d810d219e026c725817b029e052c192414fa002006c90d414b829e008204dc7290e961d3c08690cf0e220df4070809b03264d3c00d84b1029606d409f83970dca3c120a5c10d032d04ae086874f02960df40958195032f283484c41958256052c394874b219e35dc1aa83530e1a1c2c082831512ba4dac059927f27b104ae0a587290e96433c4bb863f0cfa0ab40958d7704de0d4c386870b020a25740ff81b515d504ae394874b12ee18fc33e82ad04c20bbc169810d0256119412383030abe459c4ea8a2882971ca43a5814b278a))) (q (ReplayFast.packedGroup 6 0x3d1205cc6390cea1bc499e8421267a043405880a10c7219d437886eb0be63e2c2f6892b166a02e43848703014e3b2a086c0b11092153c47f40d1816219d431c8b450e2620a480585bf078208ac736817481631c4ca7980b10b82024a058c00714ee024c20b812c8127001ca038093062e027a049c093271a001c04d94070cfa054405884551c120dbc37540b1800e026c049940702a24e3437784631aa62ba4049846308be001c25b80a30136501c0a88ad30aa20d345ed8b7500463f2439b94af12c6134419d4093800e2f3c33e87130126556418788130b8616fc06880b117dd0346003867d0be60f0433e8093000e55643898bcf061e204c2df85c31cbe02c66948e788127001c33e809320164f0c384870b0e06170c69485648127001c04d80b1286e054433e8137000e08a4049906c816308a4003829306a21c34383870b14ee41b41c8905b09dd026e33e800703264e4449394071c12067a036c10d037637aa026c1cd1ec9001e02680070bd619f4389806d05260a6404d8d5f13c21bb204dc6db021d01b602680070bc61c4c68782250dba1b5c20e916c809b013403681cd1fba18cc051809b1eb501b605186391fba39ca026c21b0c72028c7ee80d0800f26b433e8633009a29cc2e4832f0c72028c25b81d900460d145ba800709e22e2c559806d10a9001e25b80a30c6618e47ee81d9065e008c33e804d14e617241a2800101622dd4003813117da1c2c0e5802506a63e947128ecd063e2e8c5d3868f034102c609780b083b33f7433e804d17da1c0c3198a730b92009406540ed915a21fc7d88ec726b63a4a026c67d148a0f041dc8e3b077a18e405181311fba12dc0e5834d01da144c0268ed48397217c0f781f882630be4a56412f96ea04c411e8b8703962982051c0a3025e42da051ce8d0145075e25b8a5483a7074c2df830f2ab21c4c73787fc81bb037422081b103ad05e606e844102f1075e966817882d312dc1998713002a147a05ec0bd0dd5028625b833302d1018639c80610141074e113882283a3552474485bf0e26245c24d90091d8107360e692930e8245844ef41cd83a63f248b081d703a2076412a81cc83b3075c0e98fc90e82458428181d913da025451741d983a209540e941d183ae1d0439e871b22c207420ebc1d703a63f2438a818283af1d040e98fc920ba54aa0e9c1d313c61d020e9d1612526287c3a041d19822140c51841cd9816025457e41c9a85a3ef47b08380838f24d404a89a68383099c64d8f1482d31cbca7293950cb6005462a857d02d2403c7fd407580ea49f2039c07500e506f603a875e837301d445241b780ea41e2033c07500cd06d603a8850815301d405441ab80ea21a20bcc0750f51042603a911c816b01d487840a18e6a221a030c73502f20c3ca9b861705fe06ac050806103690286aac8645036e26441e0860b0d6e0c3c39a95370e1e093401981092945018630b95370e6a05e41878b35283e455c0308b1d113a2b2c050814d016a2f720dad41f036906de39a8179247906d659a8061180106ae39a81792a55069e491802e834b3f242894035992a00d20d0cb9d174e0cc45cd419f8cee3e7a0cbcf270709064e35682f10dd505160a294a283074a4c132851e83032f4c5108abc821f197c218403f829a06940bb8783007e0d6c8be410d88aa4052076c4b7295d01f65f08df880f319ec472407795d2297203ac07706b6043403c88ad0e7a1c6c4b0874122c201d403e893f0ad224cc28188dc80fb01f47a0807480fb043403c88ad1a8501e60cb8fc900f101ee33884010af2198a03cc197109e0604896807580ea04347d19301110222bc43791610e8251bc27883a51b3201ec949807880f70434a65895080eb3e8c076810d00ea220445791610e8226d4278810d041a01e64c984f9133d01d60768075030625d203ac10d00ee0dcc01180ed021e258403c807d00ea26cc4e09161115a213c1879397093a2694977858d133501d6086807706e6008c087896100fa01ec0c985b30de61cf4456884f033e01d43408652833f01e403e802513424bbc8518996832701f403d865480eb19dc086807706e6008c03a85bf201618cc7c580d710c602ba087c07d00f6356a076c19f0e2603b44b08193115a21fc086807700f606841ad8321127624dc08787568343068403e807b1ab626f20d0c10d00ee0dcc011809b896e026a0cfc0ed12c2064c456887f021a01dc1b9802300fa01ec4d785bd1a6a195a076c193115a257c086807706e6008ca51810d00ee0dcc011830f272e122c427807900fa03b42a8852d0a4a255a0cdc26f093503b6086807706e603b20cbc07706b624ba0c9c10d00ee0dcc011873d0e821c6c4b09293061e04344f1858d144501de08680770e7a04340c9807900fa01ec37a871d0e321c6c4b0894312ae25d4a50946b278e1a042a88fa32a3a14920c9c10d032e064c38e87190cb625f20cbc10d00ee45848638974832701dc39e810c80ef01dc4b48025215222b44278180814712dc38994a3050e1f2433a9385061e0bdc135930f036642146228e070dda1bc44bb86330a5217ac051836e830301e403e819680ef251c0c98076821f213c08785411345043e03c807d021d01de08681c312be01dc45681810333086c7d1418190fe01f403d933f28fa4c644b086811a9225d203bc10d0386) (q (ReplayFast.packedGroup 6 0x2c0c1b980a70156020ca958ec31fba2cc405b93b3166d02de09288c70f0235f4091954a8123012c59980830176024407e40a780962cca048c04b1666020c00280bb0156377c1f3404b80963e8c54780bd0d1e02e404182351606029c002804b016e17d40558035047a00043a480911662010c2ec8f7c812302f434780b9010608d458180a7015614fc04882f7166d02f605b8b3a8097031c05e80a7016e17d42c0808304e620147788d2706aa030416587730b42308c025891520d9031e041812b022102f605380830086363404180a700862cc454780c7017a085c9bd886b1e82217404180431662029c5c28b5d0fbd031e5478083014e17d405580c71d86490c139817306a9031e041800505ee2624a078188817b2a3c05e8373063217d464a8112817b029c7a08b02814f020c38880a6816f02dca9580bb1fba3b0c05bc0b725f602ea05bc0831d4e02ec02180050bea37a40218725068202dcaa68c4c8173020c38881491d8502ae04187110cfe029e0a48ea68123191c36487590bea17642e98685010618fc08181a91efa08f4581408396720244041866d0ce619bc1ba81412a55020e05580911e82029c97d8083167102ae053952b01222ce40478b310e26535c05580a72a56024459c808f16620d9c34690cd0b820444aa68b2d1a7602942338115165502ae05392fb15c1029e59c80911d863a9c047821b166102467d18b390156029c7538091076e3b0c9c2826b04c2528c0e688ad10fe21b4a37942908264bc41d28217166e0fc433b8131261e26548428530815702442e98ae0814f2ce404883b7039a22b443f886d1f4616dca379429074a085c255801681233e8c59c80a71d86006459d8b31167202447e780a71d86028c59b867d22c2545434288b305a6084c3c0831129be119c0888555165a100c82383c11cc9029e0488fcf1fba2cc2048c5ff16610216246855510f245ca041c00d166101ee03d80910106174c03f81cd115a21fc00c80848107029c94980190122252c3978091015601fc041830f038a157a055c07f012605a2053c07b0101024603d80190e72024403d8019043623fa04ec01911fd020e03d8019010602743578bb711fd02760419293003201fc0e9894a8123240407c408380f60064041807f039a22b443f80859d260274756408380f600644808739003203e403dc07b2526020c04280190e722254007408580fe006439c92fb1aae18f45e58666810701ec199807e80f701ec1fb808280f7020c00c87391e82003c04193852526435433785c10e264e1413c94a302be0c3c1f995590e5e153c7098e7b00f6031c0488fbb1775020e949801912964a4c4f1808300321ce41a687048107006439c808303a6435a041c1cd115a22cc3c0886d01062d1c7d18b4101ea24b4a374083a5261ce40e688ad298622d443388b30f021cbc088816d032211b401e8b2c81030064756407f8032008a02dc707260d007e00a8912803304cc00f801901461cc418781c503a6157a016cfa303ae2c9c564401f8e5e30a400c8713030645ea00cc05b005a006400a801f00321ce41a485d680bf4e2c3b4405b8aba0062016c73900320c2c00fd293003251ac00f81db294207846a2401f803e0064a50946b1a22469c016805f03763a0200fc2650031006e3f682648033196c0558019003e3534397801a805b0b2c1c2401f8032029c13382f71e2a19e40c987eb070a065c72d40198032070c56a4019a5260064016801f28d601f41c2401fa526029c39c805b003e02ec25c82be80b702ec0538d1101560f64a998182805b528416592930efe006468887310156029c05d873900520074016803107b23aa46268b430c5d00a60a090d080334a4ca50946b1a2202ac05380bb0052020c00c802b00fe02140e3823309fe020426884c700b61dfc218891f078a2ed42a592831a6619dc57740ab8cb602ac0ae80b8815702ac2b686bb07ce501c0b09020815702ac05cc72d0e723f52055c65b106651ac0778a7f028a186a004c02100120442053d0fb21be481a050c64519d9015e39c8b8c8087010c05886390cea028402b88490e561d2c23480ab018202f406880a6815702c40508713015602e202bc72900ae18e43264057808619d405880a10e2600146ef932b0172030c14794dd00ad02e60218639096e19d477340578162010c995863908d219d45a285f30bda2cd42e290a5121d010e0878005016218e433a89b9168a015c3a3812f008613bc38480d70d52460c1a84043a646043c4248d770c7219d400280b113722d1425b80b9025e1d14a24850d05e6015ca009407025a2a3c17d87130a9e28cc48d811f0b82010c061847d027e2cd452982a714e1010e096810f000a14342a784b1023e212433a84b70c7202e4a0380b105f6246c4dc8b45025e1d1402b874708225124179940101422c0c0108a8f1be61b1c5f9819d008610845378d2111a634946918d91058208f403181bc825b015c0878849016219d431c8b45137200143a3812f0e8a104409680c308fa23f41e093b31c7235dc81984ee825b19d40878849000a18e405889b9168a04bc3a280a10e261d5c09b87090bda10840968bf2826f043c00286750c7202c405c8713168a1d1c38785c50b820592097c6390cea34a4264806a825b02c431c871315b2105c9b6410f81623e12086c7130b7e) (ReplayFast.packedGroup 6 0x1d44101804480831c4c13e822d008101d6a9f8c8280c700c438987110c8a54ca026c7110e260134018864500e9013603180310c2e188c6748cf30d962a7412f8cbd191253840268cc718c606b40da4075aa66012a031c013195e185c00980311952329c1f1804a80bf32240098caf019e30d2018c0312a6e32f400987111196462a02cc013194e3304638912b185900c602c80310e261c44025805f014200c402580130e221c543a883eb07ca33246538425055e30b4145897080bf32041f28c8480b354dc67687530ea2012c02494a500a254340b8403180b200c2026c0130e261d44101832b230e0116461822c8063012ca9b8045009a54dc02580130e261bec3a88453195e012406a8ced045a0a2413e83d90bea133426a8cf118c606bc0188623193a097402f844719c6105415587690d85017e15a8109016a0c641b98342806306bc0098caf01aa1d4c37e86fb0ea233cc31482b9089e00c4054817120fe050c1c3405980a6004c3898751045a4b4c21280fa809b1c4c38890f280930fac668404199460a146444031809e22ea009c05f0092004c38986fd0e22016402f80310082013409e80130e261c441eb86450dce247c6f9405f8062010438080490df60cdc1be804d00261d4c37e87110e2a18b426a84e10b5652bc67640599fb21b74322404d80920104009870128e90126020803106e6004c38086ff0092184430b802100be1ddc02c804d18a6050c61c87130e221c5402586450a561b9c684404d8e221c54069814d028e30dc62e8c6518b2047c22682c5034605ac0d587cb009a075202fc049008200c438987110656017c63e80e10459017e020832b0062004c024861129421c4c388821701c2191409c8091039101661be934a809b16042894049808200c465e837d065631dc6318147004101063898049045a01049f48f0500621c441a48c7d00b2029c1648e55009a0394637404d8ea61d440a681470116440462b404980621c4c38880e10611010638883490082012c37386dd00624384389829f045a1c4438a8c7d197e32dc56e81c3168213e465c808300621c4c14f822d18fa0bec2ca8e67099a32ec3ad8cb0808332f4388834880630104024829f0061012638883450e261c541168c7d15ba29ac138807b1cce0d8c65840418df61c0438880410592120a020c031053e425c8598713045a1d4c388834d1b1631bc53580ab00b100c638887130c8a2f5a009c7130e2200c431e8d65197a0df463b8cc703461c440248b7500621bf43a8807504fa0bbc02f80c327220134276801319e626fc0318c351912010406680b70d121a5461340b7858a1eda02fcd65009201d401890e10df61c046bd805f260e013203ac7130e2207ca026c7110bb21e14679404980620124026871500f61bf43a88b73002602dc05c8ad71532087403a40b98e2a01ec01880490dfa1d445b98273002502de026871316cd013637e871500f600c4024875116e6004c02686c319e6503c64e85fd26d6336a03acc8900c71c4c607404d8e261c5403d8031009a1c6c37e875100922dcc32382d30df61bfc136866919c6198c21d868115c611846748cdb09ca0e3c27880630e76207445688b3105a21043c083fb1e0e45cc7b7404d8dfa1c5403d803100921d445b98647009a33cc57186c508c2117421d8cdb19c60e3c0318ff11039018e66d953320e5013601880490e2a01ec03188ad0099018e3a886fd0e361c5403d8b7300260b4c3a9886d00c60a5403a8f8319ea119c1d2843880eb1c440b6406390da1c440b6871500f61c4c3438e6726f50126018871500f6176467982d300c63e8c38a807b0e26012460d8c1880931c5403d8711076e07344598781009205b2031c71500f63e8c3478683170100c6018806300e902666748099009501d6388829f0ea61c4c1168d8b069a2b7402c8a6b00ea03940748c6f0157051c0a981cf18ae32e4a8d84d10b5901d637e86fb0e021d4417e8b73066e008a031c70105f6018c87f859480c71c44389829f045a0bcc01887530df61c0438a80a700c6008456e8c7d280231ac19f814d02a604ec09e8c3b190a047c05f9523287e1de2031c29f0e221c4c11680630c823222031c29f0062029c38987151cce018c2dd8713063200c438880750c82327203ac29f0e26016427e837304b601d410990e703620b043ee88ec80eb1c4438a868100ea33b4758851280eb1c4c388864080c70a7c3898059045a0bcc01886c90156500405b806900c6436c12d86e70dba324c6368c9f192e0b140d18074816f1c4c54b40ab8df61c0419b40a78e221c4c116834918fa000456e825b03862a5a04cd533246a0fa4668408387c632d2018c2c904a20074018808281231c4c19584d118fa32fc6588cbb0eb6399a041c7130e221c543a8804b078a19046688d2907be336a025c04b010602ac76d404b809602ec59d80b701223d040538dd301064ecc7d180b700962cc404c8b36814f02440538082816f02440419147014f08d458b404b80962ccc04180f70156020c8c88091105218d43dd80430e561c440538b4524ce1d8a053c0530b7e0434126822b24ce204a048c083012200140538727015602dc59886350b7e035c3a283d50992253458740b78122020c002850d0222020c0558711248605242e980210a82037a048cb17016e024459d40b7951e)))) (q (q (ReplayFast.packedGroup 6 0x3e8c0eb8fff00ee0d7c88b802c80ef2ba403b88e7148d020e4568841143a020a03ec03d016200f42e090a900f62ba402584b7143a19d403e8633161a1cec45688b51082219c04380eb000247dc95e90c1014a41845284087809600f425b90a9143a01f43198ae9161a1cec4568841074a0094041c00122e647da03ec03d023a00f4854804b096e2874041868100f62e8449583a5096e4cac39f8001115a22ac420903500f9020e2e0867501ae021c4d8407d80f645cc59f934d169501d602583491596038c4ce4067a2e6000201ec00d0023019ca948fc900ce012c39c807b00462d0407c952909f2004403a8001007a22b203ad0cd173d01ce009955080df004c935406783862a5c031c10700950076337817f0039000600980011b7e4bec5a7405f86d220240bc405980260772027c01522ba3e0418793852946400c4df815f02b20fd2026c0131af101261d5804a808f15140d3932e808b024c33a80ac8083081459a890e806b004c81e40098b9e0312000d0ad00122d3c0cc8a4f215a0d7458d8009169e00045ab80190302028c5aa8041215d00060518b550cfa256411a80050436062c5838de915263e8c2ec8b51006a0604342823d1efa1d240004009a15a3f24527804516ae0d7458d804700962d5400284f1215a2cf4a328861031a0022023ca4f008a2d5c856804b06ba2c6c02482e9167901162e98045008d01262e98d8d1f46058c0104045949e004c85681cd115a21fc436873906ba2d3c58d8019011e4e140c08fa301ea098410b951f08261a040b68f151e1a1b944bb4041a15a0734456887f061e4d6c0e98b50807f09e418a835080770c640594039802619fc3ab854716b500c6009830f0e624e140cd870e803b461ca304013802600e4018804b07ca0fb400e848119a9004e018804b0072007424080130ea23ad437687b929a100e65f880318062004c38987150076117c01c803f195633345d7839120a213846188d1f1f663184625804d0082321201fc4cd006100e601d8031002600e42668caa807300ec02583e9007e00c400e80130ea61c4c38a8751069612042668ced09c200e4022936b082a1dcc2fa86171862326412e81f7190a08b4310827d009e0dc480f807d14190116018803b00960fa401f801d099a33b42708c610db633bc06a87130e22338432084490bea185c64c8c13198900fe01884cd19c900ee02580310e221c54022803f00760fa41ef805919a900ee025803f0e2a00c438880590075011601887110e2a011466b804900b3166c28940498e2a1c442898013194e1c54389804b00621674638804919a60e4c20d8d1f1f6630b4623807502ee097c02c404980621674638858119aa00740098ca701aa1b2421e906b106a06dc66040458e261c543a8804b006200741f18045009212042ce805f0f5a337c222806700c6320a033c7130511018e639801319520074364825f00e6330a02fcc73002632a438987150726106c68f8fb3185e3124641814d02ee0f7466140498e2a012c1f188b1008b00c400e86fb0dfe33946768481008a13ac012904a808b007401cc6db0df61d9a018c6fb0dfe00e401884e4807f0ea41f583e5199100c6018801d0902017c00e8031009600e401f80490db6011422980630e261c4444440638d921c4438a83d90bea52bc06a8cef03723312024c04919d900fe02f8039008a00c400e86c90ea61c4c38a8751084a414c1c8834b1a3e3ecc02680d917e230c462587d9007e0ac45fd8c7480bf00e4018801d002632ac2408bf0809b097c026861719110116018801d0e221c540228bc519d501160098cad009600c400e871507d60f946678cd919e210942298ab1212a12046198c87009a061407940418516219201cc0311ee20072018c0390062007400987510dda3ad436486fb0e221c5437f8b6d008a018c02583e307d2017c3dc84e519b2329c28984410b023304020847480c7004c75a8ce509aa33540258ce7089632dc0098ca916da1d4c38987110e2a0f7c2898ccb0b5a2d648fe8c971986097415a81b11b1245e202fcccd09aa00ea022cc5f1216012c3dc83e918b5010641a82b700cd00ee66483e3199500e6093801d00261d443768eb50e261c44485860f0c8100c63a984f10b522fc200ec0130e261c44045871100be020c022804100621c4c01d801d0c8a33a200ec01316da1d44389822d118607d400e827d1a322a742fa87530e2a02440318373013201bc01c8121187a05c40a589a90c1e311a04cc7890f2244343fd94bf05ce0acc646406381221c443a880130e2608b446181f5003a34642fa80630f124434a5f834d0001024638987110c8a5382031c71500de00e40908e9e80bf010403187130e22017a031c01300c5022e3228cae80bf097402f408381064614018820525a6014c3a887530871020e009803b00c754dc657403b8e220104389803b00bf191464e403b808a1c44020804d153a020c01d85f500621c4ca6087db221a1e5c3c48fdb00c61914674805f026a2f02041c5f5008200c463c8c8313521b2c6408c890c1e322a026c04d04be097463c404d802631ec12d8c8e808b010401880130e261c4431e8caf19d2327412e8a9d0d96026467940418062004c38987110ea208dc026863d281e32bc6748041008a3224154825f15ba2a245428a830d960e0a022c0130e26) (q (ReplayFast.packedGroup 6 0x8c01880190126252a011c00f0032015401d80891fba008c0e98ec71d26098c7d8404f8aaa000201dc94b006317fc00cc0310032003456a403180623e8c39c805f02da4584455903511661e0438c801900aa1ce49ba951529be1a149b8818705ca0b6422081b1009e0da418c8e770075017e02f854700cd017e0068b5b0032017c032803d001e02040068b9481030c3caac8679270a528c135930f036600840f580910382222c786855513fe181c03c800080cb006402f9161116a219c38c800d00ca53e4109868101023f2453a4081801a13d47c4859106ee2992032c5550161017e8b088ab206a22cc3c0871900aa00d401e831901124dd4a8a94df26e2061c2ac805e809f201c0544035801a2d6a00cc055001a01bc00c837300621c648b088ad116622ac4278781206a00f418c8035009e528ca618155000201940408c0726ea5454a6f93710ab6017e16c805e81032134a0a8685015901968b088ad109e003460294151f922fda027c06f003200f400a8035806a509c0274031801a003c5b74019801e00345b7805500de006404481871f45006638c806f00460734455903511661e0418c800d00aa2ef45df951529be4dc49ba82d901b9003e00c800d006201ec032800f10b654a2007c07b0062006439c8fc9001d0196032803180f63f24018809c80ff1ce4451403180fe01ec00c8739061e55641a9815f0dee00c41a687b080cb00340404055810a2a8402a801928c5015602a8085154201ec7a0800a80ab0154042808700160c3c0e88ad300ca2b143988fdd0fd2032a032c08700160734459878100aa07440258093153a01948438a98810f021403d8aa0810b01549958055010a1c6403280010aaa02540498087153902560008555176e1a04a498786811f13d486688b510ce22b44278841223502160328581010a00040858ffe810b0194a49808500ca15547fc80550b02433469d88bf0f0e22b445a846708861a04162884f10ce4d7406d81a3011e0fc428e85210926055c88880a8811f42846af80151475021603280550cf613d486688ad116a21044278867010a3ffa041c6431e8d01960068065152d015654b800d80aa020c00640878ffe012a02ac00d039a22b443688b300aa19fc7d180f5042e023c13f808f001a3e8c02a867f0112417c0438019039a015445681111f922d2ca33804a811f00340e688ad10da03d410b887f1f4601542db946f074a12ac33f808f0112417c76380551f9201ea047c08f215201ea047c00d039a22b443680f5042e21fc7d180550b6e51bc1d284ab004a1ce40e6830f01da1cd41a6833881073d0402ac0551f46023c04140558106070c0e688ad10da00642e994291cce015433b8099010e025204cc0990106070c0e688ad10fe0c3c9ad808b02ba2b5a04cc02500ab020c0e181cd115640d4456887f10da0c6400c8373013202d402a85b728524f4c38c86851262104c9b885b90aa206c410083f10ef6122c28b8f030001015604180990386015449e804f14ad01560418055038502d604c808303860734456886d0da650a402a8afe813302d40448083012a070c0e688ad10da151c05b809901e902de04181c300324f4c3428194816b1ce40b680b50106070c0e688b30f02546400c8aa0816b020c0e181cd115640d445987810c0a154404495190d9a119c04180951a823f9a041c8ff002e02d447f85490ba61ce404140b5816a01ec91388ff297600340c78fa6816b174c39c90a9001d02ce08c8d548107020c00740b1804a0002056c0ad1f922fe2056d2db168d004e00993048157004c7a240a7802606fa052c01315e102860098d608133004c916409180263112046c0131d39022e0098dbe810f004c81d408380264db203cc01316f501d60098b7c80cf004ca79405d80261c3a02bc01314d100fe005803d0e72019c01f807500ad00fe39c803d005a00fc005805d00960d2403385eb0bfe144c9ed8acb0f4203c457d40758bfe144a033c06700950176025805d00cf1414010405d809600f4016800b00ba1ce40b6807b06922a845c7874111661e040338681065a17fc00090bd0221019e366846d00cb17fc088405d807a017410d802280bb012c010806928c5002e033803f005a00f439c804b0cf60ef42a584b900161034046922909660d240358643181a3d0a005c013077a24ac2e0864300162a8c02e873324e1002e00583bd069212e40258b3500ca01d456580791139019e009803d0cf64a9a032c0131d12420c24a8100807f00f433d803f0a9e004c3ab403f807a00b402580650026170444d807b0c1a0ee41d2867b1b0e553410d803f23ee4af427c9161115a40444208ca100cd019601e80650fc62b7c39c802d0c85019601e804b00ca13e401687390cf604a41d2807f0d6e0f040418741115a21048b980010a8217fc5bc84a7091638ec0354065809600f403285ff14390196016873902da00f4025807f1f462d2c009867b00ca11b481d8b3e81073e8c0168739007a19ec09486431e8e1c2c03f8ba10096020c2ff816d01160b4c04382ae81171f9c7c1846d043d021e2159366810701fc5d0873d115a21fc2ff807680fb15040004077921a295c9ad8a54805b01f401e809321522ba402584b7143a00b47c583a5004a020c3a0402d807a01f404990a900f62ba402584b7143a2e8439d88b310f6) (ReplayFast.packedGroup 5 0xbc0458046801f3f24004c009001d00be7e48885001e2214004402d9f92003a004c057001219c402c400980e60022011c023000200b40178a10806701a402540018a6a0002018c53b000100be2b88000805b15d400040258a860002011c49d0001007e028802e803b405c07f4019803a094a00bd03721864492008c06f066600449ca80250e5e005c3b440118022016c150401180221c9400540118ece006436d8011135900660118019003e19e437486ab0de24e4470440238046013400f872502de001a011c677009a007c0b7894b003e1bc41d6816f272a1da417d940700d9007e9c8801f0e5e0eb200fd4071dd5006604d942e802f02343b34011812650bc68c828900e200dc019809700a610c2005c04b004201a40054007800e007a007c00712250036003923c8017001c54f4009800e005c3ba40078016001c01e81410e720c3c0048ad31e69001e97d800d001e002439c8011000e190a008c00b001a24ac4d8800f179e1704737954d015e00fa006c00d0022002c00681411d59003e47f800b001e0504016400f9f2e027495e86c90012002c00691cf15aa17fc7d785c1022232840274009801a0024008830f0016003c2e38079142e1cd402e848b0016171c338800100f607344559035115a213c004800d16de3f1c01c400f801619c42e38009142e003403c873500ba122c007803500b22b52007c00b0ce2171c000807b039a00240068c0916dd00262ff800b0cde553401f804b039a22b44278f250e6a0c642e385f5001226c449580d7077628744dc809f015e1d8c052807515b2460c0fa824d0156122c55c800107e23a0c7c88f770a460aec5e34009801600fc79285c7001e39bc004860f04163c94aa6803315a203145d940098012357a007c03f001e0184005803f0e720a1c1a6400f801619bc2e3900b0c662e2406b82692305002e0188019001e008c01d800a801f006400780410a9a00c49b380148083002c007802300321ce402093852946059c02f804500fd017ea118497040a460c019867d0146190c5fa40418016003c01880190e724e14aac804104de126c0d293988083002c0078019061e4e14a51928f1f4a0cfc38180411135002e005800f807e00c40118019001e00ee18785bf03a601e40ad400fa70a0c3c87f94a300be00ec0188019001e503c03b80650e060cfc9958fa480ef0734456887f040a01dc11480c91759019639c808280bf00c40bd801880ab11b4025403b804600640518031001e243408880a306e600ec012800100aa0054526405589ea07344559035115a213c42083192182241c9a6894f282900ee08880a306be2b3c04780b08047))) (q (q (ReplayFast.packedGroup 4 0x1c08f814f152238448428be102222a1c07380110a622a840be800c801f002c01080050a1e044400980090e92001c08f8a788013001c08f8d730016001c08f80050a1e2f84842823b150e039c0088043241a14c4006822d1bca003c00440138016001c08f8021000a143c00982391ae62a1c11d40138026002c00280670022143c088802109e2001c03e8033029e2a445318aa08027002c002850f00262a1c00a401b80662a7200ac00b000a1d24003811f004200cc0a78e108027001c08f800b000a1d2453c8020801f1554733400d80fa008a004ce33028636ba003cfc900121434002800706864372003c00f16e23f2400a8029000e003c009800d2866007c08b94270775004e00d801500523f2424a80130eaa130c00e811a802712547e48737001e005400d80131d0a00342f885c5004d00a600787371f921254009907480370034742801a802b003c24a83c3016600b2006cfc90019003e7e480150a9a003c286800511fd009e9c2814100523f0413d40159f92003c2868027002a24e4002835b13050056017800f265e007c24a8fc900a2045c00a802f001e4cbc00f90a3111e1cdc69890a90c7d009e7e48035005e003c99780510a1a001439b8495004e007c08b802a802b23d430f80148057252c18780a0804f00ac0134035801e) (ReplayFast.packedGroup 3 0x53a001c00b00c6000454b8043000a002426884d50996143c39480190cde17043a2805d1532041409f80c10186367460e86c51542000c3a489668003002c004800700c62a4400284d10092000454c8013153a1d9411191511541004e005800700c62a4402480050a1e044401084f1002e4ecc51a4001801600246bb80011f46001426a84cb0e52171c02e80a70c4e04fc3a4904c8003002c003806315220124002800909a2132c01084f11f5251bc24688730002211c01291251469003e313806a8013002400580050a1e015a006c0071522012497d8a96801300840198a3500160084002850f0222004c004800f0e92)) (q (ReplayFast.packedGroup 2 0x1428781110042001c5488aa102fa28d2000c00b000a143c088800100aa006c0104001801608d40058063000a002426a84cb00022a5c0018a990c6a003a001c00b00063e8c002850f0222018c0008a9700862a740048d77000e2a4426884cb004213c434185bd19f6193c44b83f1108200c4a129173001a) (ReplayFast.packedGroup 1 0x31800300e62e5c0008a8c8007518c000c00b00024ecc00080b1004200cc00580010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42777 : (runProg 6 (evenMask 217) (s42777,get4 s42777 0) p42777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h76 h84 h90 h93 h95 h100 h102 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42777 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,Z7809,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1900 102),Z5835,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2634 u52 52),Z7154,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5063 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u102 Z2070 102),Z6374,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2825,(R Z7285 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4058 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),(R (R Z5314 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2260,Z6890,Z2260,Z2260⟩,⟨(R u121 Z2953 121),Z7497,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z680,(R Z4423 u100 100),Z680,Z680⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5416 u26 26) u90 90),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2454,Z7054,Z2454,Z2454⟩,⟨Z3335,(R Z7641 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7844 u52 52),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R Z4882 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1961 102),Z5868,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2657,Z7181,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6454 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2853,(R Z7390 u52 52),Z2853,Z2853⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4166 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5347 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6919,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u57 Z3031 57),(R Z7534 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5502,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2491,Z7077,Z2491,Z2491⟩,⟨Z3382,(R Z7698 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z4919 u84 84),Z932,Z932⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7214,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5175 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R Z6574 u95 95),Z2186,Z2186⟩,⟨Z2874,(R Z7421 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z547,(R (R Z4254 u26 26) u90 90),Z547,Z547⟩,⟨Z1427,(R (R Z5376 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6964,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7581,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4727,Z758,Z758⟩,⟨(R u102 Z1757 102),(R Z5665 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3443,(R Z7744 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3759,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,(R Z7254 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5210 u100 100),Z1197,Z1197⟩,⟨(R u107 Z2233 107),Z6658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2916,Z7463,Z2916,Z2916⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4295 u26 26) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R Z5400 u26 26) u90 90),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R u107 Z2428 107),Z7019,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7607,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z798,(R Z4771 u76 76),Z798,Z798⟩,⟨Z1823,(R Z5699 u100 100),Z1823,Z1823⟩,⟨Z2589,(R Z7132 u28 28),Z2589,Z2589⟩,⟨Z3505,(R (R Z7764 u28 28) u52 52),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,Z7814,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4833 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z5841,Z1911,Z1911⟩,⟨Z2642,Z7158,Z2642,Z2642⟩⟩,⟨⟨Z268,Z3818,Z268,Z268⟩,⟨(R u30 Z1087 30),(R Z5070 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2081 u100 100),(R Z6394 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2831,Z7293,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),Z4098,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5320 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2266 u43 43),Z6894,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u121 Z2961 121),(R Z7513 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z687,(R Z4487 u100 100),Z687,Z687⟩,⟨Z1659,(R Z5444 u100 100),Z1659,Z1659⟩,⟨Z2472,Z7061,Z2472,Z2472⟩,⟨Z3351,(R (R Z7650 u28 28) u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7849 u52 52),(R u65 Z29 65)⟩,⟨Z909,(R Z4886 u76 76),Z909,Z909⟩,⟨(R u102 Z1966 102),Z6030,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2661,Z7195,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3854,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1124 u94 94),(R Z5121 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6514,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2858,Z7400,Z2858,Z2858⟩⟩,⟨⟨Z496,(R Z4178 u84 84),Z496,Z496⟩,⟨Z1370,(R (R Z5351 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2330,Z6928,Z2330,Z2330⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7542,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R Z5588 u100 100),Z1720,Z1720⟩,⟨(R Z2501 u128 128),Z7081,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3388,(R Z7710 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u3 3),(R (R Z4939 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1993 7),Z6150,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2731,Z7222,Z2731,Z2731⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2217 107),Z6602,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2878,Z7440,Z2878,Z2878⟩⟩,⟨⟨Z553,(R (R Z4264 u26 26) u90 90),Z553,Z553⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5380 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6985,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3117,(R (R Z7588 u28 28) u95 95),Z3117,Z3117⟩⟩,⟨⟨Z771,(R (R Z4739 u76 76) u100 100),Z771,Z771⟩,⟨Z1771,(R Z5671 u100 100),Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z7102,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3449,(R Z7749 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3763,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1049 u29 29),Z4987,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2035,Z6266,Z2035,Z2035⟩,⟨(R Z2770 u125 125),Z7266,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4004 u76 76) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1205,Z5239,Z1205,Z1205⟩,⟨(R u107 Z2238 107),(R Z6682 u52 52),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2925 u128 128),Z7467,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z647,(R (R Z4303 u26 26) u90 90),Z647,Z647⟩,⟨(R Z1574 u29 29),(R (R Z5404 u26 26) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2433 107),(R Z7032 u52 52),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7611,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4781 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u4 Z1831 4),(R Z5704 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,(R Z7138 u95 95),Z2599,Z2599⟩,⟨Z3521,(R Z7773 u95 95),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7824,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4841 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1952 102),Z5846,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2646,(R Z7165 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u102 Z288 102),Z3824,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1099 u54 54),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2100 57),(R Z6410 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2838,Z7300,Z2838,Z2838⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1276 121),(R (R Z5324 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,Z6898,Z2280,Z2280⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z696,(R Z4502 u100 100),Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z5451 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z7067,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3357,(R Z7683 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4897 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1972 102),Z6086,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2665,Z7204,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5134 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2164,(R (R Z6534 u28 28) u95 95),Z2164,Z2164⟩,⟨Z2863,(R Z7409 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4192 u26 26) u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1381,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1381,Z1381⟩,⟨Z2339,Z6938,Z2339,Z2339⟩,⟨(R u121 Z3057 121),Z7557,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4682,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),Z5610,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2506 u128 128),(R Z7086 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3417,Z7723,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z4945 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),Z6166,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7240,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3915,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z5200 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2222 107),(R Z6622 u52 52),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7446 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4275 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5392 u26 26) u90 90),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2401,(R (R Z6999 u28 28) u52 52),Z2401,Z2401⟩,⟨(R u126 Z3204 126),(R Z7592 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z779,(R (R Z4751 u76 76) u84 84),Z779,Z779⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5685 u100 100),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2556,Z7110,Z2556,Z2556⟩,⟨Z3472,(R Z7753 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3780,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1056,(R Z4995 u100 100),Z1056,Z1056⟩,⟨(R Z2052 u38 38),Z6322,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7270 u52 52),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4022 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5254 u100 100),Z1212,Z1212⟩,⟨Z2242,(R Z6702 u52 52),Z2242,Z2242⟩,⟨(R Z2930 u128 128),Z7479,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4308 u26 26) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1579 u29 29),(R (R Z5408 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2438 107),Z7042,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3318,(R Z7616 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨Z2611,Z7146,Z2611,Z2611⟩,⟨Z3528,(R (R Z7789 u52 52) u95 95),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7828 u52 52),(R u65 Z20 65)⟩,⟨Z868,(R (R Z4845 u76 76) u100 100),Z868,Z868⟩,⟨(R u102 Z1956 102),Z5854,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2651,Z7169,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z293 102),Z3828,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1108,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6434,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2848,(R Z7361 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z484,(R (R Z4142 u84 84) u100 100),Z484,Z484⟩,⟨Z1341,(R (R Z5342 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2308,Z6909,Z2308,Z2308⟩,⟨(R u57 Z3019 57),(R Z7523 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4575,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z5471,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,(R Z7072 u28 28),Z2484,Z2484⟩,⟨Z3375,(R Z7693 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z919,(R (R Z4909 u84 84) u100 100),Z919,Z919⟩,⟨(R u102 Z1976 102),Z6110,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2703,Z7208,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,(R Z6554 u28 28),Z2175,Z2175⟩,⟨Z2868,Z7415,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z532 107),Z4232,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1390 u95 95),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2346 u125 125),Z6954,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3071,(R Z7564 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1744 102),Z5635,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2515 57),Z7092,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3427,(R (R Z7736 u28 28) u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z4949 u26 26) u90 90),Z971,Z971⟩,⟨(R u71 Z2016 71),(R Z6198 u95 95),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2755,(R Z7249 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3979 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1189,(R (R Z5204 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u107 Z2226 107),Z6642,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2908,(R (R Z7451 u28 28) u52 52),Z2908,Z2908⟩⟩,⟨⟨Z621,(R (R Z4284 u26 26) u90 90),Z621,Z621⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5396 u26 26) u90 90),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2411,(R Z7014 u52 52),Z2411,Z2411⟩,⟨Z3211,(R Z7596 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z784,(R (R Z4761 u76 76) u84 84),Z784,Z784⟩,⟨(R Z1814 u100 100),(R Z5689 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7123,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3498,(R Z7759 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z5038,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2056 u38 38),Z6350,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u126 Z2813 126),Z7275,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4038 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨Z2256,Z6886,Z2256,Z2256⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7490,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u30 Z664 30),Z4342,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1614,(R (R Z5412 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2443,Z7048,Z2443,Z2443⟩,⟨Z3323,Z7629,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),Z5776,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2629,(R Z7150 u52 52),Z2629,Z2629⟩,⟨Z3547,Z7800,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R Z7810 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1902 102),Z5837,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2635 u52 52),Z7155,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5067 u84 84),Z1079,Z1079⟩,⟨(R u102 Z2071 102),Z6382,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2826,(R Z7288 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4059 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1232,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1232,Z1232⟩,⟨Z2261,(R Z6891 u28 28),Z2261,Z2261⟩,⟨(R u121 Z2955 121),(R Z7499 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z682,Z4448,Z682,Z682⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5417 u26 26) u90 90),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2459,Z7055,Z2459,Z2459⟩,⟨Z3337,(R Z7644 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7845,(R u65 Z26 65)⟩,⟨Z887,(R Z4883 u76 76),Z887,Z887⟩,⟨(R u102 Z1962 102),Z5869,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2658,Z7183,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5117 u84 84),Z1118,Z1118⟩,⟨Z2136,(R Z6486 u52 52),Z2136,Z2136⟩,⟨Z2854,(R Z7393 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R Z491 u90 90),(R Z4170 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5348 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6923 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3033 57),(R Z7536 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4635,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5504,Z1706,Z1706⟩,⟨Z2493,Z7078,Z2493,Z2493⟩,⟨Z3384,Z7705,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u3 3),(R (R Z4921 u26 26) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1987 7),(R Z6134 u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7217 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z331 71),Z3882,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5176 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R Z6582 u95 95),Z2187,Z2187⟩,⟨Z2875,Z7427,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4255 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5377 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6966,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3105,Z7583,Z3105,Z3105⟩⟩,⟨⟨Z761,(R (R Z4733 u76 76) u84 84),Z761,Z761⟩,⟨Z1758,(R Z5666 u100 100),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z7099,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3445,(R (R Z7746 u28 28) u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3760,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1044 u29 29),(R Z4979 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),(R Z6226 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2766 u125 125),(R (R Z7255 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z3990 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨(R u107 Z2234 107),(R Z6666 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2917,Z7464,Z2917,Z2917⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4298 u26 26) u90 90),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1560,(R (R Z5401 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2429,(R Z7020 u52 52),Z2429,Z2429⟩,⟨Z3254,Z7608,Z3254,Z3254⟩⟩,⟨⟨Z799,(R (R Z4772 u76 76) u100 100),Z799,Z799⟩,⟨(R u4 Z1825 4),(R Z5701 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2590,(R Z7133 u28 28),Z2590,Z2590⟩,⟨Z3506,(R Z7765 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3612,(R Z7815 u52 52),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4834 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z5842,Z1914,Z1914⟩,⟨Z2643,Z7160,Z2643,Z2643⟩⟩,⟨⟨(R Z269 u38 38),Z3821,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1088,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨Z2083,Z6398,Z2083,Z2083⟩,⟨Z2832,Z7294,Z2832,Z2832⟩⟩,⟨⟨Z436,Z4114,Z436,Z436⟩,⟨(R u57 Z1250 57),(R (R Z5321 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2269 107),Z6895,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z2962 121),Z7514,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z689,(R Z4490 u100 100),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5447 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7063,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3352,Z7660,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R Z7851 u52 52),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4890 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),(R Z6062 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2662,Z7197,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),(R Z5125 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2160 u58 58),Z6518,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2859,(R Z7402 u95 95),Z2859,Z2859⟩⟩,⟨⟨Z499,(R Z4182 u84 84),Z499,Z499⟩,⟨Z1375,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1375,Z1375⟩,⟨Z2332,Z6932,Z2332,Z2332⟩,⟨(R u121 Z3048 121),Z7547,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5591 u100 100),Z1726,Z1726⟩,⟨(R Z2503 u128 128),Z7082,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3390,Z7713,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,(R (R (R Z4940 u26 26) u90 90) u100 100),Z956,Z956⟩,⟨(R u7 Z1995 7),Z6154,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z7223,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z3895 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5195 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2219 107),Z6610,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2888,(R Z7442 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5381 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6990 u52 52),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R Z3118 u128 128),(R Z7589 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z774,(R Z4746 u76 76),Z774,Z774⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5680 u100 100),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u121 Z2548 121),Z7103,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3775,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1051 93),Z4988,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2038,Z6294,Z2038,Z2038⟩,⟨(R Z2771 u125 125),Z7267,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4010 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1206,(R Z5248 u100 100),Z1206,Z1206⟩,⟨(R u107 Z2239 107),Z6690,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2926 u128 128),Z7469,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z652,(R (R Z4304 u26 26) u90 90),Z652,Z652⟩,⟨(R Z1575 u29 29),(R (R Z5405 u26 26) u90 90),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨(R u107 Z2434 107),(R Z7036 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7612,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4782 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1833 4),(R Z5705 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,(R Z7141 u95 95),Z2602,Z2602⟩,⟨Z3522,(R Z7777 u95 95),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R Z7825 u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z4842 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1953 102),Z5848,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2647,Z7166,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),Z3825,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1103,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R Z6414 u95 95),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2839,Z7303,Z2839,Z2839⟩⟩,⟨⟨Z462,(R Z4130 u84 84),Z462,Z462⟩,⟨(R u121 Z1277 121),(R (R Z5325 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6899 u52 52),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7520 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4511 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5452 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7068,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3359,(R Z7689 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4899 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1973 102),Z6090,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2693,(R Z7205 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z6538 u28 28),Z2166,Z2166⟩,⟨Z2864,Z7410,Z2864,Z2864⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4227,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1387,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1387,Z1387⟩,⟨(R Z2342 u125 125),Z6939,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7558,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4683,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨Z2507,Z7088,Z2507,Z2507⟩,⟨Z3422,(R Z7725 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z4946 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),Z6174,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7241,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z3927 u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1182,(R (R Z5201 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u107 Z2223 107),Z6630,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7448 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4276 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5393 u26 26) u90 90),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2403,Z7009,Z2403,Z2403⟩,⟨(R u126 Z3205 126),(R Z7593 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z780,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z780,Z780⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5686 u100 100),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2560,Z7120,Z2560,Z2560⟩,⟨Z3489,(R Z7754 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3782,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u93 Z1058 93),(R Z5001 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2053 u38 38),Z6330,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z2807 126),Z7272,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4026 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1217,(R Z5256 u100 100),Z1217,Z1217⟩,⟨Z2253,(R Z6710 u52 52),Z2253,Z2253⟩,⟨(R u57 Z2939 57),(R Z7481 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z657,(R (R Z4310 u26 26) u90 90),Z657,Z657⟩,⟨Z1606,(R (R Z5409 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u107 Z2439 107),(R Z7043 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3319,Z7623,Z3319,Z3319⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,Z5770,Z1885,Z1885⟩,⟨Z2612,Z7147,Z2612,Z2612⟩,⟨Z3534,(R (R Z7792 u52 52) u95 95),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7830 u52 52),(R u65 Z21 65)⟩,⟨Z871,(R (R Z4848 u76 76) u100 100),Z871,Z871⟩,⟨(R u102 Z1957 102),Z5856,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2652,(R Z7170 u52 52),Z2652,Z2652⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨Z1109,(R (R (R Z5084 u26 26) u84 84) u90 90),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z6438,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2849,Z7370,Z2849,Z2849⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4144 u84 84) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1352,(R (R Z5344 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2310,Z6910,Z2310,Z2310⟩,⟨(R u57 Z3020 57),(R Z7526 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4579,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R Z7073 u95 95),Z2485,Z2485⟩,⟨Z3376,(R Z7694 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3694,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R Z4911 u84 84),Z922,Z922⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R Z2713 u100 100),Z7210,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5169 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,(R Z6558 u28 28),Z2177,Z2177⟩,⟨Z2869,Z7416,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z535 107),Z4239,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z6957 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7566 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4710,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5636,Z1746,Z1746⟩,⟨(R u57 Z2516 57),(R Z7093 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3428,(R (R Z7737 u28 28) u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z4950 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u71 Z2018 71),Z6202,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,(R Z7250 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R Z3982 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,(R (R Z5205 u26 26) u90 90),Z1191,Z1191⟩,⟨(R u107 Z2228 107),(R Z6646 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2910,(R Z7452 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4286 u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5397 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2417,Z7016,Z2417,Z2417⟩,⟨Z3231,(R Z7598 u95 95),Z3231,Z3231⟩⟩,⟨⟨Z787,(R (R Z4765 u76 76) u84 84),Z787,Z787⟩,⟨Z1819,(R Z5692 u100 100),Z1819,Z1819⟩,⟨(R (R Z2585 u54 54) u58 58),Z7124,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3500,(R Z7760 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z5039,Z1072,Z1072⟩,⟨(R u102 Z2058 102),Z6358,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7276 u52 52),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,Z5276,Z1228,Z1228⟩,⟨Z2257,Z6887,Z2257,Z2257⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4358,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5413 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2444 107),Z7049,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3325,(R Z7630 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z5777,Z1897,Z1897⟩,⟨Z2630,Z7151,Z2630,Z2630⟩,⟨Z3550,(R Z7801 u52 52),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7812,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1903 102),Z5839,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2637 u52 52),(R Z7156 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3808,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5068 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u102 Z2072 102),Z6386,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2827,(R Z7290 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4060 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u84 84),(R (R Z5317 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2262,(R Z6892 u95 95),Z2262,Z2262⟩,⟨(R u121 Z2956 121),(R Z7510 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,(R Z4474 u100 100),Z683,Z683⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5431 u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2461,(R Z7059 u95 95),Z2461,Z2461⟩,⟨Z3339,(R Z7645 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7847,(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4884 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1963 102),Z5871,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2659,(R Z7192 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5119 u84 84),Z1121,Z1121⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,⟨Z2855,(R Z7397 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4172 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),(R (R Z5349 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2321 u61 61),Z6924,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z3045 121),Z7539,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4639,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨Z2495,Z7079,Z2495,Z2495⟩,⟨Z3385,Z7707,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u3 3),(R Z4925 u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7219,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),Z3883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5189 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R Z6586 u95 95),Z2188,Z2188⟩,⟨Z2876,Z7436,Z2876,Z2876⟩⟩,⟨⟨Z550,(R (R Z4262 u26 26) u90 90),Z550,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5378 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6980 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3106,Z7584,Z3106,Z3106⟩⟩,⟨⟨Z765,(R (R (R Z4735 u26 26) u76 76) u90 90),Z765,Z765⟩,⟨(R Z1762 u100 100),(R Z5667 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2542 121),Z7100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3446,(R Z7747 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3761,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1046,Z4985,Z1046,Z1046⟩,⟨Z2024,Z6230,Z2024,Z2024⟩,⟨(R Z2767 u125 125),(R Z7258 u95 95),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3998 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1201,(R Z5235 u100 100),Z1201,Z1201⟩,⟨(R u107 Z2236 107),Z6674,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2920,Z7465,Z2920,Z2920⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4299 u26 26) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1563,(R (R Z5402 u26 26) u90 90),Z1563,Z1563⟩,⟨Z2430,(R Z7029 u52 52),Z2430,Z2430⟩,⟨(R (R Z3258 u125 125) u128 128),Z7609,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z800,(R Z4774 u76 76),Z800,Z800⟩,⟨(R u4 Z1827 4),(R Z5702 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2596,(R Z7134 u28 28),Z2596,Z2596⟩,⟨Z3517,(R (R Z7768 u28 28) u52 52),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7817 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z4835 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1923,Z5844,Z1923,Z1923⟩,⟨Z2644,Z7163,Z2644,Z2644⟩⟩,⟨⟨(R Z270 u38 38),Z3822,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u30 Z1090 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2089 57),Z6402,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2833,(R Z7298 u95 95),Z2833,Z2833⟩⟩,⟨⟨Z440,(R Z4124 u84 84),Z440,Z440⟩,⟨(R u57 Z1251 57),(R (R Z5322 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2271 107),Z6896,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z691,(R Z4494 u100 100),Z691,Z691⟩,⟨(R u1 Z1666 1),(R Z5449 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7064,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3353,Z7663,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7852 u52 52),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4891 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1969 102),Z6074,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2663,Z7198,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),(R (R Z5130 u84 84) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6522,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2860,Z7404,Z2860,Z2860⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4190 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1376,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2334,Z6933,Z2334,Z2334⟩,⟨(R u121 Z3055 121),Z7548,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4670,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R Z5596 u100 100),Z1732,Z1732⟩,⟨(R Z2504 u128 128),Z7084,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3413,Z7714,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z4942 u26 26) u90 90),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2738,Z7224,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),Z3899,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2220 107),Z6614,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7444 u28 28) u95 95),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5390 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6994 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R Z3119 u128 128),(R Z7590 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z776,(R Z4747 u76 76),Z776,Z776⟩,⟨(R Z1788 u3 3),(R Z5683 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2550 121),Z7104,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3470,(R Z7751 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3776,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1053,(R Z4992 u100 100),Z1053,Z1053⟩,⟨Z2047,Z6298,Z2047,Z2047⟩,⟨(R u126 Z2800 126),Z7268,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,(R Z4018 u76 76),Z387,Z387⟩,⟨Z1207,(R Z5250 u100 100),Z1207,Z1207⟩,⟨(R u107 Z2240 107),(R Z6694 u52 52),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2928 u128 128),Z7470,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z653,(R (R Z4306 u26 26) u90 90),Z653,Z653⟩,⟨(R Z1577 u29 29),(R (R Z5406 u26 26) u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2435,Z7038,Z2435,Z2435⟩,⟨(R (R Z3263 u95 95) u125 125),Z7613,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R Z807 u76 76),(R Z4783 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u4 Z1836 4),(R Z5706 u100 100),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,(R (R Z7143 u52 52) u95 95),Z2607,Z2607⟩,⟨Z3524,(R Z7778 u95 95),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3633,Z7826,(R (R u1 Z18 1) u3 3)⟩,⟨Z859,(R (R Z4843 u76 76) u100 100),Z859,Z859⟩,⟨(R u102 Z1954 102),Z5851,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2648,Z7167,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z291 102),Z3826,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1105,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6422,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2842,Z7309,Z2842,Z2842⟩⟩,⟨⟨(R Z465 u26 26),(R Z4131 u84 84),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5326 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7521,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4562,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5453 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z7069,Z2481,Z2481⟩,⟨Z3372,(R Z7690 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1974 102),(R Z6094 u52 52),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2694,(R Z7206 u95 95),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5137 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨Z2865,Z7412,Z2865,Z2865⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4228,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1388 u95 95),(R (R (R Z5359 u26 26) u90 90) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2344 u125 125),Z6942,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z3059 121),(R Z7559 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4691,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1738 u38 38),Z5633,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2509 57),Z7090,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3424,(R Z7730 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3739,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z968 u84 84),(R (R Z4947 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),Z6182,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7243,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z3974 u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1183,(R (R Z5202 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u107 Z2224 107),Z6634,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7449 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4282 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5394 u26 26) u90 90),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2404,Z7011,Z2404,Z2404⟩,⟨(R u126 Z3207 126),(R Z7594 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z782,(R (R Z4755 u76 76) u84 84),Z782,Z782⟩,⟨(R u107 Z1805 107),(R Z5687 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7121,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3491,(R Z7755 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3784,Z194,Z194⟩,⟨(R u93 Z1060 93),Z5015,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2054 u38 38),Z6334,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z2809 126),Z7273,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4030 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5257 u100 100),Z1222,Z1222⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,⟨(R u57 Z2940 57),(R Z7484 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4311 u26 26) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1608 30),(R (R Z5410 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u107 Z2440 107),Z7045,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3321,(R Z7625 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z811,(R (R (R Z4789 u26 26) u76 76) u90 90),Z811,Z811⟩,⟨Z1888,Z5773,Z1888,Z1888⟩,⟨Z2613,Z7148,Z2613,Z2613⟩,⟨Z3545,Z7798,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7832 u52 52),(R u65 Z22 65)⟩,⟨Z877,(R Z4861 u76 76),Z877,Z877⟩,⟨(R u102 Z1959 102),Z5864,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2655,Z7171,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R (R (R Z5085 u26 26) u84 84) u90 90),Z1112,Z1112⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6442 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2850,Z7372,Z2850,Z2850⟩⟩,⟨⟨(R Z488 u76 76),(R Z4150 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1353,(R (R Z5345 u26 26) u90 90),Z1353,Z1353⟩,⟨(R (R Z2316 u46 46) u61 61),Z6912,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3022 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,Z4582,Z705,Z705⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z7074,Z2487,Z2487⟩,⟨Z3378,(R (R Z7695 u28 28) u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨(R u7 Z1981 7),Z6118,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2714 u84 84),Z7211,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5171 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R (R Z6562 u28 28) u52 52),Z2183,Z2183⟩,⟨Z2872,Z7418,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z538 107),Z4240,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1392 u95 95),(R (R Z5374 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2377 126),Z6958,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7568 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4711,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1755 102),Z5639,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2518 57),Z7094,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R (R Z4951 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u71 Z2019 71),Z6206,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,(R Z7252 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R Z3983 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5206 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u107 Z2230 107),Z6650,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2911,(R Z7454 u95 95),Z2911,Z2911⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4288 u26 26) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5398 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2423 u43 43),Z7017,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7601 u95 95),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z788,(R (R (R Z4768 u26 26) u76 76) u90 90),Z788,Z788⟩,⟨Z1820,(R Z5696 u100 100),Z1820,Z1820⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7129 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3501,(R (R Z7761 u28 28) u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1076,Z1076⟩,⟨(R u102 Z2059 102),(R Z6362 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z2816 126),Z7278,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),Z5297,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2258,Z6888,Z2258,Z2258⟩,⟨(R u121 Z2951 121),Z7494,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4367,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1649,(R (R Z5414 u26 26) u90 90),Z1649,Z1649⟩,⟨(R u107 Z2446 107),Z7050,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3326,(R Z7632 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1898 102),Z5784,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2632,Z7152,Z2632,Z2632⟩,⟨Z3575,Z7804,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R Z7813 u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4807 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1905 102),Z5840,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2640,Z7157,Z2640,Z2640⟩⟩,⟨⟨Z247,Z3809,Z247,Z247⟩,⟨Z1082,(R Z5069 u84 84),Z1082,Z1082⟩,⟨Z2076,Z6390,Z2076,Z2076⟩,⟨Z2830,(R Z7292 u52 52),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),Z4082,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1234 u84 84),(R (R Z5319 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u43 43),Z6893,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u121 Z2957 121),(R Z7512 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z685,(R Z4486 u100 100),Z685,Z685⟩,⟨(R (R Z1658 u94 94) u128 128),Z5441,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2463,Z7060,Z2463,Z2463⟩,⟨Z3341,(R Z7647 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R Z7848 u52 52),(R u65 Z28 65)⟩,⟨Z897,(R Z4885 u76 76),Z897,Z897⟩,⟨(R u102 Z1965 102),Z5872,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2660,Z7194,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),Z3840,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R Z5120 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6506,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2856,Z7398,Z2856,Z2856⟩⟩,⟨⟨Z493,(R Z4176 u84 84),Z493,Z493⟩,⟨Z1369,(R (R Z5350 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2323,Z6925,Z2323,Z2323⟩,⟨(R u121 Z3046 121),Z7541,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4652,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,Z5508,Z1714,Z1714⟩,⟨Z2498,(R Z7080 u52 52),Z2498,Z2498⟩,⟨Z3386,Z7708,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u3 3),(R (R Z4937 u26 26) u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1992 7),Z6142,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z7220,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z3884,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5191 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),(R (R Z6594 u52 52) u95 95),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2877,Z7437,Z2877,Z2877⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4263 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5379 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6984,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3107,(R Z7586 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z770,(R Z4736 u76 76),Z770,Z770⟩,⟨Z1765,(R Z5668 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z7101,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3447,(R Z7748 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3762,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1047 u29 29),Z4986,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2030,(R Z6254 u28 28),Z2030,Z2030⟩,⟨(R Z2769 u125 125),Z7265,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4002 u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1203,Z5237,Z1203,Z1203⟩,⟨(R u107 Z2237 107),Z6678,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2923,(R Z7466 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4300 u26 26) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1571,(R (R Z5403 u26 26) u90 90),Z1571,Z1571⟩,⟨(R u107 Z2432 107),Z7030,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7610 u52 52),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z804,(R Z4780 u76 76),Z804,Z804⟩,⟨Z1829,(R Z5703 u100 100),Z1829,Z1829⟩,⟨Z2598,(R (R Z7135 u28 28) u52 52),Z2598,Z2598⟩,⟨Z3519,(R Z7769 u95 95),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7823,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4839 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1951 102),Z5845,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2645,Z7164,Z2645,Z2645⟩⟩,⟨⟨(R Z271 u38 38),Z3823,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u30 Z1093 30),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2093 57),Z6406,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2836,Z7299,Z2836,Z2836⟩⟩,⟨⟨Z453,(R (R (R Z4126 u26 26) u84 84) u90 90),Z453,Z453⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5323 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2274 107),Z6897,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7517,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z693,(R Z4500 u100 100),Z693,Z693⟩,⟨(R u1 Z1672 1),(R Z5450 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7065,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3355,Z7668,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z4893 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1971 102),Z6082,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2664,(R Z7200 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),(R (R Z5131 u84 84) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6526 u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2862,Z7407,Z2862,Z2862⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4191 u26 26) u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1377,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1377,Z1377⟩,⟨Z2336,(R Z6937 u95 95),Z2336,Z2336⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7550 u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4679,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),(R Z5597 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2505 u128 128),(R Z7085 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3415,(R Z7716 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z4944 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6162 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7238 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3903 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5198 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),Z6618,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7445 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4274 u26 26) u90 90),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5391 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6996 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R Z3120 u128 128),(R Z7591 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z777,(R Z4748 u76 76),Z777,Z777⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5684 u100 100),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u121 Z2551 121),(R Z7105 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3471,(R (R Z7752 u28 28) u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3778,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u93 Z1054 93),(R Z4994 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2048,(R Z6310 u28 28),Z2048,Z2048⟩,⟨(R u126 Z2803 126),Z7269,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4020 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5251 u100 100),Z1210,Z1210⟩,⟨(R u107 Z2241 107),Z6698,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2929 u128 128),(R Z7472 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z654,(R (R Z4307 u26 26) u90 90),Z654,Z654⟩,⟨Z1578,(R (R Z5407 u26 26) u90 90),Z1578,Z1578⟩,⟨Z2437,Z7040,Z2437,Z2437⟩,⟨Z3317,Z7614,Z3317,Z3317⟩⟩,⟨⟨Z808,(R (R (R Z4784 u26 26) u76 76) u90 90),Z808,Z808⟩,⟨(R Z1839 u52 52),(R Z5707 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2608,Z7145,Z2608,Z2608⟩,⟨Z3525,(R (R Z7780 u52 52) u95 95),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7827,(R u65 Z19 65)⟩,⟨Z864,(R (R Z4844 u76 76) u100 100),Z864,Z864⟩,⟨(R u102 Z1955 102),Z5852,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2649,(R Z7168 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u102 Z292 102),Z3827,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1106,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1106,Z1106⟩,⟨(R u121 Z2115 121),Z6430,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2843,(R Z7322 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z473,(R Z4138 u84 84),Z473,Z473⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2306,(R Z6907 u28 28),Z2306,Z2306⟩,⟨Z3018,(R (R Z7522 u28 28) u95 95),Z3018,Z3018⟩⟩,⟨⟨(R Z702 u94 94),Z4567,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z7071,Z2482,Z2482⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4908 u84 84),Z917,Z917⟩,⟨(R u102 Z1975 102),Z6102,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2697,Z7207,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5154 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,(R Z6550 u28 28),Z2173,Z2173⟩,⟨Z2866,(R Z7413 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z531,Z4231,Z531,Z531⟩,⟨(R Z1389 u95 95),(R (R (R Z5360 u26 26) u90 90) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2345 u125 125),Z6948,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7562 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4698,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1743 102),Z5634,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2512 57),Z7091,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3425,(R (R Z7734 u28 28) u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z4948 u26 26) u90 90),Z969,Z969⟩,⟨(R u71 Z2013 71),(R Z6194 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2745 u61 61),Z7244,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1187,(R (R Z5203 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u107 Z2225 107),Z6638,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2905,(R Z7450 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4283 u26 26) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5395 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2405,Z7012,Z2405,Z2405⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7595 u28 28) u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z783,(R (R (R Z4756 u76 76) u84 84) u100 100),Z783,Z783⟩,⟨(R u107 Z1808 107),(R Z5688 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7122,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3495,(R (R Z7757 u28 28) u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),Z5037,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2055,(R Z6342 u52 52),Z2055,Z2055⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7274,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4034 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1223,Z5274,Z1223,Z1223⟩,⟨Z2255,Z6885,Z2255,Z2255⟩,⟨(R u57 Z2945 57),(R Z7488 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,(R Z4322 u100 100),Z663,Z663⟩,⟨(R u30 Z1609 30),(R (R Z5411 u26 26) u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2441,Z7046,Z2441,Z2441⟩,⟨Z3322,(R Z7628 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z5775,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2625,Z7149,Z2625,Z2625⟩,⟨Z3546,Z7799,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7838 u52 52),(R u65 Z23 65)⟩,⟨Z880,(R Z4867 u76 76),Z880,Z880⟩,⟨(R u102 Z1960 102),Z5866,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2656,Z7180,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z3831,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6446,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2852,(R Z7381 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4162 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1358,(R (R Z5346 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6918,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3029 57),(R Z7532 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4587,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z7075,Z2489,Z2489⟩,⟨Z3380,(R Z7696 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R Z4918 u84 84),Z928,Z928⟩,⟨(R u7 Z1984 7),Z6126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7212,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z329 71),Z3880,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5172 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z6566 u28 28),Z2185,Z2185⟩,⟨Z2873,Z7419,Z2873,Z2873⟩⟩,⟨⟨(R Z540 u76 76),Z4251,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1393 u95 95),(R (R Z5375 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2380 126),(R Z6961 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4722,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1756 102),Z5640,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2535 121),Z7096,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3441,(R Z7743 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3758,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z982 4),Z4959,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u71 Z2021 71),Z6214,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,(R Z7253 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R (R Z5207 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u107 Z2232 107),Z6654,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2914,Z7461,Z2914,Z2914⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4291 u26 26) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5399 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2426 u43 43),Z7018,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7605,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z794,(R Z4769 u76 76),Z794,Z794⟩,⟨(R u4 Z1822 4),(R Z5698 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2587,(R Z7130 u28 28),Z2587,Z2587⟩,⟨Z3503,(R Z7762 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5061 u84 84) u100 100),Z1077,Z1077⟩,⟨Z2064,(R Z6366 u95 95),Z2064,Z2064⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7283,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4050 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u84 84),Z5307,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2259,Z6889,Z2259,Z2259⟩,⟨(R u121 Z2952 121),Z7496,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z679,(R Z4422 u100 100),Z679,Z679⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5415 u26 26) u90 90),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2451,(R Z7051 u52 52),Z2451,Z2451⟩,⟨Z3328,(R Z7633 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1899 102),Z5788,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2633,Z7153,Z2633,Z2633⟩,⟨Z3579,Z7808,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42777 ok42777)
