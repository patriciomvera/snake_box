import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158724673543) (lf 57349) (lf 57349)) (node (lf 11208532105) (lf 9150611975841031946284) (lf 11208532105) (lf 11208532105)) (node (lf 1486246156383641610) (lf 1080989269525135460) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2040053) (lf 138003206357080) (lf 2040053) (lf 2040053))) (node (node (lf 11610988677) (lf 864791194214334518) (lf 11610988677) (lf 11610988677)) (node (lf 11216124835161333678124) (lf 1080962874132480052) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311441748167) (lf 138001058430984) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 8191020978444014092300) (lf 3416479) (lf 3416479))) (node (node (lf 100615582834835) (lf 126454038610022) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 1035933474257109050) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564909216) (lf 138001058545686) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424565) (lf 972881984257458214) (lf 3424565) (lf 3424565))) (node (node (lf 999903581619568790) (lf 15033663594) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125907571876035) (lf 105561572851776) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 138001461329958) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633))) (node (node (node (lf 1335443) (lf 126450951569419) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 9150404814656219037748) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756332327052) (lf 125359358984292) (lf 129756332327052) (lf 129756332327052)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 126454038577210) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 1008911881861595190) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 1130484879725854732) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 1071957875780075532) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007063) (lf 1080958479038808108) (lf 119309428007063) (lf 119309428007063)) (node (lf 172627285327898) (lf 126458870415418) (lf 172627285327898) (lf 172627285327898)) (node (lf 1035953273856082082) (lf 138001058578458) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 1071957878195994672) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 131951865348208) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1117012567778066504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 134702523826218) (lf 69826438324327) (lf 69826438324327)) (lf 105563317338123))) (node (node (node (lf 10000343173) (lf 125354795794532) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458404) (lf 1008916279773954100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 1117018059967381604) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056429) (lf 828753600028393480) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 123158725328968) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8412679167994082541622) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1103489670241091596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3277083) (lf 972878684648833046) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161560200) (lf 1080963976596946998) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691421873) (lf 136347898544186) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927719) (lf 138001058627616) (lf 7449927719) (lf 7449927719)) (node (lf 3260753) (lf 1071967774337515594) (lf 3260753) (lf 3260753))) (node (node (lf 55528894275589) (lf 94565114003500) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416071) (lf 1035937873914544200) (lf 5436416071) (lf 5436416071)) (node (lf 7583965233) (lf 1103489672657010736) (lf 7583965233) (lf 7583965233)) (lf 10469851147))) (node (node (node (lf 9740205138888510980100) (lf 1080958478770372652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 119858848055348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729171) (lf 1130480481410842632) (lf 729171) (lf 729171)) (node (lf 17249018049) (lf 7969885227341442498568) (lf 17249018049) (lf 17249018049))) (node (node (lf 99516339658901) (lf 126458468171878) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505339063) (lf 1026920777712959542) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321435) (lf 134702926299156) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 972878685588357156) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 1026930676673052744) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570650179) (lf 1117012567241195584) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720617126) (lf 134702926430244) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359083) (lf 1071975471321563224) (lf 3359083) (lf 3359083))) (node (node (lf 8412526040113556504708) (lf 981902378054369324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 8486529212276024311894) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 138001998348358) (lf 2023669) (lf 2023669)) (lf 98963160465419)))) (node (node (node (node (lf 548869) (lf 123159664312331) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 9150620983040286703660) (lf 12416589989) (lf 12416589989)) (node (lf 14027415749) (lf 1117019166055792742) (lf 14027415749) (lf 14027415749)) (node (lf 8523817079) (lf 1130512371275055172) (lf 8523817079) (lf 8523817079))) (node (node (lf 139271) (lf 1026920780799967286) (lf 139271) (lf 139271)) (node (lf 12953460909) (lf 1080962875072053300) (lf 12953460909) (lf 12953460909)) (node (lf 122610110881943) (lf 1103490769484300296) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 118209782161559) (lf 131951596798058) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 119860189790266) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1130512368188047382) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7969786166841337839658) (lf 3408183) (lf 3408183))) (node (node (lf 158333969637392) (lf 1035953269090599012) (lf 158333969637392) (lf 158333969637392)) (node (lf 125907571875973) (lf 981902379933417544) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164155175485482) (lf 1130512369261789222) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3219847))) (node (node (node (lf 1089541) (lf 126452293746699) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1035926877187293236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 126458870612070) (lf 7449747535) (lf 7449747535)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3288604689) (lf 10201579578) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510664) (lf 1103472078054785036) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326223) (lf 828753600833699860) (lf 3326223) (lf 3326223))) (node (node (lf 101715094446217) (lf 123157383184436) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 15033417786) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 1130512368456482842) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 108864403341382) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 8412526040109193527340) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 123158724952136) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438291503) (lf 1103489672254357546) (lf 69826438291503) (lf 69826438291503)) (lf 10201415691))) (node (node (node (lf 11074117765) (lf 136349912072312) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8855337974269622157364) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 1117018060370149476) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105533) (lf 936849886690279432) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 1080973871933161544) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 123159933534262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454455960) (lf 1130514566540247052) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244321) (lf 104465953980448) (lf 3244321) (lf 3244321))) (node (node (lf 10537361555) (lf 15033663546) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744817) (lf 8412616123096857378880) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 1130514567882424352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 1071975470918910040) (lf 3424599) (lf 3424599))) (node (node (lf 12148056227) (lf 8412580083304722071596) (lf 12148056227) (lf 12148056227)) (node (lf 4899528713) (lf 9150666034429723279432) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011731837136) (lf 1103492971191943216) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 810742494416699403))) (node (node (node (lf 13490004101) (lf 864790094702706740) (lf 13490004101) (lf 13490004101)) (node (lf 7449485359) (lf 1080987067951743028) (lf 7449485359) (lf 7449485359)) (node (lf 729109) (lf 1130488177992351752) (lf 729109) (lf 729109)) (node (lf 1157561459784024256) (lf 5903624713299868942348) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 702645114753925252) (lf 14630977662) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 8855473083357955145782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 1103496267847827476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 1071961175925571620) (lf 3375405) (lf 3375405))) (node (node (lf 846763051944411276) (lf 1117002669220626504) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161584323) (lf 1117015865776078912) (lf 14161584323) (lf 14161584323)) (node (lf 6913040457) (lf 1103492970386636836) (lf 6913040457) (lf 6913040457)) (node (lf 3539307) (lf 7969930296323065118788) (lf 3539307) (lf 3539307))) (node (node (lf 10846928735012479320070) (lf 1026940573351444524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 1026938371241181270) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007219) (lf 138002669437008) (lf 2007219) (lf 2007219)) (lf 100059450884107)))) (node (node (node (node (lf 548875) (lf 125359358771211) (lf 548875) (lf 548875)) (node (lf 828759099600830600) (lf 9150666019036560490540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13624713357) (lf 14630764650) (lf 13624713357) (lf 13624713357)) (node (lf 8523800679) (lf 1103512763743715396) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 1116992773347541046) (lf 647179) (lf 647179)) (node (lf 131954281685164) (lf 1026920777309962294) (lf 131954281685164) (lf 131954281685164)) (node (lf 122609976533143) (lf 1103496267042521096) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 7969759128750899150860) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 131951596912752) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 1080973869248479290) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 1130525562327777302) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 882809991978319914) (lf 3391803) (lf 3391803))) (node (node (lf 12953329817) (lf 125354795581540) (lf 12953329817) (lf 12953329817)) (node (lf 47834058006599) (lf 963880278534307912) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1130517866820010022) (lf 1941733) (lf 1941733)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 98966516727860) (lf 4630585349) (lf 4630585349)) (node (lf 11544125602) (lf 1008911881727377460) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 1117024664016584816) (lf 6375989319) (lf 6375989319)) (node (lf 141303956054201) (lf 1130534362313244752) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 1026926278358106176) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1008916279908171830) (lf 169328347856932) (lf 169328347856932)) (node (lf 136903762043081) (lf 1103475376589717516) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394313) (lf 1080962877085319220) (lf 119307817394313) (lf 119307817394313)) (node (lf 864795044384964764) (lf 1117018059967332410) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1099008066820260004) (lf 1103472079396962336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 130854635896942) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 1008906383632285740) (lf 11476983971) (lf 11476983971)) (node (lf 126458200129735) (lf 8486529204579442917448) (lf 126458200129735) (lf 126458200129735)) (node (lf 16108085478) (lf 1103500667370799146) (lf 16108085478) (lf 16108085478)) (lf 136349643374603))) (node (node (node (lf 13221798021) (lf 864785696656195628) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8412679166894570913844) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 9150666050922397696102) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936815292) (lf 891817188951375880) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1220629) (lf 1026938372986011734) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 119858982273078) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868826) (lf 1130534357749841932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195173) (lf 828755800930730020) (lf 3195173) (lf 3195173))) (node (node (lf 119857237680274) (lf 136349911810106) (lf 119857237680274) (lf 119857237680274)) (node (lf 9445602264933595545760) (lf 900825487046672448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941383) (lf 1130534359092019232) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 1071964476205285444) (lf 3318163) (lf 3318163))) (node (node (lf 12148121765) (lf 7896107278036934131756) (lf 12148121765) (lf 12148121765)) (node (lf 5973286981) (lf 119861129592918) (lf 5973286981) (lf 5973286981)) (node (lf 1153054011731607728) (lf 1103500667773452336) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1116987273641295883))) (node (node (node (lf 221195) (lf 123157383151668) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 1026919678201331764) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130493675550572552) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 6493920523659648335884) (lf 3219847) (lf 3219847))) (node (node (lf 810733705035423876) (lf 131956428963952) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651826838) (lf 1116992771199942710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025113761) (lf 1130491477466808342) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861))) (node (node (lf 1564833) (lf 1080981568782991446) (lf 1564833) (lf 1564833)) (node (lf 15235342531) (lf 8855464081656258527296) (lf 15235342531) (lf 15235342531)) (node (lf 8121098341) (lf 1130525563267301412) (lf 8121098341) (lf 8121098341)) (node (lf 3482023) (lf 8781650087062056714310) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952352403462) (lf 1035951071141085228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 1080981565830152278) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023603) (lf 134706147819630) (lf 2023603) (lf 2023603)) (lf 7114014727)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989262411497479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275464) (lf 8412535051706494795828) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756332376260) (lf 1035953273654001764) (lf 129756332376260) (lf 129756332376260)) (node (lf 7986798647) (lf 1130517868967493702) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961593105863934033926) (lf 117657945423930) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3557187619) (lf 1116992771199549494) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 1130525561388253192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 104465953816588) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507029) (lf 119858311430188) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 15034171450) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 104465954111536) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938201) (lf 126454307209318) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687948871) (lf 1026940575230492744) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929895) (lf 1103512761730449446) (lf 62129856929895) (lf 62129856929895)) (lf 10470227979))) (node (node (node (lf 2483200005) (lf 109961633005640) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 9150449850652492824628) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 8855473108646722584676) (lf 62127843434569) (lf 62127843434569)) (node (lf 1121531563521802424) (lf 5460866824533992112136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422740499) (lf 1116998270905679936) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995749) (lf 8855337975369133785142) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622395033) (lf 134702523580428) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326231) (lf 936853186030469140) (lf 3326231) (lf 3326231))) (node (node (lf 7969714099905612644488) (lf 123157517402166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926222913568) (lf 1117019159478976570) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130496975696117792) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 936857586492899398) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1026930674659786824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 134702523875376) (lf 1974385) (lf 1974385)) (lf 10469457931))) (node (node (node (lf 581639) (lf 123156846280748) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 123159933517876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 131949851967594) (lf 14430134419) (lf 14430134419)) (node (lf 210015244632158) (lf 7305793433487435923464) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 86321931657363) (lf 1117010365533585494) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512780695877238806) (lf 1080987068085960758) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 1103473178103300116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 855780697229885476) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 1035933477881299008) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 123159933616192) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 1103478676735262756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539301) (lf 972888582937837642) (lf 3539301) (lf 3539301))) (node (node (lf 15369412773) (lf 900814490588217388) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 123159664476246) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 16443228344) (lf 811091) (lf 811091)) (lf 123157382332427))) (node (node (node (lf 9887652990688889487364) (lf 1080962876816883764) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446957) (lf 1035926877456089140) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 1130496974085505032) (lf 52232641470487) (lf 52232641470487)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391))) (node (node (lf 1252047976952643590) (lf 125354526982244) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101717107974297) (lf 900825483422728250) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345441441) (lf 1130496975025029142) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260721) (lf 972878685722574886) (lf 3260721) (lf 3260721))) (node (node (lf 1826971) (lf 14631010410) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 8855473088855513284672) (lf 1613893) (lf 1613893)) (node (lf 1621357445350457416) (lf 1130500274633703462) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3539315)) (node (node (lf 127005875298467) (lf 123156846067756) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211819656) (lf 15034171498) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1859795) (lf 138001998397510) (lf 1859795) (lf 1859795)) (lf 1035933474257109003))))) (node (node (node (node (node (lf 90117) (lf 1035937872303685643) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 1026915281496997932) (lf 12416589991) (lf 12416589991)) (node (lf 12175328513094792527882) (lf 1117018066544164964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007269) (lf 138003609010270) (lf 2007269) (lf 2007269))) (node (node (lf 11611119757) (lf 900819991233364022) (lf 11611119757) (lf 11611119757)) (node (lf 11216124826914795126800) (lf 1116991671688314932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748119) (lf 134702926200840) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 8781316788803793485836) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 1080990364607578214) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 105560230330426) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564843680) (lf 138001461198870) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473717) (lf 1071961176059789350) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 131956428996720) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 9150666030031676768320) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 1103489671985922086) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251))) (node (node (node (lf 1597587) (lf 1080990361923141639) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 900818886352912436) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 126458870448230) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 1103496271471706186) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 10201415738) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 8412580088802280210486) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 1130485979237498892) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 882809989965053964) (lf 3244303) (lf 3244303))) (node (node (lf 88520954912905) (lf 1116987276057837612) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 15033253946) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 138001461231642) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 972881984928546864) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 136349911859320) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 119860190232648) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324303) (lf 138001058709546) (lf 69826438324303) (lf 69826438324303)) (lf 125354526932999))) (node (node (node (lf 11074084997) (lf 126454307422310) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458380) (lf 8412616116499787612212) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206729) (lf 125352782151780) (lf 15101206729) (lf 15101206729)) (node (lf 2056381) (lf 104465953783816) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 1026930676404617288) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 8855401025763917086774) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 1103490769752735756) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3326235) (lf 828753601236353050) (lf 3326235) (lf 3326235))) (node (node (lf 1269787) (lf 1116992773615976502) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 7896107289032050409536) (lf 106115691389105) (lf 106115691389105)) (node (lf 6912794663) (lf 138001461280800) (lf 6912794663) (lf 6912794663)) (node (lf 3342673) (lf 972891881070067792) (lf 3342673) (lf 3342673))) (node (node (lf 10773132750418740527108) (lf 1116987273641410604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1080973869248757832) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419363537) (lf 1130511270421233712) (lf 141303419363537) (lf 141303419363537)) (lf 131951865233419))) (node (node (node (lf 1188989884648439812) (lf 1116987275789402156) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 1026943872423198772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 680005) (lf 1103463281693196296) (lf 680005) (lf 680005)) (node (lf 17248952545) (lf 7969930263337716285448) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516071190661) (lf 14630977642) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 8855464076158700388406) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 138001461182484) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 1071957877390688292) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 1035937875927810120) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644392003) (lf 1026943873228505152) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 138001461313572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 1071978769856446558) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 1008923975818592300) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1026938369899003990) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 134703731900490) (lf 2056437) (lf 2056437)) (lf 1080962874132037643)))) (node (node (node (node (lf 286727) (lf 1035945568885194763) (lf 286727) (lf 286727)) (node (lf 11879620745) (lf 1080958476085968940) (lf 11879620745) (lf 11879620745)) (node (lf 15906513099) (lf 126458467958886) (lf 15906513099) (lf 15906513099)) (node (lf 8121147495) (lf 1103492972534120516) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 1035927980054724662) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 1116991672091082804) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 828753600296828940) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 136349643374698) (lf 12282159251) (lf 12282159251)) (node (lf 106115288703129) (lf 123158724673594) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181475939) (lf 1130514567211335702) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 104465954062378) (lf 3424567) (lf 3424567))) (node (node (lf 10805813401) (lf 125354795417700) (lf 10805813401) (lf 10805813401)) (node (lf 15369543813) (lf 1008923977697640520) (lf 15369543813) (lf 15369543813)) (node (lf 16175177957) (lf 1103492970520854566) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 872488965) (lf 136347495776267) (lf 872488965) (lf 872488965)) (node (lf 11544125602) (lf 1116991671687921716) (lf 11544125602) (lf 11544125602)) (node (lf 5302214727) (lf 131956428636266) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1103500669920936016) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 900825488791502912) (lf 5436088337) (lf 5436088337)) (node (lf 819754100241744018) (lf 9150449851752004452406) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709622509769) (lf 1130493675819008012) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178773) (lf 855780696156143636) (lf 3178773) (lf 3178773))) (node (node (lf 119307280490633) (lf 1026919681556774964) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 1035953265466703930) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 1130514567479771162) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 114361961480272) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 117661167575234) (lf 1080987069293920328) (lf 117661167575234) (lf 117661167575234)) (node (lf 110620845065368920025317422) (lf 1103490771766001706) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131951596797959))) (node (node (node (lf 13221601413) (lf 10470228094) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 9150485879449511854132) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430984) (lf 1080990361923174502) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007277) (lf 972878683709308936) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 1117002668952191048) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 119858982109238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 1103496267310956556) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089))) (node (node (lf 14698127515) (lf 125354795368506) (lf 14698127515) (lf 14698127515)) (node (lf 106115288670369) (lf 8486403099391829803072) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1130517866417356832) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342681) (lf 891820491110137924) (lf 3342681) (lf 3342681))) (node (node (lf 15369281699) (lf 8486367059599694495788) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 1080973870188331080) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837104) (lf 1130514568956166192) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 119858310512647))) (node (node (node (lf 13490135177) (lf 900818891721736244) (lf 13490135177) (lf 13490135177)) (node (lf 3154468903) (lf 1117015864970772532) (lf 3154468903) (lf 3154468903)) (node (lf 5973254165) (lf 1103469878763061256) (lf 5973254165) (lf 5973254165)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 810733705035423890) (lf 125359359197284) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490649) (lf 1103500665894404116) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413179532) (lf 109961632792648) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235326147) (lf 123158188245056) (lf 15235326147) (lf 15235326147)) (node (lf 8121098343) (lf 1130514568150859812) (lf 8121098343) (lf 8121098343)) (node (lf 3285391) (lf 7969930297422576746566) (lf 3285391) (lf 3285391))) (node (node (lf 10847144907794593103878) (lf 119858311020588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 8855473100950141190230) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056439) (lf 134704671424600) (lf 2056439) (lf 2056439)) (lf 123157516566535)))) (node (node (node (node (lf 286739) (lf 126458870415367) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 1116987274044571692) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027366541) (lf 1117024663613931632) (lf 14027366541) (lf 14027366541)) (node (lf 8523800663) (lf 1130534361507938372) (lf 8523800663) (lf 8523800663))) (node (node (lf 385031) (lf 100065759707190) (lf 385031) (lf 385031)) (node (lf 1466419) (lf 1035927976698921014) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1130517864806744072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 828759097855049740) (lf 3326217) (lf 3326217))) (node (node (lf 963870386017198226) (lf 136349643423864) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 136901614280857) (lf 1117002666804314170) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459523) (lf 1130534358420930582) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 936853187506864170) (lf 3440955) (lf 3440955))) (node (node (lf 15100813465) (lf 126454307045478) (lf 15100813465) (lf 15100813465)) (node (lf 56630151028807) (lf 8855401035659521736776) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 1103500667102363686) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 1409392645) (lf 100066028355638) (lf 1409392645) (lf 1409392645)) (node (lf 1400994) (lf 8412580087702768582708) (lf 1400994) (lf 1400994)) (node (lf 7449731143) (lf 131956428750960) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284696) (lf 1103503968992739416) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 1035933477612863552) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 8412616117599299239990) (lf 169328347856916) (lf 169328347856916)) (node (lf 119311441666201) (lf 1130496974353940492) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927))) (node (node (lf 119309428072601) (lf 1116991674104348724) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575607) (lf 125352782102586) (lf 12953575607) (lf 12953575607)) (node (lf 1099004218327990436) (lf 1130493677161185312) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 891820490707484740) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121538) (lf 1026930673317609544) (lf 126458200121538) (lf 126458200121538)) (node (lf 1966319) (lf 1130525563669954602) (lf 1966319) (lf 1966319)) (lf 94568469331979))) (node (node (node (lf 73735) (lf 900814493675225132) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 963869283418030132) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151123) (lf 1080990362862747750) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 936853185225162760) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3556941843) (lf 1035945572240769110) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 1026943872557416502) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 1130485979774369812) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227941) (lf 855777398694952996) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397525) (lf 900825489059938368) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595480224) (lf 1008923977160769600) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941351) (lf 1103473179177041956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 936857586895552582) (lf 3391845) (lf 3391845))) (node (node (lf 11611185285) (lf 1008916279237083180) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 119861129756758) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011597390000) (lf 1130525564072607792) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 98959939239947))) (node (node (node (lf 352267) (lf 1026919681288339508) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 8855464075059188760628) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 1103473177297993736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 828743704692031500) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 136354475475064) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150666024534118629430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490593) (lf 1130493676490096662) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801))) (node (node (lf 1826977) (lf 1117010365802020950) (lf 1826977) (lf 1826977)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 7584129097) (lf 1103512761596231716) (lf 7584129097) (lf 7584129097)) (lf 3359091)) (node (node (lf 12282290339) (lf 123156845903916) (lf 12282290339) (lf 12282290339)) (node (lf 7969930299079227113608) (lf 1080981566769725526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056419) (lf 138004682702958) (lf 2056419) (lf 2056419)) (lf 7114014731)))) (node (node (node (node (lf 1204357) (lf 1080989262411497483) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 8486322028001467220020) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362766885004) (lf 125359358820452) (lf 114362766885004) (lf 114362766885004)) (node (lf 7986667575) (lf 1103500669249847366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 14630977594) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 100064014319670) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 1103512759717183496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260685) (lf 891813890684928012) (lf 3260685) (lf 3260685))) (node (node (lf 88520954929289) (lf 123156846313516) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405433594008) (lf 14630600762) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 909828291610361904) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454621) (lf 131951865233514) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 1035947774485250120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 1130534359494672422) (lf 69826572574827) (lf 69826572574827)) (lf 94568200896519))) (node (node (node (lf 4630683653) (lf 117658214400086) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 9150621013826612281444) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153058410180837560) (lf 828743704423596040) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5570224147) (lf 105563317846080) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 9150485880549023481910) (lf 103915996995733) (lf 103915996995733)) (node (lf 136904298930329) (lf 138001058463756) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162395) (lf 1071961174851829780) (lf 3162395) (lf 3162395))) (node (node (lf 7969822190145161576596) (lf 1026920781068402742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 21475369008) (lf 131948912394298) (lf 21475369008) (lf 21475369008)) (node (lf 7449927779) (lf 1103478676466827296) (lf 7449927779) (lf 7449927779)) (node (lf 3342667) (lf 972886383511928902) (lf 3342667) (lf 3342667))) (node (node (lf 29140078338083) (lf 119858310627372) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 1035937872572366920) (lf 4899528773) (lf 4899528773)) (node (lf 7584211025) (lf 138001058758704) (lf 7584211025) (lf 7584211025)) (lf 105563585773579))) (node (node (node (lf 1122313) (lf 1026915283241828396) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 119858847891508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 136347898544234) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 7674728314962298044424) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516071190675) (lf 117657945751638) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1117015865104990262) (lf 101717107957911) (lf 101717107957911)) (node (lf 192420910907470) (lf 1103478675661520916) (lf 192420910907470) (lf 192420910907470)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 963880281889751112) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 1026940574693621824) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 1130500274499485732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178857) (lf 972891881472720976) (lf 3178857) (lf 3178857))) (node (node (lf 15369281669) (lf 8855337969871575646252) (lf 15369281669) (lf 15369281669)) (node (lf 5436416009) (lf 1080987070233444438) (lf 5436416009) (lf 5436416009)) (node (lf 811059) (lf 16845881528) (lf 811059) (lf 811059)) (lf 1026919677798285319))) (node (node (node (lf 1206973497100812292) (lf 1116991673835913268) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695672337) (lf 8855473082258443518004) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1103478674856214536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 1252047979033059334) (lf 1080989265095950436) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 136901614297269) (lf 119859652853818) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345375905) (lf 1103478675795738646) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873))) (node (node (lf 1564823) (lf 136354072854648) (lf 1564823) (lf 1564823)) (node (lf 6778593349) (lf 9150620994035402981440) (lf 6778593349) (lf 6778593349)) (node (lf 1621361843396968520) (lf 134702523793446) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3252619)) (node (node (lf 126456052375714) (lf 8486529189186280128556) (lf 126456052375714) (lf 126456052375714)) (node (lf 972891882211803272) (lf 131956429504624) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1859763) (lf 138002266832970) (lf 1859763) (lf 1859763)) (lf 1116998268757737483))))) (node (node (node (node (node (lf 155653) (lf 1117002666804314119) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 1035922479409578028) (lf 11879637129) (lf 11879637129)) (node (lf 14698504387) (lf 126458467795046) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 138004682752110) (lf 2007221) (lf 2007221))) (node (node (lf 94568470126724) (lf 963870386016665654) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333678096) (lf 98964503085108) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610110881991) (lf 138001461084168) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 12282175639) (lf 1117019161626607718) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 1116998268757737530) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214162190496) (lf 1130511268676403222) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522869) (lf 828759099868315690) (lf 3522869) (lf 3522869))) (node (node (lf 158333969637392) (lf 136354475507832) (lf 158333969637392) (lf 158333969637392)) (node (lf 15369576645) (lf 1080969472141819968) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545428901930) (lf 1130511269750145062) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321))) (node (node (node (lf 1597603) (lf 1080990361923141643) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 123157382381620) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1080990369439416422) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 1103500669518282826) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 131951596798010) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 8486367065097252634678) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 1130488178260787212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 972881982512627724) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349909) (lf 819754098697355316) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559221) (lf 131956428636218) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 1103489671180615706) (lf 6778806309) (lf 6778806309)) (node (lf 3227973) (lf 1071961176730878000) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 7379508371979579588652) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 1026943873765376072) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324271) (lf 134702926479402) (lf 69826438324271) (lf 69826438324271)) (lf 125354526933003))) (node (node (node (lf 13221568645) (lf 10470228074) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 8486403092794760036404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948553) (lf 9150666049822886068324) (lf 16174948553) (lf 16174948553)) (node (lf 2105589) (lf 882806691161735176) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 1035937875659374664) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 9150548930943806783542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117012018962432152) (lf 1130512367516958732) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178785) (lf 972878684917268506) (lf 3178785) (lf 3178785))) (node (node (lf 155032951603210) (lf 100066028142646) (lf 155032951603210) (lf 155032951603210)) (node (lf 106115691389089) (lf 981894682815037504) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 1103489671583268896) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 1071971072872398928) (lf 3391829) (lf 3391829))) (node (node (lf 10773348923200854310916) (lf 981890283426283564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286983) (lf 1117002666804592712) (lf 5973286983) (lf 5973286983)) (node (lf 141303419363505) (lf 1103490772168654896) (lf 141303419363505) (lf 141303419363505)) (lf 136349911810059))) (node (node (node (lf 1188989885118226438) (lf 94568201568300) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3288719403) (lf 1035951071677956148) (lf 3288719403) (lf 3288719403)) (node (lf 679957) (lf 1103464381204840456) (lf 679957) (lf 679957)) (node (lf 17248952513) (lf 5534689831825006821388) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339626117) (lf 131956026310768) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070935) (lf 1103489670777962516) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 882809991575666724) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 109961632628808) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13356277955) (lf 1035951072483262528) (lf 13356277955) (lf 13356277955)) (node (lf 7584145509) (lf 1103489671851704356) (lf 7584145509) (lf 7584145509)) (node (lf 3441003) (lf 7674737355146901635140) (lf 3441003) (lf 3441003))) (node (node (lf 56628540137507) (lf 9150548925446248644652) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311039013063) (lf 8855464093750886432854) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007267) (lf 138002266783818) (lf 2007267) (lf 2007267)) (lf 1116991671687872523)))) (node (node (node (node (lf 548871) (lf 126458467762187) (lf 548871) (lf 548871)) (node (lf 12416491657) (lf 1116987273641803820) (lf 12416491657) (lf 12416491657)) (node (lf 14027415693) (lf 131956025983082) (lf 14027415693) (lf 14027415693)) (node (lf 8121147479) (lf 1103496271069052996) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 100065759543350) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 900819985864540214) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 1103492968507588616) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 10201579626) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184565) (lf 1026930672914726970) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806307) (lf 1130517865746268182) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 972878685991010346) (lf 3522871) (lf 3522871))) (node (node (lf 12953329821) (lf 1080989265364385892) (lf 12953329821) (lf 12953329821)) (node (lf 1026930679425286276) (lf 8412679177889687191624) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974509) (lf 1130514568285077542) (lf 1974509) (lf 1974509)) (lf 3359103))) (node (node (node (lf 1409359877) (lf 1117024657037197323) (lf 1409359877) (lf 1409359877)) (node (lf 11544125602) (lf 98964502691892) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 136354475212906) (lf 6375989323) (lf 6375989323)) (node (lf 8121147481) (lf 1130525566220091472) (lf 8121147481) (lf 8121147481))) (node (node (lf 5436219409) (lf 963875883574804544) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1103473177566429196) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195157) (lf 104465953882132) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007061) (lf 1035926880811532340) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 125351439925306) (lf 12685058205) (lf 12685058205)) (node (lf 130307497435301) (lf 1130525562596212762) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 118760007991384) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 126457260597442) (lf 1117015866312949832) (lf 126457260597442) (lf 126457260597442)) (node (lf 16108085478) (lf 1130512369530224682) (lf 16108085478) (lf 16108085478)) (lf 131951596797963))) (node (node (node (lf 11074183301) (lf 819749700382408748) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 900818889976905780) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1117019159479009382) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 1071957875511640072) (lf 2007229) (lf 2007229))) (node (node (lf 14161240211) (lf 109961364357192) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 1080983769551077430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 1130525561656688652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 1071957877122252832) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 126454307012666) (lf 120407060603027) (lf 120407060603027)) (node (lf 7121298999747529801888) (lf 8855337980866691924032) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526567) (lf 1103500666699710496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 936856487383924804) (lf 3211615) (lf 3211615))) (node (node (lf 125905692565667) (lf 864785693569187884) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 1117002667207360584) (lf 5436416069) (lf 5436416069)) (node (lf 1085498367919390896) (lf 1103496269726875696) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1035922479140667403))) (node (node (node (lf 109961364447364) (lf 963869286505037876) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449468971) (lf 123157382938676) (lf 7449468971) (lf 7449468971)) (node (lf 565269) (lf 1130491476527284232) (lf 565269) (lf 565269)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 810731505810817156) (lf 126458870825062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 1035927978309894198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179297) (lf 1103512760522489876) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 828759099599880230) (lf 3440941) (lf 3440941))) (node (node (lf 1319067) (lf 123159664885846) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 7584145481) (lf 1103496268921569316) (lf 7584145481) (lf 7584145481)) (node (lf 3309935) (lf 8191291226307494019142) (lf 3309935) (lf 3309935))) (node (node (lf 10847144912192639614982) (lf 1117012565899018284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 9150621006130030886998) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 138003206307928) (lf 2023651) (lf 2023651)) (lf 123157516566539)))) (node (node (node (node (lf 548883) (lf 126458870415371) (lf 548883) (lf 548883)) (node (lf 96768164659336) (lf 7379517383576880857140) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906513037) (lf 131956026097776) (lf 15906513037) (lf 15906513037)) (node (lf 8523800631) (lf 1130514570432561222) (lf 8523800631) (lf 8523800631))) (node (node (lf 647175) (lf 105563317338170) (lf 647175) (lf 647175)) (node (lf 3691421747) (lf 100062672142390) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1103500665089097736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 855780695619272716) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929301) (lf 819749700650844204) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 109959619084346) (lf 12953526425) (lf 12953526425)) (node (lf 7181459491) (lf 1130491477735243802) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 972881984525893674) (lf 3473723) (lf 3473723))) (node (node (lf 15101075617) (lf 1080990364876013670) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 9150548940839411433544) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 1103503965637296166) (lf 1941677) (lf 1941677)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 10470228026) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8486367063997741006900) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 136354475262072) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 1103512765085892696) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 105563317682240) (lf 5570207763) (lf 5570207763)) (node (lf 169328347742228) (lf 8486403093894271664182) (lf 169328347742228) (lf 169328347742228)) (node (lf 136903762043033) (lf 1103478675124649996) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277079) (lf 972878684514615316) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 98966516514868) (lf 119309428007049) (lf 119309428007049)) (node (lf 12886466742) (lf 126450951569466) (lf 12886466742) (lf 12886466742)) (node (lf 9003074083391570215076) (lf 1103473178908606496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 936856486981271620) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 8486322023603420708908) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 8855464086054305038408) (lf 1646665) (lf 1646665)) (node (lf 16108085478) (lf 1103512761998884906) (lf 16108085478) (lf 16108085478)) (lf 98966515908619))) (node (node (node (lf 188423) (lf 963864888458526764) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 8855401024664405458996) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1117019159881777254) (lf 14698602707) (lf 14698602707)) (node (lf 210015244697710) (lf 972881982244192264) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3556941829) (lf 117657945587798) (lf 3556941829) (lf 3556941829)) (node (lf 1396180759362289702) (lf 1035951071812173878) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1126020317460381850) (lf 1103469879568367636) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 7969759141945038684196) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 123158188490816) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933327044768) (lf 8412679173491640680512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 1130494776941264932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 972886383914582086) (lf 3424613) (lf 3424613))) (node (node (lf 15369347237) (lf 8412616112101741101100) (lf 15369347237) (lf 15369347237)) (node (lf 4899512329) (lf 1026943874704900182) (lf 4899512329) (lf 4899512329)) (node (lf 974947) (lf 1103512762401538096) (lf 974947) (lf 974947)) (lf 864790088797028363))) (node (node (node (lf 614411) (lf 1035926880543096884) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 9150611980239078457396) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 1130494775062216712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 855765302456254476) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 15033630846) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 1080963974583681078) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345441489) (lf 1103473178237517846) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 1269911) (lf 15034171548) (lf 1269911) (lf 1269911)) (node (lf 15235375299) (lf 1026926276613275712) (lf 15235375299) (lf 15235375299)) (node (lf 8121000009) (lf 1130534359360454692) (lf 8121000009) (lf 8121000009)) (lf 3391859)) (node (node (lf 15503515811) (lf 1080987067414872108) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 125359359737956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056403) (lf 134703329296452) (lf 2056403) (lf 2056403)) (lf 136347495383047)))) (node (node (node (node (lf 1335429) (lf 1117018059967332359) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 819754095341912116) (lf 1400875) (lf 1400875)) (node (lf 129756332376204) (lf 1080989269927788644) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 15033630778) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 7379562420672666271798) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 936849886958714892) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 1026915283510263852) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627285393450) (lf 136354072559674) (lf 172627285393450) (lf 172627285393450)) (node (lf 15504007363) (lf 1103478676064174106) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 936849889374634032) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454617) (lf 136349911810154) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217785703672605851654) (lf 119860190068808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 1103478677137915946) (lf 69826572574823) (lf 69826572574823)) (lf 94568200896523))) (node (node (node (lf 4630814725) (lf 14631010456) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 7896107282434980642868) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 1035953267077333092) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056411) (lf 855765302187819016) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 963880281621315656) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 900819989488533558) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903761928345) (lf 134702926233612) (lf 136903761928345) (lf 136903761928345)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 7969822186296669536392) (lf 1035927980323160118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 21475368992) (lf 136347495776314) (lf 21475368992) (lf 21475368992)) (node (lf 6913024039) (lf 1130500274231050272) (lf 6913024039) (lf 6913024039)) (node (lf 3178833) (lf 1071965575314260038) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 123156845510700) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 8855473093253559795784) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210993) (lf 134702926528560) (lf 7584210993) (lf 7584210993)) (lf 125354795368459))) (node (node (node (lf 1188959098322862084) (lf 1035922482496585772) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 1080983769416859700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1117024657439916144) (lf 14698569875) (lf 14698569875)) (node (lf 17249018097) (lf 7969876220142187741192) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339626131) (lf 15034171544) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 123157517156406) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576329145188270158) (lf 134702523645972) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3309863) (lf 104465954013220) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 119860190478408) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1035947773948379200) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 134702523777060) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309929) (lf 1071971073275052112) (lf 3309929) (lf 3309929))) (node (node (lf 125906229502117) (lf 9150485875051465343020) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286921) (lf 1117015867252473942) (lf 5973286921) (lf 5973286921)) (node (lf 679987) (lf 134703329247300) (lf 679987) (lf 679987)) (lf 1026919677798285323))) (node (node (node (lf 9887652990688889487364) (lf 98966248079412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446929) (lf 9150620987438333214772) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 1130500272620437512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 1117018062114979940) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 123158187737146) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564909264) (lf 1130500273559961622) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413))) (node (node (lf 1826967) (lf 125359359230052) (lf 1826967) (lf 1826967)) (node (lf 11953940559313576148996) (lf 1080969471202246720) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621361844068073544) (lf 138001058676774) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3375481)) (node (node (lf 11879637157) (lf 1026915280154820652) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 136354476015736) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 138002669486160) (lf 1728691) (lf 1728691)) (lf 963880277192015879))))) (node (node (node (node (node (lf 286725) (lf 1117002666804314123) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 8855473077860397006892) (lf 12416508041) (lf 12416508041)) (node (lf 14631395522) (lf 1080990369036763238) (lf 14631395522) (lf 14631395522)) (node (lf 2023543) (lf 1103490773510832196) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 119858982486070) (lf 139275) (lf 139275)) (node (lf 11216124835161333661712) (lf 9150666023434607001652) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804653084887) (lf 1103489669972656136) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 855774098549407756) (lf 3383707) (lf 3383707))) (node (node (lf 14429659287) (lf 126454038773862) (lf 14429659287) (lf 14429659287)) (node (lf 136901614297241) (lf 963880277192015930) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 855780697632538666) (lf 3359031) (lf 3359031))) (node (node (lf 19327623184) (lf 15033663614) (lf 19327623184) (lf 19327623184)) (node (lf 13490495621) (lf 1116998269160849472) (lf 13490495621) (lf 13490495621)) (node (lf 1630361895557480490) (lf 1103490771497566246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))) (node (node (node (lf 106663500726404) (lf 1117019159478976523) (lf 106663500726404) (lf 106663500726404)) (node (lf 90068884478223274941366282) (lf 1026919677798334516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1117019166458445926) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 136349643374650) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 864791191127326774) (lf 12282388643) (lf 12282388643)) (node (lf 8120901705) (lf 1130491476795719692) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 1071961174314958860) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394325) (lf 900818891990171700) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953559213) (lf 136354475212858) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1130511268944838682) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 107764891713604) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 1008905284120641580) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 1035951073020133448) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291535) (lf 138001461362730) (lf 69826438291535) (lf 69826438291535)) (lf 126454038577163))) (node (node (node (lf 10000375941) (lf 131951865561200) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 900818888634728500) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16175079633) (lf 1080989263351119972) (lf 16175079633) (lf 16175079633)) (node (lf 2105581) (lf 891813890416492552) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 109961364193352) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 963870384271835190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9150593986187843141784) (lf 1103492968776024076) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3211553) (lf 828753601639006240) (lf 3211553) (lf 3211553))) (node (node (lf 1270046982567772170) (lf 109961632350266) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 106115691323553) (lf 1008916280579260480) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 1130512368859136032) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 999917876880851032) (lf 3359063) (lf 3359063))) (node (node (lf 11611185315) (lf 1008911881190506540) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 109959619362888) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507191877809) (lf 1130512369932877872) (lf 132507191877809) (lf 132507191877809)) (lf 10470014987))) (node (node (node (lf 10268778629) (lf 819754098428919860) (lf 10268778629) (lf 10268778629)) (node (lf 3288719399) (lf 123157382774836) (lf 3288719399) (lf 3288719399)) (node (lf 729157) (lf 1130485978969063432) (lf 729157) (lf 729157)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 6641530511650192507012) (lf 136354072821880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 1026920779055136822) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373654) (lf 1103490770289606676) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260715) (lf 972881984123240484) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228684) (lf 1080973872201597000) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624713411) (lf 123158188081216) (lf 13624713411) (lf 13624713411)) (node (lf 8121016421) (lf 1103490771363348516) (lf 8121016421) (lf 8121016421)) (node (lf 3457387) (lf 7969885260326791331908) (lf 3457387) (lf 3457387))) (node (node (lf 56628540203047) (lf 123159933452332) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 9150611998930776129622) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 134704134553680) (lf 2007251) (lf 2007251)) (lf 98964502642699)))) (node (node (node (node (lf 286731) (lf 125359358771207) (lf 286731) (lf 286731)) (node (lf 12416589961) (lf 94566456573996) (lf 12416589961) (lf 12416589961)) (node (lf 15906463941) (lf 136354072559722) (lf 15906463941) (lf 15906463941)) (node (lf 8121147447) (lf 1103500669115629636) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1080963976328511542) (lf 385035) (lf 385035)) (node (lf 16174817457) (lf 123157516599350) (lf 16174817457) (lf 16174817457)) (node (lf 118211661586583) (lf 1130514566271811592) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 855777397084340236) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 1117024659184746608) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 1035937872303685690) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 1103500666028621846) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 1071957877793341482) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 1117018062383415396) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8486466154184659615816) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 1103496269055787046) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 94568470216748) (lf 2483101701) (lf 2483101701)) (node (lf 1409195) (lf 7379562419573154644020) (lf 1409195) (lf 1409195)) (node (lf 7449731147) (lf 15033417834) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 1103512764549021776) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 119859653574720) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 981894682143948854) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509721) (lf 1130494775330652172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349897) (lf 98966516351028) (lf 101715631349897) (lf 101715631349897)) (node (lf 12684992669) (lf 1080989262411497530) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820260036) (lf 1130534358689366042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 122058542874718) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 7379517379178834346028) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575462789314) (lf 123158725115976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16108085478) (lf 1130514568553513002) (lf 16108085478) (lf 16108085478)) (lf 136349643374599))) (node (node (node (lf 13221666949) (lf 94568201011244) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1008923976355463220) (lf 103915460059277) (lf 103915460059277)) (node (lf 712787) (lf 126452293779558) (lf 712787) (lf 712787)) (node (lf 1941693) (lf 882809989696618504) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 123159664853078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1117012566570106934) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 1103512759985618956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 828753601907441700) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 131951865233466) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545776) (lf 9150485886046581620800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 1130525562998865952) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 972885284402954308) (lf 3277151) (lf 3277151))) (node (node (lf 125906229436579) (lf 9150449846254446313516) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 123159933796438) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 1130517867491098672) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1116987273641295879))) (node (node (node (lf 106507) (lf 119858848268340) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8486529193584326639668) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257321074708) (lf 1103472077786349576) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 810733704834072708) (lf 15033630826) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 1080963973644107830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345490641) (lf 1130488178931875862) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 104465954029606) (lf 3457325) (lf 3457325))) (node (node (lf 1319063) (lf 1026938373254447190) (lf 1319063) (lf 1319063)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 8121016393) (lf 1103500666968145956) (lf 8121016393) (lf 8121016393)) (node (lf 3342703) (lf 8781587036667273412678) (lf 3342703) (lf 3342703))) (node (node (lf 10847144912193109417990) (lf 1026943871886327852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013001) (lf 1035945570495938646) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023635) (lf 138003608961118) (lf 2023635) (lf 2023635)) (lf 126450682773515)))) (node (node (node (node (lf 548899) (lf 1035953265466703883) (lf 548899) (lf 548899)) (node (lf 101166211170440) (lf 1008906384169156660) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906414733) (lf 136354072608888) (lf 15906414733) (lf 15906414733)) (node (lf 7986798679) (lf 1103496271203270726) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 109961363914810) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 1080963973643714614) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1130522262853320712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 7969786150348663422988) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 900814493943660588) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 123159664312378) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 1071961176328224810) (lf 3522875) (lf 3522875))) (node (node (lf 106113677893785) (lf 1117019161895043174) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687883331) (lf 963880279876485192) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 105563586494528) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 864790091615698996) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1035953265735155812) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812229816) (lf 1130534363252768862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812127763) (lf 1080969473886650432) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 900819988146356278) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 1130500272888872972) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 882809990501924884) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 900819991501799478) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 1080990361923141690) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 1130494776672829472) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244363) (lf 1071964475802632260) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 8855256905078282829868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 9150611991234194735176) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958118) (lf 1130534359763107882) (lf 1958118) (lf 1958118)) (lf 100066027552779))) (node (node (node (lf 319495) (lf 119858311397420) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 963869284760207412) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1117024657037197418) (lf 14430134467) (lf 14430134467)) (node (lf 210015244697694) (lf 1071961174046523400) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1243022085866012676) (lf 1080981568514555990) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1396180759362289686) (lf 123157516992566) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 828759099465662500) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638235) (lf 1026926278626541632) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602263833815416992) (lf 9150548936441364922432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 1103475378200330276) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 1071965575716913222) (lf 3457381) (lf 3457381))) (node (node (lf 12148056197) (lf 8486403088396713525292) (lf 12148056197) (lf 12148056197)) (node (lf 5973352521) (lf 1035951073959657558) (lf 5973352521) (lf 5973352521)) (node (lf 974899) (lf 1130534360165761072) (lf 974899) (lf 974899)) (lf 900818886352863243))) (node (node (node (lf 1155085) (lf 98966247915572) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1026919679543509044) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1103475376321282056) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675))) (node (node (lf 1252030384766599174) (lf 1035953268822163556) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12416639157) (lf 1116992771602710582) (lf 12416639157) (lf 12416639157)) (node (lf 123709622460577) (lf 1130494776001740822) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 936849888703545382) (lf 3244337) (lf 3244337))) (node (node (lf 1564827) (lf 125358956576868) (lf 1564827) (lf 1564827)) (node (lf 8338874188302428700867) (lf 1035933474525855808) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098313) (lf 1130496976098770982) (lf 8121098313) (lf 8121098313)) (lf 3424627)) (node (node (lf 15503646887) (lf 1117015864433901612) (lf 15503646887) (lf 15503646887)) (node (lf 972888033719779464) (lf 126458871365734) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056371) (lf 138001864179780) (lf 2056371) (lf 2056371)) (lf 136347495383051)))) (node (node (node (node (lf 1597573) (lf 1117018059967332363) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 8855256909476329340980) (lf 32438747504683) (lf 32438747504683)) (node (lf 129755929673868) (lf 1117018066946818148) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130775) (lf 1103512763877933126) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 125354526933050) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 981890284097372214) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1103463281961631756) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 972878683977744396) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 1035922482765021228) (lf 119307280507017) (lf 119307280507017)) (node (lf 172627285393434) (lf 125359358771258) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 972878686393663536) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453062808) (lf 1117024659453182064) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848774) (lf 1080983770759037000) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897103) (lf 1130500274902138922) (lf 62129856897103) (lf 62129856897103)) (lf 10201022475))) (node (node (node (lf 9463472261) (lf 15033663640) (lf 9463472261) (lf 9463472261)) (node (lf 11068262641749675245580) (lf 981894682009731124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513271052884099088) (lf 1080989262411546724) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2105595) (lf 7674566185375712411656) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 119860190445640) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 1008923976489680950) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454570696) (lf 138001461116940) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244315) (lf 104465953898518) (lf 3244315) (lf 3244315))) (node (node (lf 7969822190145161576584) (lf 100066027978806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926222913568) (lf 1117024657037197370) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449927751) (lf 134702523744288) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 972888582535184458) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 1026915279751823404) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 9150620998433449492552) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856716849) (lf 138001461411888) (lf 62129856716849) (lf 62129856716849)) (lf 126454307012619))) (node (node (node (lf 9740205138888510980100) (lf 94568201404460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1117012566435889204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981902380672499858) (lf 1103458883646619656) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018081) (lf 7674737322161552801800) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657349) (lf 125358956544100) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 138001058529300) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 909828290805055524) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 123158725361736) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 119859653197888) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 138001058660388) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342697) (lf 999917877283504216) (lf 3342697) (lf 3342697))) (node (node (lf 125906229436549) (lf 900814491930394668) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 123159664640086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 134703463465030) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035926877187244043))) (node (node (node (lf 10537246853) (lf 100065759150134) (lf 10537246853) (lf 10537246853)) (node (lf 11215908654132681342992) (lf 1035926878798266420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 134702523547656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 125354527146084) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 1026926274868150330) (lf 106115288719513) (lf 106115288719513)) (node (lf 1013431976446263456) (lf 134702523662358) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391797) (lf 891817190964641830) (lf 3391797) (lf 3391797))) (node (node (lf 1827007) (lf 126458870857830) (lf 1827007) (lf 1827007)) (node (lf 13490495683) (lf 1116998268758081600) (lf 13490495683) (lf 13490495683)) (node (lf 61030076604459) (lf 134702926446630) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 12416508069) (lf 8855464070661142249516) (lf 12416508069) (lf 12416508069)) (node (lf 1486230763019452426) (lf 15034171518) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9224480056518695862450) (lf 134704671473752) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963880277192015883))))))
set_option maxRecDepth 524288 in
private def p34180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c321863f02fe05ec0bb817106ae0cd416782011a0236ec6b8902ca0671dec3594b85970a2df42d08b78a0631acc3bd86a2a05b320402a8269014a348481680b70d4a3eac07b50278cfa1bea370c009073909fe134863d04fe402c379800b00aa01643368cf91a121b847dd82270afe342a6b8c07100e6346a699c15d200933ce3c386ae801b40a43e5817f02f605c47fe807304da00346ad8cf31a6635c40548435205d00363e590291ffa09b4039817102f605fc0068d3d19fa374c21a89eb204e31f2817c0551c25409e1038dba93d7015401780a31377017404c89bb0d1100363e59029001a3ff40d2826d00e605c40bd817f0c86190412d863d0be617ac11b89eb204e0b7419a81fb066e09fc2ac86f31f7619b437082270afe342c02a8d6aa04f409c4f5c0a9015a27ac6a5840d1a91409e1368073204e1bcc336869f205b34046f78055086a0262813c26d050616fc6f489eb081a37927fec17102ee05ec0bf8d9f1a3633e46d98d3904d201c402a84350152026434f866d0de6368c13482dd066a0cdc2de828496371dac36049eb8c7a27aa006c177004a190c320902904b61f2c31f863d03e607d419a833702fe05ec0b8840706ae081c2e5800d163633f46798d0b046e27ae2bf89ea963701546b5857f1636283c505859d14092c6e2bf842f0c7a2c6c2de8c0c963734f463e80a3163500360068cf89ad709b40398dcb1ad635247138237015210d4805400d9a72367c68d8db31b5e02a41348071016e10d400647cb8c8619043e58ffd19a2409c815c25b205306c4119502799a2375c6f950178a720e826ebc3431b370b7419a4cd19b36409c6eb90290f9633441258db704d601cc02b817f1c6e400c04c86a30cea1b6480682cf202d40a68138dd702e235440518c9d02f640a480bd017066940a62fb85eb041e0bba813cffd1aea366c0d187cb046a05dc69780712052409c05481711aa140a6801817f1c6d409e13380570132402c35183370cea0cd436c82cf03d13ff666887cb046a09341288db71bae01cc132817f02f605c471b8d131aa2400c02a80a901321a8c33a86d91ffa366c805900d066e0b3c19a4ffd99a21f2c1268db700e609446eb826502fe38dc801817b1a2601540b88d510152026434f866d0de608d413f83371ffa0cd248cc9190da9408e3c386d499a333443e5902102e2354404e806f0c8619048118db704c205fc0bd8e371a2601548018439013209ac0fe8d9aa04b1e2435e502399a21f2c81081711aa202740378235049235d401a81771a5e01e434a866d0d7605ec68980b7028940863218641203f097c131901d835608ca80dc7870e4d19e63c486a0801b051435e86c10ce219e43508739013200341ff47cb8f9637ca718c6c10ed61ce258dc05500e618f421c8099043e088458d47cb845e36dc0b88d510f96375c1a18335059e0b7c16e8d131b3601540d3826b0412083c0f48d75193a1b5401780a31c4319b4344805c8f9708bc6db87cb046e35d46a8820d193a014c054826500e605fc71b90031c27026421cc69f0cda1b140c343938152015c0c286c50d921b2c33686750cf21a7c36a868d0df202640f5806500ba0a1429c8393087200c47108e311f2e384a80cc6b50ed61b6a714c0f700ba278635789198f0e1a223e5c63d0f9608bc6db85f50bd605fc0bd817702e238dc6898d2f016e24647148fbb1c42127423d89e0a02f0d0c6f950158cfa1b72809c19b0a0540463c887638f161d8a807c6dd013219f4353500d834e07a2805c27f20130264803c6f313771e1c34f49199a5e354480180710c8618f44f589bb044a24640a281670d7a1b0433886790d421ce41ff809906ba02ac70984131c6140160238084a00718f4218842d1c423eec71450018be617ac0fb855a9fff07647dc4ffd85ba37ca7fdc4430b911c362db85ca8d0b1a143864fd39fa61c3a7fcc1e305a93fde7ed86878d0e1e327fac10905dd3fce30486569f9b3f343874ff1852e3fbe31782b31fdb1dfc7f5c78b0dfd3f9e3028fe68d071e04341871f06751d1e3a386878d0e1df43174fe9865a19427f3c2a1058d3f96300865d0c693f8e300865d0c653f86304862e9fbf06bc0134fdd8d0e1c6a7edc6150cad3f6619e82d71faf1c6c383c78f0e0d1c06380833d0d061c7a7eac78d1fa71e3c37e4fd1852a0aca7e7c06b07f11dde3bb85de9f9b1e3c3be4fcb8c0218ca7e4c19b0a093f1e341870b05ad3f163c787469f871e0c3804fc18042008c2904fbf8be617947c34fbd8c2a0b527ddc36d080d3ee63028309064a0b127dbcfb71cc60f04730463b8cbe18ea7dbc3d7078a397a7dac2831f671b543c386f29f630eb431183aa9f5f048c0364fad8e5a3eae3b586b4835f06b40d785fe892b188c1d6849488bf030c22f4fa98bda17e424b4f9b9f3610f27d3c6610c753e9630e86389f4704c41f6806c822b04547d0c0bd01d13e7e25b863a9f3b180431d4f9b8e4e1e1c39e449b893617bc24a44ef89de19427ccc60503b214da7cbc3df1f2b0d941d64f9387ce0eb27c8c3eb00d93e3e1f383aa9f1b0f9c2254f8b88ae11642fe85e7058a073e0ef81cf004d3e2619786509f0f0ca43284f85836208aa3a9c78b0ea53e0e32a8f818efa3dfe3c7878c9efb128c5ed4f7b8c1e18ba7bcc62f1eef175c1584f75853a0c727b9c1b103f5) (ReplayFast.packedGroup 6 0x8bc3f987f11b4e41dc11b8d811ac6069c1068229190a1b94835877b0d1a017250ec21f1a461aae0bb8d21208a228a10fc21f02ee348410f829f8c7a4114471421fa0e60a7c387878f0e36087c6df8ddb0412358c19d8a1c843f41cc69181751a0608d41178da7043e0a7c387878f0dfa08dc11c8cbf20d2338c05886ab20f70a5c1585073853e1c3c3c786fd046a0a748398177045e369c10f80d71b0241e66ed907783fe080c6b182371b7d035e0bb8235045e369c03981751a06376c06b8237047636fc1078c8502f205b47018d4313d610b4218842720eb40fc6fd50659bf610bc70240d79bb608d46b182b1041a08246428dbf01ae32fc11c8da70cdb06ac11840d7814a41ac0ba8d0320d2338c058866d20ca035a839c29d059e0a7c387878f0dfa08d4691822f066a346c690904506120d0c68f8237056221da838c22f1b4541be1ea803100c128762f185f30c8214c48378aa715c206fc50e506f85fa0bdc51b81bf16dd41b62b88c42a0af05b41a9429f863e0c8414f829d052e087c35546ad9a660d5a355c6ad0d5605dc6348d21041e083468f82371a2d1aae6918c8520ae32fc0ba8d0320d2338c02a80f70d5e1ad43c3876b0d561b6c06b900d007236041008d62a0af08ec11c8d63041636fa356d0571a461ab40b68d428d5b028c835805300ba1a2434587870f121b54356900d1b02035c65f823b0472358c0fe8dbe81af41a406b8ce2a0d318f4834506b8c7a00ac0168cbf19c641a605f815902a1415e029807302ee05ec0bf817119de34b468a80a301ee1abc35a87870ed61a243528099086210b421390571a55287617e83091439419e14e831e8f1b1e3c3c68ff2a0cb1ab43c4868aa0c7346c2bf8d2a850f0a1c13886430c7e418c81c8334a0c70a1c82c85f70bd641860bd82eea0bf17cc2f5905b8abe16da6bbc26504ce35da82cc271010e190c31f8d8d207305c41ab4d8d866a07dc2db4287845e09c431f86412072021c0b8817b02ee05fc2db85b31ae216e42e984371b1a081c0fb8555208e0cd419b82870dee1dec346905b19f2319c688826500a64164804505ba08e326602a905d04ca402482c8e1d20b6326282ec05518f236b482dc3c900c94166218842d1916415c70a4d8d8c7a17cc2f58cf71aee34dc6cb855f00aa09940548fbb201210b46c642e5886210b41725039a08a417482c817103c608bc2f985eb20b6027c05680a90b6e329c6a590390abd417682c8171045e411c82dc26703c6015c2f985eb02fe16dc2d985b902ee157c6b8838f20b64024829842d1b65416e13380570b6e16cc29c85b91f6a19c282cc271010d413e14b904ea0af40fc82ac02b00b9414e31e8daf1f7636b2828d03f1b9700ac03d4d918ef61b626c4c6c90d031dec346466d80ae1a02172cd8d1f76362207ec055013240c407e4087801a1f2c31e85f30bd6021c0bd866d1b96363467b8d911f76158c6c4904b1aee01cc219805504d2190431f85cb0b7a14fc1729008a09f0ac47e9831ea09b1e3c387504b8c7a08cc0128406a0930d9c210407d80de08f403e503f8c7a3eec81f5047815202946364b8596ee2e142ce8b80a08b0c54821c303066919b63368dcb8f96021c00686410c7e17cc2f585cb0ab616f42a08dca9f5f11d45e846ff80823eba336c00d0cda35f2340c02d00b919b63e5800d010e05ec8218d770afe19b469b8345066a0c1417b86410c7e17cc2f585e30b96156c2de8c4b1676315c5408b850ace0a5c19e8c3f0e3a14c434081b90dfe0ac2336c7cb001a021c0bd90431aee15fc67b8055085e01d413486410c7e02a404c869f0cda1bcc2e585bd050a0cdc19a83031211410e67b8055085e01d4134822f046a05c469b8cab815232aa820c7890d2d402680482829b2302b404f8d91081a32ba81fce19081a331281ec63d1a3234ac2a48fbb1a5140ee02480848dc701cc02b81a70ce2089c36b87890dc540e601f83e700d940de0cd8356a06b015c33842e585ca312a7fec03f0109373e48f892d037e26226e5c63d180d19fe39880990cfe1aa26e1c6a3013119d604c869f0d4619b433a86890e561b8637080609ad71dec3954cbba04e0a0a33ec1a1046519c60d381ea810f05ec04344018afe1002172c223166d021e67e8d6b010e32ec3e582e5001a35e413785f30bd605fc0bb81711ba6347c69e80b70156028c6e78c7d0cfa08342ad85410ce119f6321863f0bee17ac1778357066919c602b8d5b034607ac36b86dd0ce219f4337872f1b960d6400c803d0826370a6e5c63d080e3e4c6e58dc71b770d7c23d83a09ad71f2c172800d1af209bc02b81771a3e01c404c86a30cea1b642a081eb0342069c1198d9e99771f2c172800d1af209bc02b9021196e08bc6cf8cbb034e09bc02b86a30cea1b642a081ea997701bc0b88099013a34f2172c63d085e10cc6e58fbb1b8d02562bf835f080500363e58ffd001a05c4321863f012a0d5c19a82e502fe36ec1368073197608e404f8def1a0210d402a8cab81321a7c33686f30b7a0a0a04ac26d00e6408411781ff05ba081c19a833702fe05ec04a8d6b04fe329c6518cab13d631826b5cd3d1ab631f44f58cfc84ff01cc11c809f04fd025631e8095085e10d42198d6b1f7638727fec00d204208bc7fe87caa05b017400280f68deb1a5c3c486f4801b00340ff800d2052)) (q (ReplayFast.packedGroup 6 0x32660298cab0d6a1dac36d86af0f0e1a240518c99002601741378007005e329c6a4c1ed1a5b14e42db4ca79b6e09246ba4c99814627ae13580128d2f1a5c3218183011e059c355c0530d5632ac35787870d121ad43b586db0146014c009805d04ce09ac1378007005e356c0f68fdd0a7216dc6db46ab8146023c009826704d6347c7ee8d1a8d2f023c0298d1900e202dc65586b30ef61afc0a240919b2e05fc6c0408f82ee023c6c086ab02da05e40bb8175205236ec34b8091086a10c480189eb0b6d1a5e31e85eb0c7e17d4039806f00ea32cc6d790531f76103423d849d0a062022048d02902ee369c0bb906b02da016c048904702ee0244110822580a626ea110c2651b7d02466dd86ab0286035c0b6817902ee05d402985eb0c7e17d404882210d2e026413682251c0a16dc2d985c70aaa140c24e8df908f62c5a34bc0531c4108860a180d702da028c0538d4b194e103464c8d488123050c06b80530136024411089ba8123026c6dd80910d5605dc02980791a5a1a6434b83b50ef61e2435986a101f60264238847b04da37e47028555076136ee0bc81771c0502460bc81770122380a671c42b085e387471b8c598aaa16da048c08f02ee02446c0472780a641ba172c63d05c902468148727012210b421a84270862400c82985b70b66155470a8e19207e10242e3802b1c12371c1ea82391a591c9e0b6817700a636ec39387870d1231640178d430146017264cc57f1416354262cc17718b207fc6b14c5982ee358c0bb86ab2052368c6dd872d0ed61ad4395877b0d461c9c3c386890d2a0b3c0a180d702da05e402d863f0c8206a40fd81fd18b2379403a857f20ee16cc2aa85b90ba610dc6a18ce31b7e028c1108c98a0ff18fc32089eb0b953166355814301ae05e40ba863d0be617ac31f86410bea3eec24e85590b66174c62c840d08f63314037809b1b95316631f86410ba6178c62c816d0c8618f42f98407081a1024011825f0a5e05440f0816b01c2226442a82231b4536ee355805302ee0b3c6dd90178c7a37ec7dd84071bf200941ac847b202e07ea6ddd0290286035c0bb8dbb20fb15fc6d350779aea07fc6f94dbb8d5605dc70285b700a614e46dd89eaa0e70ef41ce46e180a616dc2aa85391a120f2437050478146411c69e506da01a07a4714c67d1a71004e029902d0ea21b740f48013000e38a2816c0530d221adc8165069886a400a047c08f0d5705dc3554e219c421a7a82fcfdd1945416631e842d0862342c7dd8d08811f05b40bb805320d6350c051805d0d121a2c3c387890d3e1abc34b8ce3011e099c1358dbf1b4e08bc7ee823500f232fa671c17702da350c05181791c06014c31e905919c602c407c847b1bf23eec6fd8075085a026282cc17702da350c05181791c06014c8348cbf00de02642168427086241446fd5057a0661afa33cc019013219e43374d9f82f60baa6adcd5b203a367a822c2df140909260d582488e4b1dec3924fed8d520e7c398c7190e613f76125822e9f6b1a8404c4d8d941e0cfa124c249046136266c481849a5b014c04d807900be33463408698995702dc07b4c598c8618f400d804d00920544627c16d02d52cee19d8a36966b1e44388c78b0e212c0e02980a3030a03dc565d0330d911b9e3b586e6952b1d0c38c869c943b094481d4a0f8f021c7a505c5c70b6528161a183348f031e0c3c049c18d4e02623a2cd230d5705d468142298f161d1210fc2970565035e31e80d7043e08a435581751b7e340c02a816d1a8602a40bc8e031382369c1199029004a360420382671bf601d421690090b7227f62d985bd1c092706054807304ca270470285b30b6e16e429c90090dc610c46c089eb8aaa37e24e0c435138127362038dfa938309940398caa90bf07fc6ed47f38466369a355cd230453087c06b808702ee347c1148d1900ae099c35583350b6e0b3c0b885390b6634540f785b901523ed2355c21f01ae05dc68f8229010e0cdc68c826700ae18f40b8817f1a2a417c69680a91f7634ac03a842d201508a614386430c8240a482c81ff04b5087e06b821f02ee035c10f8229066a0d0c690422981ae08a410f85e30bd618fc355828906860a3c1178a0b1a361fcc0fb8635140a15ac50647f39a3209ac37185390b3a16bc66846ab81ae087c2f185f70be617ac320817b0d560bbc8228209060a14c447c885f12160a2c2b889088d5705fc696817b19de05c468a81fd040a36348148d1718d21f2c68d8d71086a09b44f54229843e178c2fb85f30bd61904507828b0512316419a817b04521aac177421f843e348a355c1fd03ee14c46278565188508a62f185f30c820824182853120da316a10fcddb02ea17dc2f5820305e618f410f8acb045209c414e870f063d087e2f985e30412190429886ab040617ac4e68b6f05162df42b2821f16ed1c3e19d8fdd0e1d1aae1448317051e282c4fe8571141908a64e0828b0d56376c59d85e30be617ac3208203041214c45968565166a087e2d9855a81af035c0bb8a1c81af08a410f80d71a451fc60fe82ea81af376c0ba82710bc617dc2f985eb0c82080c10482f30a622a5459680d716060c5c1478b3d0ae22cea06bc235045e05d419d8d031b4e360438e826b05a23fac06b4229843e1aac50e8dbf0c8618fc114905716051b967f682b08453376c13b8273046a) (ReplayFast.packedGroup 6 0x2440bd808f04fe348a169c4350696023c029863d0742035c68c82d31ae2346c83180990afe3eec20386a3207a34a41ac83670ef6349c395907285a7023c02982331fba00940d08ca500de00ac04c83630d3e14e42a487871a521a2416943a1886a0d2c0298071013209fc34f87870d2a02440bd80711b4e08bc7ee823505ca32fa13fc4350696014c03880990d461dec36c86a10f121cd435e869f0f0e1a54048817b0c7a09fc20383a106ce10dc206859f087241422cfc0711b0a32bc018807a8873014c2a486708743024431e817b086a014c03880990d421e2435e873504fe3eec34f87870e7a37f46fc83c3087509fe03884351bf615fc13f434b812205bc0bd81e98146350a048c1850026023c0298cef19ee3444038809120b207a467c834b1a2609bc2a08363014a026c82f8cfc8697004c0478cef030a34440f48cf919ee08bc82c809100e2014c2db85b30a720d2c1b18267051633f21b1d00f03d507a600981851a22416467b8091011e33bc038805304d607a468985b70b6614e40f586dd0ea21a9c04c834b814a029c67e85c71a1907a60098cf704d606146889059011e33bc038805303d2342c2bf8d0302e233c405180990d421e2435e873504ff100c00a814483d302440478cef00e2014c31e8fbb080e3424011801f06b20d9c2a48d0500620ef41ce87290e561e243bd866f0d46006404c80b30146026c6698cf119463404092815d01d10616009817d02fe340a048c1a1034e08cc67c4013830a004c6a180910fe603cc19c839303d2014c6ed827f069638141d08dbf014a0d8a1d0c5b30c7a2bec5af828b045e27141118da68697023c69180710fe6014c31e826f086a0d2c6df854103d61b743a886a70e5e02641d0809b1bf632fc7ee907d16bd0d2e1378053014a026434f86a30f0e1dec37986d9050a07ac2dc85990a722e1213fc08f1a4601c43f98053031a0d2c6df80a504ce0d8c7028435201608d41178da704fe08dc65f903b1ac50d8e13385b70b6614e42dc81eb1f660a120c2c01303d2024404781711a2a06141b1826704d609bc69e8d391aa208bc14685b286c7014c6a083431a7a02941b18d510b6e16cc29c85b9050a1bdc3bd86d903d619c471443638b2e021a0f4c013011e0ce40f48d2302e2345219cc17302fe350a0f4c01307260cdc048818508721fcc03880530c7a07a46fe80a7084e026434f86a10d461e1c3c4877b0d121cd436c81eb0a7216dc70285491bf23eec6fd83ff06b20024169c3ad05a30ed403041e983d20b4c16887f3016e014c1b181eb0dba1d4439783a11bf610b419c43a18c7a3eec2038df906b211ec21883a086c714e42db85411c090ce603880530d4e19ec04c80a519320ce400c871d06c20d8c1c8c78b0eea177a0f4c7f300a610e41c881e88873099c135826f1b7e369c21c8e04830b02440098171066a0b3c0c2826704d609bc69e8d391aa210e6117828b0b650616029818487231b743a883908727380c0b88d4e87231adc655418599561ad43b586db20d902460098d3702e23602009cd770722004c0c28091059e28146be4185872235dc00980a300a618fc32080870b66174c6c4805d0e4e00ac6c28413195d004e0bf80a300a6004c0c284390d921b2c3bd876b0d1a1acc36c86a50df20174029800501f211c4051805300ca0ed41c98d5b1ba609ac338847b0a720ec46e34393800e000c051805304ce0a1404c81eb0b72167c2d983928873028c0c44185814610e2009c013059e05fc0518a051bde06146af84399b1227aa0c2c08f1a4201c405180530492368c0c2843904d61b2c04c876b084e10b4218869b20a237924f5c05313d50e466bb808f0722348c05b8b02872335dc1c88d80996f1a0437b43918306023c05180530c8618fc6918ddb0fe601c405b8d1702ce32dc0c283530d921b2c7ee877b0ed6369c339868d0d661a9413580f9013211c46aa805f00320ed41c88359075637e26aac02f0412358a68bc08f1a4601c43f980a300a6345c6aa8dfd0d5e00a4015802f006232fc6b18df7010a287411a84111b7e37ec1338423201535de19b8cb701211abe0478d23016e01c40c180f30302028c029863d0c7e017c34487870cd61abc00c80f906b211c420384e71bf614141ae835f1bee37e46bac3e10755355668b8d55193300ac0188c99197d3556051805300be352e346877b1a931b240c347f38342069c3f94d17830603cc04781810c7a0ed468b8dfd1a9237dc1de83d31bf2380424284e909cd345e1e183d91a2e37e42428e009a93023c69180b700e2060c07981810146014c6a480f90d5e1e1c34a84131b9632fa6a4c63d08e2139c2748e0108ee329c6fc4cb7811e0b3c19a8d23016e060c07981810146014c31e81870d921dec34686b30d5603e41da847109ce345c6fe84e91c0211dc1e98cb69a2f0ed41e183cf196f37e46fb8ca786ca0eaa64cc4131bed1aae051869780a60192048c0a3011e014c34b80131a3201c465586af0d6a1e1c3b586890d4a024404c86ab1aaa27ae017805c8d57028c029805d005200ac6578a1d010a35e41268d7685cb00ac03c409185ca0242009c0a3011e329c3558d1f0026345c12489eb1a35004e051808f00a6068c009902d04de1d4469786dd1a911aae65386ab0146014c65586af0f0e1a2464c9055196d329e05182670025))) (q (q (ReplayFast.packedGroup 6 0x5cc1c9818501321a843c487351bf2316411040958122023c00990291ae2014c31e809502fe05f41c982d107423eec20086bd0f121a8483280988803051405b8d0285a3004c04a8c5907410256009902905a2025404883930f9609b40328dd71b450b4604a801300ca02440c2808f205235c402980990802375c0bd87cb011e004c8148d7100a6026435087890e6a18f426e868d1f760b4400a80b70806342a168c68d09ba18f47dd808f002640a46b8805301321a8c3bd86b30d421e2439a869f0f0e1a24680867508e20b442018de485a3014c1ac800905a20eaa346c0911bc1137600990291b45100635087890e6a35c4110c63d1b4e38146fc8fbb080237ea04ac01300ca02440c2808f205235c4029809504421d0c0bd871907261aa404c43a182fe02446fc439384fe09b46fc8c591c0909fe8148da684430194009808f0302375c0488c591bc1061631e822120d238746718184844316cc62c85c71c3a109c70c40958122019400985b318b216e42e3827f1c3102460478013205235c40298091072602546978d1b0d1a09b404c409587420254048838f002640a431e85eb0bea060c0b881730442369c70284dd1a06127423d86af9bf615fc5e843a1812a0e4c048808f002640a46b880530742026435a838f0c7a17ac2fa849d03021abc3e543a1812a01940478013205235c435087890d7a051405b83a11a051ad60bf8da704da381204ac3930122023c00990291ae2014c0bd8da71c0a09b404c86a10f121cd426e80951bf513760478013205235c41c98053012238146d3826d013218f420384dd06ce37da357c26d19f236cc23d8bd10b4a2f4a353c0990d3e1e1c34480608d1b0244047863d01ae101c26e83671a4d19ee02580848ceb014c07c467186ce101a06bc0132052023c06b90631a5d100e2bf840289bb1a7c3c3868900a600c41de805e8727024421983398f963812048c0650b66171c0488431084a38b40bf8dfc81230194009808f0122348c6eb8d20812301942d985c70b7216dc29c80530792024411083391a8637f40b78d0308f63e6c1cf433980ca004c6eb81711a81088619c839281230f2403285b30b8e16e42db853900a6088426b817f012237f426e8f9b0739167e3c3873d0881137600480170d5d088603280130442380c6eb8dee84430f2403285b30b8e16e42db853900a6167c0bd84dd016e08822cfc63d1bfa110439f877b0e560e741ac835f139913760c180650026023c0c083a19bae3402169c6810e7d0886029822080cb004c047805300ca347c6df817b02fe003467e8dd30b6e316405b85391b8e0f24218822188f603e47d6839e81fb0f24029867480cb03f400985b70aaa14e4032808f205235c40298339044234e46a18d471a9e09940bd83c9086233c404c847b1fd90886032833901fa004c2db85550a72023c8148d7100a605bc0b88d03044237e470183c908f610c433f839e81fb01940478013205235c4029800d044203f20c2cfbb1c4d03f619c8d431a4638146d38e0302de0d2c6818099016e1a843c4873508020d2c04c86a30ef61cac31e8dfb202e3eec1678df908f603f2032c065002616cc00689fd002601942d9800d030a40a483c8da6830b004c81480650b66003411086430306023c320818500ee059c12f8920830b38140c28429085e10cc83a4185811e004c8148d7100a64022032c63f0c8201942e540919c0605f468140658122023c00990291ae2014c31f86410b6e15542e9818505a6099411c83a102fe3334032840d0d12389c3c38ce308731a7c04c43a1830a0b4c11c863f0c82004c2e985b70aaa01940c282d30472099431f86410026174c2db808f205235c402986890f0e1a7c04c907f085632fc2068dfa80cb014c0328727079238242098cc485a7004c04890291b6605fc6d341858c7e190400985d30b6e155404885b9011e40a46b880530c860b4c12f840d030a36cc6d68daf02fe10ac1109008830b18fc32080130ba6190c81482d304be103404885b904ca0e840bf81848743004c2db8555011e40a46b880531c3a389c215900885a7004c2dc9029050e08840c2c0130b6e15540298df907920a0c37d80650ea21a42048c183002640a404786430c7e19040488427086a10b4218900320a616dc2aa85d31c2a1034204903f088a059c12f8e0904720f5448b40918b7218fc32085cb011e004c8148d7100a60244110885f030908861108da6830b40246d382371ac5024600985b70aaa023c8148d7100a602446cd833705a609940c2809885a7004c6cd833702f640a402d8cf91b124172048c01302f6060c81486430c7e0d5c19a82cf012209946d14091811e004c8148d7100a6026434f86a30f0e1dec344872b0d661b846558d20802702440bd80131b0109fe1ed8440830b401c142401385a609fc2db8539012205bc0bd81850026014c3a28d430fe6380c03880a306c60d2e31e842d086237ec7dd8df885a709fc2d9809102f60d2c133826b1b4e0b4c6df434b812205ec6c042d3851608ba13fc09102f609fc702826f1b0109fe048817b1c0a02440bd81851c060d2c048817b05a609fc1d08d81087205ec3f94439886a014c03880990d4a1dac3a7869f0f0e1bcc0bd83630a9214e421a8df91b4e36fc119822f004a08d41d9828308e2167426e43a1812205ec0478d2284ff) (ReplayFast.packedGroup 6 0x30c1d982e38a9615442ff42db85b60b8c666c37106de17fa662c32d058932fe48c86a4995f0f941d84cab817a045c0744ca58bda18d2651c2a1058932761f4806c993300ac1e78c978ee2017a649c743088117162c685c50ca1323e04d802b00b9322e2c68650990b03a407880c1058932061ad839a98fb061c03d90410d8d1e263c4838c98f31a9400b839c98eb099c2a085bd0b5531c6169843a98db1dc402e4c69852e0c72633d07b1fa60c72630c2b118b33fac608c71d0675302e07c8fab0031095e12b82550ca12b2e23a8187159603e2602c02103c12f4e06e81c9004d2f4607c905702892e761b283b2970b1a0402f4b5f8c0a180418d46d58cee1bf212ec4430da9096612e864f04b12c0e22285d295f7012412a8a0582be02124fec021018e0b1c0f041e983d240644e649e98d021a5a3c7c68100b91e2e390833c8f130dac1b485fe8f0f01744f089cc8f070b543bdc7070df91de632e8f9c8eef0b043b9c04d01d91dc6345876fa08201ea178cd9103d10ba617485f105e10d5600f835486c7015c1b1409184ce024224ac495092d035e05380d68edb109c22042e580de0b92371c26b0dc51dae3008f9e80bb014c02e406380a6018a02fc05300bd089e0398226828b01c40a2414780e2051a1cec059073901e60378078873701641cd439f80b20e7a0f6c05703d907be02b81ee81f3015407c40fb80aa03ea1ffc07507fd01ee037807a8c67180431947558f061dda3a4c7830e911c2e3c1870a8e671e0c3aa46eb8f161baa339c77b0ce51b4e3bd86d288731e1c21c466b8f0e19aa391c7870e651c8639187208e2f1c8c38b47058e461c12378c7230de11d9e3b887668eaf1dc43ab46778f1e19da3b0c78f0ec11c6638c876e8ebf1c643af474b8e321d2a3a1c7190e851d463a8876c8ebb1d443ae474f8ed61d3a365c76b0d9519be3c4866e8da31e2436845df8ef2177a33bc7730bbd006633b80188ce719cc00c466f8cde0062335c66b00311b9e05180530dcd07a602b81e8939b02dc07bc05501ed18ee300863a938b18047d2485f8c023e9a298c6030a610b2630282c88597181416544d18c7a1342269c63d09a5135631e84d4899f18f4267452f8c0614ba29bc6030a6d14ce30185328a6b180c29a42c78c0a0b1a166c60505990b1630282c48c6b180431a46398c0218e231bc6010c6d02661fe80988fe718747f147cb86da0eaa3bac0451f45004e0098c968e8b004c649473b8026323a39ac01319151cae0098c7c8e53004c63c46fb80263182379c4150ca11bbe2c886508dcf362402e46e1848a1b7638186d98ee21bba36ac6630ba51b0619586bb8b2a096a319c4b10c3e18ca354c59508310d5601180ee869b13dc0cf429f8dce1b020f8c3550c920d3204cc06502ee019404c83350c7a17cc2f581f118220a3c2d98c0d0ab60a7c3e541f180ca026419a863d0be617ac14785b303e1026603285f70bd60264830429f8b3a301213fc7190e7507c62ad87cb04fe166c3544099859e026414f8064813307c4032817100ea02641248fdd045e08d4107801318d231b46388c61016e00d404e8079028a1a5435ac7870d7502660328171041e004c63a8c7904d615fc04c8c9c83e301948228013041e319a032cddb00ca167c6fd86a3040e08340b681f08697159414141f182ea07c403a8d811a8636fc6b182670152068c0bc8e0306960d8c29c85410b6e0ce2351c013190916be05880f689bb004c64041f180aa015c67b409980ea015c0098a0b1926137421180990d461dec36c8d2d03e206840d3823318f101960328013190a081c6ed42d186ca0e32110c3a7093107ae29c85ae80cb348c2cf8dfb03d60b440b98d8100e2380c2168ddb002632142f185f30c8204bc10682210d6637dc29a86b500ca08cc1f386bd803a01b235acd631b7e190c31e86411b4e096c11b852713d11ace0228f90844336fc0098c85041a358c0d1826700ae18fc3208dfd015a0d8c29c822083d7167c0f582d1867236fc2f985eb0c7e19042e5855b0b7a09fa0f5cddb1b7e350c0548d8104ce015c0098c85041a358c0d185b30b7216dc29c81eb0daa1e1c3798283046a08dc16846af988e159c62946a98b32302a352c05703d51a8635280988d3f12341d5468d897214122cfc013190a083c6ed44dd802631b40558c92880713b424c44018132167c34f43a1a0361a221c9c30305d50b461178da684ff18f460a8c0d0b42301a110c5d30b5d07a6135900c830b1e2439a406180a6026434f87870d120184003836281fb026481880f881af0f3c21d4095888e174a048c0a50862150c07e408f8c7a101a032c5f30bd640a482d4013811e05c40b98e0301ae004c03280a5014e024404a809b207e023c0b9817102de18f42f585f51a0638146fd857f030a125c7d78e00830b023c0b8801300ca02940538091012a035c702809b207e37ec2bf8cbf1bfa37e431e83e5173a104c1ea8df681af004c047817104fd02562d98c591b8e171c70c4091811e05cc0b8816f00ca029c04d8013205202446d385f50bd60e3c24e863d1c06340c7028dfd197e11ec20686ae8123023c0b88065014e02942d98dfd0b8e36fa047c065014a028c0098d3d011e375c6a0408f83d20196009808f0c7a02440328d291f76316406b4065812201940478013205235c4029809502e2)) (q (ReplayFast.packedGroup 6 0x94414850dfa1ba2f042cc8bc6a1bb16742cd8bbaa143232c2b588c49f6f3edc1e490a0a1b715942b98571177d43665db8e191761435e08f83ef0e3132ae0208caaa1ab147c013437d807a0f34293837ca14f0cbc33190a6a1a706a40fd4e3187fe38c40a250d18bce178424e50cf89a2101a343c6870ca543360198c7ca1971b5c35250c9815203f2863c4f50ca1352e051802d1a95431623d80f8a187082429850c182be19423a3c60d0e8e11f285fc0a31a9542f61ea8e068f1f1e3c36450bb80e6069c33750b9813a01ea85bc58d0a6142d631382f2a167191c21046f389ea1bca6a5cd4b00b942c62c59064a15f08a423750ad84463dd2855c60d0c5d42a60d38362a06b09ac81a50a78b1e1942852c0990e75428e3bf8feb1fa142861ed83dd1ed5427e28b8530a13b17e42f684988ac33fac15a455d8ac217b42ae509b877a3cd284cc4cd0822058a84bc6090ca542562ca80830841424e0d19080a1234234723508f8b1614ba846c3c3079e3cca180c62106024122845c5930ca1318614a8c60a1131b541584cb7996e0a0a843cfdb210b0cec841c7210f2d208619788208a6b14d4162472d8a2e157a004c68f0e5a0f0c1cd800900bd42061338362a0ff17e42fe81b6a0fb032c0608164a0f30d6c1dc839a97a3068c13786a4970b10ec5c2873e8e3300fc03646e388ae17461ba85fe8b9b092c7c245ab8b9a191c2e84549816e2f4213dc54900ea15fc0d383630d4a1b8c36f827b0e3216aa83bc66320eb111c28250738c4e17fa837c621060a18da836c2f9104d41ae22a84cf1bae1272834c3172091419628b852ea0c70cbc2ca808304bd417e1c08389004d4176187806b0279416e79b8e4d077a3cf282cc61d20911c163828758a0af07441664cbf997e017a82ac06b0435414e19282c49d1b08f474650518c3a18d2824c6610c69411e2568fa2a08b06741ab503f80d604fa81ec58b0ca140c614785d2a05b165c32a501783b214c280ac4b3092d403e3ab8702a01b188c110500b9f8641ea74ac23b046e3a5276cc77f1fd641ea743ce8704723b62803c2230646160c801c7670e293fb60158d0b8856342a7f4c60f1fd13f1e7e387928d0b1a1416b4fe985ae3f7631786858d0a1e126cdc6051b353f66307829d05661dec16b4faf8c0a3fa27d3c4430a093e96307829d1fb13e8e30f8636901b1d543c941b5864e20320d9c1b3036a17fa7cfc0b701f93e6e07884069f2301d421684389ef3068c0e14e3781c60b32716c6110ca938a638e871f1fd61e047bc4e27808601b2710c6630b1a172a70ec5750ae22ef270cc56b0ade159c5da478d8f1a1df270ac50b0a5138265078f7a9bc3187c6f0474b9a060e6a254c4a90e961a4a702c4250786340c1cf4e038aaa07ea6fec69b00f537862568de08deb00d437a4dfb99a201e26fbc5910a5d37be05880b71ccd3796337868a81fb015407e4de18cbe3f2a6e5c13100d935d628e86250bfd3486219853f07391bd611e80790dea0a0a414c4850761209e150832d058d2096111859b1e2d2086041816a86270c4c1634817897618ea40ac4bb0a01203614483568ff30c5c42f47ef81c20b1a3efc1d105891f36330865081e3115426840eb81e2006c07547bf8b3619523d3c7bf101a1e9c41386010c7a1fbc3e68de10ca11f366f28825105201bc03986470fbe205c2c98d750f9a1da43b388210de21e542cd824310521e9c41382790ff20c5c31a86070ca91f7e2ca87cd1a42191c6f288250fde1e9c413806f00e61da437882450486372c0df82710ff220543ef819b061a0d5a6f2c7ef0c7a1e9c4138c8b8c02197464547ef80e201d403780730c9e0cbc19687cd0fbe1fbc14b83230e2a1b643b38245037206fc40b85311042141c2c34de18cbe20526ebc36d0759374e04182629ae3197432845db8bb614a269bc58b0ba51c1638282b08a6b17ec29a4803830614023d3c8210f4e205c2b888250b1a15d44018d1f0ed21bc40378073102a198c5818271051634da3d3c7a70efe1c446b84dcb80de01cc6944d75905201d4039858b1aea20926e3c30b059936fe0848dbb8c4e12726dbc62705d936ce332828f0b951e9e3d388149b5f0c940ec82cc9b5b05cc27e4da78cc619426cbc06b0281354633184490a09202e14a82d68f4f35443d384a710051e9e6a8849f0b22110c1c284190946202c6cb87a69b370c943284d9787f60fc4297853700860e8c28d8407004e137c0818fa89b130a841644d719ae21fba6c2c4d71fe536060cc84fe9af3189c08482ec9aef135c2684d75904216162cd85849ae301c403983209ac7066c1a84d5f8a36009a6adc64f0c9217226aac06b07f535467f088289a9f199414783569a8f0e142104d438efe18ba6a0c6030ddd34f633286509a73146c28c80269a6f090c3e64d2f89463dea696c18f0a05283e507833c9a5309e41214d278de20912691c297064534862c88821102e347e03a80731a293466144834e9a2f1e043174d158a16161a397c0570e5e35ac80a8dc3001e1a92689c64f083134461b28d749a1b41242034d0b86be0f24681839c9a1333cc34a4d05806202941ea805e9a070e8402f4d018b8e16c267ec455099d33e62ca841e99ef12e427f4cf188aa137c2674cef8ede1b5a16dc48d07ca044c16d83aa99c7020c0b34cd3805e017a2a8c0230182) (q (ReplayFast.packedGroup 6 0x466e30791ae856b466c23384690569494625188cea49f0834165524d8b3646923a7d24718451a86350874f09b5422614a9088a10b09e484246d58c361b548bf5217837e293a893d127242e30ca925c2950c361d52924c14302c930160268c04a48f0c5c82c524581a206e41654fe38c3e12c47f15243862218e2920c3190c7114a61bc8528a47f3f6c7ea917ea227444c91ec50b0b0548ee1488214a473174c10583f4a46f05940b39235808e03b2914d22911813e0e7c1862ea46703240895231861e1fba917c30b0fdd48b60ec8532a457115c2ff52298942233a913c0e503be0b2a912c6351f3a187c2605223862e353a910c3190c69487e82f852ea43b166c8a2521b860a18e290cc611171d0e261c48532a42f166461452158b361854329521388aa4762908c4d7212d483e1d383f8a41b07d42af520b8a2e14ca904c3a722c1480e3129202a40f162c84f52058b1614da901c3a70abd480618a8140a3ff2c6c00c51fd8b1645e2217c1db0a6d09ee79f8f49085e09ea8fdc4a7118144362c8807f221947e628785a10b0547de38381e323eb0a5430782d4a3e729ac2538a40a3e3129c5584bdd97ba128c2538b8a97bb2eb42508bdc84f73d2479d8ef91e3e3c3413d8f3e95db1824307860b15d947be0ec82caa3db143c2cc8582a3d716cc2ac51e986a208241a951e782e205928f2c5771489291e5408577148d478e520857714d14786203841ea12f166c84b51df83fe18d28eec62503ee145c2ad51dba10a19528ecc3ab0abd44ce2c89132a3af166c2c085d50ca9475625a89c4a3a712f44e251d19ffa0fd261fcc3f0ae215dc5d94c3f987e15d45e151cf84f206fc63051cd8b2e172a8e5c50f18754726102855ca38f189428f85fea38b0a547f751c3840a16aa8e0c0d10ac146fe7fe8420a37b146c0e58530a377188c2ff42b5856a38528dcc33d21063f6a89ec58b227945ce2d09173202238b28bec58b22f940c63329030a36f16048089096a36b157410283f8a297452c249519384e2464a8d8d173202246c28d9c051071946c62d086110ca546be14a83911a853dde7e18f76a35b17842f28558a35711ec74051a9889e19da8d3c2090ba5357e29b85310716357a807c28f069d0ad680782b4a34b42148a251a38c4a0bba8d0c4b50c3e3f2a231c50b052a18548bf87030dfa1d5c33b84631c29467e3a98feb056a0ac423685daa33b06fc372c6e51ef5466e317877f0ea63fac70a846d0569466632e9188a32f189c0848496a32b111c281519383060cfa8c8c44709f9463e22385c8a31b129c7bd51698c460e9c2494a3ba2d228ea8c5c4450b91462631083050c69461e13885aaa30b157410283f4a30706742805181837e45fe14a82b08ba30dcc2e8517d8cba17228bdc55d03fa16aa8bcc1b9213d45de2518bd4a2eb06fc15a51738a1e16842c0502da05a17228b8c5971b65459614a9164a2df0a2c12d516d84e2096a8b5c28b22b945a62d08a34a2cf0dd4290516583720ac28b1c28b0ba545863118558a2bf0fc402283f88f171e2c3cb515d83aa096a8adc4a312d91b9614a86e4a2b3087c15982951521445e19391168ac3158431751578ae215d452451558ae215d44b351538ae215cc5e24d178e26182468b5151864e1f32691c1431a45453e011801f01d94536300865f0ca1452e2fc8558a293115c0134d8d9b1a18ba8a3c28b04c5451630a8654a28703440a18168a2830dd4203512f8cce44ba89fcfd318d144f61ba83670a5d44ee22c80269753129c5d45139894e2eaa89bc5f90bda124a89acfd50ca944ce1c29064a263110c281512f888613f2896c6e3080d44ae30e8558a253166c2d08bbca24f166c2d08c248ac315843bf512588be17fa891c4590bfd448622c810f1b75447e05684009ae318046b8511d8cc6140a88dc5e10ca11f3630087cca233348c7e9907a8f1b1e3431745898a1e16842c451178512098a86ed0dd178544561c38420a147428c7bd51138ece1e5432a5111888a0e141fa510f8b3a38b2886c38b0841442e2b78c18a213075429b510792d215c44b3510586f63852881c06b027144061f2855ca1ff02fc07750e9a0ce433659a8654970b029c5c2427b84ca09ea7fbc6151fed2f4e0eb8bd285b7048416d49fd817a27f274ac09d2199002605380089d0f3a547434e05814e381203ec60d21d100d601a807ca177015c85d4815833220527bcc02f1ef138762b38e1ca173028403d4b038b1a2c0a64cc0a119311db6055876c8fdf0cb43f74daf806642e2695c3091b5d16be02a85ae85cb026c172476b8cbe1daa68dc07100ea34ac039904b1a3543f631e81510046101c87dc17700c9411e32f9046a0db038483640498092078287cc20f0b5543de03880731a45349e2428d10848b06fc12247e79a3e06fc69387688fb30c647ce47d78fb21f5c2c687e30b2215cc3ee47d98c8e1f9c2c687e30b2a1f2413c87d50fb21f942c885710fb91f6618b876b0fb11f8668f87e08fcf01bc03987e70fc6163c2c587c90fc21f7468f87690de2090a3f3c07500e61f8487b85850fcd43de3b486f100de01cc12185950f9143d600d8023071943ce2fd855ea1e317f417750ef809a03ba876c5710ad62caa875c5710ad630da874c4a3089e11fa873c839094e2122872c6170c1a184c62a50e38ae615b42bb8c3aa1c3) (ReplayFast.packedGroup 6 0x47cc47992b1255e4bf4987519784124cb2314c31b0c522d766f685fe954f162c8de93350706052401341578b16055c29785190bf617e48de9335004e03640a48b5c82af4cd42c591bd0706055c2fc85fb154e009c06c814d16bb03fc0674aa782ae14ac1c1858b1abe2a9c06c85fb0bf22f740818149019d2a9e2c581570a560e0c6af9337154d2c2608082ee954f055c2958383154e356c2cb8bff1eb22ff2553c58b1abe036499a91bd154d298608491970bfa36da13dcb470ade2d720abd3350b1646f41c180270a6209ec0ab845d029a4ccc26a41578c9202bc2038a61097e2f74273815716123d1c79f8ec5085a0514361827f07fe0d7c1d58f3a9613082499b85d282af03640628157251d298632480d925b6104c57d85d304160824970427ba66a162c8de8383004e036413d845d029a499c26a427ba66a162c8de8383004e036429882311f7e298425f8bdd1d2e2c241818101266204f41d78201041616dc13d4b0981b24b540b48413066a3cb40dc820d07563edc58492ff18692c265848bfca5f717bc2f880cea5ab036406292fb0276055496a52fb841a4bec96a4a61a66a162c8de8383004e036429884590206298418192dd1b6e05dc0674a61804e298499bc41325b5298699b818b020603640dc816525c204ec0a1820b093e16ac2cb8a60a66f03640dc8209041a4b5420985ab0b2e062c08180d902ca04e40a1849f14c329847ac8b27209e29aa96ac18b02d5298653092d4a66b162c1c5842ea667104496d93109f7f162c30183290cca0a3c7df86510ba614bc2098409261205c403253318c4a07dc8ec532f8652066c6a7532d85d207f4298932b8bf617b4176532986364c9e0368216a51f4a3c09d5325a04a1a2a94ec60925394b5697792d4a647129c2518b968aa7154c2ff53218652066c0b5531f825a04ac10c531d899e05e426a4ad18c4a157a530ca610dca2b428f8d1f115b5073628d81cd0a6148ae0b58167017e1dca872c04f01d92fbe313922a83bf43945f741cf83be073a6bac2a11ae944d689a907a8483088c120531b89be1cac0ab8500a27b128c2538b428e57137c07846fb89ae195a143c72b050e1bea891c23706753c2625784df0a013c1e11b8c689db7165c26b86589da7188c8914ed18c9205aa746cf051d1a3b42743ce871e0e3a3c11e8ed29dab19242e54e97a27a101a748c63d26353a267448f091d2e08ec76d4e899d1208dc11e8e909d133a2411c8ed4a6374b7483953198b1614dc6af8409029a356c0b352138bde484a98bc55d25521f2a95dc14d257541ce22a9072a62b088c18e4f199e323a6411e8edca62701442974287845e0a1c11c8728a17300dc85c530982ce05ac98480bf02ee013c032931186ce009a987c4a716154c3605880f8a6170eb424c5309804a05dc047c08f00c91c0638082b0a593195c7ed92c8a60f113c1c8529da1ca4a720e7c32d039d4bbe9778a1290171854405530588f63e7a981c40508311dee8bf877b10154c060a584d08d0b18243428fe0a5fb088c96041cf839e4b9c97e4b099fc2290476c8b08a5ff29343728abca5fb037416352fb82aa04e297cc7610b054bde1b292e6a5eb05f409b52f39e463b9c11b8f14a5e30bbc06485fea5df316c1118b40a5db189c89152eb8a6217ec28c851b05964ba606e8026a5cf0a8c1528026a5bb0a9c96e52e582fa04fa971c107026d4b860818136a5bf138c88e52b1a56223ca96ec2a9004d3e0e2db85aa9eb318247c140919eb239547918f011eaa01d404846878c121a1a6cfcd9f05dd2a9e013818b02920592552c14d09a928ee55385a1154928de51d8a36a5734ae445c52db829203640c58162a5b3189c22c82a90bfd4b2e9658c34a16b05fc273817d21694b5e3138ff4a5ab2d0488c8a8aa5a7020c20e52d182120ba2967c0e1059936fe2648dbf097d4b365b484a7168d4b2e2538baea59318445754dbb822236ea963c70b0f254b1606080c30bfd2b163048ac4a58705cc0b252c1a27e41ea95fc297052a2a3a95ec0bf02cd4aee22e84d097df182c5f752b9894622b281fc19902120c0c81f52b383324aca95bc1830a094ad6686841ca567110c67b52b1894e214a957c4a7118d4ab62518854a557102c32852a98c46156a250c8cb09422362953c49902fa124a952c6090c1a2fca951c6090c1e2bd2950c17502c94a7e2b3857114f54a763088beca5370a441084ee3941206fc53e4edf9da23b8c2bf8edea5330d941d75297950e15cc52552958a161602949c2191c4e084a948c56918a14a3e1068138a51b0c246a7502d8c121e44816528b8c4a156a944d25f05894a1e051805ea50b12e46a84fa789563e9a941c4150a054a063c99144a4ff28440df8a86a4fb185493b527b888649e603584b907f549de2cd927584f2476a562c6130c2a2b12939c30d06a149c68418654a4df1874936c65f096e3f2a935c4430d1949a62ba8a2ea4cf10440b452658c4617fc86ac51d21a9498e0cb8315207d483628f920ca4c306fc15a51c7a38e009a3c6c6090f1940c62c684452061403e332900e8e0b1c1470a46d5837e0a5436a525f8392075c013525d8c4a07dc28e83a50abd496e14a86150ea9496618a8d4ea4af0e9c1f85255888a494e2c68420a42b115c6ba50118b3648548088582a35f2a5421d472380d60fda34ac7230d29))))) (q (q (q (ReplayFast.packedGroup 6 0xcf28cbd1970679365e2598d9685cb334417253c787fa4a529e2c601121d4f0e322864b0ba54f0694f8a6f0ad629ca9dfc0a7014a37320f6c1a303d90e861d092caa77b0a2c5814dd3851606e46e953bb833614029dcc2670d494ede8208daea76b00d466553b3884a10ea9d8c427170908460fd82108e97029c3a553af8c8a4e560c99394a75b066483a53ab8e22419a9d4c645274f13f49d2c1730a094e8e02282d0a743180c168539f919215c4461539d80d20e1c1fd539589c614029c9c49f0c064e649c9939511ee4e6e2b588faa73323b42b388eaa72f21ec0df88fca72b15c42b3890281930c0c06453938c8a11246d68d5086470a5c1118322a7230c248074d19862e34628b6cf75067608748b644cb890a1f2a1b9c3730996101a9c7d2c5004d4e361388212a71705e426741dd8b26077484f538983aa4e1e2c98530a55f4abc0134b778b161722580c213042a01ac18d49cb93962ddc1118b009c7f029405480ad1c7d4e163278166a70715c44c453818c7a19429bfc08f06ce01929bec6d7208200d29bdc5910a6d4de605f80c309a14dde17b8ca2a6eb111c20c53739e52150c77753718c0a0b1c32185fea6df10141bb536d8c46483499e8026a6d7026c02f53698e1e3dd2996c2fd26594d9e19282c106ad1be636586f8a04b40940a2478f80561e3a9b2c0b701f14d8e05b8144a6c30ca40b346e7866e1b9a0d9c1b304554d7e1ef8ca6873b0d7c215839ca19709ac865521b8c42486a9aec65f0a094d6e0558186a6b305bc0b25357808203b29aac113003601b2397c36d07651b7e2a08bd10dbe1d7c2bc40118e5e0e74008801706c54d4e1df843aa6a3162c6d942d980aa015c16c50cba176432a9a7c64f0ba54d36819867308a24c329a5c0bd02254d26084813e996f029465b805ea68f113c8cd85250dc949660cb832924b14d1699e92dd25ad4d0e02881e0994b0c440ec9343058a193c3248ca50a614d0e2f885fb0c6a191c298533b861e4cea9a0d2e7004e036c16347df80d61f7a99fc1d90a2e0b143278530a67b14741d4855ea677162c0ec91bd1f3214c4164836b009e036c013480d901a195a99cc63d1ae14ab62fe85f1092d35d695688628e9b18146ba44db89b60514812874ca66f064419981f0a5db0c949765333864a0764976532d83ee084a994c28f0cca481c386532588b2126281cd039069d4c662aa83f6a617491c18b83011ee6084a97fc4b91b014bee17a8fe6a5db0bd465152e1864e0a3433283528ef718543bd4fc78c2a3f1c7ed46a780a61a9a96fc02d0166028c0a2932500bd4b6e23a930ca0f310c483c52cf884a11dc83c52cb88560d7c1cd528d816605128cbd1970e39499e052805e9fe318347f85227837208528cbc71122830a5c18f502f889e11f280bc14320cd404e18a813e9f7f17ec2f682ee9f3f0a5c33b4de59bca017a7afc29d05a93d1e2c78665051a172a79fc1b3046533e60418cf89d2f0cb49674e89864a4a32718c58b085d20563339012806b027c01a43078cbe20520e6c59303990b9e310865f060e0b9a6a1c071205d1d2e1e7803100bd002600483c31f5619d400a80050e952d760388f9e954f010c7ef47df874e12cc1fc46298516074410d452b808201b2273c32b0fbd124e29791bd20bd117e195865085cf12ec31b427b8c1a350a0abc5b70b91052628b9016819301ac08484b3027902462c58091065a076429885fb244e4baa048c58b01220cbc04181d5228d024604880c90b16198c22385c9216216da064c58b0122111c0ab9335237a0e0c0138149019213120a4c58b0cc6174c0ab85c901b212bc0a480ff25f616dc84f851703fa47620abc663031e1412064c18f25bd02460ab84c91f7e4cd42c591bd012242c429b852f037217ec2f68519075a09ec0648bdd004e4aec0be92d505bb05fc17040c98bda17e42648493213a009c26b810f019109ee0ab88dc8123055c7df93350b1646f41c18027012217e428b852b04f64aec0a684d5082205cc2db931884f70b9c11885ed0bf617e401384c908be0ebc0a4914109ce2f7405784c904f63cec7a38f3f1d8a10c41af8e3084f7042c31482dd00da08541388bff17ba2ff4304862f0d0609ea314cbdd09920bcc1018f8308263a244f3445f85ce043c98542e783f64ca2048c1570122162c8de93351f7e0e0c013845d029a135420492bb09ae14c40dc845f0c524cc4173462989ca4aea22fc4d70b1614c40dc82e702fe042c2db91970b550b9e26480c986360cd479691f3259648fc8f840c7821e0bba048c58b0a6206e40ab92670b1646f499a8fbf02ae0e0c01384c90c060244063933125a9031e22c86230192043c063831b16b9032622c8407092e05fc03285ff25ba0c6c79640918b1646f499a8fbf02ae0e0c01384c90c064b6c04880c9018e042c314409187064b6c1d7858b237a2a9c29893351f7e055c01384c90c064b5496e80910bde17d422f82e105ce08240fe92f085cf05c42db8ed502c90b8617681ff05e50246273858b0a62132430180911c4e004c2ff82e705c23be47608f471e76392c2a1847b07922e3a048c58b0a62132474b8f2d041a07fc2c5919709ce13240488f5ea5b7162c8de93351f7e055c1c1802709924b6c08792d4a5b7116496a862726154b5618d92b1866a3cb2957d2dd25d94a3e0b8932ca4cf) (ReplayFast.packedGroup 6 0x1a942c78dd30cf908a63118bdf0946189456e8f7b1842188c5ef84a30efe08a4237c571186508a63b18229065a188c5ef844f184217c4352846f248a19f2352cc2106f20dec5d7858d088a106484a8c2f07fa27e468a8223165119f63a98e15185d19d6323857b810a107a2a9c59525a515362cc850f25f111062c981d5213d10e61948d3c873f0ca41a9437d808232721b1c5c7052106c619292fa8357436470e90db1791033613294108197099c21283c10a86110439f8d6b1b2231e204bc3c91a41023606580cd00c3153c2ab85fe802315342a9400f8d261d0c06b4007884a4d4a001c67d001e506c0308e39036239b400182672829000e73380031cfa109c0308e3900220ed404680071cf22d742388475075639fc739801f026a01b2030c01100060f6c73e4011800639f400884270cf900460018e7d011a505c7348e7502f605dc0bf8e651bde3a040088acb1cfd004604b8e39197e025c71c80071cf20fa40018e7d011a06ac036801f008a0eac73b80610021051e1d5811d803e01b204bc0031cfa023473a817b02ee39947338def0d2e3664347408d81561e1a030c0071cf20db473a817702fe3e6a008c0031cfa06c473680571cf60d7421d873f0e7a1c9421c837d04d6099c04b8e6a800f001c007ce6502f639d2004c3b71901001e003847b0cf9001e0018e7d282e39a40558425036239b402b8e7502ee399c03880070012370c6b583c1073d00260d88e6d04ce39c40018e7d282e39a421280ab0012003a003c1b10a8639b2001c0071ce2000c007d4131c71001e0018e39282e39a40d88e6d04ce02a400383b507ce39e42a18e030021001e00381b11cda099c0018e390d6601b471393d3003a007c0148e6b0346003c35286d70da2071411a8237045a39ba007c5390a863e4c73c4007836239b40018e39001e39ac0d182710426505c73480a904ce015c09a811d1cfe39940038e7502ee05fc7338e8100e211d46e1941d1c0610b43528e791cf614e46eb4007836239b413390331b221a9429c85431cea39e40bb83b11bde11c407c40038006028c3c34003800639e41e48e7521a6278434b4003800639ec03a81b11cda19d47408061011a1c9c4f5805d1cee39ac0038f970a720d8c840826b012f39c41248e6e811b06c473680570d121a3c67986b51f221b2c13582671cea05c40bd8177139a39a47328e671bde051c9b48188800706c47368061011a0ed41ef8e770d2e00c4348875d00063a0c2bd826b04ce39bc73880971a0115ee0d88e6d00ae26ec0d5c0712836399a001c26f0005025e1d3853907be0f9473f83b5088644cc11981ab27a645dc2bd408d86da06c47368ca1193e375c3e58fb10a72102473b803107aa017c3449023206a39bc7dd84551e7d018633a8e81085a39ec04683d500c1023604686751d0210c473c80970d1210b473d805f00620182701c4310cfb3a0433ac17f1ce9025e8118097036239b433a8539206a1a9433e8e6e8ceb33cc73a817b02ee05fc7328def1d0219d421684710e5e39ea3c3d4171cd106c673a878719e6503c0bd817721a639946f78e79036203e474191ab1c05434e0bd817702fe39946f790c51d011e1e34493050f0e503c0528d050d2e27ac73b83dd079239ac73f8e7921a615546888e83091a06c4732540fa81e39ac3c394211c7200bc16780a500ba1a246798e75139b05ec0bb89cd1cc906c673a8171036239a2982d4211c711e1e9828e70836350840bf8e81086a05dc73380711c72028c0d88786939b27347335305840639ca3c3d305284a39e20d8ce39011609b41348e6f1cea39c40d8817102f605dc0bf8e651cce37bc74081fd1cd600bc02e87870d121a441678cf30eba07ec33a90c5040614e423884751cf204dc73f854f1a2239dc29993d307aa230c2bc83e50b7639f2a12c07116ba08942388475006239fc6888e76a35750942aa91aaa84b11c401283b3235746ac73c54238aaa0ecaa10c2071ce5507e2df911ea83b1b6c7d580f91bde506e0bb8e74802f005400b80f920321a92a0cc02f283146ae0bf91aaa833029c02f541782e239d2a0ace712827083c7394441815a17042205411846e0a0a854c073215132fe09a8e7280c3102473b40038a82000c030400f841a39ca001c003001e32faa07c1ff1ce5100e201849ca81b503472e83c31ed150361db83bd1cc5502e8fd88f2a8130b147f3804d01d14f262c7828b2791122e24584810bfd501e869821aa80b0444313849686b70d6c690540382ba4ffaa00c17309a14ffe02380eea7fb013c077406184de01826cccb1b0289361e70d846919cd2a5654a85410a86387a54acd990a7e361a21eca9508794e8602593a0a7f70f041ed8c88a7f300541cd52198c264862844c60f21114fde147821aa7eb066494253f3837e4bf29f8c1f704314fbe17c8d88a7db09e49b453eb8b2205229f4cf7b1f9a3dd29f3c1d9240d4f962c6918aa7c70a2c2e54f898b2a3e229f0c5f10bf6156297cc24104464be437453df84464da29eec6490c694ca62c59328a7b717ec29953d98b2214c29ebc591213d4f56103855ea1e717c487953d39cd6149c73b53d18cca366a0c2c18507fd357e2c88d5ea2c7192432791628d7b07dc1458213042a0c0c38c82590d7a08ca9e7c1d11d2d4f362c78d70a797116c98e53c98656074412d5271a4e2)) (q (ReplayFast.packedGroup 6 0x4ac1be4287a0420a1a8efc30f279d471e2c69374a37712bc9d751ab80564daa8cbc623267941e62399078a32b0bfc99b41df8c56077a878c58d21e146461f78d3c9bf337e431e8fbb00c9462e19692eaa30f3fcc96446f585524bc204fc09f0de945e622d9212a2d7190c984515d8c924c6a839c0a51a1527f600d89fc917b18f483941df8c12077a250c8bd0941452e2c9916aa1e319748c54fdfa80e08627b3c04d1fbd3d9604e81869cbf06440f84349865e08aa1a0c34106921942266c4cd080d0d6e1dd835a9cb317bc878467d8cfa50341e383bf0772396a33ec67d1cb20f4c1e58e5e9cb33d941ec8e588cfb19f47b35091a1223ce28a4c5910886451e1c28418a117198c8c8503d8e160b527b5c60320792e7630e909f03fe1cb259dc3fb173a0fe2542c14309a9299e19793cc8b9317245334a838c260cec8418656950305fc36e4a7181a24922523c3a7229521de1c291088c53187428b909f23be47622e4c8770b922a0452d8a83148e18a42b8913314e1296e25d83190c75294e0cc8502925f180c84545c98b9224bc0c786538cc646522e4c4470cc616342e486531506135c2cb8a53093e1a1c5424a538cc64e92329cde114a6163454286130cc63dac27485d304e217242cb84d70ca6296c49787970c7a4534194872116753dae3318447274919f633e8f6aa1c7164c193828922b9436e1c6804b083943667878ea104723c82869d0d318a2168462b50d38b361674626459998aa31742cc8c5aa197139498050a9846609626a7c327201e05c46a75093870a423a811c6671b3522f625384a31179400e027838c9feb145c8dd4fd783c64e32651c1e31f790bee17d8ca2834f069c8654fd5858a17c431b4f9b9fae0b526cbc0e11b2d3e5e14e83909f23468431988969db33f1c3c887111db13c4e0a191969db3152418f4e839db23f82740d00b0ec919fe02c867e9cff15cc2b88bcc9cfb17ec15482a720be423a73dc65d27c539e6330832524e539de1c2937a82a34e2c0a84e75865a4532739c04f229e0e32738c07704723a32737cccd075539b600e802101d139ae01080251abe0e32734c0e501ba43523c4c04f0f11399e2cd923c9ccb0c2c8294e61877a340a71cc42d07fd38760b3804702c9340e68192ca9c07088c8f64def818645226b1c3031ac5160e2c190030639374e297851923c11d36150874d238d371e30292e7011e17fa6b1c62303ee3fd496881090bfa05fc24b4221896608820d5c1ab21c6358c2ba856f1871358e8718d631889364627093009ac7148c87192908cff0d6c219867e9a7b04ac29547d98cba1f62680c30f1d2d32fe69c85328e4712cc3914ca18b1a369a249c58f03a6451a217c493237a34e482f842e993f45fc7ea9144993b0cac97382ca98f34f6c7ff4bdf864a371a1c4c51707112f3e19292ed009a4bea17cc2a105f2038c1644b5d85420be46bc4acb865e059255fc3a703ee157253cc649272927ae28e83a90ab12786298864f1945273615082f925ad26ee145858f0129202617b82a103ee367a3f8c59508bd1fb619581d126ed0d3e19282a125da0bd43f8834e8fd7110c2104787a4a223ca36ec6670652358a33ed40d079e3982314ca790ad62a02135c26b2151181e0a184d507fa45ca11fc23f0dba0ac222fc60508bd14361878628845303447ec40f5845219f428684a31fc21df47bf8fdb09ae181c2f784d10286133c114850d09463f843be87070be2188c33e80f50f0e17b47ac85970fd61fb40f191f5137628923f6d133262d1fae2518fe127561dfa3c3cb1f22ee3f843c6877f09ae1c4480b84d08c0f03d45fa86230c3a181c8998bdc8c0f08a47f0867d0882279c58c877f0e221e1a286c67d0c4614345a980f517aa18745ec844113c62c5c111936904f244cc0488bda8a1b188c58b867d053a03d43118bd50c3a181c2f88fff0882293c4f1850d0e2231a41118bd88a1b1c243bf82d70c5e03cc24f8bdd24c6494207ac67d0452188c30385f10a7203d4384871d0efe1e4431785711efa143440492512462293c14a8b1705aa19547ed826f086a1fac92c8b528fd70cec19e80a9212642a4960472781524022286c607094618ba14fc2d708ea3f6a07ac67d0452181c38887270fd60a743f684a3089e3f843428f5907221df407a850b0a1a1c1c16a826f044f3dd48338227053e05123f6c67d04521fac14e86230e2217bc5e79067028613442a484d71f8d1fae44e867d0c4617c458b84a3089e2c8c285919b24622892393c67d1fd6460438886230e4e293c2518a590cfa08a42f787ed14491c9e393822909461c4433e85f10bde1fac3f689bba46222723f6d067028635dc3c647eb96321e1e7ba822317f11c9e33e87110c462f648568b168e4b3f843c28f590e42165c352d187067519f63128623157e08a4251867d15a615c42ba8ad9156240c4222858d1fc21dfc3a98ad70d4a0cbc04190950516098c1bc81b91c291a9656b8aa1156211147f087850e421fac3f689b1151e0cd4117822306763d6478982730b46507a33ec6250c3a44cc55880910aee2b6213dd2a1026d08a613d8a6d065a08a42f891ef01c223d213dc2290b22188c3128add052a181c5ef84a3045218bc3bf8feb22f20ac2114c62317be128c13d862515ba188c5ef8c21045229b4251919d13f211bc19787631842) (q (ReplayFast.packedGroup 6 0x88c2c1543782da05a2a1ac33b043a09c483153c78b2e4f1aa19c32919154c3e9878b12a2c750cc0424a05888e163428292b5140a458ca19c01f080d45462ca9150a8630a248e1542f8ae22e7aa16cb0d0ae22c42a15c04b140950a62ca808304c1509e55c8571157539ee2c78e7aa5d32af48ce89dea51703949744ffb8cc63fea0fcc1f9251550962f88634a8430c2c1928667033a0d42811c5912045507e0dc91c2a06f199c1949036a7a316349e8541d8b223e62a0bc42507354dc622183f4a247448c7ba5241865e096a8eac27123870cbc041859504c5453619785932299363605180a51b19117e331858f08bd41f61c28df69dbf165c64f44b5896a187c92049e3852e3fac83d83910372141c85b454f8946278a046c16b0c9e1082006c54f0aae155476f808d040a07d4006938f0237192c32285ca811b41f404681310236155c03381f528390236103907d011a041c242813a811b3b7c2aa907d040a00340fa81f700ce009c083858d0b9636cc322808d066a06028a9cc1b04462c7a83ec5551dbe3e3c8e14edf9dbe0eaa78dc6a91ff93b7e03381f51dbe009c10282070a9e155c2aa9417020611640068f1b23aa454c030907d0896064c257813aa0fb4dc40c584190c9e41f29b8c2011ffa344c2ca902aa3ab4e3c8a9c64b23763e3420c4f1b80ce07d478d8026a1b32cfc2b98b129dbf07d403383ab004e3b7c78dc0f11f753b7e81485570a9e081c03382010aaa08141d591d503ea009c22c9371282e482c12c8c3f283e3b7c8ab85750ae2454c4ed4edf84b250844ff8edf21b23a3411b8f1aa84309642bb942113a9507e10094172416081c1d591d50aaa081461f8259283e31145009421a1b23a342de8f1b8afe3c6aa0fc201282e482c10383ab23aa15542a7855700ce08140fa8c3f04b2009c22c937122ae507c2b9915313b9507e12c8a1122a706fc76f4c3f987e31048a98c56a6e3036c9739370a83b009c22c8173092d506e322864d06ad0036006808ea83344e4618541787c60d94a0b83ac9d0b08dc742541787c601141b28201282b4f5c1c6509d8c4e126484e85f50bfa2fba563c60d158d4abe2c7825c97df2fbc9575413874a4f82a08c6470a09503e31e85ff22771174a0742218442115c89d540f88b6009aa06c5950fd5501e06190ee9fe73fcc62353e39efa30c29edc05f235600b400150578656415a9e9d12718554f3e22e80cea79b3ea495453cb88ea4d927c0cf7b1f0245129c7c041271d03c60a784e501e14eee06c8162a75f115424b4a578946295a9d5c891094622129cac45d01d14e36214941ea717315462e856518914dd65048a110aca28029b5c3351e553eb67d69364a6a700b4051805ca1a701cc1328dc28b33434c2cc534f888e458a413c2f7104d4cf6184932e8f171e2c887531b8be217ec2ad5163883a19ec20c4f9b865e3e6c4c2844722c63e6e197899f263625a47cd93378ae6263a7cdc32f263625a44cf856d1f354c6e19789850c920cbc4249285832649aa6d6c649097211246d69284a61306e483d4f9b8882265a2b1ce6f0ac532ee7cd833c94f30a2c324864f03aa32ec88446bd94f21af41978974a5f713f428284d725f548168198d48a1531c44385901905a93f660ea828b240a32ee0e68d37082642a235bc29d1fb20acc37e8feb0e0e413438e91f520ce0cf419d8267016e02a407c90190d6e15ac65d52fb830646e2978c4e328094bae324934ea52f210c2b3884096b72d142ba8b5aa02f0eb484e4a79a02e12bc53c41d3838e074c013506b8aaa0eb422485b4a02f1af4197883c9f9b25ac2ba89908d7b405c35e8fcd095e127c195832f0e56050c4258831260a20d280bc32f26121af47e684af10913f3632492fb0d7b0cac1978929065e252435e8627064e4c241978623130e26144aa897f127215ac80b898325e22cd6234821e8d7b0cbc4c38fcd065e0cac49484550d7a134426b8b351fe60a5c3c687911fd611a41594b35865e252235ec1430d7a135c7e6906b065e0cac49489491fe62cd48a0506b865e261a35ec32f2612261422a832f02ea125c35e84b30656127c0a1884b12924c144944fcda6120cbc4c246bd82ea41ac22a8fcd099e12741b6849726121af40e992dd25d60c0c26446bd88aa05d48358fcd092e4c2435e84c9060616cc94b52eb8c9a190c9755297a61207dc26492d70bf64aa27e6c45502ea125c24f814326120cac7e68a6b14da285c80b8a249f9b0cbc984849f252e4c6c5948add22823f347bd531ba60a252294bc49f26362c9a8abd157252d4c6e4c29305130d4c2619786492342378441f521f8bf60aa490f53059a2e4502507ca0f1fc1405e30a878d0c5e135c3bf80f10e22405a76cc29d1db23f6a97dd26309be13f42218494a5f3137c84552f18c2a192432786fd1fd63dfc38e86550676165c13885caa5d70184177449588aa03c40ba8494a5a706e482752c98e56137c950c16d0a051226244817501e135de0a18d769e7f17c42f48f3ea2ab45544c65019a0ce0c749b2901920694a462f88f3f8bee17f479f4b8588522e12563c60f0c122b1a939d15512c10886311822098f3076463c5263880a4f2a68cc3271a3149260528696a2f317e48bc4d478b22351a922c3db2831484e33393ba90ef165443b4009884a00224f5c62313d547be2aa85b086fb) (ReplayFast.packedGroup 6 0x3dfc600880914e607dc8bc8c47165e3fcc6bb9304a40712e45404e7fa1c239fc8eac2fd22df0ccc36e4e7f8aee438473f8b49220e22c273fce7f11fe45bc4684e7f8aee438431591071cfe2e348b7c4a32059441e181819903ee189492e84b900d6050406f92dd208a0e4a870cc1d0ad630645d68abf183a15ac60c880914c62f545d6917721561dfc7f588eb03ee0c0c035821726122c7a6cdc14d279d20263128808957f16cc55f42ff85fe366a854c1f70c4a04249a280df00ce04da714ce29067541d60e98290a08b07dc92e806b27e2085c0b88177052243849dd81d2a05b3f843c287211eb216f419d50198b2e3d627fbc4d726f13e960fb86251db30a846cf4ba1854206c45d080bd05dd37660fb92029b3707dc1998d85820a0ba26a1c1f30392085a17cc1d705f12eb65d2857718392e8692f92ec88af115c9324b0b817e03a2529c315150125ae18a8684900f06e464f480583724752114c2d712d20b5c5d6827304520b5c5db8805265e4cf4525819b06521994403944b028605942238505025a232a403c63d214e179c6c8480585ae2e82139c2d7175a0b5c4b482d712d6292c5e68b4f066a2aec5db8805100e08a45d0863d088e294c6ec8f2b214e2774a228c61193e09cc9c64a53888e292c3318abb06360664529907709ae04b491f8821288925ae16b89690c0a08a416b832d208a2e824b2c58d1b65245e331858d088e40b2460c28f012b163404a42d78452230416b8917093e257c6a190e6922f25ac58588c105ae08a47f0877f128e3d642cb8f470e22245c7ba822312c9350e0ce9076962b0c949c8495389be4eba460c2d704522304585895f128e127c4b0895309462c540c19076962b0a74307833d1f4a32ec38e85670e2240624b5c2d712d52c2e16b893691830b5c49b896b128e2e8c4a948bf82fe194a16bc22905ae22fc92c88c095f316346cd48bf85ae08a488388bf24b22be424f84a109c6484a57cc19b161522fe92c88cc85af441c19a8229162a2be445f8ba5168e2e8c24f940b17ba350c5208ed90f22361416b4ed99fd61c448c0907b1eea274c0dc821d0b1e0cbc8b74d43974603846a142d7853a183c38487911ebe0b5c2b3865503c603cc9e68ba69a870c3ca3248bf95f208a48838b150cc63b6445f88ab03322c2c24f9074917f198c14e860f117e06645d1849f0946140426b86571f8e159c3c890a90f252e8e14e8f7b1fee3e045078fe90efe1e1421a87110e423dd418f833b04ca350a45fcba3093e128497c88bea09f060c3294ed9918606643318b0b093e128c28084d71db12c2e8278ff695f308a48838b1516162be43318ba3093e4eb444b4ba39c121e340c1904e962b2c545dc8ba3175d3c261978ce29747198c9398a4d119a06645d193471e122e5a9a3c4a31fe24674068882113bd49ce3318ba30c7a16347d7510784522af455888830332220c3318aaf220e3c24556510789461e34827c4d70ca5411631e8ca09c33088c8894d438152350a5ccc2231ccd0e7e333819b073d1ade1849056845308a45e48b1315762f3430a8bb728ba2e82114c229220d1a163339044845350b49398e7f04522e64a1391571c3215c4342849f273e128c89c81991726457439584df19e2050c9098d81209e2d34206816b037e034435b4685853a182431786850efe1df43888707268e40648fa5427a85e08a25ccd427045349cca168e7f176a2acc521856b17622e64a2f849f273e128c5d28b8d033211548ae84df19e2188c27f8497081a03cc114816aa8bf2ed47ac859b187d515e2cd9294a4e749cca2b8bcd176e2f2455d8b130c2a5176a2f871728b9517e3cb87bf1789517630a906702862eb43958b95178a113c3df850b1f2e1e42a2bd457220f441c4b05457a4e650b473f945d0c12517c9cf80e1061e519419a946328ae15c489c546588d23ab2a2fce7f28ba517c0d55457a8ae0cb45da89d51186065c0708d0102d605940dc80770286419c38a87170db21e5c12385bd0ca909ae14e86091f023dec704877f0efa1e147fb87110e0e1c8421a8f7505aa0cec054826aa307137c8c15463893e2a04909830b09be1282a30c7910f7d515e18491df20ae074414480e500da086a939c95d24e606aca168e7f28ba0c24a2b8ba128bf185414e85390c5e3fa43bf877d0e221c1c833831d05aa516605b9035204a1b5aa2bc325093e2a04a05819701c25162a0cc49f23e22a065409212a4e7257493994571742127c196939f01c2516ca0c85711749515e1879456a79b165c9e6545da84e2aca939ce7f285a49cc2388ba11fc21e347ac877f086a1c44557829d0d0a419c05b84da9cff2ee473f8bcaa8b70664a2cc16502ea04eaa2ac279067549cea2a927317415156a2b830f28aa48c468080e1065a0c3c0cc816502ea04dc2d98201263606aaa2bcba1119215c45cc545597ba514e25f92b0a8a30c546a7544f87fa1352a26c2230b9134561118d14989f313c0b4544b962651148275193a2fe3f440dc80d11042464c8e1507f83ea41faa24c18b02815116a228a4aa8530cbca145447808a01b29acc17526b150b6a168b128ac717e42fe8562a88b06fc4ee538582ee05c469684152709479e0bb91e6a88739b4165544192d2128c4ad53a5888e4e94845543f889a0ff4542543d8c0a32827e9cfd3230150ee9238bb0a873)))) (q (q (ReplayFast.packedGroup 6 0x7a406f810523f50abe03e82af0ac20bac513c6630b1a463a175c2af0ac201f406f81e905d6165c34384d716b6198c39584472541233e4588575115515860f48ad0855f07a415788cf00fa3f843c287210ac2413c19e48cf81be04142ee48098cc60252252c8970aea227a17fc4e30cc63f342238d2c855f07a417f82af094a158626b878c894b037c082862b099207dc95485f928090bfe2cb8f59055f233c0f4c0df03ee0e9c87981e909c6139485a41e99bb217e41d38dba820b07dc312810906064d149688067042e05c4026813681bf0abc06f81e910122d1c08284a510d50ad69348a32820b037c1578809020a29da140ca230aea289a0f4c0df055e0bfc5a384a3055e0ad406f82af05fe406453b40df855e01f414080df227a01f414082af01be0bac082ca6f1eb1037e15682af0c5607a4250862b00fa037c15785610c5a127c0fb862506060a649918ba10f2e1c8419e833b030609c410990ef020a04ea5d0c6550b2e156c2ae851d0755158624f84a10cc615840cc88bf82fe14020f4c2af01be07a42ee88bf14df165c15a48bf80fa1a1c26b862b098a422a15ac1f70c4a400498d855b0aba179473741e9855e01f406f83030ac207a45f08131117d0abe06f880917420abc15a84a310d90ad6157807d01be31644048a6f126a01f42e486631fc21dfc49587630b1a0ad2537c07d01be20245d082af14de21f2157c07d0502037c5d0862b055e4ae4157807d0502037c5d08837055e01f414080df174229bc45d42af975e01f406f8ba108920abc6a8872510953546224866302fe34b262cc28b255d2ebe03e80df0892127c179c663274d0abe179807d01be2e84537883b00fa037c5d082f314de0aba15ad3e5278e4d3a157c44f1fc21dfc30488451082142c2378391055e0ad2537c4490cc634b426b86870b2e16347fd42f381be2e8417984a311b517a60c78d5085e7037c5d0884b01be2e8446d807d01be07dc30690ab0efa3f14537844903ee063c6a886631a5a4974047862502fa3644179858d080e17a48798da71a4e344a5d0c30309721584035817102f604fa140c2fd051e353c99693f10502389c5a8c28f23290a0602182fd03ee189492e8ba1050207825a3ca3d0aea294253bca4d0aea29da568cb630aea2d1a467cc210aea2eba2eec8ff0aea2332175cb510aea2dd206fc1f70c4a01f406f82fd051e353c99693f100860a0440481e085030a9c0f7c33305d5037e06f828103de0bdc43841ef83de07dc3128ed9053729042ba8a628503037c14088ea83df0a6c06f81ef05ee0a0443840df8ac20ccc06f82ff0c5612fc5ee85610bba15d452081e9168d177606f82ff16c6177453142ff860607dc31282fe8bbb18ac25f8bdd0ac207a61818deb03ee3be46f6862505320b3c5f0806721aa4cc45688ccd02f63cfc0bb8ec11e1a07a47624281919e18341c9889c83df202403e829b01be3164518862b098649440fb85390b720b3c77c85dd046a0a2c78f826703de3ecc14045dda4a217740df89c698b3202406f88710c56037c261925124ba07dc3128f2d17c201a496e906098031bdc1414be183ee4fc410b8271157f06e471440dfa4ba07dc312830300d60a649f882170372497c2b080df21de2afc24f817102812afe13889291c52255206fc62502e20414177813701be4b722eecb6b1d062bf22b0c30303ee361214dc80911d645dc0fb830300d64fc410b827103722d8c7148a6280fb18ac03e829b0ac206ac2ee85670ae226542b885671802240a2eec07d0ac2159c2b88c248ac30a6c03e85750ac22c242b88abf1191158603e85710aea2eac55f829b80fa15c414d856712060a6c03e85710ace2cdc03e85670ae20a6c5f592a507264a7c83689948727113c25190ab17c21dfa17fc2a1020a0bba14dc2ff053601f42b8839323aa211a17fc2ff05370e4c03e85710aea0a6c4b88b93220e235a237c62f0ac23fbc3bf85270bba42ba14dc29b08de01f4404857110f111be03e84a308dd2f867f5829720f614941c84bb5a57648da237d0ab0efe3fac3be860d0ae2113c23788a485370e4c03e862b0536441c40484a3176a455a14dc07d0ae20a6c8aa4bb58726441c855877f1fd61df403e85750c561834227942d08df41ec2928f9e872701f42b38571184a01f42b8857517560e4c03e857111e10e4e03e8571130601f42b882ff08de18ac9f1830303ee1894822839320324c6a237c46f00fb2ed44c6807d21c218ac5f081ab176a23ec600c4ab207d2f865da898d176a01f487088fb060606648544bb597c215ac870807d0c562ed447b4be18c56438403e85770ad62ed44618abf00f92ed62578109161206ac4c4830300d6066409f4b09895e358a1cbc5b30ab901f61cb807d13190e5e2b5839700fa26221cbc07d10820bfc03e83970aee2582537c625089a17e42fe8ad105e60e3c079847e872f01f4420829ba4ba07dc312830300d64fc410b907505330aa458441df98b241ea03ecbb50c5606ac87081df14de2f9461c91d521c22dc462388fb1032206c1da906d03320c0c25c806b14e6050409f80d101e6128c7f085611fde392c3be829b053236340178de51f8a0e5c03e4a6f8ad62f842b588f70ad641b40cc8303097201ac537814101a2128c7f890ec976b43848ea8e7f11f639fc5f290e1220e2ed425290ab0efa) (ReplayFast.packedGroup 6 0x40623f85770ad601f45ea8101120e2f0461481cb870a49ea080c47f17aa01f45cd8101070a15ac03e927b1202166c47088430b2245246fb842f07fa141c95d84d7236d040623f8bd5173601f40e5838508fe2f545cd856b00fa1644080842f02fe2fdc95d897e82030c0c2c88df7085e04049954b9b8ad615dc03e88c51736258c2c88c07237a0e2c1c18beba5ba2fac0134c0780fa4dec6fb81db0bf634e45cd896317d704044d0c0d91b3511fe5ea80c91af2031c2d692a517d62fcc4888c530946113c181856f179601ac25c90ab1e921df44d0853f1f8a066423f80f3027d2fae063807d17d615bc60384a31b4e2e4a6ddc64f085d301e5f580c700fa301c6d3d149070a110c1fe872f07ea01ac8b98908980f15bc0638bc3018e44a47ac4beb818e240c5f584a300fa16440638603180e265431e81991b0a2de46d381d51042036422c4da7940e14ec59b4d858cce3e1a6bcc0c711e2031c0648f7d17aa35e46c280c7254a01f42c88e77070a46f490f842f037237dc08085f90bda0b840bb91c1019d36361fa872f083136162b780c7175535e60638c2497ab031c6bb807c974f07649bb4a6194f60bdc15081d9198a2652078c2fd051240da064c07d018e35dc530857701e2032431590a109562e9a530c0f100fa03240638d77120615bc5304ba78c4e1644085842f021e254a530c8c911ca211c2c884df257610ba29bce77119103c603e80c7019235dc07881cb8ad623b2078c0c711e2032608483030c4e01f407881db039614dc03580c9096604fc6f78173202914de03e80f10396076c08480c71aee180c29b84af17aa42747ca8df68a6f031c03e8d770a6e15ac2bb8ba68a6f361461240f194c201f42c88303021201f4298932b018e35dc5ea84af093e14648de8537004e03c46bc8c071b0b15bc5d545378a6e019c0278171026d35e62b5857721be3d645e04d778b6647726b1c1db0396009a45fd09f237a076c013410b870a110c8a48fbb07e1041645f8350818f01f42c580c7020a097473e810b0892198c2c581568217162c2178625240e07dc104810a9abf0cb46d34be189c2140a082c07d018e198c7ec807d018e18ac0488105141d042e08582ee820b1894858851703ee0e0c08291d897b3064c09b4105a40e162c33184470ba6287485880510a2e180c7488d0d269d031e082807d0c56031a5a9c06b0606086a527c16f02c50d0e945882685bb128c58b8a4f25fa2f6214cc4a316a5031e73e858b070a44cc8498e77088a17b4217841905320fec1f8820d0402031c3974299870a162c2228e77266a44245538085083210bc14c8e7d09860d0c5f082dd22412f867dd848525752a9e2c584208533424c28c85ed088a39dc1c2806b060635548888299096607f4a1185aa8687130c84985190bda17cc2fc8603021e12345539110827b19941a191cd1eb1041603e862b012204f408288390ade210a5ebc0271a720e0c84744598a6e0e0c6af42dd8c4e0b7209ec62b00fa162c22c84bf17ae0e0c1c592dd237a0c0c01381011ac62f8409e813b040205b472c80ce97c318ac03e858b1ac62f5c1c58383237a009c080830325ba4cec048940721fe2f8410082e902fe13444ba4be18c5601f45eb838b0b160e0c22c84bf237a009c0808303020a04fc5f08f830b164a3a5f0c07d1ac618ac5eb838b0706024496e933b21fe501c5f04d6380fa2f5c1c583830b1646f40138101060618ac22c84bf0a624cac6b181710275358e315809102fe35469bc897497c3102426a897497af18ac22c807d0b1612fc9bd852f0bf617b471883031a720a640808201027e05c4176445980fa0414084858b0c0611645ea908f07060e2c8de83ad21392f5628c901688b301f4082862b0b162f5c1c1838b25ba46f418180271af211645ea4bd78212189c082807d0b1618ac9bd852f0bf217ec28c82e117ab0eb40bf8dbe820b04145eb807c820b18ac03e90b1240e01441c192dd020a1324a058bd500a2145c30181cb17dd2f5e858851707064cc25eace2700252ebe7e092c49377198c4dd453b9fc21e14390877f0e223a0c783833a81bf128c468407d80fa14ec06f8a0e9743128c4694b5b89560baa5a3c49f05d5283e2db8a26902715d4885460b9f824b6229dc81311d6204c5a38bd5089e45dc6108a0f0c162c7c5ad906d14c642ac14b8f590efa14ec33b4b5b902625f25a3ca0f0ade204c5d28a6111d5283e40980df1831204e409856701be23b2409c56701be30a45ad8a610ace037c40984a317ad204e5ad807d14c2037c2b387a70b722d1c5d08fe10efe1e1438887211642204c5eb8a0f0f1a3a0c634833b1eb213640df826d0e4d2e862b380df174241b45324ba18ace037c4bf4b47968e159c06f8b6494c301ac18184b3269205c40b98a6096b7037c2ba8567174d2d1e1998b4700fa037c17e900f06524a5a5a8cb1502e23a225a3cb5100f92b4622a90ca94df172494a8a50919f16348b1934e90073ca47028e428ac3193c76a42ff8b1a111c86d91c683d3198c95b833c81bf189403e81f701be465c0f482fd051e084c9f8804325ba07ba157c4a710d507a60f480df020a0abc46742eb8cc64e92157c0df05d607dc17f82af093e4aa42fc92f085ff037c17584e300fa037c0f482eb05fe165c33182af0c5a127c32a87970e42200c19e42eb855e)) (q (ReplayFast.packedGroup 6 0x1f43ed893090334f5c07a47db8dca250204ac0f5088203d49f380948bbb24dc3728926812b03d43158091012a198c2ee8727894e257a2eec0f5012a198c3158091240e06e403e89390dca24a204ac62b01ea024404a833100fa0cd4858937f1ed51296138846f8b2e158204ac665051e025407a90b10cca0a3c69b84090c5602444ba9207216201442c591bd027a2f5a135c975027b44ec0a784d481eb01f431580f5045230fc2ba8577094e311c571881b103204f411a826b16e20ad67c087270f1909ae1938289183a25ac47d413d80fa18ac07a82290aea129c4ff40f584d618ac07a849f05d62f7207ac0f5027a177423782b514ed04f613580f5135204f4252858f046a16e403e8ac7051618bc3be8f7f0fb63e047ed85970b96198c60d8811101e1c9a3edc80916c5129603e828b09490ad619582b4894b2024569413d827a51442ee413d9a9e163c09e92e1032a06344be40f580fa18ac07a82d685373e04140c597144d03d64d4826b0a720a6c07a862b098a1f6c25282808fb701f41758ad281eb09ac4d480f50536276c03e862b061e1f6c4d994528fb71f6c14049db80fa2b4c49d89b38c0a48c419686db8bee328214dcb5101eb01f4135862b053603d426292d483770a5448e87bd12ae06ec7c08e091fb60cec7de84350152420207ac9a9053601f436d828101ea1f6a140cc43140629cc59940f580fa09ac563829b066a18bc3be87070efe1c444d486db14323d64227859701ea0a042e440f5a3ea466c0f185070ab6289c07a47db92962e8c4ab46db93662b9a14dc9a905360a3c332809511d50a6e4d49259125628cc7e6426b84d601f43158a7884d70a6c36d86bd0fb609ac0e889a9177215dc623858f13b509ae03e862b045226a414d86db00fa15dc5308ae303a23dec3be870704d51c9e2d2872684d701f457186090a722cbc14e8f5905aa165c0f1931b1f7209ac5b84a618fb60a6c36d86bd0b1e07444edc28b2792098c38c89bfa05208523edc6db0d7a0a6c3ed81d1061e0b3416280e325ce25962d989ea8fb71b6c35e82b505351c9e7bd87850e423e0421a8e090e4e0cea15ac60503a20c3c9e4929105890a6e15a85dd056a259415a86db00fa18ac4d4829b045215dc47d429b937e0a2c2c785b913b61f6c7c085970b96198c14d47db9fc21e14390877d0e0e3dfc3bf8feb046a11c43ed8a6093b7163c311862b1e8e353c2cb813d0d0e4b8426b816f032a13249d78bf4937f01f444442b58db601f431582b514ee29e4237c07d08de2b9c5dc8577188e0a2c4ed899088df01f42ba8bc7157a142c307846f122f11948cd42b580fa18ac53c86db046a11c403e862b1352245c4df8fe10efe1df43c28feb1efe1c1c39082b5045215dc3ed8b70856b26a436d89bf1fc21e14390877d0e0e3dfc3bf8feb046a11c42dc82b50fb73f6c7c084351c120cec054826905061bdc8198a7b0fba1f6c8044a7b9fa24c3440542b58db60a2c4d48917137e0ad4530c95713b7507c37249bf80fa2acc2bb8ae300fa276a48bc6bd062a0a2448b86851759245e2c78d4f051a199409e819106a51b6e53085dd14c2259453086db135214e44ff8b51094b27fc03e8889137e2a4453d84a5215a1c4448b49ff80fa18ac16b8577187e2b8c4ff8a73165d298603e862b05ae15d45308ae71886280c59984a714e7088c9f44a6180fa18ac16b84a700fa18ac36d82d70aee15d4187853914c20cd45398c1d095e2a044c64a73866a06447444a6180fa18ac16b85770aea29845398b7115c609ac5974a7394c20c3c5518a72937f272413589be954701f431582d70aea29ec2578f2c95232dbc1358b2c94f72d8c1358b1e94e701f431582d70aea276e4ed8ad294c301f431582d70aee15d458a942118391b6e36d8a7714e629842ee4a738c5a129c5dc8bc724c2277a530ca7714c22ee42bb8c4713b63082530c07d0aea4ba236dca730db625964d484a711851b6e36d807d0c5629ec16b8f590b2e3f843bf871112ca2982539c07d0c5629e436d807d0c5629ec539822894f701f419a4a738aee26a453d8a7324b224aa53dc9a91466345c5304a33862a01f4147925912761b947f081b90efa47dc10949a980fa18ac2ba82288db701f43158229146614e42ba84a710e601f423888891fc21df4383877f1fd601f436d8f58850326a48568280946701f43158a3314f3129c1144a458c560b5a519c07d0c5608a42388a198aea14e403e8fe10efe1df47f587110e0e29845228f5913661b6c51982808db71b948fa829522b22f447f486db1f564c324d9ca911546286429d89b2948b0c545224a618aee15d403e862b187e2b8c4ff90ad165d28ce1358a32948b0a3c72f49e1a1aa156a4edc4af05d5240659b856f1621238628c84588a6f15bc2b589da88ff29e48a54459870637da080d2c501d103262c88458818f031c2b591e4818f29242b78a7a80fb2f5403e8101018e15ac064887505ee0a840ec8cc51085032603e847f00fa04045ea80c70ad615dc06481cb14c90326462847f1489031e5ea807d018e0404530856f019221e40ec8536819301f4063810117aa29842b788e113c224040648a8893c30e1403e40c980fa240408080c701922f5403e8a610ade23846d38a689203076417c93ef01b632fa470ca49119211fe17b81d905f24fbc4f080db1a71) (q (ReplayFast.packedGroup 6 0x6e48bf8a6c8f1b406403e80950376233c4018ac70c5e1e1439084450b1a16ac138878d0676135c48089e714b22a7c8ce8b6292034aec480855d239207d41fa837f070e009a480d2bb074a4c042f785f90ab607d4013807f2229200e222807d10062b445ff4803a0321f7c315831b074e11c419a85390b5645ec8e48f2b1dba390c0178802919f40c404a48c182fe12721cfc449102a0a3c0bf839e90470c3c6cb481b8bfa4a9a40ccf5f23ea28b2409c32d059639a41d2928b03ea1a0e11781b68c5b0cb466282cd01ca4b9a2b7c623074e48342b7855d03fe0cb44f593e125160b2a2eec32d25164b9c163456f865a27ac9f0928b058d14de0bf817b09351496196849f0f0e495c9078623074e01141bf920d25ce4a2c92782c68717111403592311a020a8c15281d7004e0b5e1bf83a507e906ee04a91330376025403e858d088a0b5c513934f05d612ac12e859707fa127c56382710c5e1e14390838b067e060c88e84e1119e34321c5c62f0efe1d8c7ac8b75252a2e0216bc987037625544ba8095088a18ac392849f05ae1e1c31183a708aa4a9a16bc1bb12aa025422287250fbe456a0ddcb5103750ad615194428537007c04241bb812a44cc0dd41e9889207a20ddc095206201f415a81bb124a24d414d8928837701f416b81bb0dc90ad6222849f056906ee14a860f0a72471431784650efe1df43c283911efe1c1c390852503750b5e49d893f128a24543049260856b0ad417587df107d0ad624f84a305d625b2063c2eb12f9025604a82b5018e18ac0d581d907160ad44a38095056a031c31581ab03b20b5c1c5c59126f60e2c8c542d78aee0ad42b7809513290ad603e82b511820254507895f056b031c04a82d7056a15bc2ba807d0c56024456f881b093e0bac40944a782e22c5216bc07d0656163c9e481d105163dcc131821504260c3c38c42b58ade15d406380950b1a0ad44be9335237a2f5c152933b10850ad604a8a0e818f025403e862b018e0ad416b82291032075449e91c304e20a24253856b17862d345e591292349129e04a88190c1e2ef45dd8b4b08b22f0216bc2b5123e031c4dd895f056b031c11a809500fa15d42bb856f0f4e0b5c61c8ae91896208c30185932712129c2f98c25132a36145bc82b518a50b5e06389bb05ae18ac048809510250b5e04a856f12fd031e04a85dd0c5a0b5c24f853705d6031a29bc095168e206448086830ad614dc4938bc28d072eec49389d685af18b403e82d70b92269450a8a7314450b5e31682d7012a20643078683238a11942b5919b0a1e2f0a16bc2d70c5a247a16bc62d05ae251e04a893d92c615ac4b34901920215ac587481980fa2ad42b58ab885af18b440c860f00fa18ac16b8947238a18bc3bf846513c51a0e5dd89d714e62c3a316c4a70c5a15bc04a807d0b9226ac5148a73143518b62b78577012a18b4341893d1202281c5398c4a927b1a0c3158091103715bc2ba809513f630dc5398b2a8d0715bc2bb8575012a01f43158adf01222ba2316c56f0aee02544ca8095103615bc2ba86830c5a262240dc56f00fa24f22eec07d0c56177440d89d323e647c49878ba9124f088c7ba87131f862cd240dc5dd1482177440d807d0c560b5c85186e5037216442988507122d247e03e88c18c56024416b481b80fa2ac240cc07d126d177625380950bba204c2b78577012a309431580908bbb15bc04a8a65012a17742b7857700fa24f4612862d0d07183c372862f0efe1e1448f894d12b21c4439091228c5b1b940dc93288bbb15bc2ba89888a773f748fa452d83b23402157c9c916de088c57f41bb837626420d7c665118103d67ac8990812b03d4220809501ea076440c4095812a0abc2ee852d0c5a06bc2e489a5145e292413c8a4d08b30cec84187be835f14b4251862d01ea025415785dd124e01f428b8469035e14ec341829505661bf47f58f7f0e3a1164a2a89d90f7e277a22cc517227a2d142c8845909be206a341c49f11062abc55684df19e237dc2048d808a7718ac8f88ba9259a274c13c93df261d06be251849f0a2e180c89c8b9311922e7c31185911bee0e2c31e895308aa33c484f8103035e4c42296c095055e177403e852d134a28bc50a8a4904f21a0c7bd452d81ea0abc2ee853b0a5a01f44d78a9d04f2164455f909e8a7703d404a82af0a75249e315807d124e127c28b895f12ba510422c849589be1252493c9270a5a24da2eec2af135201f407a80950aee177428b8a1f231a1df47bf8a5d0b22116484f8d632576135c7ed8a889353129c2bb80950a7603d240dd09f2576358a3edcc2b15b227d45398b248a7714ec296c52d0dc914ee03e8af5136e2aa429d8a968bbb24c425385dc8e4f050c03b93608bbb1f6c296c1b927ad0abe29684a7093e03d428b862b0bba1c9c40d89a923e6294c15749a9a2ca4f5a40dc4a7093e1bf4826881b0cce3f240cd86030b2237dc209916b1b09206e3158ba913a642b4987472780fa18ac44183152831177629684a7093e18ac39386672882439c8c1895c8a5b206404a80f50a2e180c40d85dd135237dc2968a3f0c7a36148f149a98372180c03e86e51bee14b4557863d1b0a2ac22eec07d0372177240dc0950aee01f440c81b901ea180c40d89db14ba18f44d48a6893b7180c3728acd0c7a2b644d4c5911b09206e04a85770372) (ReplayFast.packedGroup 6 0x3f3c97f838f09ae031c3c282dd09462fc452a8bf30a160a54230880c8f0b031c317877d1f8a40bc5f88be514aa142c3c248198216072c04a4803812a042c25c8803102703840cc832d02ca05d482e48038216025425c806b03b6110c59d47df812a042c0ec8781061e0b2416280db1b751c8e26b84df1fb63052085c723018e042c56888e48f0b0a5448b8fee87e30c24540410b818e1a1c03e92a30216223c48488fb11ae142c2278f7b0efe3e5c452410b818e23c404a91330e4602541f884ab0f0a191c217810b0f1b05343954785812a1c8c1f8860308860e146fb85911a8e3e9c2f990c087e3180c391809508860e146fb91490b2244346a385f90be617ec28c8d390e5e0fc43c284eb2576101a3c2c6512182056c0b0850302fa033a3c0c5fb05460a9482f922c8e8f0254392c1d91ced1c8e063884683b7153c04a81db00fa153c259809509720c3c11087230ae2110c6aa8fcf070e4bdc273893b131624744b7894b094629ca391c0c70966025425c807d0a9e0c3c2218d551f9e0e1c97b84e70e461c4c3c089411a5e25c2391c0c700fa25044cd8921215a253a1c0c19d284205ec80941db8a2e0c3c0ed922d267e0e0497345c583ae038c5ef454f8a9e1c8c2e2856b12591c8e04a91330a9e17142b8892a8b8b153c06389308adf17142b593828a9f12cc2b780950a9e1c8c2b5857113120e1493c88428e47031c259856f012a17141c29279108d153e2a78389a26602520edc1db0711153e2a785711082153c2b884b30ade025425c87df1f9e0e3c35287230e49116614a859b08b2451464f82710f2606e410a870b19451c962b8807d127625bc4ab844f0e8e135c27f81831c111c8e251896e8a9f15bc063809500fa153c42346df88aa137c8b4454f8fbe153c951862f0efe25044cd898d12e20a5428593068d4b199c0ce926a8d0f128c46b45e9983a159c61245c5932a159c4c6456f812a110c259c0c7012a15bc4c19133096516ae03e8ae30ace2ba22b7c9830ad625fa2a7c4a312e114ee0ce92008a1b0c9c144896a8443188c11044b38ae225f2110c3a70e4648341bf8387004e040c110439f89462b0216ec4a317c90b5e2f785f923d50abe01c907285333df42b891768273149c36f40c78272031c0e3c083065e0aba0dbc3a726d904f60ba8159026d04e6063809510ee02540638c590c5604e4222813d093e4e643c392570c460e9c1bf8387241a009c0869324827b025409c8445018e0a2c2d585971eb2212a09cc1b7018e02540358c59051611142d5859702722cec24f8f59130d04e6063858f0516025403593bd0c920b740dc84450b56165c322863f00fa06dc563850d18b240c40e381d301fe04f424f82991f9e154409c818324e2295c95f8700827b02540638c59027a25d20e3c44505ad04f60638095277a192414584450b560abc040858f00d60b740e381b90b2e191431f807d158e1434931913b03a604f40a783fd0822433c1fa84d7071e0b8c149862f0efe1df47f587631f8a0ac48178a6e85bb40ac10a42af8516163c80f41b7818e02540db828b088a3e0a0dbc4450fbd060614e9006818f06042c581b7012a031c224866302ad031e0c080c7036e02542c58445070a451c15782dd07e21cbc5688fba85bb424c28c84450b16451c31584c315a2101a157cd5500d612cc6c64181818e06dc04a8181073e4fd42a7418183022d1c0c09019144d06060c081b7273106060638095030201ac18785dd0b1a11141bf841926063eec1fa418180fa031c04a93f524b20cd40db858d088a14ec24f82dd02ae19247c18095088a01ac1fd837f27ea49640db807d0c5609c40c0818b09ae2b440bc918713ce059c3c8879700ee1bac39082430676272c2b382ae830311142c6818b15a2041c0c084072206056420e453b836e01f45768fe11eb21e142cb87210b5609c419d8a37147614ec2a08b648a9f241c2b388fe818f06dc50780c68873108439791d0873f15bc61440c7812a06dc21c839f093e153c063439f836e02541cf8439133215be2b38c208a9f159c4bf439f812a1114467839e8873111473b838520762a9a1cfc72512a90e2e1478fde836f025489981b68377162c3018438836f06ec04a81b7093e17a40db81bb012a18ac1c5839e8a4b0384a24438b888a0e2c292439f812a06dc03e844520620cd4117862b073e0b762a784a322ee485c16e439f893e188c1d387df24ae483442c831b26863c2c76e9153037e513451241b780fa02540dd81b727ea11241cf8663144e0bac5818597095609c46968ac709ae18bc34387850e420cec45d41b78376025403e862b119e0cd43c68605065a15bc5ff8b6b088a0e2c31e822f15a2130c35285c5103205e479692c301ba39a416082b710260fe41f8820706fe06dc94546a5958e18bc3c287210d4915be3c6807d0376233c19a80950c560e2c7ac85970ade130c40145dd8c5a075c0e485dc90331114117832d0c0a18f495d85c51026457c1f8837f24be009c83f930090270e942aa925f042a204c03492e6900711142c685ab236a0e944018407083a1064796807f25ee08244094803888a16ac19683a50296200c0b992c31c3a2f4c973881290073cb498082090bfa204a3c6c62b00fa233c0dd809510062b1c317877f0efa1e147f587070e421e345b5833b15ba09c440c81e31602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bda48ec847108215c4424485f8dfe0b32253cf6907b63972185c04f0201049e18584a7024d0c2e744812683230c2c3328325041606441ab472386160c943918350862741242f88e2705890626185832510be412409585f10625049e0938189124e251c093818906120c9431d904920b232942f785f1058a0b1c0eb80e9004602fc4a68e7902fe433c26a891c929b13b4268891c8313049c4a38189129700644ce4947824e260248ec91d1819249e00c8926928b0c3442f494186ca3eda49fc023003e03a249ecc85059914d62c883830a69049e00c8337024d24d6150892a83df0a8431281ee800700b401580028703437c1c0493183f60862496c17f0a051e3e0ff91d88adf4244496909b1c91068e0d1937d2771049e093878f0ade127c250830d0c7515be4988969061224d449884c50fbe0c942b7893b8ae623f249ac90f126320e44239247194a24be2b988ce8f1f0c244c284c110bd0e068948bca824f049c0c48969024e0e040c4878f27d64cda3c7c30b0b3216b46f9902303550e064cf8189864a0c2c342866709763f541058380824f2614185885f061641642d691270cc20c2c19290490be23994163812702560d5c7668e4d143a028c750878f031124b684683b71c8924ae16282c7009a3e823efc5990fbd249e5e28c57064a30fc2b6856f1899249602790031243008c07445638ac60b3248fd0dd178d24764c585651325245e30e83110c690bce22482f2922b18f4497490191f6233e2b688f6911711246aa429b895e18142c68663088e4be450283350ca24ad414d808e90470de4a064819895e066483b472f8e5e0fca409d33b03b217ec85b445f8c7a117a408c40509a9203e26492a690072ebc07447df8b5a3d223edc5f110360e8c973478d8b163e623c2c6051abd147e17b8d42800f02ac00341f98a3e07e23bfc44724a51df63308d18807f190c01f8041189d0a7e309829e8e9b02ec9a647478c0a1d32372c2a128111b7e05b8d988d9f09a49c6466b80623982317c2711ce1183e00e8e6a8bd32e8448241cf839e18b22d5c04723c115be184851703b248b46958563809e32122a7c5ef0ac5149611982608a2b08cca144461a052116610186c0885f05cc845439f8c7a1154932410f8542189417b81f705de1814087921524bd0e4e0eb804f05990e261d4881a8533127c282878684f701ac070827a8443279c5fc82231631072e931897482171a5c2118c7081eb4f541fa40df861e4b9c29240c78522084a04ad2c70f7d006604a80c70032072c07a4019821615ac00c807d01be222a0edc0950e4a031a07ac10b0ad6006403e8ad501bf0e24063c019021615ac2b8809500fa2b8456f80df018e12e40ed822115820e7c855877d1efe110c57392111b01037e085807d003215c444440c780fa042c2b88ad300330e4c085856b0ae2031c04a801901be0a6460c40df8032127c07a854f0726183c0858571012a128c06f846100d6294c1108be314a22d5422c8be881bf16ac06f401981ea0e4c0858571085e006213dc329062a065c13d40198c1e298c407881118361b94851862f00721194069877f23361c4428a8513003219ac58d86cf038a2c7c0a28322885f03d42a783930c1e042c21784610c5e1df47bf8fc5012a12e430785710ade110c1108d811f9e2f8c26b838f205d15be04a84b90c1e15c422182211b023f3c26b838f212e40bc5f444618a9e025425c83930c1e042c2b58571018e4f04875806b14a62db422c8c3c885f042c2b883930ade23e207ac393021615c40638095085e03d42308299853223aa230c0f50726042c2b88c1b08c23082259c51d074a0dfc22d936e81eb10bc04a80f5093e12cc1c9810b0ae2037c42085ab95a2237a07ac42f012a03d425c84b39026076a07ac10b072615c4063809501ea12cc2d58b6f205a310a2d5c5710adf118447f451989561b7a259c3090bba40dc22183a506fe16cc8c240f58726042c2b8898b0726042c2b880f488c3166c7c040f59322166c07a442f8726042c2b585711832042c1c980c70ad615c404a856f11ee12e44094393812a44cc04a810b0ad60e4c3a3842f070a39dc6fb8a650372141c2309088885f39dc0dc86e514c90e4e04a9133012a072c04a87470a9e0e1443b91490b2237dc217851907261e3420343938e8e153c3018591012a0e146fb85f31b0a39dc0dc860f021615ac5d086e50b9226ac51a927714fd042e063807d02160e4c56c410b8216025406383930b5617a4259829984420a62259c095018e042c1c985ab096617a4307862f0efa08846158c1d14d22f6c2858295235112ce259810b012a0384187878500d6127ca2447858726031c03e810b0966477c3ed472382f604da2d5c095021612cc1c980c70b56127c7be83850b2237dc21785f90bf6036408191031342033c0aa8dd28b571f7c04a8393018e39dc0dc86e514d112ce1c984b28a4b4d0401092888727042c063809500fa1c8c40c85ab07260884561439380fa031c391852510322b8c50f92a307262a5a292c723012a042c25c80c70fbe16ac035830f0a4a076a391c095021612e406387851006153c0cc8819088608847e792ff2782124414a910301a20acc37e8f7f0e45200e3c2810b012a200c0cc88229007031c08581db0fbe15ba3c2c8190216200c2a7807d018e4a8c04a84b90886) (ReplayFast.packedGroup 6 0x121c1b4c1070312354492f430d820e0c240e8832503b2062492f89fd0186064424e42bd82fe47a20c8c4e512e9062608381d71241041e5a883090312084c82992ed020e0a8c0fd83090c0a0c9416690530bee17c42fd82a3271e049c021418980860c2482981070c0a0c9416685f70be217ec151938f031241240c884c30f0e00643ef4191808606441849053020e181419282cd0bee17c42fd82a3271e0624824878115a200646188c03039f1594613419186120c941668107008601a46424189874a254a083c30927ee010c184905325da041c3168957024f0e944ac41078612414c2f89049013300644c24043820e010c04c8127064a0c240878685095e082c54082cd20a632ac27192ac821f389c03680410599041e2fb863f01320c941848fb9058e082c37f936680870c2404c812700864bb45e78201139a01b2021c1070086041c04c81270bba043c0c48e970a5a08044b8410f8bba007c0368098820f3a2404c83250dfe0c340c882cc8087010c04c8127064a18147ff81d91a563e2c2f885fb020e04ac08b8499072614ca083c0410201010e0218099024e0c9430281d109ce0a2435b85f10bf60a8c37f938f06ae07c4323821304c607ec38c83a9025614da021c099021e080410580431ffa049c19281cf058e17f42f892e7232e0af472f81071f1a2572083c10711810af67138098839f049c39181cf0c4606aa0e7c099021e010c09381c91bde0af41928605039e04ac9a0811705df333424c41cf8132389c087d05301320c94166804125ce0a8c2f885fd0dfe049c087821303e207ec0bd83a91181043e8298099064a0b3402092e70be217f47fe8127040a01b48cb812b022e1264225895c81330c2404c81cf22de073c04c906d021e0c04177410fa7a2073c99981cf024e4bb4087830103550d3e1c08f211e7a393479b8f41014a19aa0e7c0990612049c19281cf03362a0481b834f0bee0b1427181fd102a217c852434f8132073c18486dd0cce18141c18d84839f049c1848099039e17dc917872305df132400941cf81320c2417781cf064a076429a42efa7a20264192830905de0b1c072922f024e1c8c264822908961d1c1b442ef81320c2409382ef032e038497142ef8be217f41848127064a1c8c114940b0992203c2258393094d0266192830905de17dc16281d1064a0c2417785f7058a076404c428782de100a04cc3250612122c33382ef0bee0b1416386ad01320bbc18481270916411c143863d1f7617cc2f585b30ab206aa177c9632666258c093862706120a84245834f126a0bbc19286850c0a07dc30586e4926b0c943428934869f049c4b186270916199c4c58347069d262e4b1848b0612049c4c584af2691262e31382a125da0c9449581fd05dd258e192848b287a122c3338309064a258c0ca835692e3465c0d549638916049c4b1834712e212bc083901292e3122c811848b024e0c2482382291277006449d496f940215cc508496386120c9424583518cce06541a8495d9bae0e4c20d448b8612137424549318c824dfc2104287864a17dc16382c5009a0744042828f050e2c5204cc0650e760a1c0fe809889170c24093848b0e47187c824448b8e46122c0938309064a18145d3860b0dca0ccc5ae472389164bb4087812689174f44391848b061225040e48930891725741848127064a0ea424582cd058e0a9492f472392ba0c24192844b0e460b341638a1d054a0e4c20d836d24bd1c8e4ae848b1bae0a24802896303b2075c168844b0835122e225895d024e188c18483250c0a4fac1148723058a1e240e481d709160da2391c12727d608a44ae83a906120c941c992e70b8a1c8a4aecb5112ba25bc7ff81aa92df049c2f885fd101e171419281cb8396037a4b1c30912ad25765a8812706120c944ae81c903ae258c4ac82c692c7188c30282bd1bde499406d880e92bb0c2482989598b664f82245c6050992122c1b8934092af414c4a2c217054607ea4a0c30904350e4e1c992f690bf18f47dd85eb0bea13a4206849d02ea059a009d40b00251d1e4a0838c8e4713241b443f186f623ea1b4c4a707ba0f441eb8e5a86270c4c4ab83bd079e3d4a189cf4d1c9e0f0c7a541ef9da6115c0134127864a07bc184812703120c4a186ce2710bd049e18481ef024e0c34540903704163a5c262430d83de049c25f830d01c20394036430d861207bc0938325059a082c186835703e23b440bd813b0e310c360cb8e2683df049c0f783690cc21c8c18684c10dba41242f58e75070705fc9c2436983de049c25f86670e4613120f7c945024e07bc18483690706073a1b4c12703de0c245408bdd002625740288959071a008c1b483f10e8e06aa1f8c1ef12ba0144093830907e12576093832506120b3406e80c9064a07bc1848393024e4bb41f8ca8112b20e34114836508963eda0f7cc7907e2199c5ee81ee87e3049c1f881270e4612840f7c95912ba129c11481ab05ea07ba4aec9590895129e25383cd07aa398a4acc9590cca049c391933d098125663328309024e1c8c540922900262be2391c19701c21c8a4abce51076e394a493c9271c8107be0fb81ee927724ec487491f8f96106a356ca1d0d590e061c0891e92a70814879494f871a0d9c20e43778bde0dda4a6c1fb042d251e4a385410a863cf24a3cef30a7e3bf2493cef30786)) (q (ReplayFast.packedGroup 6 0xda225ecf111dca08ec75143f982020fe4273808f198a04f418587ef003219b4253c335094d12ce48588a711fa244c70c8862894f16cc1c043f9827a023c1fc80e11d2e06640b28175026e08042d9931a87f3023c2ee85fb027a0c2c080895906ca0e949168377927609ca185c65f122d04f604785dd06160ddc09e90f106ee0dfc18583770032163422283f886ef0404047830b06ee0244139813d0032129c1b284bd0966307a272cf570792395a25ed3e10fde23ca253c10100320cd43c6837704e6307c25389eb096715a461344a797ba12fc1bd8f4e86ef1de47f2837704f50fe69818bfc861704f4080830b066a0db67988189a7a6449c0c48c2e86d7074428a430b827a023c28e830b06fe0e941b6912b06d50c2e09e93eb011e040400c830b04e630c42b98c1e86171474895891706160d94323844b08310dde2f887ee86eb150429f8efe86db14741bb855886d70d9c1ba855d282645842ac8cc50fde130c10081fd07f10af615e8f4b079a3d4a09ec101066a023c09e830b00ca17741b2836b0b1a3ebc2e1841886d700641b783650b5a0e9422584190c8e245c98e8bfc86170db42ee413d8b2e040419a808f061601942d9858d19163ebc2e1841d0aa610642ee836b06fe23841398019094e1fbc0708e97052617c409e8c1f184e2c9c4fb8c2d0a1250e209ec55f0316080409e8164894f1c642648fb6861716cc185808f0bba00642028bfc8927185432a903d0f25122e2ae836304310c2625e9242838700bc031868b0da2070c7bc81a51e063dcc78b41cb9dce149c7a7408f811e072c18488170032037e06f897a890f12bc24a440b852241520e5c08f0612072a06fd26301bd0c260eb8e3684c301ac8e984bd0fb20c92047c08f04c21dac18481d120ae158c49e804728190c26130830902020cd43028ddb19410c26184840383b224721c9c9a3133e2b143df899c871316b41b44107820e4e2a1c0c90b114e243c431882512250c26080808f127a01a4093426184c2074404c81c904620c24185cfe50bd6322a184c101113a0cd44c189810b6623d44128858859b25f44c1856512fd0b1e2b2890e84c3023c16682c5056a158c49e85f7008e01a41638493042e07ec1308308858f01a42fd922d02020cd42f8821b042e07ec163830b24861e1c7738f4f0a4e2102185c069043604042f884c31fca0a42163c3a722c20d8c1fa408f821e023a15ec3c107763d32152c3811e610a1e2bf8c3e811f0a1c15e808f058e17c4152865f0c6d0a9604782cd058e075c97385f7050e0af43028ca10202076419a8393061606aa047c08f03b2158c9bd408f850e0af431d8101127e0a1c19a838902de05cc04782a50727128479642a58c0a0a921c4c287057a41dc48e42a5a55a3ea424d92891da60eb2143c28720ae07442b184e70bee0af43f88c85008e191c27a8420850f0af415284ed050e0b1c2fe816d09a220f2143c2a5050e040415e84f9122e13dc19a8d3312621814650832585223f7a143c2a5057a131419281d91f160b1464285630be2007c90583ad050d0c9615e82a502da13143958d3309ee040419a8273124a106c7dd8312854b0c9416682c70392075c152802724c620f2192c351194a249441c8605057a0d4432f891702020cd419284e90d461944205883d24c64c749bc85fd25110da62cc8f3086a3006442443479eb639541e18f54864b15bc186c8290a05098627382a303a2245c119864704c10c2e2f883888613040433487f0857b0af418482c70be2040431c830a8613043c08083090ef20c2ea0592b08613040419a80190c0a26143518ca5138a257c2d6830903ae03a47e092c50c3e48a47b088f511de166c47843098ac6321400f83ad089619f215ec27b099232944af897d0ae6260a13dc4c10992187c7f242119caa0ef47aa41b185220842093c2910435040608081270d4a010a0c8cc490b3631020c4c59d1845049e08085c5064a037c931810112ea09ec02141078d5e15ac2b88c3c820b0e4c5fd4101808640c41928309020e010c30281011a56415c0d882cd058e075c2fb85f103124b9c0c89049010a049c1bf92630886106c1fe80190b3225e415e87670f2a305c56286548203041c19283090cce40e40808107020a0d1c0bf81070086199c8984105864a199c0ca91e88203041c1928043061218147dc85f70be217ec0c8810100d225040838309064a199c1858351068e0412185c309064a041c02186051f7217ec2f885f703220404034830b061a0d1c0bf81070086199c9b883e50a050c36184832506a2041a15ed295239616020c8c6670dba066c6c2817702fe4a0c0b3418989561f6a083c04320620c241928189058e041c0eb92e7061a0c941848189058e010c08381d725ce049c2f8904903b200641b48c308313010c81881070392062494582bd020e100c0ec819088b715945fb4403820e06245e9804309660c2482c801917f90fe610c855707ed0da64cb8565183d06260c48309064a40e433080988313041c0c48bd3061b237415ec45b04d7052c4084191872623c20c4c19104d6062418482bd20b20eca15ec1070322062492f830909861e1c4ba937902fe3cb20c8c19106d109ae083818924be07240eb820b00860af41fb83f9081209aa15ec107064a0c34261866106d205cc15e439397ee15945fa430d861a) (q (ReplayFast.packedGroup 6 0x49c0a4864f059220249a787cb12a5052609586ff20ed05063e591c6824f0194080833500ce0214070881704e603fc0938649088e13d2093c32b065a190c327860505760b0c0718217024e05040a49414824f155c73740ff82020cac196829a81c30194196895f00ca019c1c48fe50be203841648649122e193c07f820b0e1903fe032806707123f942f880e10592075c080832d0c92245c652808523420cd43278fdf03fa287407f9299071a0d9c931841d0b8e13941ba8bf681ff05046eb841e81c30404032832d0c920e2448b80852342019c3bc8335058604ac4a680250c1e0eac0a0895e810b019c03286490c9e070c042844502ad021604280ff0386019c032832b065a192432780e1244a511c0c9812681c3019c07f8211010a0194195832d0c9e038422382611ffa01144a7426180ce03fc10880e1088e0404032832b04e6021419a86490c9e0984a1583470839098683b865309c61312070c10101c2019a108c1d9216e17ec1644127928a0b22042c1c300ce0194195832d0c92049c2228b0324a63ff450e8085003a2532093c067283a03fc032832d0c92193c0938fe50be20b2491284470842287440441418282393c1e48f4a82830f541dd8e50824f0404032832b03860cb403380e1028209cc19a8447238e375c18940ff80ca0cb407f864900ce0b0c10881c302020cd4736894d16060f8c1029373108503fe032806706560cb409380fe842301941968e6d0586070c295894c81ff01941968e6d0586019c9bd81c302020cac07f894d1ffa495207fc93f066a09ec3bc8273075a14ac07f41c380ca0cb4324891706a1064e0ec81d7071a05261b3934e82833ff43bf4127a00a1dfa070c33504f60382033c067024e0b1425c806b028201940338127058a1dac0358193020205241da833506560cb415682c3009e021400c85ad0b32395c7748ea7038608ec1178f168367098404c419380ce049c035810100ca0cac0d984b908160b0c0a0c193028106ce1758064824f04040328649065a019c0a482c503621dac1958403024d06c61f686b3274d05260338065065a19243278f9902921dac48b82cc8303011c3f5414980ca019c3278f9907120cb493d891c821f0064509801918b62d048568af6811f17440134067811e040403383350549023e0328067011e07640d586491f3a019c04781d903560b1425d810f120103fe15c85150421023e032864901fe023ca1282c8827b4c4420e408f858a03fc0478ca500ca0cb43249003127e12ec7ce408f858a03fc652806702020194195832d0c861924302808f059217f42f88637036612ec09e8ffd066a24bc0a4413d811e0b2403281010656019c15181b0811f03fc032832b065a1924327818102020194196806701fe32941629047066a192404783b1027a13dc0b681730c6e17bc26882b906f625da15ccf4b1c9e0f1c7a7413d80ce0b14080806506560cb432482b90a024b9409e42b980ca019c16280ff065a12ec736894c830346fc8c88f9c829321841f884bc81ff0da4033c2c500ca193c080830b00ce0524139406780320b141858065065a019c0ec81d701fe10141c640ff80ca0cb4195806703ae193c2bd806703b20b14185806506560ae40eb81c90586006419686430c0a0e7c89d80ff0402389c1fc92630f96497c2ae859705c6033c0a1898f133a25444a189230a160602171c17509a2135c4ce898f057b25444a18923133e268c2858223202103fe033810100ca0cac162830b065a0e7c19a82bd05720b0c321860505c60fe43e5926324be03fc24543f98c461744243439f803225ea171c06502020cd4162830b0032019c195866d0572075c0e486430c0a0e7c89d82e30f96139a171c62309be1cac0ba849d05c60e021cfcfbb080e008c22b84e6857b192432782bd1f761f2c21084df15f6140a033c101058a0c2c0328019066a0cb4324864f213e019c1cf83f9065a400c202d26312f50e7e204836720060e3402284f5068f10241cf87cb098a12841a3439f88124b24338406780ca0b141858019065a019c1cf83f9859217f498e897a873f019c03282c50202006419a82bb0c9e0c2c195832d0c8618141cf80e30af50e7e1cf8047083d0e7e736823101d2030c1fc838080cf0194162830b00320cb4296839f0592129c0338404894f0404032832b058a0c2c1cf82c90bfa181432185f103660064253439f80ca0cb429682c50616006430282bb008214ac06d839f0f9625ec931802703ea0e5a202d2e7080a25ea296c06502020cac093439f8c86188c1cf912c81ff080407f8bd88a2b0f4c1dc8e5089cf131425084e71c4e084227ac19325ea140a273c4c509423d3a1fcc011264d0a962d682a48713019400c832d13090db6598822314010b1603282eb02020b12175c019065a192448b8984858b0cd42d6836c827b39b40d840e1a8163cb2047c3b1062501960478101027a181407089b30cc60cd41628065194217ac7f282eb0d4613141058b02864b44ec2684065827a03845ad8101011e04f430280e1066a26cc331858d1942111c9c080650d461c6468642c5827a181407086db058903860808019027a03843b5833507f20e22087c5730ad2240a070c4f5027a023c08780e10976516a087c10107f2043c28a84e70649145609e84f50cbe509227ac3f906d316b40808019066a) (ReplayFast.packedGroup 6 0x4ddc07281b90392018406e85dd17fa037e89d826a81bb1634196937705420bdc3c280dd0bd6367a030c59900c2317459f8a11188a315c94e8e1880c301842cc80df0302159462a8c4d253a444a0c0c0df04f64dd42b281098446313206fcb311876280406f8c4081c72d846098c09163a27b460780df84f21532063c0c703b6283c4c240dd83fa2022063c0110542076c30280c701be07240ec80dd12f5037e0d98011018e189c17b860526ee3b64327864303e6037c49f80e31006074402785aa81c7031c0d9801105ee076c150897b08aa03846db80bd0191037e0848010818f076c0d980c703ae0b0c4bd80df0526268a063c1b300220bdc3f681db02024ddc327829b04e6498c0c080db01c6031c01341818356268c4c28293009e060214dc0110366076c3f682a105ee1c9413992630536036c071802703e6146c341429b894213143ef429381d24e549bc931d09ae0ff44cb91b1133906ce00882f703b636240ec81b2821f24fc736810e836706cc4cf427b96722cc42b28b3e84e7076c4bd408f811e19d2130d4470429084631080c38cbe18d2032c065054218848c483090c9224ac3728fe705da030c07041f588aa192483780e1091236da0e8c2a10c0a39b406e410981b604220e5c291043106de1b68c408367265c2b2898e836307cc08441938b1a11141bf83a3083248e431f86e28323011c0744149917a459c67841098c4e0a8430282f916ba04240bf8bef1bde009c1b8849c821f148489240ff82fa1342070c17702fe134206ed2630a4222f2063c1f3018d02160f98d9e81031cbc20c406985ee0046008808127ce283c034408180d2040419a801100ca0c4400c80810b1e117c042897a81030064040806506220c3c48940858cc61e143518447041e174a040c081003201941878311114e218c3d888910f5e185448584b3215a088c2d285a30e224da438e82771c260cf2040c0690022019418881010032020422f8b6081030404032831100322dcc4e78aab160a0a74034801116fe142c11182810b0501a6032831100320c3c479401180ca0c3c1888019121e00440ec8e7700ca0c4400c8069061e02042b688ca80d34fac008c0650622004400c859900d2315c6288af318ba2cfc28786111c5a1e443888f9720ce11343038c1280d300440328311061e01a42b2808180322412034c01911f901865bd856516e50046070801100d201841b584430aa6007401081f50b6615744f08fbb0bde3642030c065062204040348011061e0cd403086050cd2130c3c38e011f1101a600881d100ca01a479f808108b243ca040c0850202019418880690bf617c42fe80e10022026419a83a507c250340408dc6810b01a42fd85f123d601941888069056e03840088099074a0744221939d193901a6032830f0022074419582cb02020c4407082b5046601a4042806503a203fc360408586560b2c04c8335071e37e41f283e10fe21aa4a0684eb1f76011c9bc80e880d30194188830f0032038400881d106560ad4119809908861654360939d0a4a083c0748b0b07f6030c20884d512f5019e041837f28190186070801103a20e9c0328461072d004600c806506220c3c0338065002207fc07083a7072d0046032831100320384187801100c207d4033832d074e01a44ac82ca80d32594945406180ca0c3c1888011065a006407080690596039406e81b700cd0046080806506220384187810f036207d4101820700320cd435181e3010a14e430280990956268c4cf8393158a1e443c987970ea61d8c385872112f6110c0c981b3059601841fa8379070e44ec008899d0a16166c70a85811d763c947ab82af1cad018632484430d460ed48f783e10292018468983730a0606440c1859b067a2dfa0d9c5fd05264c7416a83fd28ae2bc20c9c0190366072a033c0670325072e4d1899f07261e443b1897b08860fd4027899d16164e542cd944f252906ce7c28019066a47bc1c041b1821e038413083e9072d064e2598ac51225043e08080650622006419a80e1061e043c15b8f3f032601a410181ca80d3040487983a505224b9c0348214821f0404032831100320cd404280e1061e043c15f81b104063e140d981cb84e635d495c812704f211a475541b38c4606cc2d9817d148d06c6324864f0a72072c91d8ffd04221e1c0d887ea8423006431183a70abe44dc26b82bd1339072e3248019066a0ed40e58211041e1acc0d88f231eb617046184211845e19ec108410f820201941888019066a038418782cb04f607d410182071f0a043c31183a7254e0fdc0278dee84f70b2c0808065062203841878261041e006419a8e6d195608c40d9810f917209cc6ba812704f2043a139d2f310c50986080923a821f00644c293ab25720cec4bd871d0e36110c3888f7f273a043c7ed8ff701d108467808e551d4a3c548d589192069021600c8085188a28045728c4916e6070e842914483670e9c16b900c832717c41d3881a83233d4472b8f631eba00ec9d841499c7a3ae475d8eb700622e12093c687121d03fe101839681c30404032830f06220dda042c1911889019e485890f0b36244a032c06501c202140338dad00ca0cb4070832b010a04040d940e1810a019c409806701c2283c032832d0656019c070864f024e3ff407f81930efd03fe032832d00ce0214070832b01fe)))) (q (q (ReplayFast.packedGroup 6 0xcd45e58ab9053a232406d8f2d021e1bf438d8fd1067a03440c1813b01e63f1c5d584d7060e259a161c8c901b619847ce82bf89762eaa15cc61505aa4b1c7ed40db8632232204ac5170c3a1e3a024c0111491005e16282b9168601245c6801701b64ca40dc809481b70ae45a180170cca0afa00bc017172e2e3c5c9859d01b627445c8850f160e0a5ca1c40db85722d0c161866100922e344ad80db17110b0e5c98b95002e15ac5c742bf80923f645c642b9972e2c1c00b921900922e3414b82b9226a19540dc87910f2e1c44390831d0676256c10e8271046e27442c992408573005c5c785a1172101265838049037e4bf45c84049802e2e3c2b28b9313a2005c5c78b97160e01242b38b952332163c73d8aad0b2e327c8a281b90f221e5c388872122da0cbc4ad4049802e2e3c5a180490ace2e52024c017171e01242b28b92809301240df82be80930ae4583829720f61bf43838048857f274415ec3171a9d012600b8b9724320c5c147919900922ab47fc929285732c1c14b8017172e48645c785090c9e0c9c4e881bf0aca41ec5c986fd1efe413433b844d233236cc556859720ce196c0a184d709a22e22024c7f9244604c41c54017857e005c9238b42802f0afc16182bd17260ae45cb8b8d0092165c29c87ff0ffa005c162c0111479005e8a287970e421e4c38587911fd6327c14a8fd110160cec0de81c11f7a4c3405882750d62005c33742bf85720af45c98b8d0ae22e5215ec2bd051620245c542bd85722e5c5c680490b2e27440088a3d037e0af464f8aac857b01f415f8b9485730a6c28b9389155a01245cb86151722165c4e88b07219a42b2024c04900322e52024cb91002228f429c8b9705722e3428582bd1726166c16281b90382012455682950c2a487402e91130f2240d47f5876307221b5c7e8929506c202d485d40498c3a462490d830503ee400432f8049042e156c08f8fbe858b2e5c0088a3d193e0b0e55682bfa312197c5c542bd85722e340088a3d1cf627440df809485732e5c30e8b91002228f428b844123ba156c4e88aad03c60a547de805d0e122e4c7f5917f037206fc9038b8c812b27445c892fd160d017630a809505a9000e001805c83eb016403a842b1b8507b60b58167017e4d5a0e4c3b307e906260e4818883af0e1404840e1837e0a5c38240d78846035a063ccf3203611ec21893f92189012603e8048810b02dc8124049818e0a9c16784c1057214e44e28bdd1df201240eb80ed0ee648d40148ee11d3e02149ab8e4a810b07b404d8cee809327145fe884900921c640708175149d01264e28bdd17fa07d44248625010a0af49f880e1042e0a2c0ba80492802058a15eceb51c9600b44e288491bd63be416786691f124a6c0248e9f013601ec117869905e23c3215cc4c105710aee38c93570dfe4af215cd21b17ba0ae2063c07d018e46640fb8bdd098e0ae61d88f3b119624141ca88d885531924a1b8ed0818f07dc06381aa854f0ccc17e82a706021b7415442a786021e1c26182a6856f4e5c43141f58bde07d215ac77f03550abe010801b03c10a9e19982a6855301f442442a785fa3cb2152c65f23110a8e8998443229216441c284388543162c8de933511c2009a14fc58b237a4cd44708bea8537145c47093308527233c461427b8c4218d43239065213e18fc28b860103ee1cb437a83651ac509ce197933884d71c0c37e86d9209a091c393914083e707dc00881d70ee64d5c10b40ff83ee07cc0ba80ff0c4207d62fe8d9e83e707dc070c2e91cb203820ebc2a9017a075a0edca870aca29f20ecc7cb194e107a0ebc1f72345013602681e0810b0a9c04241819fd61c440c041d1831e06ce041832f104206cc0b341cf813a31f20e5ccd12355072604185950086199c3f8819b22d61faa0d9c0bf21c906c60bf81771769065e2f5911a8327066c041817926c10626041859503360ca4286922b222d030e19483150185060610f8a712281052693184df225e1252088c2711011043e7bf8707053d041625c888a820301543a640e5877619fa071c6470705037e153921e81bb0ca49c040db865e2452061c19706ad021e1448086811f0b9464740698cce4e02030cd39281d004e2c5825c802301a40098fa50021004e00980112436004c18880610c3e3f94047904700221fb40808ca5065a0bec41385dd20da0a8400f84710c0a12c403680c32312072c31f81fd0dc633342d6834f0b5a062482d40c38f1218fc31a408f80c2004c00880c3011e46844e680db0c7e06c2047c08f0022030c0098061194a18140eb80e9231218fc305408f8026004415080610622411c9bb81f512e90196324918880c3004c1888ca500c20cb40089199104e0bec07281c90422177406f810480c3004c1888ca50c0a00443f682a10c42030c03082f90612036c8c486390c7e04ac3c4851f011d018600880c300c2004c31082a10622329430280c700ca462431f810e8187004c0618010818f130490d40c38c420c449ee8fe680c3004400986210622030a009c605018e0cb40308011054241b441393770c4e03940e480dd141e0d0c6f78193099201b4009811105dd0376063832d00222e9c0ed80dd1862073c60f40dd8202076c063832d00224ddc0dc87ed174e072415080610c0a05240714061818e0cb40ed810100221fb417b8827174e) (ReplayFast.packedGroup 6 0x1bb2184c087164e09ee9f98c2c844f089c2c6859117f62fd400c8bfd248e116a113c099065200645fe8661031b0c5c0cb9048810f089c043818d03a701f45fe418d813201940e98329031a052c6714227810e089c00c8c34844f074c043806500322b6c30a8c2d164e089c0a190670e2e1e5c32a87bf0b2e3d1c61842278132074c0328329031a338a0e9c1d3010f021c03280990c020ca4330827b13ea089c4f889e70c7a1bbc2b289ee844f491c032408780ca454492382bd0efa16b4043416982d20874691406580ca0c24113430b80222892184c01916d2004404c832f14d6052459342f7802229aa013d13b154a009a178d1330121089e03281d3803227da0c5c2970c2216842878e2d0f221c441c89141089a181a07fc6130c122792032c18b05ee03fc4f8809913e601944f780c9029a117495d84d509ae0ff48d889f880cb062c4f989bd01fe271c1138065136200444d382f113e901964f889f513f200444d38099137a443c3c58791030601940c040ff85ee074c18280fe83a7062c04c82f7137a00444d38297044e27d44e389b103a627bc4f982f193f2166c17841d38c3a18f43008591213e032428b90650372053422e92bb258a1c0426a81832131062e17b809901060044197814b19c605a40b9818b229e4aec0e980ed2852007411942fb8b36470c83181b9043a399c8898f770ec90bde4f38b5916320bdc084809885f3142c88985d70b050b968e1901d20c5089e30080990cba089c13d8a670c7a2c6404c8a670c7a0b9417bc01114b10b9604c8a670c7a04245ac427b93ce16349c04227844e165c13d8099065e0cb44d382e513de46644d889f905e3279c8a287910f2627cc38887630a164a54833943f24b50b96113859701320cbc19689a713ce271c327865d0c0246648de89b105ca09c42e980610372327c4fc4061a66a4dec85b84090bf217ec2f684d5029a0182172d19913620cec38d8f7f228a27e2113c27b01320cbc19689a713ce271c32e822713de45f42b08271231226c4630833b03721c749bd90b70e2210242fc8a8520cd089e04c832f044e46644d8422781320cbc4e389f904f6185411391db04e2158213dc099065e26f2113c099065e0cb44d389e70ac209c419d908703be4da438e871f09ae06f41368feb0e22087c833930101661134113850b24b5026600c89850132165c172898304f639ec48d427b84f600644c282e5130616344ba863d1ae202642cb893905e225544c0856104e20cec38e8711215a2522178c2e5130616348b8809885cb02644c3859b130102664ba863d04f602644be8019130a0b944aa8939130e26048a8891b1292185470c42e5813225f44c0850b130e09ec49c91450f221e4c172871112360bdc19586bd125225244b6829524b60c7c0a182f085ef261c13d8939228a0b9448d8615013225f44c09113043a00444948c9f23b606e413886ba85cb1e447f5809912fa09ec49c918105ed026613d8939130e18544ba863d013200644c291511236252417286550f221c44856898085cb02644c385971302166c9a88982813302644aa82f90c920044172833085f309ec49c80111252261c4ba863d1916260c17c897f0b3a327c0dc8e770ada257a17cc59104f624e4220909f123606e413c8c6085e309ec49c861b12ea11342ec845108a613544c083fd0b021d943b48fc30e161c5c13d8939052a25248bf90671fa243dc16c81c1037a47fc94640c991c2358c064427b92ea18f4178827b19160be213dc27b05f301f44c2427b84f625f44c1830512ea159407f897e84f7260c4ba863d05e216444c3830504f625fc2ce8611237a004449487cd12aa252489a91db037209c413c891b04661aea17bc01112510bc6324807d23122612177c61d0c461312171c19308823f6443b82e3108e0ba6421856d10710b8e17193890bda488400c8f9a85cb21dc17186bd271217b40c982e524420262172c4c11f960262171c6030b2619440e6c5f32711064e041832f0b2607540e685248027004c59c41098212034410f86fd1fd6413438e943518d10426041832f104205a40c18f1280d34aec150401385d201a45bd810904e2004c960821d184e265c8318a0904f220246284013821209c4156806916f6309c4cb819314123b8c13c8c3b18a2004c0484193900a04260348b7b0676077c38e871118d208740dc89972852042450441498106052438e8feb0e22087c8a1914082930cf419d818304e2338c8e1814325a501a659c82e30292164c3018327181201a4613414998763134285814907fa0b9462a8c51189a0bbc575829d05c618543df87910722265c6048c27089a064c267414982923144172c2e328a224120a4cc3b184e16e462682ef18120bc41728573089e2efc5f684ab02910bc662687650b324a52172c50b15d60a743aa861518a90b8e4cb82e9184e282417286fd209a282462682e316710b961728c3b05de460457542ef984e47544cb42ed85fa06d2175d01d25d90ba60088a7c85cb0ca4301859100d23022171c29726290b5e00885c8819f17e42fd80ce859b159443c42cb8b1e49020edc1db14e90b2600c8598858b006457942c383723f5a024c04900322f2215fd13f043d036e31e8cf109be457495584fc8093232402482e71755012602488c901b612d400b40db91920afc58882c3169a)) (q (ReplayFast.packedGroup 6 0xd5a042c0051d160574023802706ca0214720836907c614140368647075a036445f82d0810b0014745815d1d8e3bdc05581870d921a0435583db1ded00160428ec7000a3904015809b18f90216002802702a63b0c042829e81333bdc72083d9124e123477c4085806e13c427b8efb1df24f2c04286b0806f390477b802b07b60e0a002c027000a063c7634005800a3bdc01380371de202641b48ef900ee060c282864902ce0c2c77983bf084a0d5e1ab80ed1d790d5e0c38477002a1b12185c3e306ad001601380371de202641f583130dfe3af476381870d9240cc0028ef306ca0d5c1a7830a800b00dc77883131d7a009c04c83eb0dfe3b1c0c386c720821b2481983691df211dc07c800500f50266050809d1dee3b1c0cc86b2806f009c01b80a10136027477b8e411d8e110c37f4037804e0e2477c803723220df469e8ef71de60ed42128098806f00dc7208c991dee13dc1c3438987123af41c580ed1c810e2e01b83d307050e261c484751df600dc03d869b0d96061c0b98ec6871300dc6fe8fab0d964d940c38ec302a63b1a1c3cc7d1d8d0e0e8d5809b0ee10e0605e801127fd0dfe0bf8eee80c7018c7204015a03633cc1cd801501f1042e208810b1de90dde055802b192d0dd6684936481db02f4020811701d90dce4f48e4086db3eb4004436b89524a1a0abc58b0cba41440ab43698256074a17bce4108263a2c2048ef507920bda1b0c01127f90d5e02782d1017e0d942c888bf07590d3e23883aa868f4d9475e43439e36106a199c47308ee3bec0be8ebc858f0b1c9cd88fc858f159c163432b876e0f3c779837d1c810c4e08b86b286230f1c17b430ba6ca3b0a17bc3a123550a86050843d00f50a7e0b78ebc84f7109c0b98efa836306c4775422182f63bba0e9c3ed008a4c9c10592928377004407540ed802203b20d8c24b0459037e029842721a61a043554099a35e42e2043d2df1d8501a600880ee80c3093433640278442018413d80df004e074c0438069215a1c4438e833d03060184111936903761c5c3cb81b10b2209c414e80990cba172c2e98597228a50e4283852f082645ac7d78a6c83a701840e941b180c208840dd81b104f7004453441bb80320bda0d8c0110cba163401380df010e01a4111936904e242b438a876700c2298c8e6923c80d30184110801901322fe461585c9185a18f42c6865d1f5d0186030802701be06ec043806903622d8c118cfd3215901a6034858d00c2037c00c808704622fe46168c2f18364ce40df8c61094a327a118c0690b1a018401380df0032021c85682230e261c5c9b48fc30f2e09c48c08bf51842307c99c846f228901a603080270442021c61593f3183901860138221010e16440308bfb186630ac97e818b0372427c6124061804e026404380df037601845ac8b6b036242b438b87971fb6135c034406183760264043823501be0b3c19a85910c06009c00c91bd046209ec5fc8c2d185e4ce415092bb09ae48fc84381b904e20184975427b8b2242b4111871326d23f0c138907b037208f473b937b1d1e0244209865d0ba5009e1108b2504f62c7c06f801901322c9c4708b190b1a4ce41968a2516462ca415091bd266a4aec01384d707fa46c491f91fd164109ee06f8099010e2c641108b250b1a00645939339065a289459181bf08c62ca2110c2210616021c0dd822115fa09e406f829504f6164414f82b10372427c590830916510a7e06f822116461bf47bf921d165109ee06f80870376088457e91cf163d0886043823501be0a7c13c93690446088413d8c2e853f037c14e808703762dac11381b083a7004418840df8626037c0e98ad9159209ec56e41d383a6037c0088a17010e2a3c97e8ad683a7037c0088a17053e074c04381b9037e481c569431381be06ec550429f81be004450b8ac915ba2a3c0c58ad683a72b5406fc0df0022074c14f8b25186629a41898c25031630aa189c01114d2021c5928c2b25fa06e40df93d718390a7e04381bb053e2dac13c8087046a2ca4617822303760c4c182822f05223c12189c07d18690a7e043801103760a7c57e81b106220b86111832a853f074c13dc08704f2004419d871d0e361d8c7bf910f053e09ec2e482230f7e175c187429f9646166c8eb87bf0cb20ff430984d719fa2c5a13dc33b0e3a1c4404381df18d206e40df822318364f5c61141d38022021c11a8bfb17fe29645fc822106562c620d8c1bb16cd037e0e99199010e01f4593801101be29ac13d8c1e81bf00442c68087046a0264048829f05e2075c15084451cee424c06f814d25762a9c2f681570c924b0c05e8d3303620b820e9d19903a50c460dd8a30861318642ce91da844f088c18741bb803206ec17b830106120264113863d286606ec00885c914d2285c14e8309010e088c18e87150ece06ec8f6924714c90c2618581bb844e18f404c83290612180c0dd8311164d06ee04c82270c7a0c240dd8313186230b4043822306120c4c61a832b852e0c3a189c099044e18f430183290623198437743098612307c18b8099044e021c11a8b1f1836088c31e9433183a30842cd822f1e1e491c2d6430f8b360c742c187170baa1e5c3df4309844e18f404c8329061e1f34184430f8612021c0df858d061e0a5c188822318cd0c4661585650e9d0c3e5928565248e2c82120c2412016) (q (ReplayFast.packedGroup 6 0xefc21282a0806f16e477b80a1000a3aa40198037018a11c40748ef301ae3bc40e9811f1d7a037c98640d7884a035a074c0a1000a3aa4019804f01bf1dbc35840c5806e16e477b80a1000a3aa401980c51de60fa43e58ef5084601ec34e8743087d035e1db82a0818b3bdc21285b9000a3aa401983c10541013e0028ea908e2123402740bd89ee061c7634099876a1f2c2388dd706ce001475480991d8602f4204840f0822011477b8e8b00da00cc050807b071a1a6445f903302060d1a04cc3b50f9611c46eb83670812103c2088e8b01ae3af404c80c5008a22fc1c640d7800a3aa498686b102da41046d78ec6817b39041da87cb08e20014754802d1d8610242088ef701323a2c0508ebd06ea01ea057c4910f9502160028e951d5101a632e905080c70014754930d276e1ac200bc40d002e3a2c34d86cb1ec9013e9868ebc803700149a98ea8802f0014754840d1b5e3a2a00ac46b08123bc2007c46b1de1001e3a582d301ad00160028085000e3bc400b8ebd017a005477b8cab1c8202bc0078e8b084e011c77d811525ca03a200ac0151de6005c75e80bd000a35ec6be8041009e0eac7d8848f1956006a027c00502150106221802680373d9c10b4017802a3bcc0038ef1004e005c01180bf1d86010400d8e410062013c77b80630d1233cc9b28443069d013e00d8e41002e02fc76180151de6001c7788d7b1afa003c3a584290d123bf4679855108e24d9200dc017000a06ec00d806b002a3bcc0138007000a02fc01183ab0e563eec1a1401b804e005c00281bb00820304011801b004200547798d7b1afa0f9c7c78f93208e4b5c0f78517045101060038ef1010a0f4477c4017800e3bc40428ef9000a005c1e9804e802f03cc0028041002e013e0278e40802f3b1c0038ef1010a001402d8017027e1a3c3658f6503223a2a020c005004e35f40348efb09e613c477b80411c8202bc74590050fe2500a020c04102460044073406980d23b0c0428ef9000a4f2c7d5868f01be390409181ba81bf001c7788005004e35f43a591ab1dee3a2c27d90050fe24ffa034c16d02f23bec0428ef908ea001c77880051d8e013c720803100320daa027c04100d1005e0189286802b001400a8e8b002e0e0475e4017800a009c0428ef9000e3bc41dc838f08ee013c00b84431dee0fcc1b681bb1d86048c0bc8cf6809f0214079838f01f2009a00ac0851df2001c77883b9071e009c00a8ef7088604640428ef9000e3bc41dc8005195639048d58689203641e40be8efa802b021477c80071de20ee421280a1001e10ec720873f01da35ac9678ebc800f021477c804f1de6001c77b84131d16005477a80df1c820ccc18840df81be013c77980071dee021477c802707d60c4c08ccebd08ee005c07cc4e30935037e0278ef3010a0f1477c4015800e102477b4007809e3bcc0428ef9084a0efc003873f0e7a1a0406f8ef508223a2c8d58e4101da3af423b8014800f013c77980851df20efc212800701f23902003c04f1de6021477c80050376048c0038ec6821700441aa40f9814e10ea06fc0851df20efc6b58333259502be0428ef907b246ac34987430d1e1b2c04d843b1eca09ec763404f800a0d841b2804f000a02bc745900508263bdc05b838d08820eb205bc3b507c63904053810a815f0d9405783e307be00da057c0bd1d7a02bc0428ef9069e03e48198fab0d921a3c7b28ec70dfe39041ee91aa810b00146bd8d7d0232037c05b80851de2013c1b2836105a203042c881d9075a145c7694085804e00140428e4101be3a2c0a98ef709d23bec0b08ef5085a0d7412782210e6d093e1ff8ef484431a046474161804e046405b80050f9612bc0dd4153816e046400280851c82003c21384231df6132c77a40df804e00140428e411af635f4802859501be3b3c01781531dee13dc274840d218e3b1c77d8ef504a6093c051842d00ea3bb477582650449054e21b8027000a401408c80851c8235f40a98ef10d52003c2138efb09d6132c3f884b901d5054e06f804702320d941f094151f29037e0138005200a16540428e411af635f450e824d04aa054c12b8eed1dd6431c77d84f91c7e3bdc76383db01bd046600280851c823bcc08c8ef7124e1094053843b06e61cfa0a9c4eb04ad04667798027000a02142748efb02a63bc40b081191d7a11ec17b4161800a013c01384e901d24de441e4153804e13dc76384e91df600140428e4101463bcc1de803100be1a2408bc0c701b3088475e40b7804e001425c81ba801f003c3a54085825606ea002c0851de202dc77b80051d16057476380270156061c366874302c235ec6be8ca101b23be41e5843b085216cc77e40d9810a3bc405b8ef7000a3a2c0ae8ec70156061c36486810e963904366874306fa0cac9d98ef2816f021477880051d1605747638161004e35ec6be80b71c8200c405181870d921a0402f83d30de63be205bc0051d1605647618161008e009c8c88ef901b20f9c03681171d7a02dc6bd8d7d081a105477a84ef1df611d421684da81b3464477c80851de20014745815902c2011c0138d7b1afa3bcc1dc840d0886105403684ef022e3bec269849b08e62e22042c0051d16104c0028e8b02ba3b1c77b80ab030e1b24340808501b2390449386aa81b33bdc0428ef3084a0014745815d1d8e02ac1b48ef9077e) (ReplayFast.packedGroup 6 0x3a607980e901ce03ce0138229156625845dc804901e618745d8910f06121e443cb827900223fac39089d52326290a079c65f1f9612ec46140e980fa2eda073c2a5004d037e14490e303aa4c2a06dc4f70895031603e82c7002502fe04d8dfb27b502f600c8012812b06e40df8e771805020625b802680c3018443c80bd00c221e405f8027010221ac04a857310e5025605f8027010221ac04a887500c215b443c4081a4de110c25b8875018a21cc2c88e77070a0204106876a818b018416640bf817e18044188027095a197c06d886e817b02f443d4061804e0314030887a81b312dc3fc40d7809e009a04ac87111c2164484f865f012a4142063c18326b9031631580bf803221ea05ec5770ad615c44358875226621ca057c83910860e5441d40918022292a029d3130a61013e05e9077088e162c0278de122fa055c02985b6809f111c05e8663015e02440eb82f11f4e013c73b40af815e02f4223858b0cc602fc5f092b4817f111c2c58663143a174a05ec6630b1610bc27b85d3015e092405e801104120a3c23f820b09ba3dac57d833103ae1dfa05ec4470b1602f433185d322fa430c82885b6817b02bc2c586630bda3f2c31a84f7234d02de30891da815f111c3318b77240e16da055c17302da433a050c6031fe9027622380268133198c013409388f62152045c41502cd021e38c81ec810b185c1cc902e808f011c05f815901cd0186030919910cd018e11182f880c321f46f0886d0c3620241388a270b2e476c147886880b349bc01340538a2e14bc6888b9c809f34dc105858b211e48e41b881c8806f0cbc041816928510096012801f03c1006e9e081da802f09c42cb91da802b143c2d080068013163c139400784460a742c14005800a035c7634005802e00dc7458007010a3bdc26b8183000a01540298ebd1c821c6408f8ef909fe0f5c4004005810a005c77b80ab00123bd421680751c26005c01b8e8b00363bc40258007010a3bdc05580091dea10b426b8d7b1afa001475e804f00c6018477e82691dda01642dc8015087d018e0038017006e3a2c77b8ef3010e249c1df80630e31021e0048ef506be35ac00b8ef70116505a030c3651f2a0eac311854b02f612342478dc70bfe50140869415035a0aaa027c0171dee02ac6a44005802e3bdc0559205000a3aa4058801b1de2001c027808480b3005c01b8e8b00363bc46bd8d7d04da3bbc775824b082e0d04148404fa61a43142388ca71de5006e00b80851dee002477a842d079a02ac21d80158e821b2c0c34007802e3bdc0048ef5000a3aa400d8ef3009e3bc40038e4107d20052027c01b1de6005c01b8e8b016e3bda00dc3b500123bd41af8085002e3bdc055842d08761cfc0458d6b282d005e0048ef5000a3aa400b8ef10076006c030804f076a0fbc1f28e411de6028c02f868103e9013e049806100123bd400b8ef106ba00147548085085a0264745804f1de6061402c404f80123bd42168d7b1afa021c02781850d6102661ae8daf0d2a0ffa043c3ab06de008c20a808702b60542043d0c70ca2112c32e84be80b3006c0048ef5010a10b403a8059010e3ed2049c0091dea005c778835d010a00147548ec3251a1b0c13f8e38810f018400b8ef100123bd4042842d000a3aa404e80a31d16390486b8ebd01620312030c017015d006e00b8ef10132006c76181771ddd006e00d8e41010a0184043847101163bcc1d5801f00da047c75e80091dea005c778835d0dbe1ce471c408b810a11ec06c408787ce0fbc77984731df1006e04580051d52005c778803b010a006c04983b500be1a240508ef3018e021a050c3b5000a3aa41f28ef925b6021e0438ebc8127005c77883d5002e016c057806108e2022c0028ea91de200ec0c1805f0d1e1b2c0438137017a1302031c11f1df1018606c809300123bd400b8ef106ba0014754803b00ea02c49868c0b003639040318e8b01423bb41328eeb00c2084a050c1a104163b3c0d281b080373eac347801a810b0dfc77d401788260214745400f890a12fa004c0091d16035c7638017006d00261bf840d1dee035c76380ab030e0284778800f0d921b1434080090e96390406f8ef307d21f2a06fc6c50012037c08b8efa81bf028477883b5076e1f2c77940d782e23bba004c47101423bc4007901b19e600240278ef2818b431423d86b90e620eec64040a18822028474540af81323bc200ac46b1df1003e00a8e8b1df200147548411001d028620480368133026477c40159df200147548015006d0266002846b1d51021e0028ea902de05d40438ec680f7026c6364037815e3bdc0028ea90066031477c80d7013200dc1c18e40806f3bdc05780c51df2035c04c8037008a01ec1f18dd70092103c168909f04161704776407b9dee3bcc21280af018a3be406b8099014200147548033235e01ea04cc3bf01323bca06bc0c51df23bdc1eb80051d5200cc77b8ef5014201ec34e8743084610ea062cef7014200147548033018a31b472040c5815e001475487751d2a3b1a057c0051d5211b47784037800a3aa401b8ef9001e00dc77c85b91dee00147548033015e3bd421183d7054102be06285b91dee00147548033013202bc77d8427054102be0628099006e3bdc00281731d8e0ddc720804507c601b4057813a818b00dc77c85b91dee001475480331de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc080423f80de19e2117c06f0d4d08a603790c881fb01bc07e422180de100210ec06f138107d6037867283e701bc80441b1836237aa0f8c019182e23a40f7ca5b004d07760ee8435084e3dba0eecf6d08523dc20edc4832465075e0eb823b047a36720ebcd57047235620e4ce8d0c5e08ec76b41b188d23372090c12107ca12340d8802305b6180426241bb8eee0b0460241b187ca1a7a0d6c1ad1e4217047a241ad8b7616f478e411d823a0eb203ac61521d101ce4cf899d0b36268a038c02700e201cc45c890b00220184424943110c601d408b88fc80eb01cc45c88490652199c30185912702239a038c073117201d40088849064e066c0384075802201d443188fd1216018408bd3f3001101d60d686fd209a045c03a801100c20a5c485931510c506b60dc801100c241ec004407583262122039c073122500de068803680e7045c008806100e6218c03a890f01ae0adc97e890a80eb218c0088061052e089c485407380220184084884880e3020c915406f803206b403787b701ce06c2037c1ad00221ed40dd87bb00e21ecc037807300ea0724370917e839309e43e181bf01ae1ef203ac1ad00e21ecc00887b5052a06c403a806f00e608fc0dc81bf0f7a1f0412186e90ec2161c3cc85070a1e0c6429887a70c8e4142038c071035a1f1a038c1c9035a01c403a80730f721f043e181db0b1e1c543b38d1f0b121ef43d3909f03ba06e488c87b48393075c0e441db835a01c403983210f71075e03a80730b0a1d9c3ca87690e2e06c40388321243a009c3f482e7001107260d687c083631f140d6c1ad0dd241340e4807100e60c843fb41ad839206c43e8802703761fec03780731a5220b4027881f048a06b20d8c1c90fee06c438a87670326207c68f882a8393009c300865f03923e2403a806f00e6020c659904b199107260dd80110391074e25b82f28393296c038807303921f543e487d303a61f8c02787dd06421c543b387e083a701c403780731a521ba48268320839301bc03987a10f3a1e7c87b87150db2091469487a5009e1eb20ddc0270cce07243fc84b70976010c0dd81d30652066c043879d00ea01cc0eb872920961cea0ebc6011f11074e01381c903a606ec8a887b283a743f468d41bb846a1fe425b8043097618040dd87d70f6a3614194819b010e074a0ddc7f9097612dc02182350cce1e64194819b010e074c6a087a903761e920e9c073045e1ca20e4c7c5105600443f281c9103e347c3b4871721ee1fda0e4c1930fa220ac013866700de01cc00887e503921ba4121827101861ec20e4c071209a0c8c3fb41bb80de01cc3f341b1a1ee06b600887e4834333a466d85bf19d906561478027088e19940ca892d03e106462558026830b24ec032416999ba337c328416182de05f4280415b937e09620acc0110205055e163890311ee054e2b88012827f00644dc4059852a1e0c7e8400980b22294004889f1146045c30080270cbe226c41a8591032603744278895115209e492682a510fd016600480d7113d002608b800900b22292004c8a3022e197400488a10ad201947c88899089e045c8cc887f0022018428586d5109e04de62c8026801300440308117233221fc14a865d0a16491c44a8835026e22647c8837b0e0a06fc44d8009109d04de14a844f0c36492c36a86770e3e213c37e919282470974224876b24de12dc1078b3a80b315cc2b2806500b2228208cc0110635045e00c88a6822b15cc03240e980ca26ec074856910b903a64dd8de110aa187443286131012289c138859720d2476c4284065918e019446640df8a0e4f62032c01100c2037c45580650a4603a408a80490b36493464f82790372214c9c38507026d045608b80650a46004403080e901be22ac08a865d0b1604642cb85a10b96231410492068233185414a8c9f228a476c0dc879304e24dec3858ca304c1045e03285230022018407480df1156045408b804900d23f9446285ed0b42201c85b4117852a166c926805d0586327a06fc11500ca491c06f8301118a214c44181171199019608a80170232019492382bd118a15940244065802e142c466801100c2045403281b90246012409b8883060a04fc30888c5231207dc10b81f30e320aa441c413f9072004403088cd002e22ac09180490b3604648ed827105f504de90e82950c2a1e447f5839108ca3f42091c0650372233408c8017022a46641458e7b1106165c30a9113043a0b2c41c4065823223340088061022a019402491991cf63b7c4414065919a00440308119046a04542cd8c9f11060c1410880648233005c008806110a606fc97e8896822f005444b41158032232a07cc5e701f104360158382821744cc14d410380322a1a07cc5f50a9d03a6074801701ce01f406b896900922c4c14b8bcd032603ce4ee8227178903a600b80e901ae0122074c017126e064c4d78abd156e0b845464017961a03e45dc80f3169203a48cc8ab3066a18544b080270cba163408184471ab6005c2e941038b1a19740cb8d7124421a8c01f806c81e703a407982bd01f103ce07980f9976e01f411440f393aa03cc5598bb317720054a1d40f3a33203a60748b4901e62acc07c8301176d03e6079807d156503ce4b0802701e6135c1678a45176e0c1c46140f392c22e940748b4903360ca40218a4317723f6c3c881811619) (ReplayFast.packedGroup 6 0x193430186010c0a39cc8f3835083af31bc2938c86818b16cc06241cb8972009a0d4c0ef03ae32d46548237196103161f28041005203bc30185e50bc21934300864b0ab206a412d8f7316a603120d4c02907ca01042f085e50ab203bc301860100323e149ba816b8b3237546b982371b690106014804082a318044f641218c02132426284e921a1026e0e5803480b703bc052809b196901060778214807b0c04643803d18dd00a60208051009a00a40ff86010bc217942af8019002616b454a40418082016a05fc17f0a02009a02dc01705f2016c014801701de180c2f1860107aa06ac1e881ff0a723254639812118ca02fc98f813318c631ac058844b0076180c30284af07560d6401281a71d2a31dc1268c5e817f005c30186011275016e01480170c06180402d83151275016e00b86030c0224ec18183351be900a60148c7f1bba01440268ddf00b614e429f85b11be1016e6ee8051009a377c0778db9014a377420482f31fda378a026c60307be0b42014c02901de180c32686450c9618146dc8c7f1be209a40188219035216f468283d5196e1a2400b8235203601341ad81691bbe0f942358dea805303bc10c8151005210340b585b0805306a40a8837901de180c30281fd03c219b402680291b7231fc65c8da100b608e405f41fd81de1934325823304bd05ae29c80ef1b7231fc6ef8de3006241ca0a8c0ef23de0862077c6030c96181413d82b702d607f41d5828703b203bc10b8251004903be15b860104f603bc143801703fa05446538c8707a23254262864b0596171c0ec816b18e60eac1ac83b10a72178c104812d062a04846378c630522319401e824b0162069c63b428783fa0bb41078de7056e09ec0fe820f194e0a6c00b41fd82d6054407782b70c0617942f086010abe06ac2e381fd1912385c10582d3056907f60a882b70c0618040d585c701de005c1e082db192105ae077816a82a303bc0a8816b840a080c63f415182a20adc13d83b102a205ac15b80170c0618040d58a950516004c2ba89fa82a317942f0855b235a192c13d82b701de08140fe8c9b18de076400c80ef04f60adc3e58c8d0c0618049d085cd190e31dc293857f188103be15b801707aa0b0c15b827b0c961f2c0ec93a10756008c2f382fb19f2092c0a882510602007c30280ef06b20ec429c82871b52339469285550166069c6c142fb85860adc13d864b0f9607649d08419075601dc3018605004a0c1a143c2c3056e09ec32581d927421f2c705841900ee180c3008e1105f607f42e683071b520a2c14342fb85860adc13d83b10bca17842ad42f39bba104c65c42c3856e005c02d82b702d6005c1ed83c91c2e104c0478cc280b7016c17c416b856e005c13d86030bca1784302823502d6009410591b303fa47641d782f882d708d413d816b05860bcc17d935f060e321c15b801704f618041e88c95097e13142238291062a31fa183c2b704f60bec9af801706020f5413d82b70c02005c1ee8307097e13dc6a284470dce0a42183c3d51c1d0c06018802f1ac90bee17982b7002e0bdc20982f985f242f464442f987760f2464342f799860f2462f42f3840a0bb42f085e50abe0adc30186010356171c54a80bc85db081415b827b0bca17841d88a0b0ab50b0e17682c305b7083c6f342c385da05ac16182b7002e0b6c64882f18792385a176c16b05860adc00b82d327f60b6e15b827b0c960b6a169c2b704f6192c16982db8f964e8420c42d3841e377c15b82cd8782005a161c2b7002e09ec301864b19960b0c66081d9083a330c1b383c3071a011462f42c3856e08ae1e6801682d70b0c03b823502d608aa165c3d5058f0f3464842b5802e180c3258e17079a0f6c70382c7191108ae15b801704f6180c2f285e10c020b2c1158e0707aa0f446448e1b040a12fc2af82b485970adc13d864b03b105ae15b8017079201dc15b80170c06192c1dd83c102d6383464882c7a1ea183c022813c82d70adc00b83c507760e3c03b827b0c0617942f0864d0c0218141158c871aca383c10284bf1a7a13dc2af8d8302d6150c6e7422b856e183c11542c380ee0adc00b827b0c0617942f086010c960b0c87a81d9058e0f2430782cb040a01142af93110356006420e80130b8e2a52165cc77047631ba161c077056e005c13d864b058607641dd82c79ace08ec6d542c39aca08ec6d442c1a2ee307a15ec60105550ade300829f0557006403842a196822cfc2cd8b3c853f009c322928485370f346ee427f8c020d4213dc01904f646ec013427b8c0201c2139c5ad0b3237c2136c569002d0986257802684bb19349ac4257852a0acc7f580f38e3a0cf4048c7090e3a1e447de833b1fb6451413780a909b20922032c4790451005e03281ef002d012690e92c71015005e00c809116262f3414b8969002e095c5a78049021203ca12bc969004e010c5258b130336199c00b8bc504ae2f3412e82ed13b9097614b82270091095e5e2804314962c4c0cd801700920ca455d8bcd0c2a0604a3040178122095c4ee80d7002e06fc58992fd1789095e4b4801114962c4c2c7832f010605245a7828d203d095659881bf1455072674681c91d0a3a4a129c8d3004e296c05e424fa24645fa123c33f039e091a037c06f223d09260378e1281cb01bc072422580de0892122c06f0d41090e03786ce8203)) (q (ReplayFast.packedGroup 6 0xa607793c28007000c0158029011e0af401781250266170467484691c5500be014803d002e0af401386450d1900ae07780350432027c30280ef005201049df803d000600d4301802b04ce00bc19b8315050a1bdc3408cd300be00b401886ab1a6233546a280eb036606ea017c07d000600a401a803d0082027c01582670c02181408180ef277e005c30183030d2e1a448138283046a011c01784d719ee009a017c02f188a49fc91f8c5c808f1804162402f81de01040018035007a005c91386010c0a040c301923f188e159c02d402b81de4efc6c7802f008e00c40158d83195a104434b8d8b0d26108c649404780be1a246798d7f20861804302810316be0b3c16f8cf50b5e03ec03880f70946183405c8fee805f34d4077864d0c8a0c541a9802f00be1a4c3a1876d02fe3652017c6030c0a00b4015802f19b232b46a980eb008e3c240dd409f81de00a402093bf007a000c01a808f013e0cdc18a83451afe099c14286f70d0246ac02f802d19c21814075815d1979027e0778035042a023c04f807d006a023c092813319b211a46c9407d96be01f49e2409f811e180400c809f15e60c0c9e2409f8c0618040148003007a005c020808f00323114302810303720b3c8bf811900b61c0c099853d0eae14a41fd408f81de00d410c40798ab6055a020c079008200d4077821906060c5419a8c8280f3000c01485c11921010600c93c4807b00d40778215076a180c01e8041190e00a464891b306ca0f04644404180520b1c01ec02907b600f41658e0c807b00a41ed83b505e2180c01480351b1e000c1b293a123660eb46658d6d0a72068a001c02901de373463d83db005203bc6e68c7b277e000c34786cb007a36e415e80ef024a4d6c69d403d81de31ec01e80ef021a32d201ec0ef19b600a46e68c7b277e00f400b80ef004e11a425c8dd0807b18041a880ef00061a3c36586890d6a097467d80ef030e34ec0aa93631a39000e34b80ef0e96370430183b5078637141b293a12006000a01ac035007a01e4047801901360c0c020409b8c0618040ab408f80f200d43018601011e3dcc1818156811f00f407780350c9a192c12d86030c0200649ba4079807a03bc10d40419ee603bc30085ad02d500f601a81ff003218041394035807a03bc01a81ff1b7100f601e80ef006a31ec0148dcd07b614e46ac92450d221d7404d403d81de00d463d80291b9a0f6c00b80a70a72193432585bb1baa15546e283f5007a07fc6ac9245005e1a2c68590411b92104465a82631f0a06a403c403d81de36e401ac539005200d401e85bd0b8238bc2aa80291c2e0f2400b83f501de4efc020802f19a6342c3458e23208210449da403d8a7200d4014803d00b70ed404d875f0d264922020cd6d03fe379a01ec603002e0b2c1e483db1c2e38341688555274201447178ccb007a35b201ac0290c0632442e08035002e0b2c1e08c8719124e84168855518be014464d8c6f007b09a404f4035805232442e08539006a006464a83b5005232442e080ef0c061934300864b0c0a15f4622875b203631fc0ff8c6f03ae49fc1f08263191210441ce8c8c806b00a43228601093e483c9d393e2805303bc30186010052023c062803507ee00f463d8c9503ae08540209319074e326c2de82dd1889010601480ef006a00f463d81d70c06180400c8c450b7a16d464d403d811e031401a83f7005203bc3018601007a37446ac8dc10a4e08540208019188a016c1d180270c02006400980ef0c06041c835859d1ba9016e0778d590a4e180c300812c80830fdc3018601074e04b201ec02901de085402080c5076a00a401a803d014a017c348875d011e0fdc301860100b64c641d380cd0b7a35cc7088527025b110c16040cd8a720ed404dc0190af9016e02080c5076a00a401a803d0c061804302801b0032016c2de8269188a32dc0df84671ac9025e2b2815280b7010404780c5006a0fdc23391ef1c21010606283b5005200d401e80a500be1a443ae9027011e0fdc6b78e0f0a4e010402d80970b7a47bc71a40978c06180462280cd00fa3dcc6d8405b876a14e498c85790b7a38d201ac08f006a102471280c5076a023c01a8c9501de37440148d6f005e499c344901b07be386c1af9073012e14e42da8e34806b026c0968029018a0f7c1da80ef0c061804221841300b600d46e28d59005e340c685847127c61594160403580b600d46b38ca9085600ac117907304d214e42da8d72806b00bc933868b208200d466190730a7214fc2d88cce813704b406283b5005203bc20484131ad2372404d8cc6825b04b42048c8c825b03141ef8c8906be00a463780ef18f60ed42098c5f006a1a646b58d21073a07ac64d40c5811e00a40778017042a07840968413018907861e883d5192904b664383dd1c1d031632580ef0c9a098c301860100323e140f0408f805203bc3018601018a005c10d8215011e0be449d812d062a05420f0c1a912dd05463018601035607dc06d80170bce0544206844b09d2006426781e1104225ea0f0c01901de180c3008f8512de0cd46b08dbd046e36920a8c64b04c20762047c02901de031410a80170c9a192c2f384090826098c0f0808f1a4e133c00c8f8503520542047c2f7190603bc1e4808f1b8a08f46b341e18c06031401480ef0c02086c10a81ab03ee078418a833483c3) (q (ReplayFast.packedGroup 6 0x4a34068814315961ad4362816300ee029462280270e5631240c38be70152194c26b8a82814b280437581b71a51028e197922a80a3014487a85950279027e25d84b710820454423409d90b60454430409b804e026c52d88ac813700645ab40038006361204ac003214d023e001834080fb000c650407980063e22037c00325b10116001866701ba001a01bc435049100a6270814f0649001e01b8007008a22ba003c027000e00a41948661062e1b74071818c80bf15bc00b40378022011401b806080b70a74113404d8b361722023c2e7004d00de01b804583de001a021c56d002d010614a8700806f07c4020885711c6045c471804110ae00dc46f888701ae49f44724041805200f61978149001100de01382a5000d00c63888feb20f6087c0dc8036805f10d41224007803200c4609800701ae300a003cb1d0052001c5b0803d005e27b201ec1f1007a2b3c0188c130022297c0df8c9f05022ff2003cb1d007a2b3c0188c1300521994607850b008227b485680070e26165c39993e5002e010c52f81bf2209010614682e4807b000c0188c130b1a00a401e83290cca194402089ed01060a348104041800600a401e803118260ca460786650b1a194458e822327e6297c17582f51b4500f658e8b61007a27b40088a5f037e4bf4607403d963a00a4017c109005d00c60f880290062300c0c98c0f13da2c7400882e114bd00d62b98016806307c42b98011002e297c01889ed012a2c7401a8c0e807709e40ef40359d022e62018c01114be00a419780830b2a00c412f942904e20a240dc8b6103be2c72018c573002e025c2dc80290b6640a42ae8fbb0aa60f7c67c402f8022297a014c01912f6009c52d883c804b0dec00b400f815207ca006c56d0aee004a001c5e70c0217840018025001a127c007806b00520f9c8d6802f001e000c014802507ce46b4077864b0c8a172c035800d0c02049c2f48a95040e37c42de8db88053003c001806b001a00942f286450c02181401480eb0062482401a82988063003c001802501de191432585cf00d6026a014c003001e00a41da800d093e00940778469036233b467281a1041a081c66b813919b100a6001800f004a0f8c8d6800d093e178430085e700d600a4017c49908d203b46768ce7272600ba014c003001e01ac01283e3235a03bc32586450b960fac0068601024e17a454a82070359003e018800f004a000c30185e50bc218040d582070ab5003e00b800d001e0f146ef400f802e003401483d11bb9003601280ef0c8a192c2e5800d004a000c30185e50bc21804007803b00d637ac10380788077009400183e9235a047c04d400f801a009400186030c02003c08f84c5091a46b40d5400f804a000c30185e50bc2180401d400d804a000c30185e50bc21804006800f006200ee0d5855b040e37aa018c02501de046a007c025001a38d40778dd1076a343c02a8003001e0f9c1218e2a801f009471a86011c3646b429f80bc801b009407786030c8a1804325800d0b9646b4007829f02ad00be29f8012801f00948d680ef0c9619142e586030c0206aa006c00d0006192c1f4800f1a4e132c2748418801b009400185e50c020034018802f00760fbc09084c5040e4aa408e403b805e000c00685e10bce343c24b8e3300760f9c0a3403b804a38d470d91ad007900be018802501de192c32285cb001a000c09a812f025200bc71a8dd11a1e38cc6a68501016209a421a8f8d045211ec6c3403180060104035804100760034001803101de506c09d802501de192c32285cb0006180c2f285e10c0206ac2ac855b04020542020c02501de192c32285cb001a000c30186011bd60fbc0c2403b800604ac6f54031826237aa006c0310082009400185e50bc2191430080450076434402383a90ab600342648503031e09fa023c0290c96375c20c4045804a03bc00183b507d2371470f8d071c2e07742de826900aa01ba020c031004a03bc322864b0b9e17842f38e351ba2343c24b84fd1c6638ac70d8269086a01542df80ad17f6133c3e583b5044100c6012838f21a246b40188e351a1e38cc01ec47b0a7e094a018c38f21a2000c300803b07da00c42618135007900c6001838f21a200ec1f686450a0600c401ec02501de37c46f38ddd1b7209a405680e48077000c3228601098a12fc0988502805f000c09a802e806b063c3c340258c020064038829f004a000c00b803b026a04a401a8ceb078a0f44673802919c900d601d8025000604d401a864508d202fc6ff403b806a0064001864d0c0218140438848806b0064012800301de1934300864b025e08340368719003a098c431822d035100c60018775000604bc07786030bca178432286010c960fbc1f485d301ea055a017c12919d5009601280268053000c30193a2804b000c30180251bce00a400b83cd078237749d18dde805303bc6dc80251bce00a400186030c02170401783e907da377c6ee80cb000a08046ae852700323112017d3a9004b110c32580030052005c3268645004a37741798045009a377c1e28deb2322036c0b48e951a7d009630080290c0606ac29c8003002e03bc32686450c9618141dd83d11bbe37ac2aa9191000a084c9498169095e047c01d8f8f03b233fc1ac8025049a02c40d38da08053111c014400f8c02003a015c0a30449000e001809d0006) (ReplayFast.packedGroup 6 0x3c404a827104ea09f48e181b905621c0491f8c9f1fd602440174095a49a004a043d27d00250136008804c80fb185438d8f7f00e31efc009404d809e040c098812d0052038c02681c30185013e013816b0022021c01480c3025e003403e8071088e163402780190ca6060c0af833d083a1c741fe80130ec63452043c04f003205ac04380db0e061bf47f587571efe1c7404a800d020a03c40df8e15002502560068097012a03fc19e833b030609c43298edb1c4103fe02780190232038400940db809e006408880ff20f6036c0df8105023103fe0b58111001a013c00c82970b72087c83d81bf055605b404b80950f2e066407f85d50df6194a0b6c2970e421c5c19e833b063a02a413282830df2061a07fc465103203fc2ef411182d6013c00c8087001a041407881bf02220ac43ac85da82231bc4390804f003206fc8ba80d50222091a0b5c011026204ec14b8087004e013c00c800d012e025408e81bf0e0a004a082c0970129021e01382ab06f2013c082808680fb009c04b807c81f303e41668e488253005c0948e4682d30c540474167852a185465d4165a13e02f206cc1db0189023e03b82aa810f009400c407781b20c5c008816503360ca404390370dba137403b808e82cb1fe425680d9248e0c5c008800301d601ae0358eaf25323ac407c94471c7501ae06e83b11d61000e0d7800302ca06741a89247108601ac0b4416582ca05740b3800882d3010c4234167800605940ae8667062e06d43fc84ad248e059c153883282cf20bc4258843002a21120b2c003001901ae00180d101b201ac1a8415d89761fe2001c0d12642199c0cd815d0a060ca40b28003081a43ea001c0d12642199c0cd815d0a061054001415d81a2066c194817902c9055e39a82cd0e890536262865f0297131417786348037013400d4017876e005a095c3c7002d04a61e7801682370f6c00b40f98792005a07ac3c5002d03761dd801681670f5400b40ad8772005a053c3dd002d001e269800680e3138400340298052040c03880978c7a001a038c0a7001900a6014802680a707e404b4029801a00a400b8083281a019c0e84029805215cc00c40298326003200dc12f0026040c071805b025a00a4098800d004e001c31e80530cce0ca46a0801a80c700640dc93d70179014e6bb8063003100a693a85d7044d0036009800d01ba009c1cf802901b6062c05e80190a160a5c02981350ae6005c28c8071089e184c039c7550f261efa029c0271376004c0068019029600a49f980dc80530044039400d873e1644013804f026a00348de851700a600a4064400d804e0e7c0068443016639dc0ea82a2801b003400b40a5852e0a540764039829a001a009c94b002604ac01c811b014a049c07a8027015a09c413c8809025102b60568615002604ac003833b23b6421c38e871f0b2e135c388870b20ce3d7c0a181e305561cac26881992566194c07c82c8814b00e408d8007004e03d431e801302560294094804f00fa111c00c832d0b9206fc0ef827125d502960568013025609e419d871b1efe443c05e80110b92077c05281bf02860064395810a80730b5c009812b021203d200cc0190071054e00c82a082a3006412a414f8032218a0a5c0191245052600c927e828f006486c414580324bba09ec0190f9d04ee00c8b04827300645c141358032267a098c019147104be00c8a2a825b0064510412b80322dfa094c01918ad049e00c8af0824b006455541218032284208ec019139d046e00c8a0c82330064509410d80322e1a083c01918b903ee00c8b4081ef006457b40f580322cf2078c019138503be00c8b3e81db006454c40e580321fd2071c0191515037600c895081b700644d140cb80322792061c019135902b600c8c5a80e700644994071803225ca009c019133a02b400c899d0032004c0cd8c2c8027009c00c80110b9228340098039037e2cf4333907b04d609c406180708027006459e80110b92252c013819b009e315c0398af118b61854194829703021c243c882d5221e3f6c8a281e30026135c2cb8517102a484c880855d262e4aa4045c3ab06de022a039c019004e013c62b894b03360ca459e80110b92316c0c08791221e35dc00940458032009c14780cb062a01cc194804481970a3c0658026819b00645088a0d0b36284a065c0190022001c03983291b22066c22e814b246d013600c8a8b009a040a062c4d1000d02fe95d80068173470c84a828b089500de0548269006d01be085806f019101ae03584b90a75021626c80848167137c39584ab02da13fa033c19901060cbc0b38595088633dc03384cd083902c603e8026814f0254013408b899e001a03bc0e30db901160cc86dd02fe05dc022808b102900e6601898f15a231245f38b310c26029c5b9801114ea0a5c01c86570f221e5c3888721063e0cf40c180768073004453a82970c26207426b80b11fd61c4415982b1063a0c7c0598039034a050c0a284d10d7e11340fa83910a263102058c4d9014e2dcc309881d0e3a1e4419e833b0caa02a41348248814f307c0568a0106520cdc31e80a718922b940088a75052a01f46228c41044e2cc2056c189004d029e5b980f116e6029c00181b705fa41c2053c64116e60ca4053807d1889029e0088a0114ea31045988297044e3122052c70f228101de5988feb043e)))) (q (q (ReplayFast.packedGroup 6 0x251a006c0cd003e001403480d7000e033400880fb0166006c089801905163f7a002c007019a001424682610322030400e844b001900160668005003f030c0134005820e001c0898023004205bc0bd934b003a01fc05681fb0b6a0ecc0028f311c863ab47948ec9086609bc016802a803b0424066800700e2006e08f9354801b03e40238129001a042a00bc099277a2152003c007004d005604181b3014602e2003c01d01b6033406383b1019a030c003801501b6031c00b80af1c8e3ca40168171217e3b2a00bc0cd0186001c00a8843018e006c0028543019a030c063801680371c647b98201040a072412c882e802f1c647948e9b006605c40e78eca802b004406680c3000e03ac06d80c700d5001e0278007003a033406180c701b6005c00d806b002a13dc7218d4b1d91006e06680c30022005427480bf21c9001e00e80db019a005c05b8007003e01fc2f68df7019a031c02f8447019a031c061801a803f031c05b8caf0619001e06684f709da005c06d80c7003e055402f87cb000d007e06684f7002e036c063891f00bd005e06680c70186511c00b401d819a036c06180c70299005e06680c3018e036c05b804f012601b40a5801f075e007400b8046803b033406180c700da007c06d80b702960ebc01f801d041608140278719002213dc0f68079069203bc4a38edd1d323c2c11d885c8127013c06680c3018e1c6406d8011021a13a427b81ed00da389c197801f0756036c06680c31d7e3c6479780931e510436023804f019a030c063871901b6106c3e580179e4e005c7944015819a036c06180c7016e052c00a410b9e66511c723410981b6009a066c0cd004d02f605680bd020f02dc013409f815a4832001c09f000500a6014834c820b18a4001406980d2000a081c123000503a6074800281ff084400140fb9fca000a07bd14d000503d6319800281e339ec00140ef80520d8a076d26d0005039e937800281cb3f8c00140e3a1e2000a06dd047000503663f98002819b18ec00140cb80520cc2063c4b70005030e25d8002818312b400140bd9f96000a05bc65f000502ce30f8002815b187400140a780522dba04dc029013502960148b70814300a40cf4095805222c2048c029106d023e01488b6811b00a445a408b805222ea043c02916f9021601488b2810300a4440407f8c6a000a03ec029139101ee014885080ef18c40014073800618cc59d40718102000a037c003018e1e2a033c3190005018e001865f25f501766f0800280a7000c182831902ea05f406c404f80520cd2023c003009e000c02e804700a50176014936a80a7014c7a1805d01ea3ce202ec00300c60174029801100ce392438c83b11f46192415d82a880cf014c0538f4280c7000c02989c480bb20fc001805d00a64d7202ec0290006014c7a1819f0cbe411c31b861d07623ce409580ad1c92511c79a40538052000c02e8053033e411c03183b1015e3ce2029c05300063cd402e80dd01663ce472487191b96007c85983ab0c3e18d2029c05d00a63acc3ba8e49005a1dd4724817300f63a742088155000d017600180270cbe018c28188291e720174a2380f880bb000c01380630cbe0174281882900a6017c38c808c80c7000c823814c80bb000c01390470cbe0174423814b05d101760018027208e01a4057865310523ce2029c00300a637a400880eb00ba187431a865f098212040318f3501663924859807f00d9018e8728e730182028202ec0530022453c1d640539e7214ac07c404f8ed6009a026c1d3000501263e5808a808b039c00140438c22184c1294031852e0a5454d4029804e000c0ae8076802b03e494c80148037006c47d826d1205006e01a829280330084157894c802b391c006c0f90019004e42681bf1111003608d8f388007003400a8329000616e400980270cce023c4b580450b660ce46a0401380320054001802702d2023c90180348007009c00181690029000e00a8195004e004400a81350206000c0c4812101de004c11182be802b00340088049009e00c400a8013003600a419785950326020c14b8019004e16cc02181b900a61492021c705104600d200dc01300220124018804f009a006c02180150092009c9f9801905562c240854043802602f470185650eca00647e1907b037239dc021404d8026004402480310232030c14b804d017a143c308910f0f223fac1c88465043d01360188049023200440618297002a0174026802680bb042c0658019089e184c2858072809b0054584814e8093004409d804f00620054097804901e209e4026805d003205448cf8c1080bb145c04b806e809b054c09d827901f602dc05e4049832600640278027028e019c1554031809e041c0278159009e04e40778013052e0ab4084812125fa4c5411181b902921c5400c87670b2247e40b2402f830649c200ac04f005e01340188049058a041c090801325fa005411880628093013c02680a5005e00c402480f7027e089c0934049814a01c40248119028a4fb2024c09500fa09e413a827d067a04f40428013019a0124187805d28b201d2042d10f0b3a1e443c980751fd61c2c3a48fd11016092423480850a9101c609c810d023a089c0094031809e00bc026808702720494086861500621e440384087805e0424026402f809a013c077813b01da039405280fb010e) (ReplayFast.packedGroup 5 0xc022888f052a001c07981b901be0e42007c003001e073404880f7004d003e047808b00f60024022808100b60232001c027001e000c00880610046004c47f80210012219413c81bf04822432011c0950aca02140738034804302dc1978595022a065c076401380060044030803d00220184001800f00420024022801300762132010c03d0046473c0104023813a039c22180c700de2172010c85b24fa23e2007c00300220184488800f008a223a007c08f007a23ec0478861037e001a001c0911096211c4208027008a20cc00181150886018a002c0b7000a0582006c4d7017e0322005c0990892031c01080728003165c00580e3000201142ce800c80170004022859d001600362d08aee8017035c02280010b4209b45704001802200042d085c88003150400082950b52002c7de81670e121c2c7f5871f22fe003419d400b8002142414a861105aa1c241c8844f001d000600580010b42029a007c09b00ba009a005c0010b3a168400540018b421674000801b01ae2422000c001052a16840118fbd001e2cb2011c5a70b5218442a280290e261c2c011880a805318442d485a700021514014801b00123dd40158237210d00ae26b829520ce448c0a1871d072211340624029852a0ac43bd923f18c21bf413b8677017611e407e4023852a1c4c38b87111f861d543cb871d1fa202d47ed833d00ca0cea007c7090e163fac388871f049d00062d0859d0b2e000400580a501e201f2005c0d7010d000614a859d0b52184400780550002002c04482d90ef61c2c0e2871f0da6300419d400f8b3a0a542d385a9001e15047de400f8e161c7c19e800f067500160298004804343e4002401f841e001200ec005017a04cc00f80a102e200a405680ed003a008487a8775018213b4024809f005620248f5802300964352011c011004601449a1402b800a02b405e8133003e028400e80ed018213b402482030aba157c2d985f90a3a02ac17f402382b608b4743882e8043001405680bd0266007c05080ed00520304276804902e2008411580dd1ea500867a682cd1e95007e0c78026803b145c83e8005017a01dc01380c10b222384082401b80ce001200cc1e704d2124a006c509001a06f40e080a900320a5430a801b00ae0b6402c870908ca0e4200dc0a90491006614a8615086a45143c887931fd60e443858fd1101604046a4400d8a120a5430a923f1fb60ae47e3880d237206f40df81c10f22079c0548feb1fa2040437b834a800f010491f877b193e318402a8036800b001407f8026800b033400681cb018e001403488ed000a03340068007039606440898023004201a40fd83b30b6e)) (q (ReplayFast.packedGroup 4 0x5669381408027004c00d80908027005c00e80030026006c00a800f00f6045c0464015820e006c4dd93bd0029005e000801b0109004e00d80948003006413680190026003c0018017089e1424000844f00361b5409b88648003000492d9280802f026407a801b11b6000464f81bf002d006600980030132001400d800f004203d40118619052a23fc04a87a311a200048d291450926006422787910f261e5c0f2925b1fd61d2439085110a8e3f4419e847d01aa034c05484d9047d008e14a8003093e23fc04a88d1021e23ac38d81e88043003c0098295000a006c47f80950002327c8d29145092606e413887910f2e078c7f58721042a3f4419e871901a221040c18163028601d40044013808a0014009801b1111004e001809904da03d42c68103004d003e00d8060801b0134001400581ae000e00d8003001e009c05b8013000a0b8c4328279008a224c48693df00110016009800f002201840108045000a06e4003884d04f2077c004400580220114001800f004e01740098021004601840028833105e49f4422400580120a5c014800d0f36095c2c880c9000a03442988039019d003613c800d150500a642682271119008e42a8023008a2212011d27d11a900860018027016e0b8a009c02700ba235c22789110c261eac0088061001e) (q (ReplayFast.packedGroup 3 0x64001800f004e011400d8025003e06fc004800701c2223200fc01b01d1006600b800301b200940078027018601144328031037e1c144864017808a006c00088f70026005400780010032009c04b8017136a2a4c0df81df04e2202400140198032003c0098295003e48fc6308c9f0082118c3bd917f086a09a405480550dfa0874383875118ea3ef200fc00f037e06e400d8015009e007c00b859f2385007e000885c8033006c0008906802f041c03c4015804e000c0008015131203640618840802b000c0138015020e00049d280c31085005600e80d9004e111c02e88090186194c00f801502ae02c407482350195) (ReplayFast.packedGroup 2 0x88001000a004a000c00700120004003800d004e031c00180e50892010c081800b2822165c017400d800e0034614400981ce009a000c0110001001e0088005004e001c00b800301b2007400980c300ba2024329827109ae23fc54188d0800f000c00a81c70026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34180 : (runProg 6 (evenMask 217) (s34180,get4 s34180 0) p34180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h42 h46 h52 h64 h79 h84 h93 h102 h106 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s34180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4485 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),Z5301,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5825 u45 45),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6588 u31 31),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4800 u12 12),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1204 u20 20),(R Z5412 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2217,(R Z5992 u28 28),Z2217,Z2217⟩,⟨Z3331,Z6898,Z3331,Z3331⟩⟩,⟨⟨Z522,(R (R Z4894 u12 12) u117 117),Z522,Z522⟩,⟨Z1427,(R Z5516 u93 93),Z1427,Z1427⟩,⟨(R Z2503 u110 110),(R Z6196 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3566,(R Z7601 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1741,(R (R Z5649 u117 117) u127 127),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6416 u31 31),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4695 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5325,Z1027,Z1027⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5842 u48 48) u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4821 u12 12) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R Z5436 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2244 42),Z6032,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3384,(R Z7000 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z582,(R Z4934 u14 14),Z582,Z582⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5567 u48 48) u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2556 u117 117),(R Z6256 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z7696 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z5055 u14 14) u127 127),Z811,Z811⟩,⟨Z1791,(R Z5685 u45 45),Z1791,Z1791⟩,⟨Z2836,(R Z6454 u28 28),Z2836,Z2836⟩,(R Z3999 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4745 u12 12) u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5356 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2055 u48 48),(R Z5858 u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3197 126),(R Z6808 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4842 u12 12) u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5475,Z1328,Z1328⟩,⟨(R Z2290 u106 106),Z6070,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3446,(R Z7253 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z598,(R Z4963 u14 14),Z598,Z598⟩,⟨Z1634,(R (R Z5586 u93 93) u127 127),Z1634,Z1634⟩,⟨(R u52 Z2620 52),(R Z6312 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3692,(R Z7758 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z884,(R (R Z5231 u93 93) u117 117),Z884,Z884⟩,⟨(R u52 Z1824 52),(R Z5701 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2897 52),Z6502,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4781 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,(R (R Z5396 u45 45) u127 127),Z1127,Z1127⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5956,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u126 Z3303 126),Z6865,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z478,(R (R Z4878 u12 12) u45 45),Z478,Z478⟩,⟨Z1374,(R Z5495 u117 117),Z1374,Z1374⟩,⟨(R u79 Z2431 79),(R Z6134 u31 31),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3517,(R Z7527 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z695,(R Z4996 u14 14),Z695,Z695⟩,⟨(R u1 Z1677 1),(R Z5630 u45 45),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2664 u116 116),(R Z6366 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3801,(R Z7793 u31 31),Z3801,Z3801⟩⟩,⟨⟨Z915,(R Z5277 u45 45),Z915,Z915⟩,⟨Z1846,Z5802,Z1846,Z1846⟩,⟨(R u121 Z2949 121),(R Z6544 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4595 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z5305,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1951 102),(R Z5830 u45 45),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3019 57),Z6604,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4807 u12 12),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1219 84),(R Z5416 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨Z3351,Z6955,Z3351,Z3351⟩⟩,⟨⟨Z529,(R (R Z4898 u12 12) u117 117),Z529,Z529⟩,⟨(R u84 Z1431 84),(R (R Z5524 u45 45) u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6208,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7639,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u48 48),(R Z5042 u14 14),(R (R (R Z783 u12 12) u15 15) u48 48),(R (R (R Z783 u12 12) u15 15) u48 48)⟩,⟨Z1754,(R Z5672 u45 45),Z1754,Z1754⟩,⟨(R Z2745 u61 61),Z6424,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4707 u127 127),Z35,Z35⟩,⟨Z1049,(R Z5335 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R Z5846 u48 48) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5440,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6046,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3390,(R Z7097 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z586,(R (R Z4945 u14 14) u48 48),Z586,Z586⟩,⟨(R u126 Z1542 126),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6268,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R (R Z7734 u28 28) u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z5689 u48 48) u117 117),Z1805,Z1805⟩,⟨Z2843,Z6462,Z2843,Z2843⟩,(R (R Z4035 u12 12) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u12 12) u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z5360,Z1103,Z1103⟩,⟨Z2073,(R Z5862 u127 127),Z2073,Z2073⟩,⟨(R u126 Z3203 126),(R Z6843 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4846 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5481 u45 45) u48 48),Z1338,Z1338⟩,⟨(R Z2294 u106 106),Z6080,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3471,(R (R Z7444 u28 28) u31 31),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z626 79),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1641,Z5592,Z1641,Z1641⟩,⟨Z2632,Z6328,Z2632,Z2632⟩,⟨Z3719,(R Z7765 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z892 84),Z5241,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1828 52),Z5705,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2925 u116 116),Z6510,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4786 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1139 7),(R Z5400 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5968,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R Z3315 u127 127),Z6886,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4882 u12 12) u45 45) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1388,Z5500,Z1388,Z1388⟩,⟨Z2485,Z6150,Z2485,Z2485⟩,⟨Z3527,(R Z7538 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R Z703 u110 110),(R Z5000 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5636 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2669 52),Z6378,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3809,Z7808,Z3809,Z3809⟩⟩,⟨⟨(R Z938 u20 20),(R Z5286 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,(R Z5806 u127 127),Z1853,Z1853⟩,⟨(R u121 Z2953 121),(R Z6552 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4651 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1017 84),Z5310,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1957 102),(R (R (R Z5834 u45 45) u117 117) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3029 57),Z6626,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4811 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5425 u93 93),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4902 u12 12) u127 127),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1435 84),(R Z5529 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),Z6224,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,(R Z7652 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5046 u14 14) u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1770,(R Z5676 u117 117),Z1770,Z1770⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6432,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4735 u12 12) u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5345 u48 48),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5850 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3116,Z6688,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),(R Z4832 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5447 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2276,Z6054,Z2276,Z2276⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z590,(R Z4949 u14 14),Z590,Z590⟩,⟨(R Z1547 u93 93),(R Z5575 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2608 u116 116),Z6294,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,(R (R Z7740 u28 28) u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),(R Z5215 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5693,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6478,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4043 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4771 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5384,Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z5866,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6849 u31 31),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z440,(R Z4870 u12 12),Z440,Z440⟩,⟨Z1355,(R (R Z5487 u45 45) u127 127),Z1355,Z1355⟩,⟨(R Z2344 u110 110),Z6100,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3489,(R Z7502 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4977 u14 14) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1655,(R Z5597 u127 127),Z1655,Z1655⟩,⟨Z2656,Z6348,Z2656,Z2656⟩,⟨Z3756,(R Z7775 u31 31),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z901 84),Z5249,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1832 52),(R (R Z5792 u45 45) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2929 u116 116),Z6518,(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4792 u12 12) u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5404 u117 117),Z1182,Z1182⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨Z3320,Z6890,Z3320,Z3320⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4886 u12 12) u48 48),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1392,(R Z5504 u117 117),Z1392,Z1392⟩,⟨Z2489,Z6176,Z2489,Z2489⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5026 u14 14),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1701 65),Z5640,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2677 52),Z6392,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3830,Z7831,Z3830,Z3830⟩⟩,⟨⟨Z943,(R Z5293 u48 48),Z943,Z943⟩,⟨(R Z1865 u116 116),(R Z5811 u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2957 121),(R Z6566 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4681,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5321,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5838 u48 48),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z3033 57),Z6636,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4817 u12 12) u93 93),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1244 57),(R Z5429 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z6020,Z2239,Z2239⟩,⟨Z3375,(R (R Z6992 u28 28) u31 31),Z3375,Z3375⟩⟩,⟨⟨Z576,(R (R Z4929 u14 14) u45 45),Z576,Z576⟩,⟨(R u84 Z1440 84),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R (R Z7688 u28 28) u31 31),Z3613,Z3613⟩⟩,⟨⟨Z797,(R (R Z5050 u14 14) u127 127),Z797,Z797⟩,⟨Z1782,(R Z5681 u45 45),Z1782,Z1782⟩,⟨Z2826,Z6446,Z2826,Z2826⟩,(R (R Z3975 u12 12) u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4739 u12 12) u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨Z2036,Z5854,Z2036,Z2036⟩,⟨(R Z3121 u116 116),Z6713,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4836 u12 12),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1319,Z5451,Z1319,Z1319⟩,⟨Z2286,(R Z6062 u28 28),Z2286,Z2286⟩,⟨Z3430,(R Z7140 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z594,(R (R Z4959 u14 14) u48 48),Z594,Z594⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5579 u93 93),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2613,Z6304,Z2613,Z2613⟩,⟨Z3666,(R Z7749 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨Z1820,(R Z5697 u127 127),Z1820,Z1820⟩,⟨Z2878,(R Z6494 u28 28),Z2878,Z2878⟩,(R (R Z4067 u14 14) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4777 u12 12) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z5390 u45 45) u48 48),Z1123,Z1123⟩,⟨(R u121 Z2125 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6856,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z467,(R Z4874 u12 12),Z467,Z467⟩,⟨(R Z1365 u28 28),(R Z5491 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,Z6118,Z2418,Z2418⟩,⟨Z3501,(R Z7513 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z4986 u14 14),Z683,Z683⟩,⟨Z1659,(R (R Z5625 u45 45) u48 48),Z1659,Z1659⟩,⟨(R Z2660 u116 116),Z6358,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3783,(R Z7783 u31 31),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z905 84),(R Z5254 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R (R Z5798 u48 48) u117 117),Z1836,Z1836⟩,⟨(R u57 Z2945 57),(R (R Z6534 u28 28) u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4287 u48 48)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4796 u12 12),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1197,(R Z5408 u117 117),Z1197,Z1197⟩,⟨Z2202,Z5984,Z2202,Z2202⟩,⟨Z3324,Z6894,Z3324,Z3324⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4890 u12 12) u117 117),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1423,(R Z5509 u93 93),Z1423,Z1423⟩,⟨Z2499,Z6188,Z2499,Z2499⟩,⟨Z3548,(R Z7593 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6408,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3841⟩,⟨⟨Z958,(R (R Z5297 u48 48) u127 127),Z958,Z958⟩,⟨(R Z1869 u116 116),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2961 121),(R Z6576 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R Z5302 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1897 u45 45),(R Z5826 u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6592 u31 31),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4801 u12 12),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1205 u20 20),(R Z5413 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2219,(R Z5994 u31 31),Z2219,Z2219⟩,⟨Z3333,Z6900,Z3333,Z3333⟩⟩,⟨⟨Z523,(R Z4895 u12 12),Z523,Z523⟩,⟨(R u84 Z1428 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2504 u110 110),(R Z6200 u31 31),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3568,(R Z7604 u31 31),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z5039 u14 14) u48 48),Z758,Z758⟩,⟨(R u102 Z1744 102),Z5650,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6418,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5328 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5843 u48 48) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z6654,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5437,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2245 42),Z6036,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3385,(R Z7001 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z583,(R Z4935 u14 14),Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,(R Z6260 u31 31),Z2560,Z2560⟩,⟨Z3620,(R Z7701 u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5056 u14 14) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,(R (R Z5686 u45 45) u127 127),Z1793,Z1793⟩,⟨Z2839,(R Z6456 u28 28),Z2839,Z2839⟩,(R Z4025 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4746 u12 12) u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5357,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),(R (R Z5859 u117 117) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3199 126),(R (R Z6839 u28 28) u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4843 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5478,Z1331,Z1331⟩,⟨(R Z2291 u106 106),Z6074,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3449,(R Z7322 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z599,(R Z4964 u14 14),Z599,Z599⟩,⟨Z1637,Z5589,Z1637,Z1637⟩,⟨(R u52 Z2623 52),(R Z6316 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3696,(R Z7759 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z885 u20 20),(R Z5233 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,(R Z5702 u117 117),Z1825,Z1825⟩,⟨Z2912,Z6504,Z2912,Z2912⟩,(R Z4111 u14 14)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4782 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1128,(R Z5397 u48 48),Z1128,Z1128⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5958,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3304 126),Z6874,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z480,(R (R (R Z4879 u12 12) u45 45) u117 117),Z480,Z480⟩,⟨Z1377,Z5496,Z1377,Z1377⟩,⟨(R u79 Z2434 79),(R Z6136 u31 31),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3519,(R Z7530 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),(R Z4997 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1678 1),(R Z5632 u48 48),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,(R Z6368 u31 31),Z2665,Z2665⟩,⟨Z3803,(R Z7795 u31 31),Z3803,Z3803⟩⟩,⟨⟨Z917,(R Z5278 u48 48),Z917,Z917⟩,⟨Z1848,(R Z5803 u117 117),Z1848,Z1848⟩,⟨(R u121 Z2950 121),(R Z6546 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4603,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1008 84),(R Z5307 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1953 102),(R (R Z5831 u45 45) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z3020 57),Z6606,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4808 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1221 84),(R Z5417 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨Z3352,(R Z6961 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4899 u12 12) u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1432,(R (R Z5525 u48 48) u93 93),Z1432,Z1432⟩,⟨(R u57 Z2512 57),Z6212,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R (R Z7643 u28 28) u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5043 u14 14) u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1757 102),(R Z5673 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2809 126),Z6426,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4715 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5338 u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z5847 u48 48) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6674,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4826 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),Z5441,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2273,Z6048,Z2273,Z2273⟩,⟨Z3412,(R Z7119 u31 31),Z3412,Z3412⟩⟩,⟨⟨Z587,(R Z4946 u14 14),Z587,Z587⟩,⟨(R u126 Z1544 126),(R Z5572 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,Z6272,Z2596,Z2596⟩,⟨Z3645,(R (R Z7736 u28 28) u31 31),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5690 u48 48),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2848,Z6466,Z2848,Z2848⟩,(R Z4037 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4750 u12 12) u14 14) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5863 u117 117),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3204 126),(R Z6844 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4847 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R (R Z5484 u45 45) u117 117),Z1339,Z1339⟩,⟨Z2332,Z6082,Z2332,Z2332⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4973 u14 14) u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1649,Z5593,Z1649,Z1649⟩,⟨Z2651,Z6332,Z2651,Z2651⟩,⟨Z3732,(R Z7769 u31 31),Z3732,Z3732⟩⟩,⟨⟨(R u84 Z894 84),Z5242,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,(R Z5706 u127 127),Z1829,Z1829⟩,⟨(R Z2926 u116 116),Z6512,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4787 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1141 7),(R Z5401 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2151 42),Z5970,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4883 u12 12) u48 48),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨Z2486,Z6154,Z2486,Z2486⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5001 u14 14) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5637 u48 48) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2671 52),Z6380,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3823,Z7823,Z3823,Z3823⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5288 u45 45) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,Z5808,Z1857,Z1857⟩,⟨(R u121 Z2954 121),(R Z6554 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4341 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4653 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5312 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1963 102),(R Z5835 u45 45),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3030 57),Z6628,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4812 u12 12) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1235,(R Z5426 u93 93),Z1235,Z1235⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨Z3359,(R Z6982 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4903 u12 12) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1436,(R Z5530 u93 93),Z1436,Z1436⟩,⟨(R u57 Z2524 57),Z6232,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R Z7655 u31 31),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5047 u14 14) u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1771,Z5677,Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z6434,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4736 u12 12) u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5346,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5851 u48 48) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u116 116),Z6690,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4833 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5448,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2277,Z6056,Z2277,Z2277⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z591,(R Z4950 u14 14),Z591,Z591⟩,⟨(R u79 Z1585 79),(R (R Z5576 u93 93) u127 127),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2610 u116 116),Z6296,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3661,(R Z7741 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5694 u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6484,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4772 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,(R Z5386 u117 117),Z1116,Z1116⟩,⟨(R u57 Z2099 57),(R Z5867 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6851 u31 31),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4871 u12 12),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1361,(R Z5488 u48 48),Z1361,Z1361⟩,⟨(R Z2345 u110 110),Z6104,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3491,(R Z7503 u31 31),Z3491,Z3491⟩⟩,⟨⟨Z679,(R Z4979 u14 14),Z679,Z679⟩,⟨Z1656,(R Z5618 u48 48),Z1656,Z1656⟩,⟨Z2657,Z6350,Z2657,Z2657⟩,⟨Z3776,(R Z7777 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z902 84),(R Z5251 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R (R Z5795 u45 45) u127 127),Z1833,Z1833⟩,⟨(R Z2930 u116 116),Z6524,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4793 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,Z5405,Z1184,Z1184⟩,⟨Z2194,Z5978,Z2194,Z2194⟩,⟨Z3321,(R Z6891 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R Z4887 u12 12) u48 48),Z493,Z493⟩,⟨Z1393,Z5506,Z1393,Z1393⟩,⟨Z2490,Z6180,Z2490,Z2490⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5027 u14 14),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2678 52),Z6398,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3833⟩,⟨⟨(R u84 Z945 84),(R (R Z5294 u48 48) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1866,(R Z5815 u127 127),Z1866,Z1866⟩,⟨(R u121 Z2958 121),(R Z6568 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5322,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5839 u48 48) u117 117),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3034 57),Z6638,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4818 u12 12) u45 45) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5430 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2240,Z6026,Z2240,Z2240⟩,⟨Z3376,(R Z6994 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z577,(R (R Z4930 u14 14) u48 48),Z577,Z577⟩,⟨Z1443,(R (R (R Z5562 u45 45) u93 93) u117 117),Z1443,Z1443⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z800,(R (R Z5051 u14 14) u117 117),Z800,Z800⟩,⟨Z1787,(R Z5682 u45 45),Z1787,Z1787⟩,⟨Z2827,Z6448,Z2827,Z2827⟩,(R Z3981 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4742 u12 12) u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨(R (R Z2052 u38 38) u48 48),Z5855,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3123 u116 116),(R Z6738 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4837 u12 12) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,Z5452,Z1320,Z1320⟩,⟨Z2287,(R Z6064 u28 28),Z2287,Z2287⟩,⟨Z3441,(R Z7144 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z595,(R Z4960 u14 14),Z595,Z595⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5581 u93 93) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2614 52),Z6306,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3670,(R Z7750 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z869,(R (R Z5227 u45 45) u93 93),Z869,Z869⟩,⟨(R u52 Z1821 52),(R Z5698 u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2884 52),(R Z6496 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4071 u14 14)⟩⟩,⟨⟨⟨Z141,(R Z4778 u12 12),Z141,Z141⟩,⟨Z1124,(R (R Z5393 u45 45) u117 117),Z1124,Z1124⟩,⟨(R u121 Z2126 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3237 u31 31) u61 61),Z6858,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨Z469,(R (R Z4875 u12 12) u127 127),Z469,Z469⟩,⟨Z1370,(R Z5492 u48 48),Z1370,Z1370⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z6126,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩,⟨⟨Z686,(R Z4993 u14 14),Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z5626 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),Z6360,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3793,(R Z7787 u31 31),Z3793,Z3793⟩⟩,⟨⟨(R u84 Z906 84),Z5255,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1837 52),(R Z5799 u48 48),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2946 57),(R (R Z6536 u28 28) u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4289⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4797 u12 12),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1198,Z5409,Z1198,Z1198⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4891 u12 12),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1424,(R (R Z5513 u45 45) u93 93),Z1424,Z1424⟩,⟨Z2500,Z6190,Z2500,Z2500⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5034 u14 14) u45 45),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u42 Z1726 42),Z5645,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6410 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3854⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5298,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1870 u116 116),(R (R Z5820 u45 45) u48 48),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2962 121),(R Z6580 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),(R Z5303 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1902 102),(R (R Z5828 u45 45) u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6600 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4804 u12 12),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1207 u20 20),(R (R Z5414 u117 117) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2220,(R Z5996 u31 31),Z2220,Z2220⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z525 79),(R Z4896 u12 12),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1429 84),(R Z5519 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2506 u110 110),Z6204,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3570,(R Z7633 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u15 15),(R (R Z5040 u14 14) u48 48),(R (R (R Z779 u12 12) u14 14) u15 15),(R (R (R Z779 u12 12) u14 14) u15 15)⟩,⟨(R u102 Z1750 102),(R Z5651 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6420,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5333 u48 48) u93 93),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5844 u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z6658,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4823 u12 12) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5438,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z6040,Z2250,Z2250⟩,⟨Z3386,(R Z7005 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z584,(R Z4937 u14 14),Z584,Z584⟩,⟨(R u126 Z1539 126),(R (R Z5569 u48 48) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2564 52),Z6262,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3635,(R Z7704 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),Z5196,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z5687 u48 48),Z1794,Z1794⟩,⟨Z2840,(R Z6458 u31 31),Z2840,Z2840⟩,(R Z4027 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4747 u12 12) u14 14) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5358,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2068 102),Z5860,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3200 126),(R Z6840 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4844 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5479,Z1336,Z1336⟩,⟨(R Z2292 u106 106),Z6076,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3469,(R Z7358 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R Z4965 u14 14) u127 127),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1638,(R Z5590 u45 45),Z1638,Z1638⟩,⟨Z2626,Z6318,Z2626,Z2626⟩,⟨Z3708,(R Z7762 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z887 u20 20),(R Z5239 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5703 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2913,Z6506,Z2913,Z2913⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4783 u12 12) u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1132 7),(R Z5398 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5962,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3305 126),Z6884,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z483,(R (R Z4880 u12 12) u45 45),Z483,Z483⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R u79 Z2440 79),Z6138,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3521,(R Z7531 u31 31),Z3521,Z3521⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4998 u14 14) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1689 65),(R Z5633 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2667 52),Z6370,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3805,Z7798,Z3805,Z3805⟩⟩,⟨⟨Z932,Z5283,Z932,Z932⟩,⟨Z1849,Z5804,Z1849,Z1849⟩,⟨(R u121 Z2951 121),(R Z6548 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4631 u45 45),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1010 84),(R Z5308 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1954 102),(R (R Z5832 u45 45) u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3021 57),Z6610,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4809 u12 12) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,(R Z5419 u93 93),Z1223,Z1223⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1433,(R Z5526 u93 93),Z1433,Z1433⟩,⟨(R u57 Z2516 57),Z6216,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,(R Z7648 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z787 79),(R Z5044 u14 14),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1762 u106 106),Z5674,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6428,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4723,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5339 u93 93) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5848 u48 48) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z3079 52),Z6680,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4829 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5445,Z1288,Z1288⟩,⟨Z2274,Z6050,Z2274,Z2274⟩,⟨Z3413,(R (R Z7128 u28 28) u31 31),Z3413,Z3413⟩⟩,⟨⟨Z588,(R Z4947 u14 14),Z588,Z588⟩,⟨(R u126 Z1545 126),(R (R Z5573 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2605,Z6284,Z2605,Z2605⟩,⟨Z3647,(R (R Z7737 u28 28) u31 31),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5691 u48 48),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6468,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4039 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4769 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5362 u127 127),Z1108,Z1108⟩,⟨Z2083,(R Z5864 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z6847 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4848 u12 12) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5485 u45 45),Z1340,Z1340⟩,⟨Z2336,Z6092,Z2336,Z2336⟩,⟨Z3475,(R Z7452 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z632,(R (R Z4974 u14 14) u93 93),Z632,Z632⟩,⟨Z1653,Z5595,Z1653,Z1653⟩,⟨Z2652,Z6334,Z2652,Z2652⟩,⟨Z3752,(R Z7771 u31 31),Z3752,Z3752⟩⟩,⟨⟨Z897,(R Z5243 u117 117),Z897,Z897⟩,⟨(R u52 Z1830 52),(R Z5707 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2927 u116 116),Z6514,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4235⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4790 u12 12),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u48 48) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z5972,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4884 u12 12) u48 48),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1390,(R Z5502 u127 127),Z1390,Z1390⟩,⟨Z2487,Z6166,Z2487,Z2487⟩,⟨Z3530,(R Z7578 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5022 u14 14) u48 48),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2672 52),Z6382,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3824,Z7824,Z3824,Z3824⟩⟩,⟨⟨(R Z941 u20 20),(R Z5290 u45 45),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,Z5809,Z1859,Z1859⟩,⟨(R u121 Z2955 121),(R Z6556 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4343 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4655 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5315,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1966 102),(R (R Z5836 u45 45) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z3031 57),Z6632,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4813 u12 12) u93 93),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1239 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨Z3372,(R Z6983 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4922 u14 14),Z573,Z573⟩,⟨(R u84 Z1437 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2525 57),Z6236,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,(R Z7656 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z794 79),(R Z5048 u14 14),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1773,Z5678,Z1773,Z1773⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6438,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4737 u12 12) u14 14) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5347,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5852 u48 48) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),Z6698,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4834 u12 12) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5449,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2278,Z6058,Z2278,Z2278⟩,⟨Z3427,(R Z7133 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z592,(R (R Z4951 u14 14) u127 127),Z592,Z592⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5577 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2611,Z6298,Z2611,Z2611⟩,⟨Z3663,(R Z7743 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),Z5217,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5695,Z1818,Z1818⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6490,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4059 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4775 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5387,Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z5868 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6852 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4872 u12 12) u117 117),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5489 u48 48),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2346 u110 110),Z6110,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,Z7508,Z3498,Z3498⟩⟩,⟨⟨Z680,(R (R Z4984 u14 14) u48 48),Z680,Z680⟩,⟨Z1657,Z5619,Z1657,Z1657⟩,⟨Z2658,Z6352,Z2658,Z2658⟩,⟨Z3778,(R Z7778 u31 31),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z903 84),Z5252,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u52 Z1834 52),(R Z5796 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2939 57),Z6530,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4794 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,Z5406,Z1191,Z1191⟩,⟨Z2196,Z5980,Z2196,Z2196⟩,⟨Z3322,(R Z6892 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z509,(R (R (R Z4888 u12 12) u48 48) u127 127),Z509,Z509⟩,⟨Z1421,(R Z5507 u127 127),Z1421,Z1421⟩,⟨Z2497,Z6182,Z2497,Z2497⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1704 65),(R Z5642 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2680 52),Z6400,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3835⟩,⟨⟨(R u84 Z947 84),(R Z5295 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u116 116),(R (R Z5817 u45 45) u48 48),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2959 121),(R Z6570 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4413 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4685,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5323 u117 117),Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5840 u48 48),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4819 u12 12) u48 48) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5431,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨Z3380,(R Z6996 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z580,(R Z4931 u14 14),Z580,Z580⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5564 u45 45) u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),Z6250,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R Z7692 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z803,(R (R Z5052 u14 14) u117 117),Z803,Z803⟩,⟨Z1788,(R (R Z5683 u45 45) u117 117),Z1788,Z1788⟩,⟨Z2830,Z6450,Z2830,Z2830⟩,(R Z3983 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4743 u12 12) u14 14) u45 45),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z5354,Z1088,Z1088⟩,⟨(R Z2053 u38 38),(R Z5856 u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6739 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4840 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5453 u127 127),Z1322,Z1322⟩,⟨Z2288,(R Z6066 u31 31),Z2288,Z2288⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z596,(R Z4961 u14 14),Z596,Z596⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5582 u93 93) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2617 52),Z6308,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3689,(R Z7753 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z873,(R (R Z5228 u48 48) u93 93),Z873,Z873⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u52 Z2885 52),(R Z6498 u31 31),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4779 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1125,(R Z5394 u45 45),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5872 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3301 126),Z6859,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z472,(R (R (R Z4876 u12 12) u45 45) u48 48),Z472,Z472⟩,⟨Z1372,(R (R Z5493 u48 48) u127 127),Z1372,Z1372⟩,⟨(R (R Z2427 u15 15) u45 45),(R Z6130 u28 28),(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3505,(R (R Z7522 u28 28) u31 31),Z3505,Z3505⟩⟩,⟨⟨Z689,(R (R Z4994 u14 14) u45 45),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5627 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z6362 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3799,(R Z7790 u31 31),Z3799,Z3799⟩⟩,⟨⟨Z908,Z5256,Z908,Z908⟩,⟨(R u52 Z1838 52),(R Z5800 u48 48),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2947 57),(R Z6538 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4291⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4798 u12 12) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1202,Z5410,Z1202,Z1202⟩,⟨Z2210,Z5988,Z2210,Z2210⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨(R Z519 u15 15),(R Z4892 u12 12),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u84 Z1425 84),(R (R Z5514 u48 48) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2501 u110 110),Z6192,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5036 u14 14) u48 48),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1735 u38 38),(R Z5647 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6412 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3858⟩,⟨⟨(R u84 Z997 84),(R Z5299 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R (R Z5821 u45 45) u48 48),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z6584 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4507,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),Z5304,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5829 u45 45),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3018,Z6602,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4805 u12 12) u45 45),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1208 u20 20),Z5415,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2221,Z5998,Z2221,Z2221⟩,⟨Z3341,(R Z6950 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4897 u12 12) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1430,(R Z5523 u93 93),Z1430,Z1430⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3572,(R Z7634 u31 31),Z3572,Z3572⟩⟩,⟨⟨(R (R (R (R Z780 u12 12) u14 14) u15 15) u48 48),(R (R (R Z5041 u14 14) u48 48) u127 127),(R (R (R (R Z780 u12 12) u14 14) u15 15) u48 48),(R (R (R (R Z780 u12 12) u14 14) u15 15) u48 48)⟩,⟨(R u102 Z1751 102),(R Z5652 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6422,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4703,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1046,(R Z5334 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5845 u48 48),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4824 u12 12) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5439 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2256 42),Z6044,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3388,(R Z7008 u31 31),Z3388,Z3388⟩⟩,⟨⟨Z585,(R Z4940 u14 14),Z585,Z585⟩,⟨(R u126 Z1541 126),(R (R Z5570 u48 48) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2576 52),Z6264,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3642,(R (R Z7733 u28 28) u31 31),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R Z5201 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,(R Z5688 u48 48),Z1799,Z1799⟩,⟨Z2842,(R Z6460 u31 31),Z2842,Z2842⟩,(R Z4031 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4748 u12 12) u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5359 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2070 102),(R Z5861 u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3201 126),(R Z6841 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4845 u12 12) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R Z5480 u127 127),Z1337,Z1337⟩,⟨Z2293,Z6078,Z2293,Z2293⟩,⟨Z3470,(R Z7413 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4967 u14 14) u93 93),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1640,(R Z5591 u48 48),Z1640,Z1640⟩,⟨Z2629,Z6324,Z2629,Z2629⟩,⟨Z3716,(R Z7763 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z891 84),(R Z5240 u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R (R Z5704 u117 117) u127 127),Z1827,Z1827⟩,⟨Z2914,Z6508,Z2914,Z2914⟩,(R (R Z4119 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4784 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1135 7),(R (R Z5399 u48 48) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5964,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z487,(R (R Z4881 u12 12) u45 45),Z487,Z487⟩,⟨Z1385,(R Z5498 u127 127),Z1385,Z1385⟩,⟨(R (R Z2448 u103 103) u127 127),Z6142,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3522,(R Z7535 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R Z702 u110 110),(R Z4999 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5634 u48 48) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2668 52),Z6374,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3806,Z7799,Z3806,Z3806⟩⟩,⟨⟨Z935,(R (R Z5285 u45 45) u48 48),Z935,Z935⟩,⟨Z1851,Z5805,Z1851,Z1851⟩,⟨(R u121 Z2952 121),(R Z6550 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4649 u48 48),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1013 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1956 102),(R (R Z5833 u45 45) u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3022 57),Z6614,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4810 u12 12),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1226 84),(R (R Z5424 u48 48) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2230,Z6008,Z2230,Z2230⟩,⟨Z3355,(R Z6973 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z535,(R Z4901 u12 12),Z535,Z535⟩,⟨(R u84 Z1434 84),(R Z5527 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),Z6218,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7651 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z788 79),(R Z5045 u14 14),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z6430,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4734 u12 12) u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5340,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6686,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4830 u12 12) u45 45),Z387,Z387⟩,⟨Z1296,(R Z5446 u45 45),Z1296,Z1296⟩,⟨Z2275,Z6052,Z2275,Z2275⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z589,(R (R Z4948 u14 14) u117 117),Z589,Z589⟩,⟨(R u126 Z1546 126),(R Z5574 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u116 116),Z6292,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,(R (R Z7738 u28 28) u31 31),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),Z5210,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u67 67),(R (R Z5692 u48 48) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6472,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4041 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4770 u12 12) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5383 u48 48),Z1110,Z1110⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5865 u117 117) u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3208 126),(R Z6848 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,(R (R Z4869 u12 12) u48 48),Z436,Z436⟩,⟨Z1341,(R Z5486 u45 45),Z1341,Z1341⟩,⟨(R Z2342 u110 110),Z6098,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3488,(R Z7491 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4976 u14 14) u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1654,Z5596,Z1654,Z1654⟩,⟨Z2655,Z6340,Z2655,Z2655⟩,⟨Z3754,(R Z7772 u31 31),Z3754,Z3754⟩⟩,⟨⟨Z899,Z5245,Z899,Z899⟩,⟨Z1831,(R (R Z5789 u45 45) u48 48),Z1831,Z1831⟩,⟨Z2928,Z6516,Z2928,Z2928⟩,Z4245⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4791 u12 12) u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5403,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5974,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4885 u12 12) u48 48) u117 117),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1391,(R Z5503 u117 117),Z1391,Z1391⟩,⟨Z2488,Z6172,Z2488,Z2488⟩,⟨Z3531,(R (R Z7588 u28 28) u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5023 u14 14),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2674 52),Z6386,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3825,Z7826,Z3825,Z3825⟩⟩,⟨⟨(R Z942 u20 20),(R Z5292 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1862,(R Z5810 u127 127),Z1862,Z1862⟩,⟨(R u121 Z2956 121),(R Z6560 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5320 u48 48),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1969 102),(R (R Z5837 u45 45) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3032 57),Z6634,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4814 u12 12) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R Z5428 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z3373,Z6988,Z3373,Z3373⟩⟩,⟨⟨Z574,(R Z4925 u14 14),Z574,Z574⟩,⟨(R u84 Z1438 84),(R (R Z5552 u48 48) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7659 u31 31),Z3596,Z3596⟩⟩,⟨⟨Z796,(R Z5049 u14 14),Z796,Z796⟩,⟨Z1779,(R Z5679 u127 127),Z1779,Z1779⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4738 u12 12) u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5348 u117 117),Z1077,Z1077⟩,⟨Z2030,(R Z5853 u117 117),Z2030,Z2030⟩,⟨Z3120,Z6708,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z398 1),(R Z4835 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5450 u117 117),Z1317,Z1317⟩,⟨Z2285,Z6060,Z2285,Z2285⟩,⟨Z3428,(R Z7137 u31 31),Z3428,Z3428⟩⟩,⟨⟨Z593,(R Z4954 u14 14),Z593,Z593⟩,⟨Z1606,(R Z5578 u93 93),Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z6300,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3665,(R Z7747 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z859,Z5219,Z859,Z859⟩,⟨Z1819,Z5696,Z1819,Z1819⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6492,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4063 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4776 u12 12) u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5389 u127 127),Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z5869 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6855 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4873 u12 12),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5490 u48 48) u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3500,(R Z7512 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z681,(R Z4985 u14 14),Z681,Z681⟩,⟨Z1658,Z5623,Z1658,Z1658⟩,⟨Z2659,Z6354,Z2659,Z2659⟩,⟨Z3780,(R Z7781 u31 31),Z3780,Z3780⟩⟩,⟨⟨(R u84 Z904 84),Z5253,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1835 52),(R Z5797 u48 48),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2941 57),Z6532,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4267⟩⟩,⟨⟨⟨Z247,(R (R Z4795 u12 12) u117 117),Z247,Z247⟩,⟨Z1196,(R Z5407 u127 127),Z1196,Z1196⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨Z3323,Z6893,Z3323,Z3323⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4889 u12 12),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u84 Z1422 84),(R Z5508 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2498,Z6184,Z2498,Z2498⟩,⟨Z3547,(R Z7592 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5030 u14 14) u45 45),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1706,(R Z5643 u117 117),Z1706,Z1706⟩,⟨(R u52 Z2683 52),Z6404,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3837⟩,⟨⟨(R u84 Z952 84),(R Z5296 u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1868 u116 116),(R (R Z5818 u45 45) u48 48),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2960 121),(R Z6572 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4687,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5324,Z1025,Z1025⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5841 u48 48),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3047 121),Z6650,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4820 u12 12) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R Z5435 u45 45),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3382,(R Z6997 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z581,(R Z4932 u14 14),Z581,Z581⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5566 u48 48) u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7693 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z810 u72 72),(R Z5054 u14 14),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1790,(R Z5684 u45 45),Z1790,Z1790⟩,⟨Z2831,Z6452,Z2831,Z2831⟩,(R (R Z3995 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4744 u12 12) u14 14) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1097 u30 30),(R Z5355 u45 45),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5857 u117 117),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u126 Z3195 126),Z6788,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4841 u12 12) u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R Z5474 u48 48),Z1326,Z1326⟩,⟨(R Z2289 u106 106),(R Z6068 u31 31),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3445,(R (R Z7248 u28 28) u31 31),Z3445,Z3445⟩⟩,⟨⟨Z597,(R (R Z4962 u14 14) u117 117),Z597,Z597⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5584 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2619 52),(R Z6310 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3691,(R Z7755 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z882,(R Z5229 u93 93),Z882,Z882⟩,⟨Z1823,Z5700,Z1823,Z1823⟩,⟨Z2888,(R Z6500 u31 31),Z2888,Z2888⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4780 u12 12) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1126,(R Z5395 u45 45),Z1126,Z1126⟩,⟨(R Z2131 u106 106),Z5954,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3302 126),Z6864,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z477,(R (R Z4877 u12 12) u45 45),Z477,Z477⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨Z2428,(R Z6132 u28 28),Z2428,Z2428⟩,⟨Z3506,(R Z7525 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z692,(R (R Z4995 u14 14) u48 48),Z692,Z692⟩,⟨(R u1 Z1672 1),(R (R Z5628 u45 45) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R Z6364 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3800,(R Z7791 u31 31),Z3800,Z3800⟩⟩,⟨⟨Z910,(R Z5257 u127 127),Z910,Z910⟩,⟨Z1845,(R (R Z5801 u48 48) u127 127),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6542 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4295⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z4799 u12 12) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1203 u20 20),(R Z5411 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2213,(R Z5990 u28 28),Z2213,Z2213⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4893 u12 12) u127 127),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1426,(R Z5515 u93 93),Z1426,Z1426⟩,⟨(R Z2502 u110 110),(R Z6194 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3564,(R Z7598 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5037 u14 14) u48 48),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u102 Z1739 102),(R Z5648 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2735,(R Z6414 u31 31),Z2735,Z2735⟩,Z3859⟩,⟨⟨(R u84 Z998 84),Z5300,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5822 u45 45) u48 48) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2964 121),(R Z6586 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34180 ok34180)
