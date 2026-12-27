import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s30519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 954863182198259764) (lf 15100813469) (lf 15100813469)) (node (lf 14966972615) (lf 828750301493461000) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 936849888569327652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 221195) (lf 125351036878859) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 9371954895824997842998) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577519767) (lf 7010429357724455305228) (lf 16577519767) (lf 16577519767)) (node (lf 16711884985) (lf 8781541988576371720240) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 1144000075715215388) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 1103464381473275916) (lf 1515703) (lf 1515703)) (node (lf 140202833862863) (lf 8191048004439824875540) (lf 140202833862863) (lf 140202833862863)) (lf 3211553)) (node (node (lf 10404368998033204142090) (lf 100059182432300) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 125358554259650) (lf 134704671424600) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911015) (lf 828750302701420570) (lf 16040911015) (lf 16040911015)) (lf 3473755))) (node (node (node (lf 1204359) (lf 2953117707) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 136347495530548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131956429430990) (lf 7674593206973476683784) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507191877809) (lf 828755801064947750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85771571798154) (lf 125351037075467) (lf 85771571798154) (lf 85771571798154)) (node (lf 7449468967) (lf 1035953265466703948) (lf 7449468967) (lf 7449468967)) (node (lf 1843417) (lf 7305604284502109274124) (lf 1843417) (lf 1843417)) (node (lf 1148553160883421374) (lf 972891881070067792) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801122323) (lf 9150539909450900865052) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 1103496267847827476) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 8781397857995132813332) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391789)) (node (node (lf 88521223397525) (lf 1035927976698888236) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973352519) (lf 1103512765085892696) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 8191237158922709663770) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 139646432772107) (lf 2483134469) (lf 2483134469)) (node (lf 15302172804) (lf 1144034160575987764) (lf 15302172804) (lf 15302172804)) (node (lf 14698569923) (lf 999900281473581064) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 7305793449980110340134) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 8412724223781565628506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610379350171) (lf 828753600296828940) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 8781541999571487998020) (lf 3211529) (lf 3211529))) (node (node (lf 1302679) (lf 125351036813352) (lf 1302679) (lf 1302679)) (node (lf 12819308721) (lf 134702523744288) (lf 12819308721) (lf 12819308721)) (node (lf 6913040483) (lf 6125012669280108625942) (lf 6913040483) (lf 6913040483)) (lf 3326271)) (node (node (lf 6375612447) (lf 1026937269984591916) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 5903624711100845686792) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 7674638256163890004000) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3285391))) (node (node (node (lf 73735) (lf 131948911886347) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1080992560946430004) (lf 26940786663433) (lf 26940786663433)) (node (lf 9002984002601856041108) (lf 8191246156226359771144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 7453376411968333201450) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1026906483658686492) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 1103464381204840456) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008927827197329564) (lf 7453376395475658784780) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178773) (lf 8781650092559614853200) (lf 3178773) (lf 3178773))) (node (node (lf 12416360585) (lf 116553870311464) (lf 12416360585) (lf 12416360585)) (node (lf 15235326147) (lf 1103489671985922086) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 8781397859094644441110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667)) (node (node (lf 14966841503) (lf 1080987063388209196) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 7010438362724686807048) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 7969885240535582031904) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 126452897726475) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 1035927976698888244) (lf 2617548835) (lf 2617548835)) (node (lf 53331750412365) (lf 7969714090555602108424) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372022478413690945710) (lf 8191210142822503530532) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269899) (lf 128652189450292) (lf 1269899) (lf 1269899)) (node (lf 3288702989) (lf 9371981917422762115126) (lf 3288702989) (lf 3288702989)) (node (lf 1108004269683425430) (lf 7674512144379207122956) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1941725) (lf 936853188446388286) (lf 1941725) (lf 1941725))) (node (node (lf 5570207763) (lf 8486322014807327686684) (lf 5570207763) (lf 5570207763)) (node (lf 12819259563) (lf 1103473177566429196) (lf 12819259563) (lf 12819259563)) (node (lf 14967070879) (lf 7305631310497920057364) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 14698127515) (lf 123151745187884) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 1103492972534120516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 7969714100451206758426) (lf 131407143526599) (lf 131407143526599)) (lf 3244383))) (node (node (node (lf 1335435) (lf 5100601351) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 1026937269984591924) (lf 55528894275619) (lf 55528894275619)) (node (lf 1080987069898670224) (lf 7453250292487068925960) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16174948529) (lf 7674638259462424887334) (lf 16174948529) (lf 16174948529))) (node (node (lf 385041) (lf 1026937269984591883) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 1117024657037197388) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 8781343810401557757964) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 8191237178713918963774) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 9371927859933582409756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1432213954964602910) (lf 134702523662358) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025179345) (lf 891813891221798932) (lf 123710025179345) (lf 123710025179345)) (lf 3211569)) (node (node (lf 88521223348365) (lf 1144014369366392876) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436383241) (lf 5903588682303826657288) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098570) (lf 8191291202118238208026) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 5100634119) (lf 4630814725) (lf 4630814725)) (node (lf 56628003266595) (lf 1080987063388209204) (lf 56628003266595) (lf 56628003266595)) (node (lf 46734814781461) (lf 7674701293364533772296) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 85767007567900) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 9150621008329054142554) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 7674593209172499939340) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8781587035567761784900) (lf 3178765) (lf 3178765))) (node (node (lf 10134659209) (lf 139646432804904) (lf 10134659209) (lf 10134659209)) (node (lf 104465954111648) (lf 1103503965234642976) (lf 104465954111648) (lf 104465954111648)) (node (lf 7181492323) (lf 7305631311597431685142) (lf 7181492323) (lf 7181492323)) (lf 3260741)) (node (node (lf 4228112407) (lf 1117009263874179116) (lf 4228112407) (lf 4228112407)) (node (lf 1053962173196812426) (lf 7010429355525432049672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177957) (lf 7231979448788838760480) (lf 16175177957) (lf 16175177957)) (lf 3408241))) (node (node (node (lf 1122439) (lf 139646432804875) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1144046255204073524) (lf 1400875) (lf 1400875)) (node (lf 14564352199) (lf 8191291192222633558024) (lf 14564352199) (lf 14564352199)) (node (lf 16712130743) (lf 882806693846089776) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 1116978477548273692) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1103473177297993736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 8191327223218675843084) (lf 69825498701855) (lf 69825498701855)) (lf 3293461)) (node (node (lf 14563942537) (lf 1008922871206674472) (lf 14563942537) (lf 14563942537)) (node (lf 15235375299) (lf 1103503965637296166) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 891813891356016662) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 53328528777233) (lf 1053967664244621356) (lf 53328528777233) (lf 53328528777233)) (node (lf 6375989323) (lf 7969669054559328321544) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 8191327234213792120864) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 85771235459100) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1144014369366392884) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192781) (lf 828752500516749320) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723713584) (lf 7674737337554715590692) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 42334217707533) (lf 139646432870411) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719403) (lf 1117009263874179148) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 7010438364923710062604) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640414) (lf 972885284000301124) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 981870486714155036) (lf 10403094675) (lf 10403094675)) (node (lf 12752142506) (lf 1103490769752735756) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 7305649324896429572116) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 1286173) (lf 131948911951916) (lf 1286173) (lf 1286173)) (node (lf 6912860231) (lf 1103512763743715396) (lf 6912860231) (lf 6912860231)) (node (lf 16175128805) (lf 8191102050933888303130) (lf 16175128805) (lf 16175128805)) (lf 3375457))) (node (node (node (lf 1597603) (lf 125351036780551) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1117009263874179124) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704933395) (lf 7453277314084833198088) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 891813892429758502) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 1035951068658057312) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 8486511196778003169364) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7969930293024530235454) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 1564831) (lf 1103500666028621846) (lf 1564831) (lf 1564831)) (node (lf 123709890961569) (lf 7674728321559367811092) (lf 123709890961569) (lf 123709890961569)) (lf 3473717)) (node (node (lf 990879889489084564) (lf 125351037075500) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477229061658411016) (lf 828739306377019400) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 13355938164155175485482) (lf 828753601639006240) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391851))) (node (node (node (lf 13221568645) (lf 116553870049291) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 1053967664244621364) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 7453367386077380771848) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 8781541983078813581350) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 1053928081825529884) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 9150612004428334268512) (lf 1499315) (lf 1499315)) (node (lf 999920078253801626) (lf 7305703363693911605260) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 8191264204709729747014) (lf 3293453) (lf 3293453))) (node (node (lf 12416458903) (lf 119852807651368) (lf 12416458903) (lf 12416458903)) (node (lf 12349472928) (lf 134702523777060) (lf 12349472928) (lf 12349472928)) (node (lf 15369789635) (lf 7010501420816051503126) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 10805829783) (lf 1035947767908483116) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 7969660047360073564168) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 8191210140623480274976) (lf 69826572574827) (lf 69826572574827)) (lf 3539313))) (node (node (node (lf 1122313) (lf 116557292929076) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 8265096208204882935862) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577667271) (lf 5534689831825006821388) (lf 16577667271) (lf 16577667271)) (node (lf 2023655) (lf 7305793455477668479024) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 954848888547082268) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 1103489669972656136) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357382577569822) (lf 6125012668180596998164) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277079)) (node (node (lf 972865490509791368) (lf 1026943867054456872) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5704884293) (lf 1103489672657010736) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 7674728322658879438870) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 1297089471455674384) (lf 1117019159478976556) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 7449862223) (lf 6051225685288554807304) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 7674593222366639472676) (lf 132507192090799) (lf 132507192090799)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1008892087498440732) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 125351037075508) (lf 12013854883) (lf 12013854883)) (node (lf 7583965201) (lf 6494001586253917896712) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107217) (lf 7969930278730879074340) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81000834017446539126980612) (lf 1116992772206690358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1144034160575987788) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 6125012663782550487052) (lf 15101272277) (lf 15101272277)) (node (lf 140204243271902) (lf 936857586492899398) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013756563) (lf 1144000075715411996) (lf 12013756563) (lf 12013756563)) (node (lf 104465551409306) (lf 1103478675661520916) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287299617) (lf 7010510426915794632724) (lf 53332287299617) (lf 53332287299617)) (lf 3195179)) (node (node (lf 18143888187405) (lf 954863182198259756) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 1103500669518282826) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 8781442897289941483546) (lf 136355549855972) (lf 136355549855972)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 128652189450280) (lf 1409359877) (lf 1409359877)) (node (lf 15302172834) (lf 1035947767908483124) (lf 15302172834) (lf 15302172834)) (node (lf 14295916691) (lf 882806691161735176) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 999900283486847014) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 1053967664244621323) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 9150611997831264501844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224209946) (lf 7453223273088327909388) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3514795) (lf 7453376426261984362564) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 5100634152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325151) (lf 1103500666297057306) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764448) (lf 8191246162823429537812) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871)) (node (node (lf 1302559) (lf 136347495530540) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 7674476113383164837896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 7305676353091263610912) (lf 131407411765419) (lf 131407411765419)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 125351036813323) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652230) (lf 1053968763756265524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307415701) (lf 8781532959386884407304) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 7305703380186586021930) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 85767007600668) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 9372063005305799114848) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 936849886958714892) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 8191327255104513048646) (lf 3244303) (lf 3244303))) (node (node (lf 14564139159) (lf 131948911951912) (lf 14564139159) (lf 14564139159)) (node (lf 5033746499) (lf 1103496268921569316) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 12819095707) (lf 1144034160575987756) (lf 12819095707) (lf 12819095707)) (node (lf 1495237412451287052) (lf 6051207670890045292552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574799) (lf 8191237162221244547104) (lf 69826572574799) (lf 69826572574799)) (lf 3506547))) (node (node (node (lf 9731907717) (lf 119852807651339) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 9150566945342316298294) (lf 26941055131685) (lf 26941055131685)) (node (lf 14161600663) (lf 6124985642184786214924) (lf 14161600663) (lf 14161600663)) (node (lf 206716307161176) (lf 7453376415266868084784) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879587985) (lf 1035913683047710748) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 1103500665089097736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 7305604288900155785236) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 972878685320413320) (lf 1144039658134208552) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55531042021381) (lf 134702926594110) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007367) (lf 7969930271034297679894) (lf 15504007367) (lf 15504007367)) (lf 3490133)) (node (node (lf 15100813471) (lf 1144042956669141036) (lf 15100813471) (lf 15100813471)) (node (lf 16040730831) (lf 8191047997842755108872) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485287) (lf 7453277329477995986980) (lf 140203773485287) (lf 140203773485287)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 100064618266635) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 981884780365135924) (lf 1319057) (lf 1319057)) (node (lf 16040714439) (lf 7231844327605877866504) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 7305766427282834440228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 352267) (lf 126450682724363) (lf 352267) (lf 352267)) (node (lf 3020251149) (lf 9150611981338590085174) (lf 3020251149) (lf 3020251149)) (node (lf 1108007568621060294) (lf 7231790286609372577804) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531563521802424) (lf 7969930285327948841008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 819740899189112860) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1103466580496564236) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 828750302298767380) (lf 140202833862815) (lf 140202833862815)) (lf 3244321)) (node (node (lf 10404368998033136959498) (lf 5100699692) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 116561454579844) (lf 134705074077790) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577781959) (lf 7231844337501482516506) (lf 16577781959) (lf 16577781959)) (lf 3490139))) (node (node (node (lf 1335431) (lf 3489988615) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 139646433067060) (lf 1351717) (lf 1351717)) (node (lf 123159329751184) (lf 7969741112153366380552) (lf 123159329751184) (lf 123159329751184)) (node (lf 16175177937) (lf 828759099599880230) (lf 16175177937) (lf 16175177937))) (node (node (lf 85771370446980) (lf 136348502523980) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449600047) (lf 1117018059967332428) (lf 7449600047) (lf 7449600047)) (node (lf 2040025) (lf 7453178237092054122508) (lf 2040025) (lf 2040025)) (node (lf 3162371) (lf 999913478834339920) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 9371900838335818137628) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216672815) (lf 1103500665894404116) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212121) (lf 7231916391796985692180) (lf 123710025212121) (lf 123710025212121)) (lf 3440941)) (node (node (lf 88521223397517) (lf 1053942375476805676) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436399625) (lf 1103512765488545886) (lf 5436399625) (lf 5436399625)) (node (lf 61030076801099) (lf 7969885237237047148570) (lf 61030076801099) (lf 61030076801099)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 3490021387) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1026943867054456884) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 1071957875511640072) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7674728331454972461094) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 1117021358502264839) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 9150593986731289870426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510733373595) (lf 7231871351402665394188) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7674755369545411149892) (lf 3227913) (lf 3227913))) (node (node (lf 1499287) (lf 128649974349864) (lf 1499287) (lf 1499287)) (node (lf 12819308705) (lf 1103489671583268896) (lf 12819308705) (lf 12819308705)) (node (lf 7181475939) (lf 6051252714582900473878) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 2080595991) (lf 1035944469373550636) (lf 2080595991) (lf 2080595991)) (node (lf 981897982089117834) (lf 6124985639985762959368) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071985919098699946) (lf 882806692772347936) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3309935))) (node (node (node (lf 188423) (lf 136348502523948) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 1117021358502264884) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 8781541966586139164680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7969885246033140170794) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 1035913683047645212) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1103466580228128776) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7674737324360576057356) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 14563844233) (lf 119852807847976) (lf 14563844233) (lf 14563844233)) (node (lf 13624729795) (lf 1103490771497566246) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 7305703369191469744150) (lf 195719848296484) (lf 195719848296484)) (lf 3375437)) (node (node (lf 8191210140627843104918) (lf 1117015860944044076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6376005711) (lf 7231799291609604079624) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324271) (lf 8191246169420499304480) (lf 69826438324271) (lf 69826438324271)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 85764591550475) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1053942375476805684) (lf 2885984291) (lf 2885984291)) (node (lf 6510223439) (lf 8191075019440519381000) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 7305793448880598712356) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 131948911951883) (lf 1400971) (lf 1400971)) (node (lf 3020201997) (lf 9371999931821271629878) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568620961942) (lf 7969660049559096819724) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16376496348) (lf 891820490707484740) (lf 16376496348) (lf 16376496348))) (node (node (lf 1812127763) (lf 8855256896282189807644) (lf 1812127763) (lf 1812127763)) (node (lf 12819259547) (lf 1103478675124649996) (lf 12819259547) (lf 12819259547)) (node (lf 17114587343) (lf 7674566191972782178324) (lf 17114587343) (lf 17114587343)) (lf 3211559)) (node (node (lf 14698143899) (lf 125351036878892) (lf 14698143899) (lf 14698143899)) (node (lf 125358554259588) (lf 1103496271069052996) (lf 125358554259588) (lf 125358554259588)) (node (lf 135805726941383) (lf 8191075029336124031002) (lf 135805726941383) (lf 135805726941383)) (lf 3277151))) (node (node (node (lf 1597579) (lf 116557292929064) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 1035944469373550644) (lf 29140078370853) (lf 29140078370853)) (node (lf 131956429430928) (lf 828759097586614280) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 7969786164642314584102) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 647185) (lf 1117009264881107028) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1144050653250650188) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 828750301761896460) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 7674737351848366751806) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645083369476) (lf 8486511165991677591580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11732696719070564040734) (lf 1103489670912180246) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025179297) (lf 936849887495585812) (lf 123710025179297) (lf 123710025179297)) (lf 3244337)) (node (node (lf 121506840682637) (lf 116553870311468) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973254153) (lf 6051162634893771505672) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 7305649331493499338784) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424615))) (node (node (node (lf 9463472261) (lf 5100634123) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1117015860944044084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 7969849198544423469064) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 981870486713860124) (lf 1695879) (lf 1695879)) (node (lf 131953275027600) (lf 9150639022727563657306) (lf 131953275027600) (lf 131953275027600)) (node (lf 120410684874907) (lf 7969741114352389636108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8191327254005001420868) (lf 3195149) (lf 3195149))) (node (node (lf 12416376981) (lf 100059182432296) (lf 12416376981) (lf 12416376981)) (node (lf 12752191664) (lf 1103512761327796256) (lf 12752191664) (lf 12752191664)) (node (lf 7181459491) (lf 8781370837496880168982) (lf 7181459491) (lf 7181459491)) (lf 3293509)) (node (node (lf 6375596055) (lf 1144030862041055276) (lf 6375596055) (lf 6375596055)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 7305766425083811184672) (lf 131957302051044) (lf 131957302051044)) (lf 3441009))) (node (node (node (lf 1237127) (lf 100059182432267) (lf 1237127) (lf 1237127)) (node (lf 58826892337187) (lf 1144050653250650164) (lf 58826892337187) (lf 58826892337187)) (node (lf 14967054535) (lf 8781587002582412951560) (lf 14967054535) (lf 14967054535)) (node (lf 17114783975) (lf 891813893100847152) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 1144000075715149852) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1103478674856214536) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 8781623033578455236620) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 14564139169) (lf 1026937269984591912) (lf 14564139169) (lf 14564139169)) (node (lf 8338874188302428700867) (lf 1103512761730449446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 936849887629803542) (lf 15906676901) (lf 15906676901)) (lf 3490125)) (node (node (lf 1297054836638056464) (lf 1117018059967332396) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 8781623044573571514400) (lf 132507192090855) (lf 132507192090855)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 85771235524636) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 116553870311476) (lf 12013838499) (lf 12013838499)) (node (lf 53331750395921) (lf 7305649318299359805448) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792661942320) (lf 7969885242734605287460) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 42334217805837) (lf 981884780365135883) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1144030862041055308) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7305586270103599759372) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 999906881764573252) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1008892084881031196) (lf 12013707411) (lf 12013707411)) (node (lf 12752142490) (lf 1103496267310956556) (lf 12752142490) (lf 12752142490)) (node (lf 53332690018385) (lf 7674584206371291693076) (lf 53332690018385) (lf 53332690018385)) (lf 3326247)) (node (node (lf 18143888236565) (lf 136347495333932) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 1103496271203270726) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711999717) (lf 8781397861293667696666) (lf 16711999717) (lf 16711999717)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 125351036780555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 1144030862041055284) (lf 55528894275589) (lf 55528894275589)) (node (lf 1745107) (lf 7674638242969750470664) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1080987064931844192) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 8634085149367948017748) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 7969714092754625363980) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 8191291221909447508030) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 9372062967922403770396) (lf 14295408773) (lf 14295408773)) (node (lf 2089151) (lf 1103469879971020826) (lf 2089151) (lf 2089151)) (node (lf 123709890896033) (lf 8191237155624174780436) (lf 123709890896033) (lf 123709890896033)) (lf 3506485)) (node (node (lf 990879889489084556) (lf 126450682921004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 7231871362397781671968) (lf 131407546245347) (lf 131407546245347)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 119855827861548) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 1080989262411497524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522401300) (lf 7674728314962298044424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007269) (lf 7969930279830390702118) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 1144000075715117084) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 9371972933313251541088) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 882806691430170636) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 8781560015069509140550) (lf 3326221) (lf 3326221))) (node (node (lf 14563942551) (lf 123151745187880) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 1103486373316771876) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 7305649325995941199894) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 12819112095) (lf 1053962166686400556) (lf 12819112095) (lf 12819112095)) (node (lf 44535388872717) (lf 8191020976244990836744) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 7305793446681575456800) (lf 62129856929871) (lf 62129856929871)) (lf 3359091))) (node (node (node (lf 2751537157) (lf 116553870114827) (lf 2751537157) (lf 2751537157)) (node (lf 15772016811) (lf 9150539923744552026166) (lf 15772016811) (lf 15772016811)) (node (lf 14564253847) (lf 5682263784414951669772) (lf 14564253847) (lf 14564253847)) (node (lf 16577781943) (lf 7674728336952530599984) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 981870486713958428) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 1103490769484300296) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321435) (lf 6493947549655459119124) (lf 15101321435) (lf 15101321435)) (lf 3293463)) (node (node (lf 972878685320429716) (lf 1117015860944044072) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 6778626117) (lf 1103500667773452336) (lf 6778626117) (lf 6778626117)) (node (lf 61029808136231) (lf 7674737329858134196246) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 1297089471455658000) (lf 1144040757645852716) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14027448523) (lf 7231817306008113594376) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735783) (lf 7969741127546529169444) (lf 140203907735783) (lf 140203907735783)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1026906483658555403) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 126450682921012) (lf 15235080355) (lf 15235080355)) (node (lf 101553901350691461298487312) (lf 828753600028393480) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192107185) (lf 8191291207615796346916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000834017453136196747268) (lf 1144014369366392843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 1026943867054456908) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 6272586616372495335436) (lf 16711885013) (lf 16711885013)) (node (lf 140204243271870) (lf 972886383511928902) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 434221) (lf 134702523645972) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 7231871355800711905300) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244331)) (node (node (lf 2214830101) (lf 981884780365135916) (lf 2214830101) (lf 2214830101)) (node (lf 5436399685) (lf 1103500669920936016) (lf 5436399685) (lf 5436399685)) (node (lf 16644882660) (lf 891813891624452122) (lf 16644882660) (lf 16644882660)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 136348502523944) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 1053962166686400564) (lf 125355399856260) (lf 125355399856260)) (node (lf 1794259) (lf 891813890416492552) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1080989262411497483) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 9150621005030519259220) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 7674584201973245181964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 1252017190627065862) (lf 116553870049320) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17114325167) (lf 1103472079396962336) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714698912) (lf 7969930269934786052116) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244351)) (node (node (lf 2214846491) (lf 139646433067052) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 8781280757807751200776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 828759099197227040) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 126450682658827) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080990361923141684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330671253) (lf 7453376393276635529224) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 882806693443436586) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 954848888547016732) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 9371981942711529554020) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 7969849200743446724620) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 8781650087062056714310) (lf 3260687) (lf 3260687))) (node (node (lf 10805747849) (lf 136347495333928) (lf 10805747849) (lf 10805747849)) (node (lf 13356277955) (lf 1103500666968145956) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7010510428015306260502) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 14966579355) (lf 1026943867054456876) (lf 14966579355) (lf 14966579355)) (node (lf 1495239061920055308) (lf 6124994647185017716744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574767) (lf 8781532972581023940640) (lf 69826572574767) (lf 69826572574767)) (lf 3252619))) (node (node (node (lf 79174032212100) (lf 123154362794036) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288703019) (lf 9371927874227233570870) (lf 3288703019) (lf 3288703019)) (node (lf 16577716423) (lf 6272559594774731063308) (lf 16577716423) (lf 16577716423)) (node (lf 25233924214) (lf 7674737344151785357360) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027071633) (lf 1053928081825628188) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 1103503963624030216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 7453178241490100633620) (lf 15101321423) (lf 15101321423)) (lf 3277083)) (node (node (lf 1269787) (lf 1117019159478976552) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 134703329247300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007335) (lf 8781587010278994346006) (lf 15504007335) (lf 15504007335)) (lf 3359067)) (node (node (lf 1319069) (lf 1117024657037197356) (lf 1319069) (lf 1319069)) (node (lf 13893198023) (lf 8781343808202534502408) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 7674638258362913259556) (lf 131407411994831) (lf 131407411994831)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 9060319243) (lf 286725) (lf 286725)) (node (lf 1843361) (lf 1008906378532012084) (lf 1843361) (lf 1843361)) (node (lf 16040845519) (lf 7305631303900850290696) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 7674701308757696561188) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 614411) (lf 128651921014836) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 9371972910223507357750) (lf 3288703013) (lf 3288703013)) (node (lf 999917878626533526) (lf 7305577262904345001996) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007277) (lf 882809992917844030) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 8043600157037493141532) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1103469879031496716) (lf 16711622839) (lf 16711622839)) (node (lf 14967070927) (lf 7010483405318030360596) (lf 14967070927) (lf 14967070927)) (lf 3277089)) (node (node (lf 10671595675) (lf 116553870114860) (lf 10671595675) (lf 10671595675)) (node (lf 125357547602052) (lf 134706147819630) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 7305631313796454940698) (lf 16577781927) (lf 16577781927)) (lf 3162463))) (node (node (node (lf 1597575) (lf 3489988619) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 981901273039798324) (lf 29139809902627) (lf 29139809902627)) (node (lf 131955422773392) (lf 8781397851398063046664) (lf 131955422773392) (lf 131955422773392)) (node (lf 16175177905) (lf 7231916401692590342182) (lf 16175177905) (lf 16175177905))) (node (node (lf 139275) (lf 1008922873824018516) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 1144039658134208588) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 7674539165976971395084) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 8486484144393913319452) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823216672799) (lf 1103472078725873686) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025212113) (lf 7305703368091958116372) (lf 123710025212113) (lf 123710025212113)) (lf 3522861)) (node (node (lf 121506840682651) (lf 1080963973643681836) (lf 121506840682651) (lf 121506840682651)) (node (lf 5973270537) (lf 5460866824533992112136) (lf 5973270537) (lf 5973270537)) (node (lf 61030076604459) (lf 8191246166121964421146) (lf 61030076604459) (lf 61030076604459)) (lf 3506533))) (node (node (node (lf 2483200005) (lf 9328558124) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546787) (lf 1035951066443415604) (lf 30239321546787) (lf 30239321546787)) (node (lf 1744981) (lf 7231979435594699227144) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7969876236634862157862) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 85764860084252) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795094032) (lf 9371954915616207143002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245066955) (lf 7305658327697637818380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 7969930296323065118788) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 131948911886376) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819243169) (lf 1103496268653133856) (lf 12819243169) (lf 12819243169)) (node (lf 6778806339) (lf 6125039690877872898070) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 4228112411) (lf 1053958868151468076) (lf 4228112411) (lf 4228112411)) (node (lf 1053955576127045770) (lf 6493920521460625080328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177963) (lf 891813892027105312) (lf 16175177963) (lf 16175177963)) (lf 3342703))) (node (node (node (lf 319495) (lf 136347495268363) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 1144042956669141044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9003002018649834291348) (lf 7674755336560062316552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 8781541985277836836906) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 1053928081825562652) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1103469878763061256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 7969885229540465754124) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 14564139157) (lf 125351037075496) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 1103496269055787046) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 7674638250666331865110) (lf 15369789637) (lf 15369789637)) (lf 3391821)) (node (node (lf 1318945) (lf 1144037459110920236) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 8781541979780278698016) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 85764859985927) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1080963973643681844) (lf 2886000675) (lf 2886000675)) (node (lf 6510223437) (lf 8781370829800298774536) (lf 6510223437) (lf 6510223437)) (node (lf 62129856716849) (lf 8191237164420267802660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 136348502523956) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 9372062982216054931510) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1108007568218308758) (lf 8191020978444014092300) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089087) (lf 909834889216999492) (lf 2089087) (lf 2089087))) (node (node (lf 5570224147) (lf 9150404801462079504412) (lf 5570224147) (lf 5570224147)) (node (lf 12819194011) (lf 134702523580428) (lf 12819194011) (lf 12819194011)) (node (lf 17114587295) (lf 7969714097152671875092) (lf 17114587295) (lf 17114587295)) (lf 3227943)) (node (node (lf 14698111123) (lf 126450682724396) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1103500669115629636) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7969732114849716273178) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1335443) (lf 116553870016523) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1053958868151468084) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 1026940568519524363) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 9150566961834990714964) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 7969885257028256448574) (lf 3285391) (lf 3285391))) (node (node (lf 14295408787) (lf 9150593952646429409308) (lf 14295408787) (lf 14295408787)) (node (lf 1564855) (lf 1103490770423824406) (lf 1564855) (lf 1564855)) (node (lf 123710025113761) (lf 7674701299961603538964) (lf 123710025113761) (lf 123710025113761)) (lf 3309873)) (node (node (lf 121506572181645) (lf 119852807847980) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973352457) (lf 6124949611188743929864) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545428901930) (lf 7674584212968361459744) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 116553870049287) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1144037459110920244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522516036) (lf 8191210127429340741640) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1008892084880736284) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 7453250294686092181516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 8781623064364780814404) (lf 3244301) (lf 3244301))) (node (node (lf 14563860629) (lf 5100699688) (lf 14563860629) (lf 14563860629)) (node (lf 12752191648) (lf 1103473179177041956) (lf 12752191648) (lf 12752191648)) (node (lf 15504023779) (lf 6125057705276382412822) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 6375858207) (lf 1008926169741606956) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 7305577260705321746440) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 7674701306558673305632) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 1368199) (lf 5100699659) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 1116992771199696950) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16577716441) (lf 8191327221019652587528) (lf 16577716441) (lf 16577716441)) (node (lf 2089207) (lf 936849889374634032) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 819740897712701468) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 134702523547656) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 6051207677487115059220) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211543)) (node (node (lf 14564139145) (lf 1117009263874179112) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 134702523875376) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674701301061115166742) (lf 15369543845) (lf 15369543845)) (lf 3178833)) (node (node (lf 10625756950164884652048) (lf 1144039658134208556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989319) (lf 8781325793804024987656) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 828753601907441700) (lf 140203907735787) (lf 140203907735787)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713761803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 119852807847988) (lf 15235063971) (lf 15235063971)) (node (lf 7584096337) (lf 7453223270889304653832) (lf 7584096337) (lf 7584096337)) (node (lf 202317723467824) (lf 8191246171619522560036) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 80999653353768227677749252) (lf 1008906381149601846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026940568519524428) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 7674521151578461880332) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563509310) (lf 1071964475802632260) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 1035913683047907356) (lf 14161191059) (lf 14161191059)) (node (lf 12752076954) (lf 1103500665357533196) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018337) (lf 7969732111551181389844) (lf 53332690018337) (lf 53332690018337)) (lf 3457321)) (node (node (lf 18143888236557) (lf 139646432870444) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 1103500669249847366) (lf 15503777987) (lf 15503777987)) (node (lf 16712081639) (lf 7305703371390492999706) (lf 16712081639) (lf 16712081639)) (lf 3440993))) (node (node (node (lf 1089541) (lf 126452897726504) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1008926169741606964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698586323) (lf 7969786148149640167432) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 936849888703545382) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 1117015861950873696) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 6272631652368769122316) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3449251) (lf 8191327250706466537534) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 3490021416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114325175) (lf 1103475377529241626) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 7674737328758622568468) (lf 123709622460577) (lf 123709622460577)) (lf 3359031)) (node (node (lf 990878240020267148) (lf 128649974612012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174317131) (lf 7305541231908302716936) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307900137643) (lf 7305658338692754096160) (lf 130307900137643) (lf 130307900137643)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 119852807585803) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1117018059967332404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530437) (lf 7969876220142187741192) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 8191327237512327004198) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 85765396987932) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 9371981940512506298464) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 891813890684928012) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 7969930297422576746566) (lf 3162383) (lf 3162383))) (node (node (lf 12416376969) (lf 125351036878888) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 1103489671851704356) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 7674584207470803320854) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 14966595743) (lf 1080983764853276716) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920104516) (lf 8781316786604770230280) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929839) (lf 7674728328156437577760) (lf 62129856929839) (lf 62129856929839)) (lf 3391859))) (node (node (node (lf 2751602697) (lf 116557561364532) (lf 2751602697) (lf 2751602697)) (node (lf 15771984035) (lf 9371900852629469298742) (lf 15771984035) (lf 15771984035)) (node (lf 16577667223) (lf 5903624713299868942348) (lf 16577667223) (lf 16577667223)) (node (lf 2023607) (lf 7969876242132420296752) (lf 2023607) (lf 2023607))) (node (node (lf 11879456905) (lf 1008892084880834588) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1103492968507588616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 828747003763834900) (lf 123710025195727) (lf 123710025195727)) (lf 3326231)) (node (node (lf 972878684649324680) (lf 1035953265466703912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6778691653) (lf 1103503966308384816) (lf 6778691653) (lf 6778691653)) (node (lf 13208400242012121219110) (lf 7969885235038023893014) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424597)) (node (node (lf 10805829789) (lf 1080992560946429996) (lf 10805829789) (lf 10805829789)) (node (lf 14027448519) (lf 7305604282303086018568) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735759) (lf 828759099465662500) (lf 140203907735759) (lf 140203907735759)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 128649974612020) (lf 12013887651) (lf 12013887651)) (node (lf 132506252353743) (lf 7231871349203642138632) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 8191327236412815376420) (lf 16175194321) (lf 16175194321))) (node (node (lf 702640716170477700) (lf 116557292929100) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 1117015860944044108) (lf 7449468971) (lf 7449468971)) (node (lf 1777877) (lf 828747003226963980) (lf 1777877) (lf 1777877)) (node (lf 140204243140798) (lf 999907981276201030) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7748434236364146507923) (lf 8486457122796149047324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434205) (lf 1103489670777962516) (lf 434205) (lf 434205)) (node (lf 1585320401457315872) (lf 7305658332095684329492) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309867)) (node (node (lf 2214830093) (lf 1008906378532012076) (lf 2214830093) (lf 2214830093)) (node (lf 5973270597) (lf 1103503968455868496) (lf 5973270597) (lf 5973270597)) (node (lf 16644964582) (lf 936849887898239002) (lf 16644964582) (lf 16644964582)) (lf 3375461))) (node (node (node (lf 4630585349) (lf 136347495235595) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 1080983764853276724) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 936849886690279432) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 7969849215037097885734) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 1117018060974129252) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 9150639019429028773972) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765570287405265141786) (lf 8191093036038052151308) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707))) (node (node (lf 1252030385236402182) (lf 119852807585832) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 17114325151) (lf 1103473178908606496) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976446263456) (lf 8191327227616722354196) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277119)) (node (node (lf 2214846487) (lf 981901273039798316) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 5534689829625983565832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 7231916398394055458848) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 128649974349831) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 1117019159478976564) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834406084) (lf 7674737322161552801800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 891813892698193962) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 981870486713892892) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 9372063008604333998182) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 7305793435686459179020) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 8191291228506517274698) (lf 3293455) (lf 3293455))) (node (node (lf 12416458901) (lf 139646432870440) (lf 12416458901) (lf 12416458901)) (node (lf 13624713411) (lf 1103512761596231716) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 7305658333195195957270) (lf 195719848542276) (lf 195719848542276)) (lf 3195211)) (node (node (lf 12819095703) (lf 1035951066443415596) (lf 12819095703) (lf 12819095703)) (node (lf 1695823) (lf 6493929528659879837704) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 7453376406470775062560) (lf 69826438324327) (lf 69826438324327)) (lf 3375481))) (node (node (node (lf 1138699) (lf 123151745187851) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8412724203990356328502) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966907031) (lf 6493920523659648335884) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161176) (lf 7969885249331675054128) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 1080949679992504348) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 1103512759717183496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 7674539170375017906196) (lf 17114603743) (lf 17114603743)) (lf 3326235)) (node (node (lf 10404098780955983101962) (lf 1117021358502264872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182403) (lf 134703463465030) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577847527) (lf 6051252716781923729434) (lf 16577847527) (lf 16577847527)) (lf 3391835)) (node (node (lf 15100813469) (lf 1144050653250650156) (lf 15100813469) (lf 15100813469)) (node (lf 14966972619) (lf 6125039683181291503624) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 7969786163542802956324) (lf 131407411994799) (lf 131407411994799)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 123154362793995) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 1026920777309929524) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 7674566185375712411656) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 7969849213937586257956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155211) (lf 128649974415371) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 9150620988537844842550) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621060246) (lf 7453151215494289850380) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007261) (lf 891817192172601406) (lf 2007261) (lf 2007261))) (node (node (lf 3422724115) (lf 8264961085922410414108) (lf 3422724115) (lf 3422724115)) (node (lf 2039993) (lf 1103472078054785036) (lf 2039993) (lf 2039993)) (node (lf 17114587355) (lf 7231844334202947633172) (lf 17114587355) (lf 17114587355)) (lf 3195173)) (node (node (lf 10537361555) (lf 119852807651372) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276495052932) (lf 1103490773510832196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7674566195271317061658) (lf 15503777959) (lf 15503777959)) (lf 3211615))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 1204363) (lf 1204363)) (node (lf 55528088969251) (lf 1008922871206674484) (lf 55528088969251) (lf 55528088969251)) (node (lf 1080987069898670224) (lf 7305676339897124077576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 7305703377987562766374) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 1026937272333533268) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1117021358502264908) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 7969687071156861091852) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 7674728344649111994430) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 9150566931048665137180) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1432179319744348190) (lf 1103478675795738646) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025212065) (lf 882806691967041556) (lf 123710025212065) (lf 123710025212065)) (lf 3178801)) (node (node (lf 121506572230797) (lf 1116992771199516716) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973352517) (lf 5682227753418909384712) (lf 5973352517) (lf 5973352517)) (node (lf 58830516477995) (lf 8191264180520473935898) (lf 58830516477995) (lf 58830516477995)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 100059182366731) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 1053965465221333044) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972369429) (lf 7305766411889671651336) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 8191237165519779430438) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 16174686383) (lf 8486529214475047567450) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 7453232280287582666764) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8191291225207982391364) (lf 3293449) (lf 3293449))) (node (node (lf 10805764245) (lf 136347495268392) (lf 10805764245) (lf 10805764245)) (node (lf 12416589985) (lf 1103500666699710496) (lf 12416589985) (lf 12416589985)) (node (lf 6778806307) (lf 7010483406417541988374) (lf 6778806307) (lf 6778806307)) (lf 3178821)) (node (node (lf 6375596059) (lf 1080980466318344236) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212746) (lf 828743704423596040) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726117) (lf 936849888300892192) (lf 15906726117) (lf 15906726117)) (lf 3375473))) (node (node (node (lf 581639) (lf 136348770959404) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 1117024657037197364) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14967054547) (lf 7969930263337716285448) (lf 14967054547) (lf 14967054547)) (node (lf 2040055) (lf 7674755355251759988778) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 1080949679992438812) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 1103472077786349576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 7969930265536739541004) (lf 69825498701903) (lf 69825498701903)) (lf 3277077)) (node (node (lf 12416458889) (lf 136347495530536) (lf 12416458889) (lf 12416458889)) (node (lf 14161633475) (lf 1103500667102363686) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 882806692101259286) (lf 15369789605) (lf 15369789605)) (lf 3440973)) (node (node (lf 53328528793629) (lf 1035953265466703916) (lf 53328528793629) (lf 53328528793629)) (node (lf 5302214727) (lf 7674521149379438624776) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332567638062) (lf 8781587015776552484896) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 85764859985931) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1116992771199516724) (lf 11208532131) (lf 11208532131)) (node (lf 7583965261) (lf 6125057697579801018376) (lf 7583965261) (lf 7583965261)) (node (lf 202317723713616) (lf 7453376408669798318116) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155085) (lf 136347495333899) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1008922871206674508) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 936856486981271620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 954848888547278876) (lf 10134659219) (lf 10134659219)) (node (lf 12013887643) (lf 1103489670241091596) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 7010501419716539875348) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 128649974415404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6912794691) (lf 1103503967650562116) (lf 6912794691) (lf 6912794691)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 1597587) (lf 123154362794024) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1080980466318344244) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 7305703361494888349704) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 385031) (lf 1026943869403299936) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 52232909905995) (lf 7305631306099873546252) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293443) (lf 8191246185913173721150) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 9371981903129110954012) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564847) (lf 1103496267982045206) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 7305793440084505690132) (lf 123709890961617) (lf 123709890961617)) (lf 3391797)) (node (node (lf 720662262378037388) (lf 123151745384492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477229061658427460) (lf 6493884492663606050824) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630361895557480490) (lf 7969732118148251156512) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 116557292929068) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1035953265466703924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522515988) (lf 7305793433487435923464) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1108019663920054450) (lf 8191246172719034187814) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 1026906483658653724) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 8486529217773582450784) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 828759097855049740) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 7674755370644922777670) (lf 3260685) (lf 3260685))) (node (node (lf 10805764233) (lf 116553870114856) (lf 10805764233) (lf 10805764233)) (node (lf 12752126112) (lf 1103478676735262756) (lf 12752126112) (lf 12752126112)) (node (lf 15772459235) (lf 6493992586751244533782) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 10805829787) (lf 1026940568519524396) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921869) (lf 7674512142180183867400) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 7969849211738563002400) (lf 62129856929895) (lf 62129856929895)) (lf 3482023))) (node (node (node (lf 1630343) (lf 9328754740) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1144014369366573110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14967054487) (lf 8781623031379431981064) (lf 14967054487) (lf 14967054487)) (node (lf 17114783927) (lf 972878686393663536) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456909) (lf 85767007666204) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1103486371437723656) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357932668928030) (lf 7231799298206673846292) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227927)) (node (node (lf 828750302433935496) (lf 1117012562409111592) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5704818755) (lf 1103486374122078256) (lf 5704818755) (lf 5704818755)) (node (lf 9003074083391570215076) (lf 7305793441184017317910) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673)) (node (node (lf 1297089471455674396) (lf 1053968763756265516) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 7305658340891777351716) (lf 132507192090831) (lf 132507192090831)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 123151745384500) (lf 11476983971) (lf 11476983971)) (node (lf 6510223377) (lf 7969732104954111623176) (lf 6510223377) (lf 6510223377)) (node (lf 16175194349) (lf 8781541981979301953572) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 1053942375476805643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1117012562409111628) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 8781325796003048243212) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 909835988728627270) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 1116978477548535836) (lf 10403111059) (lf 10403111059)) (node (lf 11946770586) (lf 1103472078591655956) (lf 11946770586) (lf 11946770586)) (node (lf 53332689952801) (lf 828753600833699860) (lf 53332689952801) (lf 53332689952801)) (lf 3162411)) (node (node (lf 15944730714125) (lf 100060658843692) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 1103503967784779846) (lf 15503843527) (lf 15503843527)) (node (lf 16712081637) (lf 8191147086930162090010) (lf 16712081637) (lf 16712081637)) (lf 3473761))) (node (node (node (lf 872488965) (lf 126453166161960) (lf 872488965) (lf 872488965)) (node (lf 11074289796) (lf 1026940568519524404) (lf 11074289796) (lf 11074289796)) (node (lf 14295916739) (lf 855785093397463048) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 972878685722574886) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 1144037459715145824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 9371954912317672259668) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 7231862344203410636812) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3482023) (lf 8781650082664010203198) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 100059182366760) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 1103492969715548186) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 7969885233938512265236) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567)) (node (node (lf 990879889489035404) (lf 131948912148524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979623499) (lf 7453115184498247565320) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027)) (lf 3506539))) (node (node (node (lf 13221601413) (lf 123151745122315) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 1144039658134208564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510599237829) (lf 8191237149027105013768) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 8781623047872106397734) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 819740897712635932) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 9150666047623862812768) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 909828289194442764) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8191291226307494019142) (lf 3211535) (lf 3211535))) (node (node (lf 14563860617) (lf 128649974415400) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 1103490771363348516) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 8781388851895389683734) (lf 15504007363) (lf 15504007363)) (lf 3408201)) (node (node (lf 10671579287) (lf 1117012562409111596) (lf 10671579287) (lf 10671579287)) (node (lf 1495239061920104460) (lf 5903633718300100444168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 7969876233336327274528) (lf 69826572574823) (lf 69826572574823)) (lf 3424627))) (node (node (node (lf 9740061023700435124228) (lf 119855827861556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 8265123229802647207990) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14967005383) (lf 6051198665889813790732) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 8191237171017337569328) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 1026906483658752028) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1103496267042521096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 7231817312605183361044) (lf 140202833862875) (lf 140202833862875)) (lf 3195163)) (node (node (lf 972878685320429704) (lf 1117018059967332392) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 55531042086981) (lf 1103512762401538096) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 8191246163922941165590) (lf 16040911075) (lf 16040911075)) (lf 3473749)) (node (node (lf 1319071) (lf 1117021358502264876) (lf 1319071) (lf 1319071)) (node (lf 14966989007) (lf 7969687068957837836296) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735727) (lf 7305703376888051138596) (lf 140203907735727) (lf 140203907735727)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 2953117703) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 131948912148532) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 7305658325498614562824) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 8781623046772594769956) (lf 16175194289) (lf 16175194289))) (node (node (lf 79174300680324) (lf 125353386082380) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228243495) (lf 1144037459110920268) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 7231817308207136849932) (lf 16711950553) (lf 16711950553)) (node (lf 140203706269886) (lf 1071965575314260038) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1220629) (lf 8855392004271011168284) (lf 1220629) (lf 1220629)) (node (lf 368669) (lf 1103490770289606676) (lf 368669) (lf 368669)) (node (lf 1585320401457250336) (lf 7674593213570546450452) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375405)) (node (node (lf 1946329101) (lf 1026920777309929516) (lf 1946329101) (lf 1946329101)) (node (lf 4765294601) (lf 1103503968992739416) (lf 4765294601) (lf 4765294601)) (node (lf 16644964580) (lf 7969876230037792391194) (lf 16644964580) (lf 16644964580)) (lf 3391845))) (node (node (node (lf 1409392645) (lf 139647037456424) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1117012562409111604) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 972878683709308936) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 8191210143922015158310) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 1144039658134208523) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 9372062998708729348180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350219) (lf 6272640659568023879692) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 8191246189211708604484) (lf 3178761) (lf 3178761))) (node (node (lf 1237139) (lf 123151745122344) (lf 1237139) (lf 1237139)) (node (lf 140200551833775) (lf 1103478676466827296) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013430876934635680) (lf 6051225692985136201750) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309887)) (node (node (lf 4228128799) (lf 1008922871206674476) (lf 4228128799) (lf 4228128799)) (node (lf 129207314800843) (lf 5682263782215928414216) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 7305703374689027883040) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3260783))) (node (node (node (lf 1105927) (lf 128649974349835) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 1144040757645852724) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002018649834406036) (lf 7969885227341442498568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7453367404769078444074) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 1008892084880769052) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1103463281693196296) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 7674728317161321299980) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 8191327260602071187536) (lf 3326223) (lf 3326223))) (node (node (lf 14563942549) (lf 1116992771199516712) (lf 14563942549) (lf 14563942549)) (node (lf 14161584323) (lf 134702523793446) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 7674593214670058078230) (lf 195719848542244) (lf 195719848542244)) (lf 3244363)) (node (node (lf 14966579351) (lf 1053965465221333036) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 828744803935240200) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 7674737335355692335136) (lf 61030076833839) (lf 61030076833839)) (lf 3408249))) (node (node (node (lf 106507) (lf 125351036878855) (lf 106507) (lf 106507)) (node (lf 3020251173) (lf 9150593966940080570422) (lf 3020251173) (lf 3020251173)) (node (lf 16577716375) (lf 828743704692031500) (lf 16577716375) (lf 16577716375)) (node (lf 25233924184) (lf 8191246178216592326704) (lf 25233924184) (lf 25233924184))) (node (node (lf 7674638256168252833928) (lf 1116978477548339228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 1103463281961631756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 7969687075554907602964) (lf 15101321375) (lf 15101321375)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 1144050653250650152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 134704134553680) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 6125039693076896153626) (lf 16040911047) (lf 16040911047)) (lf 3440987)) (node (node (lf 10805813393) (lf 100060658843700) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 6493974564656153624584) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485263) (lf 891813892295540772) (lf 140203773485263) (lf 140203773485263)) (lf 85771235328007))))))
set_option maxRecDepth 524288 in
private def p30519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec80a4fc180da3f0279ac08b1e693cce0458f329dff03dc77f4f0b81f63c2a1e1c08d0785028e04380a2813f021c04f425380da094a1e2c08d07890f2604683c884b701b412d425780da095a12ac06d04a90966036825884ef022c13b445f8caa117a1ccc06f07310276043809c8143021c050456f8ca615ba232c65508c9118632a846088bb195422e44638caa118a341c6510d053bae0448eea831f02240c7501d809e3c2280dc0f71f313b9e0368ee6a0330adc7de47178e2e09ba80bcfcf00ed40560408105032605f27d8c0e11f611ca614a80e5057d1c6639487189f9b071403282e31f99404e2b68384a02314d42144fb38876134a39fc78d0e7d1d863a187608dab01fc06d828700820252352c0e5010a3ecc28c86a50da9403e0818138a01b02240ed8ffaa017066c0f650098c3e0b2a803c22f1ded401610782b51fef01b47fb500380620e22800c20f04791b6e1588608816f1b6c05b4fb387be3eca7ffc4a10a7d01ee011801d00f53ff607e83f501a53fee07e8ff987ee034a7d3cfa701311b9e3e086e69fef160412a4ff581063ed27f9c0d301de03e40db4ff18faa1ea27e3cfc703e13f7e1ac8fde9fdf03f47f54fed8e9a1d763f6875c9fd7022c15280d2878f02341e34f93816e3e4c09d43cb811a0f2a7f4c06d054e034a7f3c1c501023f9a388c2e30e213f9e0858fe585c63ed27f1c03701311b7e36f80b69fc3018409d4fdf8b4a0ef27eec6d5016d0906120824c8fab1fbc3ea86389fb7018412f803b00ed3f66361872a9f37037c13082930e213e1e0dc8fd88e2301847cd878d0e22092c00780051f0d3e6e03086c70de63e6a7ecc68f06551cf63e0873c9faf18a41654fd58dde1be238ec78d0e391d563a187549f4f3e9c05b4fd380aa3f4610882368daf1b5c05b4fcf9f6e07aa37dc20f0df53eee02c8fba9f9b042c09c4f6f80da3dba7e5c42f089909b6041826c9f93018406f81bd03d604e47e3c6ef0e053f163b787430da51b4638e878d0da13ebe04380ef1f5d3f0e102853e8d671acc3b74fc1854e094a38ac7cf0e291ae635c87789edf0a9c7b74f1f8fea1df63f7877c8fc31f8c3f046dd8dba02da3b9c7ef0ee51c5e38b8f1f057d3efe100834e835303b40d447f18fe61fc47ad4fbd87f2034a7d1c0eb1f453eee10782369f731fac38b470d8fb61c327dbc7030d871f6c3614fb180ca09847d84fb580c61ab27d9c0e9016d3ec601c80768d971fb43654f7f8c723dfc3ce4faf80aa02727d6c7ed0e313eae10083509f3f01947cf4fa98376065405b80971f4f1b543f586c89f4b036c14382c09f47021c025809c9f431d54359c0b70d661b7a36cc6d9016d1d3e3ed874e9f3f08341264f9d86b20e4a7cdc077000604e27ccc04f1e0d1cb639680b68e531fb43944f97811a0fcc0694f959f2602da356c6ad016d1bbe3ed86ee9f271bbc3ed86d88d5b1ab436d472d8dba0b0c358c6b10e593dce2ee898c8353021c0d48f728dd71fac3754f8380c600ec06f8f7580ee02dc7ba86be8df70acc03682ed04a51bc63e086fa8d5b1ab437881388e133e0c3844f91838604e27c7c7eb0e111bde3f686f68d4b1a947c6c6ff03d93e2e07281eb016e3dd437f4f898de21f043874f87827201dc7c2c6eb1f071fac35f4f818e021b8e3f686e29eff1fcc3e94f7d8d621c427bdc5a91ef31fd43d8c7ef0f61090638880b70d621b7211cc239003a09027bbc2bf016e1c9c7bac7eb0da93dce029809c9ee301b41598f6f841e094a3e6c06d0566083c12a46b78d6e1f327b6c6591eb21a4a7b5c01f006208da7b4c0511df93bbe32c8eee9ecf196433d46bd8fe21af43ee867a9ecb17cc34d4f638cea0c040a182d305f11ce624b84151e5d1aee35d87389ec3086410d864e9ebf1de433e86b98d721f9a7accf590fe13d7632d86789eb7196434a472f8fde1cba7acc6bd0fba19f27abc6590cf93d5610a80329ea7198434a47358fe61cd27a8c51b0ee61fbc3c94f4f8caa10cc24e84df0262117a7a6c31d11c13d2e217844e9e93238418e898a9e8f091c17247d78fae18e23bac7e30ee93d162808f369e871dc43bdc7f30ef53d063bd87f30fb91cde100853e8d6b1ad439b82e69e7f12dc79ec6390efe1f8c3eb4f3b86260c5416b82769e730d3c79bc2c9058e034a30bc6170d153cd610f82b104ed3cce15682769e631a4430787f10fe61f1a797c6791e5b146c215c7e10fc61e52210c421018210aa795c01b005e0e0a794c21304220c5a793c313062e3c960458211055e09da791c3330625122e1b1848a9e4302341fd836307953c7e3f587269e2b3c542444f1d80de19c41cc4f1b8ea23c663e086f09e2f0e642bc85830c9d3c560ea866d0a1d3c4e06280cb0065085610982150c9d3c4620280d29e1f19b456c4f0d87be106a3c2c7eb0f093c2e29683f708513c2603480f500f53c1e034807a891702341fd83c2890b122c32284848a6714cc3454f058a4a1a2a77cc08d06ba3be2781c3f51e0301bc1ad83989dff0fd42144efd80d203dc03d4efb80d20fd41cc4ef987e60f0a77bc67b0abe3bd63ef879f8fde1e7a779c3b709753bc632c858f0b9a3bbe33d86930fba3bb63f987f09dd7046c0c74ee9892e19fa21cc65d0cf910de21b843900653ade75b8eaf0ae638fa773c217055a096a772c24704c93b8e20784151539) (ReplayFast.packedGroup 6 0x22426e81fd03651a0e3338682994b06640c98ca4a2c31eec3fb515f8cce128c3414cb3832e32ca8aec2ad042e09527c2cf850271456e1539154a2b3015c04f421d843a087c327515781060a4436e5155841e09527f6c3e706b20e4c7f683bca2a7019410486a2a2a30fac1ac85730725453e0858f92a29b02141f4879aa297036c0728ba8a293014c87d51478a2613ba8a2c5a104ed450e32f8692a28303e489fc1d301a544f607c913b83aa034a89cc2a504ee0b2c2e285baa26f18a41fa84248fe31fc43ee5135885e12da899c5631dea19ea892c06b224944c621d90bea25f150c2b0489f86e20dd444f512d8c2244ae35b87e4a2531dd43d951278786170a892c06f0909448e07d80ed1911448614982971a41447e01b83cf012d447625883b89f0709f47c1511b81c60f7c7c95119841a445e2d28270a04f011c81351158b4a179a889c08b055e034a888c103021631ca7c9c0631f25443e0e1817d1faa04ea886c27d041a09b2885c05d0ada08f2884c05d0065441e2ab91058ce6193a38cc291057e1c64136426f8522082c13c826ea2070344060807b04a943ae1fd90ea9f2b06f47ca813c8f2b1e5428d51018b5643fe1908269062143f63168690a1f703bc04f45e1865a0b4418844eb89d617843484f3188223cc287cc4db0d1543de26d845ca1eb10ec26750f38ba21a4a878c43508b943be2e2868aa1db0c1c34150eb86c60e62874c55d07171e843d943818702007c1c550e780ae0d741c150e589ca1472871c4d7086a117a870c7df1ead437e3b9879f0aba18cc22650dd886a118a86dc6530d1543660c481b4a1af19d417c50d588661182869c7b50b5d4346219845ea19f19d40a182f8a19b17442d650cb8a9e16ea864c7af0ec5431e3c9851aa18b139425c50c38fbe19f2860c4d9217f062426747958f261e543b987e1089e18bc33e50bd810a020c2d650bb8c761a2a85cc5f701a542de3f08438a16b1edc3b5840f07ad42ce0b281b0a1631da43c050af856242b61088276a157021403f90aa9107021404190a090b7216c18d8882a15710441eb50a98efe429e3f0867ca14b0ccc34d50a387ee107c06950a18a8616ba84fc42f0975427603287530e9e3df436c800b0499426e04283eb0f35426600d82369fe33fc42ba504d83d6413404a509781e2425602b809ca127016411e509183aa03ec7fc47db80c61f6c78d8138a11f066404a4327852a0c9a846c5550b75422e14a86dd21131cfc1934f8381b60f440218f82a10f13740db50859cea39f41d58e709ceb0e7c1d28e74a0c7011483150838a0a10ec26644c7898e3baa840c66d0d3541fe04a904d03d941f607a907b80a23c1a83cc1bf202d41de0e482e30271412e2e3904a9dbb14bc345458b8b160f8c1f68ece8b173b741f08ed08b1316242c5864ea0eb1954345507389be1a2a838c4fd0a6d41be0d5809ca0db1e2c277506b87ea0e62834c5f50d31419e21784b4a0cb08247ed87090495418e1158126a0c30f8c3cd505f8cda13f434e4f8d8dd63e32804c2ab2011417631484248c4f189c345505b81a2108a82cc6f70e0207aa82bc33101a5415615481e11ff5414e0f08f10a0a317bc069501983ba01ac80c504f83da025c826c6cb0e0140a620290289e230adc788504b8a9e1702824c6e50d993ede7db81eca0531a5c81450478dde04ea368c0e5033200fc368504587a6025a368c27d0da1410e01b8076a08304ec7c4824ea07f04ec78c86aaa07740e481d503d87ea108a81dc0ed084940e6311868aa06f03c40d6809ca06b0d6c1c1503380620e12818c6510d1540be09d86eb0dc140b602580eb1e0d40ae3cd8f8ca0530adc3035027889604a2812cf29046d408e09d8fd502fd403e33686989ffb15b41c34fe78dee40527f1c35b07093f86078809e9fbf0d6c1c346d1812a1b441374717810609e4105871686c30d841af864e9fbb015404f4fa980ee3e147c84fa78cda13f434c4f9d8f32146a7cdc0fb08450bf6217837108990bd617a864705f91c5e14887169f0701fc7d3424180ca090278bc0d91f511fce0378f168fdf06f47c147ed852a0b123f5c0851fbd1f8e14f8fe68fb70fa47ce47d9837a403a3ebc06f1ff91f4e0de8fe08f9f06f47cd47c580fe3f8a3e1c059046d01de030807682fb02040be424b80ca092a04cc07f0131026e03f809a84df020c137417f810205fa0c1c0810305025603f8094877702141dd439380ce0e4a0c0c0810301093e032824e849b0194126413b80c604ea09ec063027904e60318138877302141dc409780fe025a3e0c41107a909c60418270877b02141de47bb8fc61f5a3d5c7e30f551e863f187a08ecb1fbc3b247218fde1c82354c7db0d511b963ed86e48f371fac7ee46a38fd61a8a3adc7eb0f751d163f5875a8e4b1d1439247998f361e623c1c79b0f051de63cd87788ed71e6c3b547b58f9e1ed23d6c7cf0f591da63e787688eb31f3c3ac47a38f9e1e8a357c7f30d5d1ebe3f987ae8f4f1fcc3d347438e861f123c7c7430f1d1dbe3a1876e8f1b1e343e1478b8f821e2a382c7c10e091a9e3f686a68e0f1fb438346398fb218e2357c7d30c71005635780148d571aac00a46a98d520052353c6a700291a8e3518014a02f037c0309016a043071414d8326a03f01840dd80e104c200e40c990169f23042c0318f90a02b)) (q (ReplayFast.packedGroup 6 0x424a766cec523ce3b32918c06d0046164484991f3907638ae8f9825f04c6394c3148e2aa3e737cc70c82610c5237f2796c3a5019602ec03685730846394a446cea324063cb424b8491115604c4446831d10393cb62059203019602ec037806d1daa393421486291e5a39f27fec497092222ac33892069d47102c06580bb00de3a8c2118d349e5b09846ce4ea388160e7c1d292011a623a8c79691e91a253cb60368d1f04be480c6ce4ea380da347c901856d1a26097c6cec83b1aff3cb433f4d6b804a005c32a8653070e2c72695cc75037a31c23e2c1bd1afd1e5601b8f7482ef102c06580bb02ee108c695417782ee057c20580cb01761e542118ea08f2b01bc20580cb01760e943e2417780d601a40bb848f081601b40358025002e12745d4839f0f2a2dfc7518e351ad6371c747846d08ce037c0de83871b361594700864f1fb61afc37587d3027a042c1718d9d06163a223cac39f019602ec03684290f2a18a44158d9b1c5e37fe1308e689b37009400b8ffc905737d48f947958816480c41d879510552ea606580bb00de1f162118e98881701bc036806b00d2009400b84171752102c5be8c3b1c6235a474e83ad24263a6c3e28d2908b2057c1c3846d08ce37142b2856d037a193c6ff8fdb0d7e1bac3e9813d02160b8c6cd830b1d0d1f16205806f175201a461d921300d635a40368e31081a105c08192310d7e1b0437586cb20ee3a1c3e28cd5246702ec00b809e8f8b01a40378c3b0072025c3e28199032e37146cd830d068a397413e8e6aa46301a40378c3b00da38c47ed8dff245f15b48f4522d8176005c04e522b83220272824c199209148969128d85032e32ba912c19903263282907d2110d153e8637581389c1715a4345440b9f420eb45d484170816382c78ac0cb00de01ac034849d0866483c0b890e31e29382e705921d804a005c1c14e0b87520eb4037806d00d6005c0118ebd242a35bc720816b0206374c3e98f190d8a3f6c11b8e0a900320043cd4e638cb21a42205cfa107520eb45d4840b082e398a756c2e3053e3e52731c06f004a005c0b2815d1d7a37841c2806b00de35d40de806d1c9a15b4709825f1fb61afc37587d3027a002408582e30fde368c7568299061a398a7d0c40d24063e8424b88a29f4310345d4806900de3184402840b082e317c0b2816b179a3014034806f00d62f940de810300da307c06580c71f260a8414c829f18c6309c62386970a1e12b4186902317e92fce7d0839297530e6c1d1840b081a105c0348ba918722fcc62b4c518196009490e4bf380d20e6c03583a317c60e8462a816b02ca300c90a81bd020604ec37686ef0eba1c0c91284ad20462fcc2648c5124530d641dc522580d201ac5f181bd00da307406580c70042143c9128bf3031e06440f552278ae617a2912c0810fc6453c62282a10d2e31625d4c025002e2ea41c152218386453a5d4d21f07422ea49079221244719b490352218caa032c063850f17df135c3454ba9a43e115c83a4ba7974e2f045d28195177d2e9e5d38ba9032e2fba5d3c19903262e9a90fc025002e15a41c25049812e4124094521d8b8a0f1290dc2a10526310c30f8c2aa433484c61d521580de485490bc3a3075234ba90ac06f00d22f2e5e6839b1795484e1d183a91d15484601280170ad20e1a907c06f00d231b41d18ed8a41b01bc0368069183e37be6f782631c4d482e037806d00d20e841d68c1e9c5301b40348c211be2098c714520980de01a4637857318bd481e037806b08661222902c57304ba20d2901c30722bd480606591ff8176108a7cecf9d0ff547f626c8189036147ee3b98452a3f3137c1c151f786660d3a8fac4d90d1547ce03680691836388c1318dec9beb098412f8df4a3e33a648f7c39f1d1d47b603780691876097c6ff51eb80de01a461d82611cd547a600b80230479479e06580bb23210c9e0df8326a3cb0a4c12051e385a20c4a8f0c4d9036d477e10491dd854209328edcf13073147662018398a3af161c8aa51d5818202fc34b8608a3a70d741e151d18cde1a6a8e7c29701b61b628e6cf6104a5472e2588182a393018c0e586dca38f0a6412750238386042c0c99022a2f745ec2f251c586fe01642b7518f8666417a0a3c49922fe45a40a3918ea3871ed43c051c186020d328dfc06b00d208140b851bd80da095401480d2a3771f7c3cf855c8be717cc8dcc66b0d3146de21986750c9d46d631a82dca3670dd48d8c5430ab946be26e853aa35b19bc19a869ca3570dcc2ae51a986ea437a224c633089215828d3c689036606c4029809ea34b15042ae83d523471dac3d250e9a1d216a28d0c4e50969467e2e785490b51467602b80a29d2b3a54621839f1d3d466e60d8e2f073e38c28ccce211c66169471d4f658cd63d928cbc22d0ac546561238ff0a327103c30751918c3a10a28c7c43309fa19b4243518d9dda1a4a8c5c4e30b9a1a7a8c4c377230f18e4681c779089933d66818cf5032a31fa8c2c5cd0d35460e32e8ef6a303197433d517f89b61264868517d8bd245ee3c686dca2f3150c2af5177876e12d28bac3b70b5d45ce34481b2a2e3006401482368aef15dc3274683860e1a0a3f4c7e90cf545be32e916e8d6b1ad43fb516f85ce19f43f4c6bb0fd145b63bc916b8fce10e28b4c4fd0a71459e27284b6a2cb07ec1a65163810e) (ReplayFast.packedGroup 6 0x201c45881771a3e01bc034872d175634745da839d17652eae05d80cb084a01bc0368069004a005c01183851a3a2ed45d686290c3a424c2c88baf177648145d5472d9a3e02ec06584250c1614b4037806d00d601a402f802300fe34cc60f8bdb17fa0e74314861d037a036460e8c19184a424c14b83ef181e0a1c3964d339a3e02ec06584251a660e1c90f8f049a6714b403780690c52187469b8d33189e15cc62c4d3380de01a41ce8d33185d34de296806f00d218a430e8d37185a0e746174d37811e01fc037806b00d2017c149914b1a66313c5f18c0318b206f41f78f93113200441c94d3380d2023c8a5806f00d6008c1ce804317ca30140de8d3320fe0a1c3e18c129a67031c03780690042005c0c88195026a2fd426390f69a3f02ec06584250a4a01a457c90389a3b005c7f04d1184ba4792632c5f90d350e1e01280170caa194c1c348b180de01a46368c61073a315c4588c41804a005c22d8382916301a40378c6118da0e846348afb17a5229e81c8424900f10642338069100e229c29488b0914f201c2338069114e22c60b28c40914f119c20c8807116201a429188a7073605942538aed241e30e2453c80700d23a8c233489f98ca0f445dc489d913e22741b988a69163201c6888466900f106423388b1100d2f4e3458bbd819602ec5d4c623084922c61cf83a906da01bc5d4852911612ea60378bd2900f1064233806f004a005c40385290a4605942538ba9070e484486d4ba9a4263a3a45bcdc707463712459cdd307463752458c1651d39201e2538806915f3aa41a08e76900f48740b28e928acb3edc7ed441982ee480c45a8ba9115e123c20c88b10cb619e43ef8773100e0e7c247849d0ac9201e457846702ca05dc90188b5083222c4457848f0cb619e43ef87731752119c0368069183615cc62191e7187a0e6c61c84590acb114c4524419915e123c5d48177240622d44038467019602ec037806d00d601a402f8025002e2ef468e816508b23c5c6208bdf02be0e1c3388c010b22159421488b30b1e30f420c85cd07c23ab461b8f6d0d2e22da68ec17708ce2ea44578bbd019602ec03680691a3a306c61c839b187a10a43148591185620bc12e91e9182134762338165115d2ef61d180cb017601b40128017177a059422c83871b361644214882f1c6a097c7004bbd873e0e8c06580bb00de2ef42148bd382ca47c25dec06f00da20bc0b291f11c5e18a46ff48af9a3a2ea40bb9203116a032c05d806d00d2229424a8bd318462ef462a839b06ea319c68f88ae977b05dc90188b5114a12541b68bbd0cfd347e21491e70b2248244584bd382ee480c45a88a5092a2ea41d18bd3019602ec0368d9b1a3e10a47298bc5978a386268fc06d1a3d2f4e1cf83a3019602ec0368ec51c8a10a43148bd51ce92ea60bb9203116a119c06580bb00de01b40348bd31a3a229424a8ba918be393475e83a91daa10a43148bd51cf92ea6037806902ca30ec9098ba89a2301bc034816518752f4e0bb846717a634742039203116a01bc0348023114a12546998d1117a134ce037806d02ca38c46cd91ed105d2f4e0bb9203116a119c68e88a5092a2f4c0b28ba897a7032c05d8bd3085201bc0348c5f00da008c8498d1f9c5620ba68ec17708ce04c440c831d10f52f4e037806d00d2008c74c8e4b18ba05945e94d1385c63aaa688cc5f17a7424c5e2852a97a301bc0368e4d2416392a295ce13075a3842233c17700de01b40348025002e119c68e8bcd0a5634d490a8bd1070a15b45e28d1097a3119c0378069179a14ac69a83ad1a6e485458f8bd11a712ef68fd87de8a5701a403784671a7201ac295817708ce01a40378bcd00da347406580bb085218a45ea8d2488cf119c0bb8bbd24022f4a5eac261105d2f4e1cf83a31a622f4c9178d1297a701b468f8bc584be20ba5dec467073e35ac1d283a3178a2ef46988d3b17a3148c253920e978b34f46998bc3804a005c2538382977b01a4035852b8a5214b40b8446782ee01a45e9852b100e01b45e1806b177a2b7c5e3805f004a005c5e28bd5179e48541f083a11e2a2f440b5838708ce11b45e085650c9e06f40738ead229e2f241858bbe8a5701ac034852b23e712840b84bd580d201b45e1806f00d6479c7fe8bd5178215cc0b588b10ce2163c3248488978b01a40368bc3053e0a4c5e483411789448633c86178d5e1f72295c52b0a5a2f441d08bce82ef032c05d80690a22102c0bb861708462f3a7fec06b00d22ef40de80cb017610a40368bc300de2f3402f862923ce2f145ea912101ca0fbc2b98899072600340088f9291331d443a78f190db2002409d4617913214440bb806f00d2185c61d816518bd2266288920302ee032c063806f00da01ac034848f092e12447fe88ab1182121491192070a1e19d487188990c2e307c123883a9e2f01b40348c2302ca306a30bc1772402102c90180cb019201b40348af718423c5c633849709223ff41ce88ab1182314c22d92230ae631ac30b86069e2f01a42058ea382ca30f2446c68b0c4b032405d8625059505de0bb8ea302ca2232766c0811e2d2236205888d074a35fc7664f2d853e1c42766c88d074a0e7c751840b2406032c05d806d00463b342148e531d8a424c70c825f10753b3644683a5073e3a8c205920300da008c91888c11e5a3b348f990938ada))) (q (q (ReplayFast.packedGroup 6 0x47ac7184b2d977a0d045964b638a2234da596ccc5114a344c1d48b6302ba2cb40818b111c052d8e037806d004a005c5b18e111c812cb6037806b004a005c5968d6f1c2347e44464e0381be00e403781bd1f9207ac80b82e30e06097c75286e51c0604a42228d9a9a272c443ec88a502ba01bc036806b1d32392c6b981030682344c7e44cc596221f640ae811f00d601a4662817099a31bfc0f546b98d7219e2662c8a502ba33142508e4c998b01ac0378d7300da392c06f8017004633147ed82371c2133160818ea296231f640ae80bb00de005c0c88199162202746714b1182ba06640c8806f017601ac00b8b11013a324a588c19102ba066403780bb00da005c588809d19892c460ae8103032222941d483ad033201bc9168cdd16223394750888d19a23aa67d88ea38d7e1bac3e94ea1804a005c749c4570705393669b8818977b057408f806b00d205ba3ecc0cb01762ef421142458dde040c3ec82450d51391615082991cc92ebe5d7806f241a37de12f8df69ad7040c8234bbd82ba047c035806923e52296037806902ba01ac61d8be50206229460281bd02761bbc3818d6b177a317472280d91d513916288806900de01ac5f281bd03da06647544bbd8a2201a4037806b17ca06f4081813b0dde1c0c05d801701ce2ef40f64d6b80d201bc0358be502ba30ec4528c05037a040c09d86ef0e06480462e80e71a6e07b40c88199245a2ed269bc517081522ae0cc88aa99df020c10686a69157036404b48a580de01a4452816b18bd2296034806f004a005c452844508960e0c62748a580d201bc035848f023e031c01088a511562ed46778bf5031e068c0b84cef80d201bc08f88a511562ed405d8017013a01a4037806b17ca040c0e1813b0dda1b8c4558bb5032204a40228c1301763f72455c06900de01ac5f2810311562fd40e1902f19dd22ae01f806900de01ac5f2810300da307c0638021031e064409486e10dca1bac36690770276311c05381bd061a02546028c2704fa0d1c61748a5891e01bc03590e3090a13cc90188a5092e22aa677c03f032e04a25efc6e50df12f06012801709b60e0a5dec191033202745da4b1f8332413a0bbc03f01b241220aec177163e2ef469b815d00d205ac0b28ffd178105760658bbd017634dc2148b1f1ad60574037806d00d601a402f801715da2f1c61d8c1b17be30e41f681cb06aa479c3148e95185615cc1c9875519de2ec481b90389a6f2c7c6b5806f00d234dc61d8c39073630f269bcd6b163e34dc7264c0780de01a4601cc03180e0e6c6024e138736308268ecbb907362eca621cc2d073630ca5decb1f1ad605dc0ae8c431d4214d47518e450d16138c5de4cef80fe0a4c06d86de9887310c58f8d6b02ee01bc0348c3b187230041cd85351879310e6778511163e35ac0ae806f00d207047498c3b18720fb41cd8355187a310c7098d1d1761384e06580bb00d2017c03f80d90dbe486c2124c4380d201bc61d83ed019603243aa878f072613bc2b885730d1a384c6214ea99a3a2ed2749c15d09c607940bb8d6b163e3a8c5de8e929d4714bc750c1651c993a4e0bb8b1f1c8a1a2a73bc06b00d22f8c73ac39b17cd39360349215179d3916034816515bd2ef63448bbd0a7538ae895860e9c2718743034dc780d601a45708be307362f9c691c52f17a533be58f8d6b02ee01bc0368069183e30741cd8c210a5e01a40368ae917a52c7e677817700de371c6918e130a5e2c7c5be868a963f14bc0378165163e1a2a709c0cb23fe348e69183a919de05dc0378e9902ca34d26ffc2e30f9d3756338848c9b8f348c1d48cef1b8e34dc0378bbd1a69371e69183a91ad6032c05d806f175247c204cc287013134be29a92009a4733bc6b5817700de3a2c0b28d2e9a3713b43c786f499df0e8c1cf8d6b02ee057406580bb00de33bc0b284a1084647c2677c3ed019602ec036806b00be34c46778d1b084a072c3148d1d1a46320c03f8bba9ad705dc699c017004a0e142b4838308ae34ca69cc08517751ace359841a9a6f05940bb472da40214bc3964d33870e1a2a68fc64d0c8e1232620cc4118760eac7454c41874a0e7461c46b98d7211325ddc0e104c20a4c458c79b1f261afc0018076900f1afc03b417782ee0572396c38717a5119e03788b108ce0e941d18ea088cf3a6c1d68e9888332e541d58b8682ef138c892415d88ce1064403872d02ee0e8c1cf83a517760572612d21f0d15303e06580bb20b92eee6208ecb0a4a3b120aec72d02ee119c20c880702b92eae106824082bb0e7c1d28bab17a605725d5c387171905761d283a302ba3a820bbc4670832201c396806f02ee2eec1d583ad1d762eac74c4bbb80de3a6c76a83a917563af2453c2991f3d05de396880700de2eec20c8467114e14b46f080df00da39340bb8023181e3f6c3e18e12981f01ac0378d750a5a37840de80df0d8a1c140f84bfd84be41925ddc72d075610642338807114e14945dd806f17fa2e1c81c4bfd870e40e25ddc0cb017610925d7c2bb04c24832453c0cb017601bc76c8b9707560eb475f8ed71882229a396c8070832119c03780690e5a22c45d78c5f18ba0e9c5d58c4e975f22c40348baf18ce0e6c5d58c54975f22c403483a1073a2eac6294bad8fe23d9a5d5cc4102bb057429f48b180de01a461d8c3f074230f2396c41908ce) (ReplayFast.packedGroup 6 0x5741b78235019602ec4018d37103210a431480cb017620042148b712071206606f8025002e144429484a7070606f40818fc7058241dc4574801870e2002401c1bd01be0924083839f02ba0dbc081806d240214a4253880310320b045b488011c8d206628880df0176005c3778703245607b2401c36f0a5214440de815d020601b490e8cc31c8e06647c682c08e0f01fc0428cc68493041c1d1839f02ba00e41b7823502d601b44018249103a037c40c88b71c861c1c03b888d245e38a2383c3a3073e01b43838e42916f037c1cf83a3100634dc45b8b110e0e22347394b119fb62c42383c03902061c1a45bc39f0746200c081922f111a3aa473948199032005c01182369033040c40c80df074601b46648cbb1d463f6a40cc0df073e0e8c40180390206206445b8ea300ed22de4468e2890330e7c1d188030072040c40c88b71f622c464468dfa916f06640de80df1f9d229638281ea903b0e7c1d18039020601bc03688b31b6e48cc658922f1b5a2066104825f00fe035c7ed86bf0dd63e3c8a9813b071e02c41264249820e08d41b784a1073e05ac0378025002e092474988b284930dbc7508107073e0e8c0368e43037a037c0ae80390206032c02f8025103213641e18ec3010a0f9c1ac87d31f261bb437a86a70eaa09241c9481986de08d4083839f07461a040368e43037a037c247815d0176017c00b809d19be01fc0cc8819103a19fc3f387990a360fb47568bbb1d4e0d047394803870e2e2a1b7c15d023e46fc1b744678332064c653436f820e119c1b783a502ba0e8c11a811f00d601a49018171240201b472983471d06098441d4467819602ec211815d06de041c1d1839f074a047c037806b1d8a121427188031afe119a401c06b00de121406580c71005119e0368e531b362f121b7c10702ba047c034836f07420e742338c530fb2201606580c700de01ac0128017090a0e0c401d0e32446143a3ecc15d023e46fa233c15d023e46fc900436f82ba047c035806902e208d4083836f02ba040c0348c6707c201b40348c2300be0d1c1a18c3518960a4c07482e303921ab4180880286df032c05d84230a5a449211ac069046a0dbc2338c3d020e0e6c61c8aed0fb1200690f80cb0176108c5e0868a846b08d406f80e101ae041c1d1839f100239b47348ccf100a36ea400c0cb017641740378107074608d406b8cd901be22dc05d801703f6027211ac107074601bc0368235100247c471a8fdb245e3802400c15d046a041c1cf80c9017601b44008e2f1f623f5c734482b9dba10a2400c15d007208d403b8c0f245e20aa11ac23506de34cc23347d9804a005c205c383070a115c705436f977a032c05d836f00d2057408f806b02e90b060e5813a846b1afc375810707460e7c1d2815d00d63a447478d67020608d429a87d31b8508d6083839f00da38bc1d18e8f0d7e1d6c7c780cb019202ec0378069004610a48f3860b0c523a5473483ef0ae60a5c1308f9f0bca451472d4107819602ec03788a5020e08d4160840b24260dbc74c440b846a01bc08382c1081614c45be8c248817229411a806f02ba041c0358d69058234bc74c80e300da38c402f840b1d3a072c1f187d91cd633141498fb110021afa3ecc235114a0574035806f1ad2040c08382c11a5e3a64071840b1d3a072c1f183450fb1225622b868a8fb301ac0378d6900da38c402f82f51d0e0a7c17188030d59102e11a806f020e01ac6b482c11a5e3a640368e3109c6102c3ec8b1106420b8c17a8894962301bc73583451d0d1f66452806f046a041c1608d2f1d32138c205806d17aa38c21b7c53508450b060ae806b046a01a408f8174846b041c452815d023e032c05d806f004a005c1a3836f0fb208d473e83ad116a39ea11ac7d906de041c0ae88a500720b040818235100a2f447d887078d821b8c05d8025002e02741c181911a2514ae77c90e3070508d601c806f16222f441308fb10d821c1c917852b046a338c1d68ce4846b08240128017050e08d42ad83849623047c06580bb004a005c45ac42322fe0e0a160c0e1007201bc036806b1aba35d413083ad1ae601dc36386b1100a324c035806f00da357414980cb0176009400b8425070a182c2b682c1050e354a402c387019602ec00b906f20751f660b58106812b0a1c04a4419839604e21b7c107114a01bc20c816b06dd106606580bb175201bc0b58419019602ec299842286df0dbc1d683ab1d750dbe75e83a91da9041e0ae806f020e37141b78dbf00de01ac6a4810300da36d41a08dcb03920a7c171907721121bca1b7c15d00de01ac0838d49020601b46da88a51f620a4c35f8fb90dd641dc6e5836f0fb232bc912830d221a36e23ecc15d114a041c1b7819124590dbe037806b1a92040c0368db51f621afc36086e30d96038401c805f0252111490e8dd306e20dbc04b8cef195e36e47e98dab100a454a083c15d114a00e4037806d00d61f645888b2d175e02c40de81bf1ad235746b98d6307520eb45b18fb104c235bc6ba86bf0d821a047c786e3243a1114094800f020e092c8b784a711692ebe452815d00de01b40358baf1c9635cc73d8d3782063aa25d7c8a502ba037c01c806f00da01ac1d48b6303da1c0c36186e500ee2ebc7018fb11aba34dc7204e0380de01ac7388d631a6f366c0818d13888a04a2662c06f00da)) (q (ReplayFast.packedGroup 6 0x1a24040808506362f440d487630ed23bb43bd8797097221540c4861710a210d426985b50bc20c54423832106663d4c43446178b5a2f144218bc30c2e2ef4208851b09261a0c43246178d12080429f81b301e2469a0d4c5ad178a210c042807f07b206a41bb88508353021403f884307ae101c1ec836d21562ef434480810106126429f846521ee07540d484350c2e328c2da8c9a97831c7c4218bd7177a42ac3b387630fc21dec5e88be917ce0ccc34e831b17812fa6344913097cf0c6c040808510d2431442a4bdd8c8e0c425edc2bb069d2f4618e8bd097af1a245eac4a117a7081429c4bd18636203a5e2c8590b8e217a5e1c48f1086021403f837707b21d9c3d0877508a6113416d8448977b0c6c42b45ad908616b418d808500fe020c43490b5219916b6421831b010a020c1998bbd17861f9c3db8bc1230a16b25e1c4e3010202143b58783215612e442b84f710a92f0632b86650cf621925dec08501061a7c34e85cd0cae19942d6886517531ecc5b1c7e10cf5224610091ae910f062440c4873841e094a435c31b10c1210e18d884a8e4b0b4417b4723845e157a38fc72311161c9438f47b98f42157a392c843057a2092391c08500fe17142e4888710da220444187b70ed60dcc1ec471f80fe020c38f888b0b8a172442188871102220c3dc8725051a08b4412471f904a1c7c44385c710e6210c440886d0e4608b43d087d186e6158a38fc7d10f721c94435871f10b521ae3e887b10f92173c308471f90861c7c447882500fe020c146822d16c51f4638f8ba9111d1c7e4128bbd0fa2173438f886b0cba19ec3ef872110e6221c2e885cf1122216c43ec66b214921ce03f808317891f46042807f010618442d688430f92221c39085c717851c7e5de8081010a01fc0418bc1175e224486688870b8e210c440886d045a0a34391871f0e4a1f843d0877b0fa219e48cb855f0c2a123c1b683770c66104425d887310fa21e421a90f6978b171c4218bc3910208b41464bc18cae196444883350d352ef63d987e1177a19ec32e886a977b1ecc3d887e10f923d9c30888910b9a2ebe19a91d0975302148cf888310b62d8e2c98880965b0a9c12c4b1f85d6095a588c20f04ad230630a912b0cfd1c263848076917b03c4050472984f21ca245bc40503c21a5c28748af841a471a451c059026922761bb912e911b0c7418f899288cf119c6598d88907f1dfc3c187a10ff6157c3168694907701a40758f10906b3e2409e482f84120a7c125482b91b223841bb88da903b15b411dc2110475206621a84ce8ab3156401947bd8cb21ef2404c357079a0ee2402c57f23b11f662dc83c48c93085c799461783423baa22bcdef04c237da205c3fd0992143a1c3c3870816235411788e0881708ac11688f6870f23144678231118d08d6321863d0c923d84153825483073f540c1415d8cb615048dd867a820f185c33d40bb8ae6477202fc0cb017601ac0ae810700be08d41c383a5074635e421182350fb10e1e0358069023e2fa41d0839d17ce2f8c90f8805224a01ac0348ae11e0908d6035806900be08d4083881908ae0e1c0b58bd6870f032c05d8025002e0e7c1c384230816202222bc81900be041c0ae881d073e0e1c06f83a3007201ac06580bb00da009400b84231012357c1c1838508ae15b44468d551aca3f6c36086cb012a027c64a481d80d2017c0358ae11032041c900880917ce3a845b1888d17ba01a4035806d17b6009400b83850ada2f6412e882e812b066404a481980be041c40c881d073e348c1c3c06b070e2caa40ec81900d601a402f810715c23b7490f8dc69033041c02f8bc3101301ac73b839f074635c2401c63f0c761232400c39b18d11ef67ac86908eb700fc58f436f8412344202fc36f1a66017a396c4c9031d1ab62888422849306f40728f92819308dc2b7405f86de092402f80cb0176108c29784a717a601a4329889d15e1017e083824900d2017c621836f046a05ac60380e5037a057408180c903d606440cc922d1a390c9e379873f064d1896136871d22ad0326823870280bf017c064424581b2413202fc10700d209240ae823506de189430f87bd07de1cb40b58c07037a040c00b824518a6039c02f807f21f62eca02fc2a100d2017c35682e306823112122c10700d209240ae823506de189430f87bd07de1cb42b9860b0d0205ac60382bb02060e6c1aa8af7111a1d6c2c88801048a0b0478d8392848b041c1cd824906de123c0348c690a4609146ce882e900301a400b807f21f62ee2122c15d020e092402f8245117a0dcc45147bd98d60e6c62c475b820e09240ae823506de1894396868102d6301c0de80690576040c02f83ef0ae60a8440488351182091462980e71f250916150857307de040c1aa8047048a1ef42f48f670fca1c5413382090d563c64160907717591cb603680691c263072064c0c901760b2a312c0cb01761a0431486250852167c29790da849320041248107073e0dbc11a816b00da1d6c3968db28eb720041248107073e0dbc11a816b019602ec3ad872d168618a4312882a8eb709241b7872d10020924083839f02ba0dbc11a816b0206032c05d8dbd0d023ec413082930d7e1bac3ad883b058241dc5d68dd91b9220fc29486970852376c30583ef244d2006124836f019602ec400852f084520061248107073e) (ReplayFast.packedGroup 6 0x2fa46a98fdd1cce05747ee831b11b2238447488eb2062130c2f08ffd062a235c3fa83210cc21a4c2ee859511c5057618d8be911b22384475882b0cb205744718ffd0fbe3a3c33e4ffd8f3e3e7a7eec08d0766240446a88fb1fba194c06483c501a2164447c85dd1fb61ed43fc914306423cec261868a9fbb0ecc47d8e7791de23dc1bb85431cee3b0e2ae82831d852fa626c8be89aa7354c7e7c31d1e69354e18e821f1f9e354c2cb888c9aa70c7c4ca90db09aa130c4c483150b22124c1908d5313190326018801f01913f6e2a485dd0b513f3e10f83b31f9e3f6c2618315062e0c841688f7b9f92150c18f888d132a26043308f7b0bba16544c64fdb9f9e40c44464fcf9f9e13547eacfc90a86236c1bb831f132a26242498f109f9f087c1d9868b0c820c447e485430642236c1bb831f132a19647e783d907aa06742038fd51ef73dec3494fd58b9a18ac1a2838116853f3e3b387a10ab93f2618f898a91b70c7c4c1438b8e3e06240fd81b2843f0e2c7e4821f19de211e18d88da843f211c10f82690766284c5168a290a8642843d987a123553f2618e838b1f6f0c7c4c2438b908e087c13483b3071633bc7a18cef1cee3cf485087b306361e8446c8f9f870e22727cac7b30f6e1e843b5889d05160f627a1c8fb1e830c6c4724f3d863623821c5c847043e09a41d9831d07163cd618f898e87170c7c4c5838b1305211e016802f108d3c4e3b583d8843f220c10f803101930da41ae80c8843f0f14789821f04223cce1c1856e9e37015404e4f178926241a78ac3771e23157477a8f569db32274761d1a307b13aa686f90e09d4713543454d2f87e634ba221c443031a133a64ac40d1929112633e87df0f3e1dcc224844c9d430c041a54ccf8666333c34e84c31d27191c7914e8f891e10ec7004e838cce128c2414e7d881a0f5273bc8ef11ee0e2e1bb838a9cdb0b448834e6786c60fec1e24cef89b206246774bdd97ba1a7272fcf3d1b11396e040807f10b645742b98c989ca719c42c74e4d811a10dc22e845f06ba04bc0194e47859e45ba714c7b30f4246c2709c4150a4138463be90c69c1707ec1a740cb859e0b72012c0250195380e2178e029a6729545358d331495380e33e87df0ee61df4227909f023e05ec0da40cb81960f2a700c6710905041e2a4865b020d37ee24f8df98cce120a6fbc7790f4937be335858e99c7338c3fb4ddb8942120a6ecc2f9022f075c08b818e9b933d0421c4dc7865a478a6ddc7df0cf534ce6998d889b6f1f8433f4db3892610e26d6c32102f60c4a6cec4150c1d366e2a18722860f0c1c0fb834c9b1310bc8d04d37885e468432c8d369af300cc16c8d75887e193a332c66520d1359e2178d67213d35a651d8a4714c6299421784932342359e7a1844c8717150c1c5855c9acb17747774d5f862635761908bac9aab17743de4d538bba3db269ec955146e295c5278a07085e152432f85dd23291e463bd87909a77007c11e4d379e8219ea699c54321a61e02697c3ff0c55348e7af84529a3b124c229438b871616ba3f8c7f10cf916c62a485dd0b61344e2e887bc9a2308442b74cef899e18fc3454ce58ba23db2671c7e11ecd337e102853a99b3073c0694ccfa1761a72663c0631f291ee63dc87b2998b196477b4b9f973e144c28c8b489987343469d85171a7932ee32c865d142132e67ab843914212e7e5a38517173d32d602e90129967036483f47d987fe1f6204ac0e501291d6e06c875a994f01fc8e74c9586e6469241dc3e3228d1f6e0e587da8da30a443684099810e20ea020c0410131324e0e391ca98b319548db4c4381ba411261ac0fd226d30c615491409853042c8874c2581fa3f5a611c03f211d305614d826c8fdb03943f647eb87ce1faa443c4d7110d2c7e10c8b1e903b017440e480987be2022205c1db0815303e0ed872c915700fc4554bd181c2452a5e1c4d9226121862e390ca846b15ec11a44c783b6131a421c5b71e6920862e2871f10420304050809f180e007c1e448218b8a1c7c1e383c5180e007c051471f97ce220c04f41a98e3e06a441085c510d520860d4871f10d6210c430807f010a172438f8821047232e2410c5c91041218638f81a910d6172438f8bc310861a2403f808317a2303c040807f0c92305406883ff07f609dc018821f079206242678c99195232843228860982b0f1c1e28367217d2f465e8871e981f08e44108cb49107007400f884784ee03441e248438e3e06a45e18c0f108e03c434480ed0a7603ac07780bf11061a2460a831b1086215c42a834f066613944344883810a020c8ce80a3003a09dc72f8c290752399a423c84710d6027c02980a122b21a2404080850b920c6c42c8c15110621543db87830976427c216846310a130560c484d0981f2f0c60780c1078e0f1400f8be7180e028a607c0a1013e007400f83c9078a034413b8c078d122fa60c484cf0c9a0c5a410c821045e08ac42c4be7817e03045ebc27700620f125e1c1a90e3e138c4214bc1880a20ce15880d2904320cc1188820977b2ef460a82611bf12ef612e825f186121862b9858f10b5210e18e831b10be203c42186890102021403f88610b92216444187b70ed61e0c1ec84b906da0ddc42a8851086a16b6098846283531c7c2d681a9108f0c6c42f479786423efa30bc4110a3506a65e0871f09c6)))) (q (q (q (ReplayFast.packedGroup 6 0xecc35783030ee2150c17b877b0636208421785b11342277416786611cbd20864e68c9513a11dee18d8a848ee31dec52785b10636279a357c5950b920ecc73b85950766423c18d89f28c7305743ce85c9076618e45608ac7154229446b48377143918e61d9815d0f3a20842e483c707920d7400f8031047e034413b8689113a32dc68885e10c7219646fd842f21960c6c2a189af133a0ddc16786af08921dc42284dfba21e0c6c2498659135a266c1bb82cf0cfa11243ef87731a393596129858e9a23434c8984cb79a2232dc5258a21132628fc69984e506ee09fc7064cb78a86359478a90cb142e0ddc7ca90a104fe0a0c65b4d659312432c4c34d11a09a295244ec3b3113a0f1c06883c9006209dc68885e120fe424c85a914b09260c6c4d4865d1c0522765358a2314ae29344ca8a4106ee124c217844d1f2a1ddc85087a304fe2272688c31d180f0c7c4ca479d82ba1e7479083c906ce3a0a3d7ca51148e287464a8a588f3b301c3ce87af02ba453c68888911e81344644888fa8f5f1e740ae87ae95b7154c68847af87662b045638aa10f5e2b1a550caa1159f0c6c4ef4ac793a60c6c51d4ac194ca2a9618d89f8954334dc4bac31b13ed1ebe5318d37148d1e766b2815d1e42165c3ce83c906ce37ea3cec3b3078e0f2406883f307fe00c400f835d0b2a0bdc11f827704aa0c0c4ba8543063627cc54283770aba1e743d287af0ed63f6c1ea840d13b92a164d685b1136527ce4f289f3192a26ea4baca850ef6293c2d8897513ce2b3c115840d09ca386a2d8c42f0a92177432f8fdb0b621ecc3fa87bb1efe1a4a542cad3154a25e456d8a85152b0dc420682471c85293e5608ec9158d1dee54a8a9b1542139432f85b10fea4432181ce77149e0c0c3ce91b286071dec3d78302949f290c50c8a37149e139420685dd1dc139de5268a571446325452f4d6582ba451c0ae8f7b229e301c6b28e76a29f0fcc1e34d659e420f1c1e480d1019e0ffc6978031005e0da413b8d6511223ff26b2c5e11f8222440c78317062a191c190858f1ac9452e18d88ea9cef3dec603815d07660f1c1f988911cee23527bdc15d1ef6451e06483c8a28b0c6c46e4d3d8fbe3d9a2d8c549085e1df43d887d5213e34f42d8510d8bba197c3484ec98bba0dc42068ec8a05f429c3b383d49ef705741d9902f1ef644348988639a28210bc31c831b1c0118e62a187810f061ed4850831b04d217844d382cf0cc218e28a0c31b13ad44c618d89eaa21b0ecc32c90d3221a432c8985137859e4482898c543224b0c6c803893ea21b4434887c31b1399443624991078cb243fe33e87df0f3e46ca874c37721bd434e85f8d370636276a85fc31b139d3dee81783b3217e295451f8a4b1a66150c2178d8909ca09a43bf87830bc21fec5078f530cc20c847bd87baa19710bc2a186591b1213943bf87810f061eec3da87fb059a428487f8f5aa18f150c7ab87df0f3e1ec42af827f214142fe32c83b3209a150c78a8d371312254c77bc22d1ded3c5651a8a1509263c52826ca371a6e290a817d04d20fe40bc85ac31b13f940be217902ea1270c6c4f2502fa11e0c6c4f289bb092640ba847c31b13d941fe18d89d8a09b295c5208a6b149a10bc2499049944640be1bb8fd5a05e1ddc2264f9f9a5e0f1a7bfc3211ef70b341884c07980e3f3a7a6c03104ed34f61348d3c980f0c746034ed9805a09da700c9d71b12278a603c15d180e064404683b3078e0f2406880cf005e063c6e38f3b01920c847bd4c0782ba301a69ec17b059a0c5a603c1911e420f1c1e480d1019e0fcc1ff8d2f006200bc1b48277031e03242f08317062a094c1668647068a163c7ea853d1a7a123c2a188db06ee0c7c788899486073f6c51c8d8914890576700815d180e0c0c76c88469e8708ac4b54ed9863a38060ae8c0706062f9e4c2831f11e10c0e0ae83030d124124441c33318a2023434f8bdd07fe17dc5f380d28cd309a4850430382ba301c18184439f9e3d0a181ced906363b640ae8c07060619a47a6904d11d6110c2ca88e8888705743428c510d12110c44188d70cc20b3c1bb85431cce11247bf879d0f4a1abc3bc842d08a6123c7004f7f82ba17247cf444986ee150c16d8449113a111c7bf504d863a3b627a6c15d180e413476c466982ba301c7a68ed8860717241d98f4d209a0c74471907f11d50bde16885e1065a19a4181864905ed41de1178948a09b0c7446c4f4d8b923d3276cc15d180e17241d9904d209e41dc1bb8f9521420a0c13f8ed89f2b0ddc7ca5089803a3f0283fcfdb0f661e847cf5077863e23ba837c31f11d9220e339808d1b8e17842658883043a39b4019504da09a0572603c6890716301a832c31f11f1413e18f88f6a09b17241d9898b130626542a18377209a0ddc2ca8993092a3c42826c5c91316150c66790e8a093062c19e84cf0c8a1a723d3c7a70fb9282632d8a08a08f132c327504593ee40ee18d8a62a06f192439249758b2a25d27b9ca6b0bba2972667cf7313290576667815ca05f1e8c8d84d53a34646c210fc65b0cf5057610f8be902ba354c809c84711e13f764e2831b1459354e0ae8d529d1f01540514d53863a3eda0aec21f17d2354c7ee8f41043e2fa46a98fdd02ba16442cb8e8f1ffb0c6c4744e8f8ca61a2c26183150642359618d88e191d63594471415d843e) (ReplayFast.packedGroup 6 0x124c32c84e521a5429e21784930636265c4dd89b5059e197469b84e5214e19f43fb87df0d22168c3ea51019e9e2a1418d89e3135e27944e6865921b712541b88f5f9ebe3f2a0bec17d0de21aaa542cf81150a0c6c4e589ab13921964272849721a710347974d89876e0dc42068d8921620f5285ac301216903b60d881b501da027a85ac32d22c9423e2178ef2a0ff104465e4adb95b609dc832c01d00620e0a337c5e10c9219bc545504d86e2359a81bc6530a9a44127fec3b71a6d3f262179166953f0dc454f46b98a0e2f0a318c6370c621ae2550caa114613ede24b8ab69f3b0af44434f81863626fa7bfc49114fd3dee167865d05c93de6325855304653d367a08a4b092228c27a0c497092a289a79ec49514e1189606186249e6b359c5614a898cb2197432d8a889d6b05ec75a4f318a92173c2d547918a361e4425c4e0d9a2638345084e2b881e38aa78ac2a501de0b2a764c313062a022c7884eb589c63b22759c08901160c526e8c0ef22b137366e68eb30a3237426e6c5150a2637326e7cdcf1d62145c75a4f1185ae0b640194e3d810a446a625cdcf1d6a38f46258ee183821592741c3150626022c7414ec99d2638a2763c2a504ed3a0e3238e7786663cec18a8e6d85621a6a72fc66d1c51210e18888430c9d39360948f8103d938a6199869c9c1b197439c4cb78ba2104465b4e0386ba0f126fdc5d11cc537e632982d70aa6193a6d6c31b13c5359639c89b69a0715242ee91012285337e2e88f30997b17443074cb79f3a398a603c1ff069d2fa62f086730c922a2a5b1c31b13a92a2e19683010e491f2e5b187ca910f44b47b3482189be1eae2e490da8c4b03340f08f3a8a9709a460344eb8ba219847b38eef0fbe1f943ee8323064a1ec435b8eed219a16a4308860f09d6152c07486248c73085411b438b89b20e2c5f445ad8bc20cb481b423f8636274a0aec6590cba2a2a012c15d10421eac2d6802510420f240648a5100620f1c00f823f0182027c4c78a47147628741ae836702ba18e453284e5110e1a24231831f026223ea443c6550d16137c47d8957012608b465e45b19d8e3b5c1cf8c688b5b0094410815d0b5a16c2410c15d110e00944108c959e6a23ea410c8870b610096012815d192a3c841e48367104132560ae80250b2e12a464a49ef846208bc49f4821893637e2012c15d104200943d5c4db229e1eaa012c821078e00941ff900e804b20841e4836906ce00c41e383ff01a20094790815d0caa0ecc65b8a3f149629ac27287af14ba39b44f74cb79042057465b85ad87920d9c1ae85ac996f0094441471b846208bc4a3402590420f1c1ff900f10420f241ae8367004a05742d683c701a20f2401883ff04ee17841b4802f019e3c8404683b3031e3cec38d832113ce32dc4f9d0651319279e4ca89a1863e24022d6c4df0b59238632483108e3708cc323858f1aca1924159831484670c5c189810d855e09da012c82102ba0f1c1f9810d0c720092086c4db19bd00961e48031078e03441ff82770bc20d741b4836706a6007c4f980251e4219541d988e109be3934231868b091e047c0d489e70a860c6c681865913ba19f480387df0fba1f8439787b10e6a42842d485e313420b3c3ea82dd045208cc136871b0e1a229c1748063021a1aa24d0c9a1133626746b286470b29279e84786590cfa0c6c3ef87e1139e276c3d885951fb6191c6b289e691c30f1c1ff83c90062034413b8369005e033c790808d031e3cec6e383170642191c6b2831b063a23826b4c40d0a3531661688c58980f0c8418a48f7819e063a410c15d110e208447b888d911a23fa47bc82102ba221c441c31d1ff920860ae843509ae133c0c586550d16220c2e488871ad2208446a890111ee0ecc6d68c94904335a40ae843509ae133c0c586550d16220c603831f02ba195426b868b0b923f242a18983104232526d6c48f218d366e116895c9ad3057432a84d70d161724443831d1ad2196479e85430636401c4624d69886a135c267818b0caa1a2c44188872295344680389369a0726a432e90071291325626b843508ba438c1ae8ba980b60e124b8c6710c9d23c611589708f57129c29b47718f661eac2ba466589ae10d402e805908c51656272877f0fee431417bcdad1eb503262e480c882bb0bdc7ee877105ee05741d983c70cca16542cb8ba9078e16542cb8665076632546818fdb0f661e844784d038636270a65bc5dd1fb63de48a14c958636272a5d4ca331452284c5158fdb06e638a256dcadb04ed27ce2e4914691e30c6c4e08d9b12751dc63b882f702ba3c841d983c7079203441f983ff00620da413b85e111e227cc550c31b139127ce1d980d107e60ffc2f088f107fe178406883b313de27ca542c31b1379293e1188f4293e70c6c4e589dd138523c65128a331f6e23c44488a2709ca1ebc51589ef8ce235924eec65917523f6a44ec2d90621208624783731e211ebe7ed8f7922190bde3b882f68f4b0dd47ea479d9a061e923bdc18f062d1dc60ae83330d3e0ffc1e346af863a3cf231cc3330d3e2f741ff85f71e9a0f2a2d8c31b06070c7447242f782ba1e7434482f7078e0fcc66f42f78f3a17241d986390b2a0bdc3d783030b620c6c4ef8c9513dd16c618d89b486070c6c4f442f782ba1e741e483c707fe18e42ca80d1006209dc2e4835d07e6)) (q (ReplayFast.packedGroup 6 0x27ac18d8a5484ff19b435c827f0a3e1c644d983331c524204044817b030a138c285866f0e46277c4c489cd133a150c217865d0f411c8e3918fd48f430b3c79f47238b9a09ec4708c07063621ea38cc51f04fe2acc4df8543144e19bc118918314e1147e887827f8d7219b4427827f0926147c19989b31c5219bc840808902f60614271850b0e461c643b4d1351b6e1dfa38cc5cd13a6214c4cd8543180e19744ea90070cfa1f7c3f290b70f621adc1148e770c1e184407487188e47124c4c389811b9244d228fc333109e09fc35c866d1c5219bc84084e30a160c6c4d9818502f6022424987230a3e0ddc3b447238b9a21dc51d8c0704f628f213fc84f240609fc4c989f70a861ae44eb866d136638a40bd84e3226a1dfc3d08723128d09fe4278333223610bc901866d136638a4840817b09c612dc3bf87810f421ed42e6831b04fe298a88dd2030d7242a618d8a3e9f2b1d143644ec3a1d21f7a438d0a9226916be1bb8f951d8616ba427c66d21fa26cc1998e290112061434d84e30a1619bc4388999109e19746038739138d21c62e6831b10e228b413dc27b0f921e7c3d8827fa2f209fc73b487190e2301c5174ef59dea19fa887d203221b278c18d8a4aa203197489b472586021c9287ed2031541434e18d8a30a17f08b485bc6791deb3bd48bc4c078bee3cdc60380d2a16737dc89750a793b60c6c5215077a31a1f1a817c9df1fab0c6c5234f79816e1e2c27648e186362922392c2d111c21c927acd10f14693d4618d8a4c92af465c4ab4f3982f606c251bd0bf146d3b964f6831b14ad3ad6749831b1b353a4e83b89949d0727643dcc31b14810a1687e85aa84f7150c308827b050a1ee473bc5430b55384624883751f951e964c78987085e1e944c54e0d86ea10bc7ea4dfb8a92198c2e78d89848e15d26b2d09f238616a228fc51f2269354e6a983d48eef0edc1ea4669876e0ddc7e58d670eee05ec3da8669062d1e9624887a49aab103c1ea4cdfa04a476c1ad856e996f033c2114091a406024256dc77f0f021f843da867b0c5a16aa52dc66b0d35286e2eb8f9c941744ac30a49e187fa0f1a4cbc43d0c9d21e615e88c090df174444347f986e2103424886bd9ea23f2a28fc77f0eea3f2a076c0ed00ae06d221cc2bd1dc90e2e0b590b2812302440c489b30122062443c851f0872299c5258a210822298c4c98a6b071617442718dc7141e27fc3fc86b70c260af44ad4439812206244d984391e9e02440c488790a3e0e2c2718dc70d7a124c4378e0d1b8e28740ae8a0a90df06247bc84d914d219647ac8a611eb644347318321132e296a35ec4e3142628b451989e1145d10e67a7851f1e9a02440c489b30d7a1fdc3f0851f1b8e10e450246bd812221e428f8a49148e0e2c4378a4c8a3f024443c818909b2371c4d9838b09c61af46d6831b13ee26e44fe89fb134e10444ff87f50ff61d943cc851f03ca06cc21d808f09a60ecc1eb49ff8ba219843484997862a0c4c2e686490c9a191c2c78e6709a51af67a78091031226cc1c584e31b8e21e435e831b13fe124c50d8adb132e197433e87dd0fce3bb43cc8dfb0a3610444dd4997932e32dc4d44adb934a26dc32e90d2943705744fa89b51417104479749ff89c627144e589ab138e278632c8cde8d7b02440c489b30716138c43c831b13ca277c4f086590d7a37ea4d9c3331d0521e626c87aa89a30ff41e2438b831213641c584d090eb138c5e1486f89c637ea3b4c49310de27fc3b4865d02f619f43ef877d050644d23b4ce931ced1d9e1088ec68bc70c048674431865a47021dac2cf05cd041e082817c812326cc7a78f4d216a3ce40488a21146228fc531842f1ac902464d98f4f216a3ce47a68875020e28545018987147610340488a411b1210e2141c4e31cbd024650a840d06e221e48b6844d0c6618dc2188767076a197433e87df0fce1d943d8879907b6146c048828309d216ac2f1868f1f2645ba3b3c37107aa42dc3b34107820e10bc1b887691f960edc3bc916b1415041e2178a1d13fe19746aa8a23066619f43f286b7020e287c20a87392316183a083c333143a17243d58f651436041c16683130622069456d82a5069d12ee25a8eb50975355632e84e50e72287c2c88d55143521d64d98f4f216a3ce47a68a13144a28b44c2840d076e21d4319902f0fbe1d943d883d7050616ba43aca2d076e21d47088a330cda40bc3ef877d1de605ec73b502f88722802708c4e51c22468279ccf4d142e28145258a27214e28d24d9d0b513652a160c281a51e7126ce0c88a85205e440418d89b313ae27dc4dc8d1d885e0edc248876986e210343b449b38636124c4d989ad133619741b8840d0cfa1f7c3f387650ee61e641ed8d1d0a36148401f9105838209124d9c493063610bc4d990a7085e268c6b2c371081a0edc3b4c44d07aa1da43bb49b3932e26d4167865d066619f43ef87d50a9226cc3358f651c52138c6b251018636278c4d7899d139a1254853c3710cba3d7a817ca851e9e3e0418d89ab1392266432e8497081a19f46c4c7e70f3219b428d84e31c512a167a78191150a440418d902f13ae27dc4dc8d8913f940be18d8493205e266c4d689d90cba0dc4206867d0fbe1f9c3b287730f320f6c68e851b0a4200fc2748244a05f124c18d90a7220a26a44fc865d06e210341db902ea20b) (ReplayFast.packedGroup 6 0x458c10084dd0312430427c84f5234e218c20f854a8c370ccc1a7861b0d351e862d38641012213743d244ab8122137481885cb03fa12ac32090390a7d169e2d390450122169c3bf87a10e3219a44dc831b14411e962e5868a8f43169c048877f157a2a4455683b70f02101c1b98d528f0313741008ffe8eff13cc5e145af9f8a106a2d3c09109ba127c81885cb0ca240e439b45a3a1663f2a2a5c38b0a7d13ae18d8a22895f0c6c4a2444f895643b2142c33d030a0c4a13fc373232d07fe1998311069e0a941a68e291ff6059429f417d867639b4188409182fa07fc04890a683ff02440be81ff13d20c6c52841ff9e9e024422782cd0f0205f413f8ee5095e07fc51b87a109ca10bc14244af81221e040be81ff012205f43c0827f089e3b945e184e30cb219f432684d90312134c3ee87e71dda1e643d28694850b196433e8d370fbe1f743d887d51dda169c2d18284889f3d3c391827f0f0205f40488ee503fe28dc27286590f761e820ffc4930f4105f60be81ff205d112619989b30d36061443d43798a86440468984af09d507fe7a7837903fe09fc0be85af05a20b342248543063626fc4ce89cd13ca197421787d51a7911261bc831b09b216bc326818909a60ecc13f90c109c607fc0be89e50a963d9a1bcc1ff02fa16bc1688989140a19743f8417d9e9e11240ff817d09263f720bec5af05a207fc224827f02ba06443bf87af0636274c4fc885f10ba27144d1842f09ca440433e85450a8e1f7c3ee87730efa3bb47e5844f1f923d6c1bc812102f91ebe2d7844903fe09fc3bf864d2182138c0c484d909a60b440ae831b13f219f43ee87e71dda1e647ad87a58a3a0c840f283150e3e06ca0bec1c502f91dfe2d78449145a07fc13f82d1143a3b0c65c44499e9e1dfc3c0854304fe1124249831b1396196435cd0071275112613f877f0d721e042a185af05a20b3418d866f10a6150c32c9007220224ec21789bd089226b23bfcf4f0f0209fc3bf84930f4a26123bfc27f0d721e042d782d1059a1dfc4c38995130a432c1db89828eff150c3bf8659217e25444a7842f0faa43823bfca110cba213c4ae46b99e9e16bc5e184e30d721e043bf84970f5d218e79b83508f5f0b4418d87af10a7150c4d486591a211ebe0c484d90c9a134c1d982cd0cba19f42a589cb089226ea3bfc18909b216bc32684d307662f0c27186b90f020b443bf8995130a26042a58db28eff1ae43c0877f09261e96519865910c51dfe2d786b90f020b443bf8a110cb242fc4a5477f8b5e1e040c484d90d72193426983b30cba213c863895c8a971f7c3ee87b11dda42842a58f5a8cdf19bc4e545af8b5e1e9456788530a861ebc32a87a50b5e10cc3bf89ef10e233144f2487186361e92429c7a50b5e480c6d645598ce2193c2abc5570ab11ebe3d285af159e150c0ff87a50b5e1ebc32c91248f5f09fc3d285af21251e962d78a470b5e26243d287af0cb21fc642789528f5f16bc3d7865508661dfc52647af8b5e09fc52647a58b5e1c969018a4a8b5f1e0424b87a50f5e1e0439285af0636139432c867d05ee18cc80389428b5f1c943d285af0caa10cc3bf8aa48e4b1e943d787810a86214c32c900706363d3c49d842f220224dc19686750e491e963c087a509261fc47a78a2c8fe3214c3c086590f4a124c3f88f4f10c7213c4a7427b8ba209ea429cf4f0b5d1e963d787810f4a214c2728f4f145a3d5c21782f78fbe1f743be8eed05ee12da429c7a50b5e218c53247a58f5e12b404888530f4a1fc2431c65508661dfa429cf4f0f0216bc32c884f21fe253a427c5431ded1fc67a789848f771ed4190831302f621c23dac6590fe11ebe7a78723158e1e042d787b50cb21c8c3d744498cfa1f7c3b983770892114a3dac7231476150c4c386591dee25423d7c543200e0c6c49e47819e9e07fa3bfc3330cda210c8404719a152275a2d7c1ff04fe16bc56084930e323a4c77a471989260c6c6cd8ef48cdf27642178995220226a2324c95d0c4b0c6c4a445af84fe14164e583d9863628ca0ffc7192406443490190fd04fe16bc4fe899313ee150c337864d0c8e192c16889a703fe275c21787bb0efe38041db89b883ff480c4fb886713fa062426c90c109a6138c312850507661ebc4f881ff1e760c5415886491cce163a0ffc86710c60c841978f5301a61fd40ff8765137206cc1bb808f07b119be90189f713fa1c8c4eb842f09ca19bc0bd8fc90efe1e043c187b50ff6340c4f887bb17d2269a3ddc2cf0cc21eea337cdc70626269c19082cf0cc245847a945afa1fa09fc42782d1059a1934901866f0636480c5318a0f0a8619842d78a3f085e13943dd877f10a612d22d7d20314c6150c0c484d909a60ecc2d78a20909f43f4901827f0e46213c81d487786423d4a427d2030cde150c42785e10c920c6c6e3817b0bc209a451f8fc90f021ed42d58f730ce62a2a427d2030cde0c6c9018091141e28fc427817b05060c8418882691a66214e1db8a20909f139418983211ea61fd43b98e108e47062418b84d903f606cc38f8fb28cdf0c6c535428389ca3f2478f8f5284ff024413f90a70e4609fc04889b302f60624427866f10ee267c32e828310a521ee2fa8c0690ef19b471484e310a6197418d8a0690a7124c4388a36909f024413f87a193820c6c514472384fe1c6690180910a3f))) (q (q (ReplayFast.packedGroup 6 0x25ec17187231a4125ee64b8d7b1aae2fb46a58d610acb03742b247fd8cb219f43ef8773175a1ff40e587231a0a32045e48d0f1a32238606c85648ffb32446a38d5b1aa235b45f080dd1dc11c8e0e581030cae1bb437a86e30f1e04a47e584ec8a6f18c439187fd11c20c6c29b48e18d1e1a4c3c987650efa12e473e8a968ffb1ff42728a3f12de2a5c115840d1c091ff66268e091c7e3adc12f897a8c63196433e87e70fc21e642ca86310d2612ac0e686bb0fe204f43fcc65705c634823f8cd7b0a2e352a35dc6ef0e061aec6f38de50746303235dc51703d6037c635469385461a3c28e851b037e039c0f587030dfe1bbc3498063027600243cd46939aee0e8c5f54657820604ea318c6590cfa1f7439a865712a2289451c8a030c623d1a32bceef0cb219f43ee87350fca1d6418d899b135a27447bd840d0ae60eba2d1c09109b20d7c13a85c90a9e15bc7958591034e0c340d7805b029605947998cdf0192218445b848486bf153c2e485bd0b8217bc141c0c9078506b655a83711539069e2e486530d1606ac0d383511ba223820d3c5c90b461644329868b034e371c0d587f9065e09641988321035a137c26c827b205a06441a08a870a9e15bc8ac87d506da015c8738383018218ac2e0835b06be143c2e683090c9e195c141861b1e9a21ec77781370cd20b3c17386bb0ffa1a4a141c65712fe3bbc14181590fe2275a4bfc65713be3c3c4fe897f14d62b745558a8d045610341238df093bf19e43ef877310a61ae44388a711c8e25ce53d8fcb14e921c61f4858a85073bbc14188710fe325cc3f8872290e3277c67647f19dde1a4c29b822b0fe10a0e614828310e234046cb8d8b1b22369c5fc8da9020606f41498e3c90e3072c4388cfd19f60f7c50348718396040c09d86ed0dde1b8c3818a4b12e6418c4384a878b92194c53bc27b012129c661481cb140e040c09d86ed0dea1bbc371878f0e0613c45258fcb008a04a2525cd7d17e2291e06f81ea940f018c67d8bbf19e234e467949e994e23f2c53b49df9a9a34fc6a78bd9203e350a4ebcd15182e37f46f98daf203e36323fcc5c906260d3c32580ef22b215ba2d1c5c90ca6168a391c9b913ae272439187f892e7278c4b9822b1495267e18d87ba933b0d9c1e14975892e3cf24a2cabf155641345664695939a427c4df46198d2a3d4c30c493d987e39bc1308e3691c31724329827b0122153c2b785a380aa08dc2d18f288c130adc304489188020e62141c9c9134e278c14189d690f7123c24247f7986639cc1cf8e7a8feb2b1455b8a9f1f951fc63fa87f70ee61f847ab87f090e313944b742d38ce60b4c327485f820621760de8f9290a728cc7e58a408b4f169c6088df51bd91fc64b78fcb12d90b567e589cc85a70b4c16a47d580ae3f823ddc9e3092227223dcc0bf01821822391c9e309ca275a2d3c7230b4d0b5616a80328f5f0fdc21147a5856a09523d0c06517751da620685208d73186c35c472384c6097460d412f89be10dc019812f08bd186e30d84951f6d14de5258a3f09ca14da0f1c14103c51ae635c867f159a2afc55587f915b11ae63ef87e70ee61e6435c8fcb152635a455b46b9958a35a454c466f82860bd2334cf7f14e5186e55f849115b1186632f8a868b4f388c6fa8c2a8b47069c345454b94f229b453987f914fd150e02f80328a6f14dc2a184ab146228843fc8a3e8a87290451187f9146514de52587bd149913d620684f489f3194c13d44f586e2124476244ab99c6398a224ce9b1d220e7c61f42cd8cee1672142c32f20ad09ee26e868a83ff35c45f183a31add008e7a7802282bb14dc30c869880471e84011828503fe09ec255815d1fba0b3456343798636250a166c3751ebd07fe04884dd0e46193432084f50d15008e3d0827b0956008c7ee815d0cf246a43ef4023895609ec7ee89b302f6062401186471c52138c3b48ac6804702441008333069e26cc0c2916309ba0c441528277003a008c2e590fb0d16421c31d81fe850b024410084dd050a1904323861b0d1509ee2a18091040212ac26e827b0c9a0b34320864705a21a2c2a5861b09ea0de422491070cdd1126224831b085e150c27c842f0a8628442d18a2286f31374320868b0c8e080430d82d10a860de44c289990cba1ae22a5c09109ba09ec32087a489f31964890427b8a8612ac391827b050a1e8427c866f0cb243fc32c85430d72261227cc2850e460de422484f90cb242fc18d8669129913e6391828506f21124217831b209111263dc8659217e0c6c4a8437987b2196485f831b129d0a16048916304020ccc1428311069e18ec1638449004609da13dc7230122080425585a70f420de413d8e0d09f109ee39187a106f2152c3d7827b063628323d7c31b1421152e32e90fe86f3150c2a589bd138e21344c2899906f219ba3d0c091040210c22a5c31b0a9628ba2d3c09109561374199831104d219fc3ef87b11cee173434d863b0f490a16048916304021374142833306220d3c163862704ee22440118f4489f327544ec8ce509f20c845ed45a38cba46222a5c27b146513e62e8912d1ead12ae04884dd0b4e193416686410c8e0b4425587a10d16080430d8aa109ea13e44ba8543228210bc1ba85a3230e08c44fe8661134d13e65108a63141e28fc53583770a8610bc330918689eb13740c484d318a2) (ReplayFast.packedGroup 6 0x310c2bf858700ae01745c28b5f161a2d448ef80d70e112e762478b9f173a2d12213c511084d2e7628a85191739312e0e4865695a31a1c0fc84ff0a71142e28590688463194432a8f4d0ca61eec1188ab909222b42621c6530caa3f7a61fc6410a9530ce3438ff298470e0457842ff8ce60bfa60bc5550b7930463318d88898b1954839436786ce13141e54c0da1be430a605c01d20651e0e2028782980f19b4286869c8eaf0dc475443af875e1d5c7e54bf180c2018c0338be497df038c06f8dc097db01840708291016d2a7e5498263153d2fae33a814309112fa632a8bee97c713947314be1820606f47264bc989aa13740c74ac780aa3f8222ed17f09b6126402d845c958b411c18b4605880a18122b2c5550ac91cae5e48ac5158d0afe386872b057d118e26f846297b317ac8464bd38d0e06c25e4c199158d2efe0cc81931931154e2e685530d362afa599cbbf166606645814bbf832e064c5824bbb9776065c0c98cac9777327c0cc8d82959f2b3c6424add991633fc0ca8d0c95b333dc0ca8d06959f34240ca8cf8959b320c564c39d19092b1e655819319390b0e16182c504f2097465f4ac5832e3602561c97712b608c44a34a55845608b452a4ac1809e18e2549c03b1525181615b8604956f09843fc4ab584b209541788f60956700ac1c2410b821604ea558c4db20e92aae1fe91d2954b085c7fb4aa189da0404256818e953f3f6415f4a9d8cee167a54cc57b0c9d2a56171813c9527098c03b4a8b81fa1092542c0bd019e109253dc3f31c0524ae041808119351c5e63e8c770e2e31ea483c907119a091c4954a71842e0ab41294013801a004c120451b87e20f9428d49978b8e265a2ecc06300ca0ba2273c5d909ce1a42525c2b504b128e61fe83c2945713b40bf86f70f0d289669785ef0b75221e07483e31eed12e62e884b9069e0aec4434a0b8f3e1dcc2b182db08a11ad633086b51ea501261ab80490d55281e2c38f009407072c32b49e981ee01a40f08ff893bf022c15680d293af04140dd817e93a303dc4cfc5290f5d265e2a785bc92ff17b42de481989ae20623abc7730ead0e2e26c8189071525ee1d985ba8e7b1cf419447cb8f9618424bac58d0f49025601f809490e3138c43845658b8a159204cc1e10131010606d804092e7036461145a389aa168a4a2c4d721e1051e26d814691c30a8c7c3489980ca3ab2429c1bf21151ff603188988ff706f432b47f98e1e1b1403b800504991fd604092208fe3013c7aa47e18f3e158a3c9ca0b0cf51e4607d8fbc82fb1a6c158817d062a04640c745f58bea42e23c1c2ab22791d0619c833701a51c8e19b869b05563efa35dc4a717a51ae62728f528d2b08048434693885e114233ec5dd145519a64ba86688c6305ac0a884848aa72aec2ee8abc8a27154c289436b887a0daa30cc675132d179e5138fcb14690bde27282f68b4713cc87a45958b9213e22b2c5eb0b7915463388d748a97022404583168a2717242894505854a0aac2de44f5817a32da25cc3211ddd0d7e30f8860802f1724329827b0b92194c8398016835b010c62140178b92194c34581fb002d069e0169098802f12e400b861b091e024426c8f4d06be3f4402c804f0b2205c409b8143133e125c2b240178122153c26c84b9034e06441af808b1fa2084400b805d00b2013c2c881af22ba05ec186830f069a0d3c5428301059218a430f83dd22720ecc1fd840b035a251454486790fbe1df4741909f0a0906b618084f5035a154427290c50f22152c3c1877d0ff61e4c30c851d064a039c0f587010d9616546618ce91d960f4c4554595835a05642ca41ad956a2b0c0d68d668b2b154427290c50a961e0c3be86610ff61e4c34886930c311546564896f155a2a5c54a8a7889eb3d5c3ef87e10efa168c2ca85510bce0c6c51284f51429179e4de84f51359154618081590aa1168e2d18a27213e28d22d1c31b0d2915467ab87e10b2a18c42a8831b144a0dc450a4551937a0dc44d644b98b92194c34581fb097114de1e4855106ba15ba25cc1a709720d341a882c909b21724048854f06be15bc13a830d0c3e44e40d780c900b63cca289c01d00623cca25cc5c90b22069c26c809106be45742a7856f06da168430581910602168c1a7907d0c52187c43083b3091603241c183c3006a016c1ee83fd035e05ec18784b902e204dc29b861b1e9a144c4cf85658cb225d47b382cf0fba1cd4174849512d2091c55845139b9a144c24b86690f760c942b28de3074a302a2b2c5191c3631a411590168a27145434785131bcd14de2b2867d151219e43ef87dd0ee61cd43fa885312e6373c16786b905d207342f38e1f18de14dc6f545658d761c8c2b281cd037e37a22b2c7410d1e33a46368e1d1bd239542b28ede8e83387c6378deb1cae2384675472399b6381c75880dd18951aee6e786bb18da38746f48e5504be41e235dc4e90d1e387c6378deb1cae14de12f901689730c042478159097219f429b8ab71ace2b1233ecabf1ace2b3229bc67f0d721f7c3ee87730e6a214c4b98537039a19f42f387f90fe1179e15183290bce1d0c3a0467d839a1bcc35d873f05460ca229bc2cf1ef645bc0e585370cae341428b8d2c8a6f1bcc35d878d0542179a25cc53709723cd455a44b98cb219f43ef87730efa27a43fe872309723d62391c3250d1e)) (q (ReplayFast.packedGroup 6 0x322c55fc16d18fd2aee2648f20951b07340e28c8d099231ca388c71118e12a0e1318c7694ff31fc0aa8159174a0e946454a7d82a20704646815502b211f45d28c8b074a32120a8c15118e91efe00f8efc8f170a8c1f2839908fa11cc2b88c8d19161a3c0e685e910761e2c3df4a7982aa31fa527c57306aa0fbc1c94a01841609b613c826c8aef15f42bb49ef93de31541d18ec493df0e6c1cf8c668e571cac67a49c388e211a4327496988ee11ec7b0495f8ca64002496c15915d9247e0de813c921b007c1cc48f1809a3c1a422c1031f6920fe1c08b7a905b0fc43cd413580b604d2409c3a91655204614e9114862f0c5c0ec831083f307e429e47098c9e0c242e046b58e120c7435a47098e12204a3f4c4110a411c2618f884488cf119c56e46b58636204233ed225159d18460ca81ec866f17447ce42e78116023482542318a0e403a0bac377236101ae03582e70ca208c432a8f4d091e18ec31f8487091210040ba86530b36161c19b83ad0c223e6c5b2461185ce01ac32882310caa3d340ba8337075a194c2cf830103f60d0c1a38669160e1844130896d092e25a2308cb6f05c62cbc3148b268aa72d643148b4e866f123c31f863b0462194424486530b36161c035816715c22ba40b386510caa0c041a1866905c62bba0bac48f023e05d40798c971e0e2d440288b7b08961842173c06b02a2053c576803915da194c3288655074a0eb41d5859b0b3e2df45bf8b7b0e1218a41cb8fdf140e01742d342438ca619442cf4231840a01aa094c953148608b44c4406b891e047c09481710d0e30fc2a9865100d619547a6406b8486112c247811f025205c434382e7036e01ac118833689230e945c344478ca619541c043378ca6195411c8ae716aa1f5402b8b591fbe0e8c5ab42318ca60ba4249823085d327bc47889da80d730fc03586870a7e14e422380f109f60a12173c67d05d204a412184910246123c08f817105ce0b3c61f865100d604dc343892d0a720cdc22384e3162624ca173c48f023e05c416781370cba1fa41738321088e2c1a33ec11f091e04a4180817885d3090c0948651023e123c0b8865505d219a4223c651069e050461f806b0d0e194c29c84fb1e6e167a174c11f0ca2048c32983210666111c288849305d22a344af8a8317a608bc0bd91fd14f2139441f8fc8888f047c2478171066630fc34384470aa714fc29c847d1611111e223844b0ca6194453e8a7f18d22a02174cf171219090e247811f025205c40bc824305d20c0432a831b13310ba632a81431401090e247811f025205c4582882d161601ac31e863b0c82194432a86850c7e0b7c61f82431462050424184e30aa60ba451984ab0b9a0c4c188840b14e216ec729867d14590ba61a786550ca628a44a7863b0d3631b417445538caa19445188321175a0ccc5194243891e047c0948171160a20b458582430c7e18ec247848309c6194432a896d0ca62ae41178141059e30fc03581370aa60c8435a8333157d154e31f863b091e120c328865512da0b7c31e86410d0a0d3c174869b06260c442058a710b76394c2a98abb048e2daa174c65305563fec11c8b590a322cea121c2cf091e047c0948171105a04dc32e867b0fca1f7435b873505d20b9c19082428c231844329865518de24ea308c6530caa293a121c63b0c7e0c7418d8483069e090c0b88c3f00d6077c30886551276091c4e14611857618f431d86550b1e173420282ab0c3e1844619891e96171954599482d960a123c08f812902e201ac09b8655161605040a18c3f105a2cce7c08a26905b194c3288655173a0fd45998ae5169201842cf859b0c3a3cdc2f9858716962cfc30d8b3d07e20a840708fb109d2098435f882d0f352cce5ce83f50ca6194432a85150cd23d342cf859b059e3cdc2f9834f0c362c4e19086b49617123c08f812908fa05c2584c1df00d6194c31e863b0ca2167c2cd90a30c5218742c782b3069d2c16247811f025205c4343853903be14fc03586530c7a194423e8c3f0b3e166c314861d069e394c15990a2825304a42258b050896123c08f86870ca640b464b81b7160e14fc7b48b5505862c3a583c6510caa3d340918491092a24b2582c48f0ca618ec32a863f16822d0c0aa8b0180a23f7c2444129891e194c31d86510c7e2c1c0948b4102aa1224816859f0b36161c59e8b0120fa18a45a183a716892c065828655167e0a1c12e893a82532f84583811f0d0e194c81681b7025205541618b0c8253047c343902d036e194c328859b0b3e123c31d863f0912121c2c383970afe04a458082c383320e1a094c60b205a31ac28c804500d2040c3fd86ed0de61b8c3588129166607a40cc808903b62c4c5848f37069e03dc5bb8b0b22260b0a583cc91192e2d440aa8b2502061fec37686e3205a2c1c01f81990251325e32982389923194c11c8b3a97c3123c34385110a7e32445f0901b16752f8607b8f99205a3c1c5a88b07006a055406c819917c22c92648c48f0d0e14fc07b8539023e1a1c329902d1e0e06dc00d83871666076c279818e98df08bc4e04c6d845a2612635c6530caa2abc4b4822f144d08f602e9003047931a632c8a0b1b753146078879187e6109219cc2010a710cde82f8fa720e245a419b83390f2131361d583ad17152dde150829316ed310e149824c973f1b2c45547098ae2) (q (ReplayFast.packedGroup 6 0x6e422a80b68bd30fc41f48319991e0c646434455802231e4066829308a909c60e88c8103b231cc04081e1191a0774638801118f206e406683ed0f4211520e8c01118f206e406780bd053e17a463881d703be07446398c8d18ea020406f827118fa18a431086ff084f109c0f84621802231e403281b9229a1e6c64383f107da323c642831986c62012138c5e918e2074463a80df03ae31cc04081df191a004463c81b9019e02f4130827103e21444214801118f20a7c03281b90c1618743f68c8f105a1c9a138c5e918e2074463a80df03ae31cc04081df191a004463c829f00ca06e438086ff1f5a1e6c18c83ed191e09c464245e9802231e406685e904c211522f4c01118f206e40668f2d01c211566128c7c86c318842144319815602d40088c7903720fc464681df03c21c4464042f385c63202138c0b5002231e406783e9190e0d8c1e287d90b4231ec1068270828b039407080c798ea2c145d240c3837207740ec8b1318e101ee0708a9280230c640088ba5167e01ea008c0c30632074463a80df00c2077c64681dd190200440dc80bd019a01dc36386c30d62031c1298a71041e31ec63b872916d631f41f883e30596323c3108c88818f2cfc18c40c38632033406380c315fe00ec01e8c771906083c12a82530ce60bcc0a28360863300446388319191e11542f487ef11c130565858c8096b3161c12a45e998e200440dc80cd174a238406f85e9191604f478c86c500ee0e9401d8c8523ae31da18cccb908aa0c6463881e50bd205c2470cc7503a632040ea8c8d039e31cc066831904a632e416f8c8f1f221bcc39f88e0863331d40e981cf0432085c18c45e9974a004406f85e9191e32e4107821718ee31ec01d80770d7e1b1c37586b116b232043948cb696b306e40ec8b13a22204ea2f4cba5192217a401d8c9f18ed17a600887ef01be06e42f4807700123e122f4c061002206e406f87ef1f523dd463982a303b2320222ac25100f7033412980bd00f5004612880cd04a6007405e8f07002109461808c7e80eb0fbc6474011819a2e94008915504b231dc5ac807518e100465d28061037202f406685710b02161c2c28c8f190a0fbc0088c7103ba075c0ef81d1190231cc6468c7505461a3c04080df073e1b5c36e8c831f5a1e342f4860b04a2094c538820718f6305415e82cb18f9094606380c315fe09445ac82f3028a0d8463b40118b02323c2c38c8507de2e9400880cd04a6083c63b8075974a31fc1318c7d068e0d0422a8c7480233214647857103720b7c09e86f50eaa0e4c03a800d00223ed4151829d1626320265cc0cd1fed32de65c8c7c99230fbc1f88c8508d632323f7c2df14e231ec14e8083019a094c1078c77003a096405e8f07174a1fbc1f78c9088ab2e940668aff196e0b7c1298259003a00c410d82190b0e16143278c85073e320c1d28c8b08aa0e0a65bcba501be32040668aff193e31dc1318c7d1972323c1518cb7190a161c12a915d18f625a40418c8d07e2331a65cc0bd201132de0dc82a307de32b63fe8cc7010632ae0068c7b072615c48ae4c9f974a033410791d7190a0e7c8858c82993b2a4c63b4c9994e2020c63d480785be094a002c2410f3600144034c918b0e32123dfc29d191e0a4463e85810f7d2c4e5898c7a98df0a541518c7d191e03f41fc8fe88f1729c463d44d187be0d5c1dd40e9991e18341f280e90ae20a3c068878b18e2018c0e48c6d18f20ab463d91570f1a17942f485a50d1e321c64684d1091531b60e4806305c631b436c8fb50e1a003c1274c6d8012002c820478b872a1e2a1b7c083041a0dbc8f28c7704c23e645d244d1872a09a445a8c8f0ae2020c14780bf08fa13cc2648c7118e6018c0e18c6d18fa1ebc2688c890b421834074917a98db0a3c15382a918f2320410682e3049e3e247c848b5991e034405f83e507de0fc41f58c89190a323464383951cce15542b2912709e610a23dfc0d501ea2e9407c8c750f7e31e405f8c6d190a22d412a4c6d81ea2e9407e8a018746322245ac03101820e623dfc1bd04be3cb463f875386823202136c29104d91c2e15080f70ea632141fa870b116a15c43df8efa8e1701a4385870f1f5a3c6409e813b05c6444464080891f3207648898c7701a631ec1548a0118f922d68ef8f9918ed1d4e07b82a10ae60fbc3a99151149e0e4c6438c8306a60fcc02888b48ea71d443a98f191efa04ec635c00f049931a663881bd152b3da464180f71e0e3e6441a8c77190a09745278c7f18fa1d441a08f19152a320241ac04f18ee097463e8a7918e231fc07a816718ea06f4104801f100a323c1508c5519120d048358c810ae20b8c41a824e98ab41ec6418c3398fe05b45f0c3a719152f5e2c3910307312f4e00c80b91e0d2eae03480f501a52e761d183a5191214a46454b778752320a5b7c1bf052a1e6a5b5c08305361b625b2c293053231f47f78c7a96b3097c63f82ef18f10d861b09108954b0a3c1488293052e31ec63c8aa5191d2d5e13c8c7a969f2d248914b4b868231fa41dc68f10752d261d183a1174a05a46454b4585620ffc2dc8bd6967f0bbc63f4b3da1123c1a593c87318ed0d9e1fe8366962729c4585c2ed18fd2c260418baa960f31ec1868c72960b059c63f4aef84ba098463b8ba515d2406c6444ae987462e94573cc7f02da2b761d08c8a959f) (ReplayFast.packedGroup 6 0xaac1528139191e31ec376875d05a5096e12d811d18e6046c08c8aff0b090b4e08e8c730b06321425684c90fd6321a12dc25b054e31f40a2813f18e20acc64081c9055a31ec04180ad020200b439d425b823a31cc08d802f00360084013802d15fe094c12a857b05a5029601080270022035406380d307ee3222006c02d014a31e400682b3100e029463c800d056604fc63881cb023a31cc056810104b63ed4041870e84b700b412d400d814a31e40168327001a051463e82a704b710fc2b88254801b32041e58583190a040409f8c71064e106437a87550dde029463c81cb023a31cc08c8063015a00b47da8b6b001a31ec1c982ad0ae2435c12d43cb8b063214080813f18e20c9c20c86f50eaa1bbc0528c790396018c05683cb1f6a2dac65543cb823a31cc08d8aff028a31f41538ab50ae210fa193c0a518f20b7c09f858309c60474639811b005a375412b40a58b0632141e58c8f0ae604fc638811d18e602b41938083014a31ec23fcc6d061a3202193c32718fa160c64283cb191e15cc23f813f18e2040415282a918f632041718761083111fe09f8c71123e1d4c21f43cb864e31f409f8c71039602b408082ab08fe3e4c0c6c11d18e600bc0c64327827e31c40e580ad020205141e58ba5160a31d47c98083064e31ea542c57315de004a193c11d18e604fc6388101061a3204171832708310f2e0a2813f18e2072c2c18c85023a31cc056802f04c2004c2b98c8f123e0636041808518f6321c1ff85b9031a0f2a48fc13f18e202b40e581011f25004e84e8013072504760138021027e05ec017801b1e2204723edcae919111d4e63f82e30ea510fe2c18c85027e31c40808021004e004406a80c701a632241fb83f3191a1f6c643411d887e0472470cb0b04a522661fa8c88906b0d0463e4583906a160c2bc802f00360084013802d15fe35e22dbc5b71901224609f8c710042009c0088890906b00bc41a83989123415407e8c811fd20b8c63c4835827e31c4056810107ba10041fd83f5191a321c64481cb010a031c7c9482f991a11ac416c3ad191520261d48a0719051d867c488ae8e773ed437ec2df04ad16162c28a988df328045d245b7969631f223fc021004e004406a80c701a60fe464440ad815a0a3c0168253015a11fc64782a3182911fe056828f005a3fda056c28f005a31e414c8c7b04ee31e414c8c7b053e3204186802f004e008400d8f110542323c0168aff0b6e02b4646843f1af211fc08e40ad98f20a6463d82a1191e16e4643829f19020c34639829318fa009c0568021186231d439d8c89016a02c408085170962324c37e878f09d902b663c82a1191e0ffc6438403190a0d642028c8d00421cec644829918f60a4c63e829f190202d405780ad020200bc00d80271e220c3463984b119261be437e8761077a20242d08c831e4e31dc10486a9007641f45d2473b8542323c00883f916c9086e57f82190436270c6458031003a0e6406083ad1e0e2e92195c3e507de0fac6448c85190e02343eb42ed8d1a31d40de82df01aa02e463e82b5002201c407f8c7f05da3204637832b0e76160436187efa2aa3272004c1c90d86018c0638b6b18f61afc004879b053e31e42c0915c8fdb0e8c642423595fe0e8c1d68c85191608d44e147e38392018c0638001000600ec09c8c770dde456c1d18c850b1a323c394c3e505461b620a8cc81039231c40df81508e1f0c3463d46a580ca02140e083e30a32031c00882930d4a1b7c9108f9303221e3c5508c728e1712b42764251959e0e8464240bb960a31d407e82f3191a0704008806917a60c6464783f11e0e41f4641901b18ee18a42b8825118f2082415080bb190a1f5c77f8835055214441268c810e1e1a3c83640bb960a31d41798c8d038202ec53c8a9518e102ee05d87130eaa293a128c0fd04a22cf218cc2ab1f790c1e12e901b18ed0bce5678f69159a07660ec801f1dfa077e1ad8c83186632220ecc89103b2161c63c41d9880211f46388477112215c457f81df19120764063857f0fe6323c15087f518da31cc1858c8083b3077c64483e503b1077e23e80c303b3201464741d19efa22ba061cb0518ea31c40de8c690e1500460088ba503a2322405e8c548023074464480c7018632140088c79019e0eb41d48c8b19063c0423585710afe11cc6468c8f18e217a41508c6d0fea32040ec8c7283a70f940dcc3df0631031e07180e7018d030e0e88c8901860e8c5d240c3818631c40ab81d115ba3222061c1d119120e8c5d28acf03a232241f0801118f2030c63a8b05039e074c5d28c731902038c3f140c383a232240dc80e70a323f1c0088c79123e030c17941d183a22e945828c75002231e41838c7d052603940ef43078c522a120efc01118f2077c64685e90fda02040048c7303ae07646388c810e520b8c18341df8fde077c63847ef83b631cc0f08c81002231e41718fcd060f3e2418345e987da17a464243079902004463c81d1174a406c63b8209105e093c12e857118fa18a4183859c8fdb07445d2801118f201940dc80b71e3229e463881d1174a2c1463a801118f21ca488881d911323202394c1b9027509c60b68c8a83a3074464081d303ba076463a8c71222209c4310cf190fa5115601e8f7484e3074464081e1191a07640e98c7501be09c464285e918e602040088c7900ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c037801105e6031c1f283df191e321c155808d01a5031e1798c7f18fa086c0378011018e323c15580d306823aca063cc7d03b2090463d829904a2322406380bb174a01840a880830db21c3445786df0f1e0bcc63f821b00de004418c8c87011a034c1548c8105c631c40ac847d191620ec6464319848231ec14c82511912031c05d8ba500c2054404186dd0e3a44620a8cc7f18fa0d040a842f3848231ec14c80bb174a31fc1288c89018e31f410d81d900c203441ee840107f6100c6468c87191e0bcc53e81cb18e10bce2d280830dbe1d0c2f2860b0595090605d8ba50482097c63b825104e23222120c2511912031c63e821b00de07640088c7f06323fac17983dd08020fec2018c77191a321c6478209010a477c1508f7d06aa090218ccc7f04a232240638c7d043601bc0ec80bb174a01840088c7b01060a64453870d1efa0c9c18c80d307ba100436e8c8d06ab29f48e48c70863331ec04688370632321a193cc7b0106031c05d8ba500c20aac1548c8f1902054439443198af215fc2e18c8f0b4a20e2179c251191202ec5d28271903a2dda128cc7d186a086e10d905d0fb6321210dcc8501762e9450080d11fad077e0e081cb18ea054c63841d983b231e42b8821b0c3e18a41638c8f19120a842b98c85018e004419580bb174a01840ef90eb0802321c64680851696320434781cd0e7a02da10dc1d918f215c480482cb191e03442b98c851e02320c10d8c351911086e05d83a91749077e03780d300560e620ecc2a703b23f5c64441d98ae2004415391bd06160a9c176889881870a5c36c40bb8176030c64781d9190a077c40241d981762b9c64440c38176322412880bb19120f940618c7d154a031c53c8c7118fe086c63c81d9010602140408c7b190e31cc875857108fd07660ec80bb1912031c1f28a7918e2018c0618c7d154a2c1463a81bd0dbe1e3c63f821b18f2145c1388c870e16122a138c0c318fa02ec6448a7918e22c1463a86a504e1086e05d8c8915fe161c5eb8b1f04360d9430c8256818731fc83e8c8302da030a0ecc1d91919030e05d8be1191102ee0618c7d20fa02ec6418c85157e0e7464540c385e6004c6478a7901ee3c1c00f8bd701850bce55281450026323c53c8c71160a31d41798c8d07e206f46428efd003a01443fe8c83149e0d5463c83930ae21bf465640bb87ea02ec4868f0886172ba46424307838231d2176c21b16b10b4e200880884b731fc1758234849b43ac64341d198e20724388418d874a0eac6428f031905030e0618c78827f153c2b74013802603dc5d2813f18fa0fe430e8c7f04b60b4c63c8261052605140c685710afe32140e88c8b0d02167c1cf8c830ada31dc104824d1f1e1afc54941d1802603dc0e8418d802603dc5d283f90c3a31fc0c6859d0d02322a169c0bf0b02096430382ef05da31c2009c3f900220c2c09f8c7d05260b4c63f825b18ea051430e83f9060e322c34084290b3a14a42b8857f191a32142f481c100250c1e63f81d11dfa05b483d801f1916320c4028ac885a70fe400882d318f209841838ba4861731e4169c2b50b0246f212dc2af04b6322a157c0fb0c3a0fe4808425b960a07465d283f9031b0eac1d28c83190a15fc780418386b6201209fc61d07f22a2a09cc16b18fd047615388e0815b07048a640ab81fa0c62010c05f014a004401082ab1ff502960068029003200ac0468c8707ce32142bf91da804331d45d28c7d00420f7400880d3014a31e405582ed015a428c2c08606815b0b7c63a8ba5004202cc1ee80110a1e02b4256911118e6060c09e40ab974a008405580b510e631dc2c08a9f1dce2d5a056caff0816321c1f38c850b1a25a412a40a5804202ac05980b5002237fc64080a5222231cc0568511214607c481487050ae22ada056c0b3116e12b40c187d2814b1a5c1ee801101a6003457f830b014a321c1f38c85015a22dc23b847b09821624327868b0b664752056d0a30d2a40a42638588814b102c34a8c0e80430ad415b8c791bfe3202006c02f0b06321408e8c73001a0f741f683e7055e3232006c11d18e604fc63880ad020200840138011001a323409c81d1191e063420280d3014a3224891900d18ea092463e40a584b6029463a42af990e13241e140a582720744647818d001a3234052813f18e202b4080885c83a300346468139014a04746398583190a04fc63880ad02020084013801103a231f48068c89055e31d40de83a3174a2eac1fe8c87010a3e4a157c139001a3234010811d18e6074463e900d1912096e2c18b49190907462c18c8504b631e42b9800d191a04e4052813f18e202b4010802715de004c0de8c75160a424437c413984b631e42c18c85027e31c405682d302720c9c647857318da320415482af18fa31ec5778ae9114e3224389875522a2293c6438ef9190504e6068825b18f200346468583190a04fc6388101014e031c0a28c8918fa224415582a50272323c63d86f30ae60742193c25b18f204fc63880ad02020adc1588c8118f607241718ff485a7096c63c800d191a0474639813f18e202b408084c9190e02141698327191e0adc64081c91fc90c9e169811d18e6003464684c9190e12b412d8c790b06321409f8c71015a15cc6368fed190216941578c7a85a703440068c8d027e31c408080a7018e05146448c7d1122) (ReplayFast.packedGroup 6 0x3232007c20f000a02fc12a91d70b0201d464240018002003c63c806d018f2c2c00280bf01762e9412c8f7118ee098c63e80fd0b0e1fb4644406d818e01b2037c20b04d901b6000800f18f201b40068c71000a035405d8ba500c23dd4001803b1f6a31dc16f806e801f0004036800f018f00140068c71037a31d489181cb191a02ec5d28b49075a32142358c8a801f003c63e800d18e202ec3d08ba4801f003c000806d001a31c400280f918ea06f406a80bb174a0184458400f800a02ec5d2826104be31f463b80fd001e3222036c08301022c1a007c0bb174a0ea464183ad074615b402e8c8b190a12747ef4001801a31c400280d5018202ec5d28061190207240008c7d01fa32240368c7905c62ff40078c7680db000463e806d014b02ec5d2800501fa32247e082190469000603680bb174a00041318261018e31dc1078c788003001406a80bb174a00346388c81039200047968c78800301b405d8ba5000200ec63b806f841e001405f8252800300346388c81039202ec5d28061000a03540008f74801702ec5d2803d014900060368c81001a31c400280bf010600040058c7b00de31dc10880c7014a1afc7c780e910e631e2074c2e30495031e00280bf01762e94130825318f1029600280d5017601dc5d2406f80da00346388c8101762e94131806f18f20b8c413406f993201b6640806d18f201bc0408c73010a321c0418c7b000a030457f915d18fe15ec33982eb0c9e132c4ce406f85be02ec5d280a500de2dda052c00501aa02ec5d280611912448c07e8c7510a631f2037c0bb000a0304203806f01fe2d3c5038c8480df02ec12d8ba480db0b7c0068c711902072400280d5018202ec5d280611e5a2ff41308c7718fa03f4644800f80da1b647da870d001e0ea41278c83074615c47808c8480db001407e8c8901762e94041827118f5004e28b84ee801b001400680fd191202ec5d283ad191611cc3f6400d94fe32142398c8b18fa003463c829301762e94130800501aa0eb46448013031a1c142b887f8802729fc642847d191a11cc645800501aa03ec63a81c10a2a07c2006c005017e2bfc0a18a7f190a11e424091cc800b00340028c890272321405d8ba5002631c40e5882e802700146448139190a02ec5d28473105900360028c8901762e945bb8139190a0d6c0068c7b011600146448139190a01bc063801100260e6488980d319020ac4074401381762e9403080c7028a01b463c8293027232141fd8c8704c21004646914d0e4e00146448403191e1834162400d800a32240528139190a031c0368c79052602ec5d28261028a01841068b0922ae15c438e83a919060d6c87591d9190e445c6474005802604e464283f5000a2bfc212903d0c46003464681c10a6631d2006c47d0a5a34aa002c00d190e021400280c700da31e41498145001a321c04280bb174a01840528139190a09842b88f0308aa320a002c0a5018e01b463c829301762e94130814500c20012006c139190a43ac2b8806d002204e4642806f1f2e031c15d8c8f02a20ae46408363011a0fd40528c79052605140068aff1e3a31b4638847908fa08743508033006a05446408139190a0294063814500da31e41498c6d18e211f4646868f039a02ec5d2826100c221047ba4151827232141fa80a500de02ec5d280c700da31e40a28011222631ec875857103b20dbc64183ab191611cc2358c7103963232052c139190a054464480a50482323c1f5824c82a3086c64680c700da31e4149814501762e94130815103a2320409c8c8500de0f941ef8c8f190e02348294241802204e4642806f014a323c1f58c871f2e0f74063806d18f20a4c0a280bb174a09840a881d11902444c45a40a584363234063806d18f20a4c0a280bb174a09840a881d1190204e4642806f014a414a10dc0c700da31e4149814501762e94130815103a2320409c8c8500de00441f183f107d232246478c87056e3e5a0a8c139190a11f42f48c8c827302ec5d283a51916054409c8c7108de054c1838c8c8273054405d8ba5074a322c0de813918e905465748c8902a2077e0098c8e82a3031c0368c79052605141f78a8480db02ec5d2815119121fb40a88c8900da034405d88091749054603682ad18f60ad464780c715fe077c642858720d643ac1b28c870b8616940a88b110c322c7c63f415198f602ec5d28c7704c605420efc06d055a31ec04182b319020ad4647828f018e051405d8ba500c20fbc0ef821b190e29ec1ae8ef90b42265c1c28a8d00ba1b7463b871d04dd086e03682ad18f60ad464785a503be031c0a282bb0482086c38b424181762e941318c770437083c88541df81762e941cf8c8283b310942b28a7a82a309e44a1406d80da031c0a280bb174a0184008815119123e5c643808503be32140ec83e706b2098c0098c7718fe323c8aa86fb10e60bbc14b8571190231c40e48bf283bf0544644806d00220fd4069802b0b0e41aa0ecc151191201b400883b303b232341fb89df01a631ec0098c8f0b4a077c1fb80bb174a2e7421441df8026188c2df883883b3054464480c701762e941d280131916323c0ef829706b20f9c042814501762e9403086d90e9e0e4c14b814501762e94030909b0d7e15c43f7415182a20c2a063cc7d0436094464480c718f20a9c0a8c58705d9031e1288c8918fa)) (q (ReplayFast.packedGroup 6 0x183a300c4e3054d07ce3d5823883df43bc04840a783e6029c0f745f585761e4a2f9c39f1bbd17a6270868a8b87135487744d789ae43722dfc4ad078516de2fc8dee8b671abc827898a8b1b239c18e899088cb137c23245898ca637e46bc4585848e3dea2c1c3b713b907660ec8741210107e625081f885d305a429d412985d204a22bdc57b032e0654685457b8002064c6584575811233622b9c5731d020a7472c457385220a5c732455f80fe02146514541810601fc0428ccc806700cc230453387c20f941ef8ed28a1f0454451450b8a1606ec0e18d448a171f146a0450381162f02004c34b06a2080c004450186660c42277c22d045e26521c4c0510711134621d8486899700e406f8076894b020c14886d8893f037c06b8cae8913036c7c944818822185223fc5f92119117e00c8ab288bb1524608445587fe0f0a227c495124510fe245899d091110a606b9042881710cc87b429b853e0a6c71041338bda08c2019c12d026600ca15fc1bb057d092e32f824a88070fac40843cb837a291a1b7c08317d90d862e28a248047156c011435587ce48a21a1c3cd09a1096626d8258849f03f4127433b81ea2cf219cc6970c090cae0708bee864f064c4eb43198b8a25fa185c66d0a150c1e2e28bd8860b01fc49542fd886611720bec33b02f901a603487f085f30fd411a42f39a36195a176c5bb0b82100c41942d380b23d5215fc0d90c21042e0e1810a85730734347917c801b00344f783a507420e74629400d801a0ae41d583a718b90ae675d83ad189d00360068ebc856f486474c425586ee124c606415d82ba095215ac15909190ace00b859a82bb0acc0ae844f14c50ace0ae866714c50966252845e82bb09640ae84fd14c909b626e873682bb0574530825909c63d9c3f286b70fbe1df43b98bad0642325426e820117b61854203853f091e09b42538a2c84db137412c84e304da0ab62178f4b096e0aae08f8f388553175c77742a789ba0ce212cc25917a90a66196834c84e3125417e415d84be0574531425b894212120aec15d04b3137464a415d992a096c5328259040214e4247815c84b7096c12c8a1d0be6296432d84db09aa28b486d8a3a84b7081412c8885111214ec20e841f0e82187434f415d8d1a057433b801714a228743ab827082bb096434485c914a228744c7837302ba096c3ef879f12ad05763448259053219b40ae42998b92294450e82590be629642a091ab0f461f942478f5c84b7299432c8679091e096c29c427989b61aea138cab11459096612c826d89e628ea12cca1d04b228b41b8826d04be298c7e587790fce13f47ab8a6484db097c5318495145a096612c8ab084bf199c227425984be096453285c914a2263c50e826d14c60c7c47d8f4f145a12543ab426d8d12127c311853e84bf263c12dc201063e23ea12cc2050a02140c44288891e6e47da006c00d1da909564c7831f012223ea129c12308a5094603f806101ae1e52127c3f906c1093612e828701b60afa125c5490bba15d2120d0770c1d08d629a8f9a8443069c451421d8a9a25c210dc275044106e6180832d037104fe2e3813e8433141c71442178a22125c90187ba841f0c148af41df837a07b20ecc741180e17d20e9c5811495074633585010c021a620dcc2d1219d06d61809164831b19ac34e415187e60f0a0a2c3e90a2a13b209ec3e9223904e60d980530361047602c8055036903a6030826105263dd2063c5ed2101030e208860e81771e7c39791b50abd02d62f8905081670ddc2ae40a58a9a316203ad02d210d01be26d853e80db27ec4f184111371008604683fd22750046322864d05f1003e7ed85490ee100364f783a918bd002e2e8919280130adc89f400581ca030a001c0e720c1000600482df001e31e40068c71000200140018f6f18ee1efc3c540038176000c000800b0009002605d800300020014004800b98fa03fc14b81de8013003c63c8001001a31c400280091902002c63d87bf18ee083c08e400b801232040078c790016003463880bb174a001406a8217061a31cc7d48035007608dc63b4009800a03f4644800f18f2002c0068c7101762e9400080b50162035415187e3191e01dc35f80091f41003e63f8001053e32041498834801700040058c7905260a7c2db400b8002001405c80bb174a00440638c81052a31bc63e8c8904b60292001c001000a03e45528c7c8003003400280d501762e94000800b0006448c03a8c7903a231fc1a18c80801703a463e80bb174a09840078c788007000405d80e9000a03fc0058c8718ea01b4642800d18e22e940378c7900061afc3758f8f21d615c463587d28017003463880bb07d60fa4010400398ea01bc63c800d18e202ec5d280e9000a03fc63e800100da321406a80770016000c6418f030ae2188455b406f8166001405f8b2701762e940748c7d000a035454986bf1f7204e40378c7a827302cc000806d190a161c773400f81d231f400080bb174a003c54140e9800201b46428005017e004407e832b03723222059c00100da321416f80b318f2074c0068c71000a02ec5d28c89224603f463a87cf18f902ce16f80b3001a31c400280d501762e940078c7700ea322407e8c7d15261afc375813c80eb01b464280bb174a0f8c1698c8c80db0034638800501760f841f783ed1912448c010cc8f0042) (ReplayFast.packedGroup 6 0x19fc3ee87350b2210ac0f2831d069e235c47183210b0929464c48983081a10ac0f28be9069e261c199873b132921e618d88791459292e19980c690f301bc40785c90cfe21e43f38799081a1da40f2831f17d20d3c47983330e76240243cc31f11e9203e3df806f093a203c512880d8636163433f87e70f321f9435b880d1495203e5128615884219fc3f287e70b1a1adc3cc82fd082a185470c88790a42098c46a819d18ce3e8c673480d863a2034407851b11b1293e0378a4b863a237a17eca491312285c207887880df01bc166c4db0f5501be2c6860b00de09e41fb842501720bf430582cc948f282c47a47ef8fde2f9a51dc00b146528b650388ee9457125c50b4a25892e287650588df063623d2505c31f063a2622504c31b11b1281e18f831d13050866336821892533f2c49442d7863a265210dc2d70435094e7e5825312a1258e4b08fcb12c51f063e080c30f730ecc3dc48898afe122c43047b98b9a218210dc8af0435028605087b91111280624a8fca85e7072c17949ef8c3a00324efc4931381277624e90d493af3bac08b84869387115c60f825d185d20d67928834933b0af414648e780aa43ea45ec3b70d4b467c3528dfa8f4f46043d38dfa9113140c45e862a8f970af43e547f78fee239c4444913882a103c489498f97762b6400045ff87862aac2ff498b9f9626b2459cc091bc20e7c6eb45f3980609de45983a90be503360668277062d25c65ff8dbf073e36f2220cc0112e2370a1e0c18909b211041e084d292ff25fc55c837106ea2a8a4bfc37306ea2a424b8c39f1b8917fe2ff869e92df0efc8414969951219ea4abcaaf06e22a6a495c37306ea26aa48fc37306ea2a3a2abc6710aae163a313c53f0a7203f431383f708490a7e073829e89ff13fc27d86ae801f198c123800e919f21cc4be45798af2270a45ac8cf116a0e7c1d48eaa919f3a9c62283a31d4915462aa8550801f0edc00747278cfa2e9c1cf8bbb0002233c0ca8cf68aa315443938542921b43ac8ec88609217485c698839f1a6923ee1f683e318b9239e1d483a31ce123865e58bce919f341c1cf8d08918b137c1c048b5988e0e6c62448af94e2074c4cb4877915e306a0ffc1ff10ee39d45f2444998821122458c565132e166a457ce31074638d2400cc5710023182453c29305890a066f68cc105023882162c0e104c201de1628fd900ed227e7358e69073e30aa44cce25073e389a307c60f184230741cd8c1e8c1f183c1d483a31c81183e3078e4a91232ecc5dc839b17692226616839b185d221606f81f090ef0ea41cf8d7290bb0fdc29c42418ba2090215bc2b710ba47bc61e487392ce0edc4b74863881a2aa242ed213073630e2429ceed10ed211e0ce83da9087098c40e442b892e1da42158ee88abb1e7c3b9855d108318cc22840b38166282a28dc41101861fa430b86150a360a5c0e08f8a907740b460d48398a92177460848378cee166a41ad0af0d3d20ce18d815c905f105443c4395872a166a416c40f07b518b6249862c80270f8c009482789b243620fcc4ff03f1157e040855e849b0a4c126481d80c23dd2074c0e101d1003e2ee800e82fb03340be4811838e28aa0a2c1c1028920260728b6e8007070400140138382004a14fc29f18d9012604280488f77201c3dd43059cb60c12403c495092e26fa3fec5cd0c211fe61428fbe8fe33d2c87290151f9113f627e853c831b0ccc0c647ef863a211a3f6c31f1319153618e854d11ad1fae18e890a8fc729242498a2e8fb7290c2498a28867b0cf460347d38cba28223e7c42f22ed1f1618e831b11891efe3ce87a9918a0c6c463479d863a1e523cbc8c70f2b0c7c49a47539502124c53a42b987e20ae22a6c31b20dd1266142834e88171d4c3ab42fd8a9a19c4219849905fa102c1be8588899b19ac19989b3099a38a434d82d983b60b623c5c0f11e351d867e58a3c8b1b16343b0831f11f91e0e10080908ee3250418d89548bef255418e88ce82bf057c0b2834c84b7050c12d433f867e17dc8e84761863616323abc98d063e024447c475386360c7404888e28e87287c0ae83b714791d0606680bd0595119607f80b48263136c09881fd094e119429f87d5036d00c60188d3a80df129c102806e8e7b062c189473b8cb21394797473785a20cb46ec8dc68e4f10f42ac45f58402137432c86010a7e0c8420385f51f7d1c7615d87968c0318045d645fd8bf617f406941ef8caa137c0f744f789ee0f3c1e68cd289ef3a341e98cd6898f227c1e683d3176d076618581d885b3131c0c782d91085133627b84cc8a0703bc050405f80be140a2bac05f0ae900ce02f80328013017c004458980be1622169c05f05a50bb602f82ec8043017c010455780be155a2acc05f0ab102d602f80b483b3017c0ec471780be3e5a055c05f01551c4e02f8d788e23017c3c1428580be0a12097c05f025d1c3e02f88628e1b017c788470b80be3b2237ec05f1fd51bee02f91128df3017c82946bb80be4152357c05f1e6d034e02f80d2886f017c21b46a58f621ea2059c633016518b61bb82550c5a18bc3ce855c8d430c1c2cd469d894214f2340c4e32371199e3358c648147028c8ce8055027d188626a85ed0b8a42ec30cc4f70d311336714864506661a7c5ee84d5168a1332308ce2b0cf1183e1cf8e428c0f138c6ae4605910e))) (q (q (ReplayFast.packedGroup 6 0x19c44d787fd0b1d002e0378f4f00160c6c16a806f01220ab4247826d080e194c13d8139054e2784271825702be458c005865d0cf61f7c3ee877d0e6a0bf4172879305763efc190832f1ef618044f48bbd13760edc4fc42fd93ea26dc4e387cf13a90ab6329806f04ae0b54048815f04f604e410084dd0016197433c831b0fbe1dcc3be838b05ca0bf4037820109ba0ab427184a1054d0e2e4fa89b7138e07a44ea42fd939610444e242e593a610444ec41398122080426e818922e604e487d8fe11f560e2c13642d580de095c155813f06da171c005865305ca47d416a42e58636201a16ac65d0cf20c6c3ef877305aa0b94049898b13550b964e38fcb13a90b5616a89be8557171c27c42578ca601bc33b80730b9229da0f3c59500dd002e0058f4f00dd07463b08a2e80170744037809103ce0744037800b00de08c6329815f8402137419991f70c4e057c34a8f1501de140416586470e45002e100815d046212540054231945e12e451941e9a11e0aac7a5400b82ba07a432e867b0fca1adc3ef87730eca080411883710016094e8fe811f06e2348a118ca3b145d07a64c18a1f066e288a005c80f00163f2c1db8d55145d002e51e800b1481079e0e88a8700dd074609f836d0b8e197403786530cee09ec0e88073098a28bc5098a27012619ea0e8c5c700de194c13d8677088a3d3433b806f088a01cc2e3865304f604fc1b6865d0cf21f7c3b98fcb23ea28f44078a3501271f9435b87df0eca1f02039c54f027e171c329801723ea17b42dd80c905f901be03787ef012601cc2a64133863a2422049c3b100e701bc039865d03a216440498f410cf21f7c3f287dd0fce1dcc3d687350f32079c09f836d08a611347e586330c6e18540f488f511f223bc4638d69048e304409982e50d1e24020f4ca0b140e066c21541e78cba01bc0e8859100e6024c7a086790fca1eb40ae81e711ea23e447788c70a9220e46088d1d0461079e03781d10b2201cc0498f410b921e540ae87ed04a6197433c87dd0e6a1f943d687df0ee6091c2a48c110b9a07a42e6844d0c6e079c172425382ba197433c87e50f5a0c7c3ab88391329024e037807303a2194c0498257027e0db423f8901101a094c7b34257918e164447c82470cba057424a86790fca1eb422e824b0b9a3e9c480409380de01cc32e81d10ca6024c09f836d101a19e4129c7df0ee63f2c2e18614812701cc32e81d10b92194c24a86790fbe1dcc049894d06e2094a049d18f012507a61b6856f0c864292049c1d100e601bc28984950b22095c2e4865d0cf21f943d6815d0142024c41c87ec8127288c4ca8a5f0126091c2508cca80e707a432e84950cf21f7c3f387650ee61e6418e8073119223341b8840d08a61da46b483db06360494882407386360c7446f88d9063601ca23fc54f0b9217b42dd80c90c420bf619985fe83d3125403781d10cba19e43ef831d0ee61724329831b05fa0dc446c41d183a216320f3c321210107462c281e7063a28240f3831d03a20c6c0f488e48823081425c41e983ce197433d831b063a07a43f286b7231e002c47541e983ce07a418e806f202507a60f3831d1412079c32e867b063a0b3c3ee87350bb21f9c3cc87e50d6e07a4405847f051507a60f3831b092a2874039c37100e5079e32e867b0fca1adc0e8815d0c3213340f387a703d223bc47a88f90822030c83f84931e5e1734340890083d3197430c84cd0cf601bc33b8f4d03d20dc446d41e98fce1e643ef87730eca114c0cd819f105a384c50b41e782ba1f9c3cc87e50d6e208c41288c70516253418f8493018612043f485d30baa07a40f38f76899b18640e8815d0cba19ec3f286b70fbe1d9430287a7099a23bc1b8840f092a1844005877704631734480823111e513360e8831f131a260c33d831f0fca1adc329815d099a002c4ca46058cba19ec3ee8eed0fca1adc4118825118e0c7c8c7895d21e627fc43785d106460c94302461980de1fba23fc4930a350bf63f7831d06363a8c46a4245840a14f20e8c7c500de19dc0e886690cfe1f943ac82450fd61f140e8806f0cee19a433f87e50eb20bf2122c421027e0db4457894b140a091450641d183a21f142a641d1827e171c33b859d03a232ec35a41d183a217e4335847f0c32474a3e2c58d00de197433d87e50eb221e440682fd80de22bc09f836d05fa10843e2831d0636091446f42fd8cee3d342c684210f2e091417e487980de203443c865d0cf61f7c037813f06da171c329831b1d461dcc3f7831d11ab3f2c46e48798cba1ad2407ca131f96285235ac06f027e0db433d87df0d6a203624a87ee8d6b1dcc2e386531d461fbc7e58615930e0c7c47942539d46094a2c2c54d076341bc4c0428b8516254a122c4150762230413182611be101ce33f87e70f321f943ac87df0eca10ac2068d6907620f6c0e08073063a0912145c31d119901be0378a250c2a0a2c2c2880d149e203c16485c9081a1ad418e8be911ba076439d88ea901b01bc406828a8c2b0c6c14545038bda265a145c5850a0601bc3df828b131223544c08983081a10ac30a8591131a2cb4123819d0c523322145d06f00de16143df867f0fca1c5428182bb0c2a1644596831f11f2091c132828b093a332a30ac49d0c2916160378a2510f21614407ca0711b11616407887900de1efc2e48a51149e) (ReplayFast.packedGroup 6 0x3dac0d388f707851066081841883c707dc0f1427989aa132413c853a88c7292c12e433d8b920acc2b78f6920fa18aa159d01b203a18aa12ec02513c212fc3d5424d8b2243aa11dc067010a0f9c36c42098412093412e8c4283e727047a18a2880ab118c0f980550666005a02ac1f3061a11dc04884630476007c02c8055104e06bc15981510d410ace2e282b3068a18aa159c5eb0b3507ce23b809108c607cc2f685eb056507ce19e84d903e50cf62318477012208e400b8861067a1a7a23bc4dd03e5118e2cb823888a311ec23b821482bf1f7c3ee877d1dda057a222c0db094908ce2e183c4819b03340c78232886b02fc82d442b974e0de41d1867c87b733545d8839f19a50f66030806718750ec61f883ef1d390e2e6948bc7073e349a1c3ce3107da38e21bec5fb132d0de62bd8d870af6329467e4373931e119c1ce867c869316c440083a307523afa19ec0c914710cd6048810685fb10d432a86650c710bde02e854285db0fec176412f825e19cc39b41239392048c47442d79216238215ccda51b420e7c5fc42ad9dc6218c56b401182862ebc19a8f630cde00444ba8bea84ff03f4069841d059509e607c8574825304a45ca415f97c6057c8d042558c2a0c748a2861484a7156c118c239016508b625084fc84370ddc2284107820e279a0fdc3330ccd067615182b882eb02442c64129873e2e32059c6770016167c059812586663acc18581d9067a1abc101834e8243187c34f410786360c7447540b3837202ca05dc5d7232502ce05980bb1e9e1efa05dc00b02ea02cc0838655017613bc0928f5106fa0c6c3f28cbb14460c7c35b884f120204840ae84df21de29a2092c9a91376197433d87df06e61f8205dc00b02ea02cc08386550cb202ec18d884f02ba049450b831f11de137c515882f21de287a092c1071ece1f7c3cf827e8177002c0ba80b3020e3d9c3ef8659024a260c4d7822f01761f84803831d023e0db431988d909ae118c4d6864d05ed049600581750166041c09281ef153904960928a251ece1f9c3cc87df0eca1e7c206876906e6158c0ce83da824b3d9c3ef879f02521f42083cf4f0b6502ce0ba800b020e19247b387710fbe02cc18d894d12a618b44a7410782ea002c0838ee5024a0f64275862d1ea104964f289bb0c5a272a083c00b02ea0ab47b387df0436041c116834882430af42404107801608c40fd82311ece1f7c3f387990efa1dcc3cf8659020e094c4c189af109621241179007092602ec2a28547023e049409091fd0d5626b437887f0820f06447b387dd1dda1f7c3be879f0cb226fc4c2899910a2213411790070176158c31985450a8e047c02391fd137a139435c84b7064a041a129c25506ee04a42b142319ece1f7c3cf865907161fbc1c38a0b04aa281a10dc25303223d9c3f387990fca1adc10d842b04620c6c0488a43145221fc440851b14a60c1c2e283b305fa34dc51b421b84a63d9c3f387df0ee6086c4ed89c113621e641b88d691f96138c5e189ce84a70e2c7a4417584a6002c0ba82790c9105d63248f670fbe1e7c3df84dd0ee202cc18d894f129a43a41bb8175091e15740ae85f500d60de2059c79f127224d449d83770165094e12983b102620b5c18d89a085af04c416b43b184a6002c77284ef088a0ec48cb83d906ee13aa222c9a91376272c32e837722650ec63d187e506fb19ec18d8cba86931e7c18d837d0ac50b5e16b88ea84a7094c13cc4a704f2181c1a4425380163d9c3ef879f0762094c18d919706fb09fc1ba8a1284a70df41008f670fbe1dcc32c842b063628a424a837104a63f2c51b442b863628621d8c3b11ece1f7c3cf842b092a46a2215c985045e24ac2b143b186fa27044d88f670fbe1dcc24a83711f961dfc51b437d86fa0e2e7b387df0f3e16cc18d9197063e1fbc1bb88ee86fb0df47a44387870e20ac2b1437d9ece1f7c40691a90fdd0de687789588693081426d86550c4e0d3a197c31b12750bf60c48cef23ea138c3208d5e85eb247c4ab42e5877e009216ac6af050a0d2a0cec19d070d0ab633b800b0b350a66357849884631f6c18d821b93be276a0f3c85d0a7d061e33b80170b39057e2e6897a806710cc24e80328273115c4e18c12825f17846e3915d025d002e0dc800a825f045c17a40ed8a0e46b2049c20506020d22039c7ab0b3901be18082050531002e076806f012201bc07680731042002c329815f0402024a076c06f00e6171c262407380e601bc048806f03ce08c403981e700de08040058093825e024c18d815d09722842049c9a3097226a2039c2e5012601bc33b8073115e16742a788890b6d024e005813f06da0ab433b806f00e604bc049800b027e0db415682e50cee01bc03988af025e19647b386770cd216740768889063604e2097ca0d06362692049c753150229bc049867e80170b54037800b012103b67a687df0ee6179c407809303a1002e172865d0cee01bc03982d50cf604fc1b6854f05ce002c10d80ed05fa201c18d8959129a024c4a940ed89be0dfc1be812f0a8611640c380ec85fb1f7c3b9896305fa12bc18d8093127d0bf63ef87730bce024c4ac42e580de194c2e391f485ab079c037865302be0ab40f3800b05aa12bc1bc84110c490b560ae895d08222562156c5c709f201ba09cc54f0b6e04e404989ad1376095e20a873a8273)) (q (ReplayFast.packedGroup 6 0x4a18cce370512306c07a82f7874a38c2144c05b00063c1a13ec0411e5503d6020805b206901060208e3501ea052471b419d800623c20a4c003074e0eb47178c1b00b63c1a07cc149183503d622c8e2f008238d4079c16301d70ea460d404180060104717903d012a058c8cd40959c62015e1ce8e368083116c5af8037a0721082018c27d050e388402a8dec805f056c6d840138ada169a001c02f1c6a03045af80031c6e0eb41d383a1183638bc71880f501d603cc1ad81831c4633046d88e3b0c1a146414b80371c7200c40e087f3002611e40318d58806f00bc71a80031c6e0eb460d80f51c460e8471883a71c5e060c71d829707ca03cc6d8851901d6330403f860d01aa02f423e8d5900c606f4359823d20560f3c68b84691c6500c60178e35000638dc1d38e2f075a306c02883a11c620d6c0ce4013805e38d41f1807f01aa1acc7bc83cf095a122c7194003806200bc71a80c1006e060c2bf8e2f08e611ac18c90eb1ab238e407a80eb01e638cc27b870700c6388c6608db100821b243a2878500060d0c00982910b421a3436d8e20806f00c40178e3501aa03045af8e3b006e38e404a8e2f1e020d6c2b8857908e635640e580571c4603bc07c8cc11b62145c11e8d1700b6067211ec1991f1a1fea0cec0b90e19015e05c819d1982015c386419d805e38d471d860d052e38e403183e501aa030403f91c9033a1e3471685e50b420c241e29198812b00dc71c802f1c6a0f9406a83a9183603d407580f31c4633046d8860d07a6010428b85ae806f11ac018c02f1c6a035443b8e3101ea03ac079806707c20e6c7118cc11b6238bc03f80370d9600c471d8297051100c607a8e2300ce00bc71a83e101e636c40758cc100fe00dc36488091c5a1b4c3b787451f721b2c02880d5012a00c471c823d1c660d641aa83bb095a168445b83390a22182c786423d81ea388c0798db101d6330403f88091c5a03545af823d1c420a44144c6d7037a09be0ab8d58806303d471180eb198201440178e3501e636c401b86c91f720254369876f07c2035428b81c10836182c018423d8b720c241b3857723a902560178e3501820f3c719835d0fb20f141c28e210b4215b41378dec806f014402083cf1c660d7401b838308b2345a020c8ab02c6345a018c05101d633040798db101ea388c06a80311c660d740b18d17033200dc45286ce806f0e1404a856d1bd900c60178e3507c2019c1ac80eb198200bc71a83cf00fe03cc6d880f51c4603540188ded00821b24367874510121c141dd8e2d0b420ce471c851703e100c62b6859f095208f2017c0fd01ee388c60d803700f637b40178031233500be0178e3b01fa03dc60d80f1198200dc214861d08e224f42bf84a30b3900de0178e3b01ee306c07d8db101e2330407e8e23018202fc35f86c10d861d1436582f708e238dc01b8d1709be38e414481831c5e18742bf880521d6180c1a98e330b420f441f483ba8513306c030807f23360e1c22c8809088a38b471082e51bda0a2436a44df983611c471b85290c3a1082238c3ab074a38bc0c18e3085ef07040de82f71c72356471b83a508fa38c2234c191032a363c088872c851306541868d8e806f1b04365828912e500be07b802f2336137c71b8037042b11ac71c403781fa388c14b80f7183601840788cc100fe03ec6d880d507e207043cd86ff006e345c0cc81ea806f03ec6d881c101e2330403f80f707e2035407e8e23052e137c71b802f233600dc05c8b5f00b205346ac846908e2092410a81011ed6150a26fc02f1c5e03dc266c3ab18350b561868e20805f03dc60d82d51c6200bc228c3a51c6d00c602e856d00620e1201bc07f183600dc2d3881c805f03ec6d8802f05ef07040de8e3908de3562017c2d51c620fbc07e8e23052e173407b8c1b01e2330401b807f01aa207407b80fd0172169c2b6805d070a00bc2ab84a30b350b5607e8e23052e03dc60d80f1198200dc03f80fb1b62035406080b916be0d6c78e82d508d611cc2348e391ab20fc40e0881d0492169c080821505ed0b56060835b1e3a3c0c07e8e23052e03dc60d80f1198200dc03f80fb1b622d7c266847d1ab211441f58e331df20b5425684f31b1e108481185911752345a228c1bd06b6035405c881d0492169c080845105ed133607b8c1b01f636c471b80fd1c460a5c03080f1198201fc06a80bd1c7214541f881c120563de40c88195095a275c6c74319983638d443b83a91e0238ba063c64b018e0c2418c44b78ac21de442044a794ba0c6c4f8434d81be40aa039c0730b350b962b6838085ab132451c42cb8d9e0c6c4b9413d86ae0f4409e8f95012d083e0978090836b12c440841238246264a0d2c2030ae904be19681b5041e008618082cb0f56153c2f0827304ea0b442a58dc7065a0d2c1a682c9039e069405a82d522720084172812e886310c456142cb8bc209cc180832d059510c62538a550e36264a165c34b0596080c218420f841e08e405984a4894f25dc52a89ea894b220c446447f8cee3d3c7a6447788c61644875847708fe15b47b5815114720f0c0608f990626193432382b7056a003223fc5c90a6e04fc2318597002e0d7455584770b2243ac385837f0626193432387ab1bb6138223bc597002e164487585c90ca6045c23b8537027e474c55580cf031e3cac44a848488ef) (q (ReplayFast.packedGroup 6 0x25208dc11902c638e40f0800302320fdc37d8e2101ea38dc0168e33010a00bc68b80df074a11c47188e3b08fa0a7442f8d58823303d471b8e3502320eb460d411980a20252088ce37005e0e8471880f988fa05ca07ace3908d603d4028809510ed03d671c8003133d02568168cc080a300bc68b819901e9012e06c80df10763302016c02d009603e410a404b80a2330404a8db1005e345c0cc80f5009600b207cc0951b6207040288cc1005e345c0cc80f507e60364016800308e63564356823c811b01846ac81571835014607c8e3500a238bc016808d08d60e6c718408d812a36c407c8e3501ce00bc68b8e390382145c805808d0dfd03e604a8db1005a000c5af83f300960d8c2458c51046640f204ac02d027638d40288e2f022200b2046c0511c5e00b4375839b03be38c2028c051005b00b466083b3205a0682016c02d03fa36c2016ce37005a306c17b802d183638dc1d580f91c5d00b60018b5f012a06b404a802f1a2e2d7c07a8191032e363c0e7814f06c60fec78e802d181e13440c7402d86c60fec78e90eb011a00b400d811b0232121c2a88aba812b00bc04a8e2f032a067a11ac61d1c75067e0178d17033e03d20fec3b3034200bc68b8e3700062d7c0cc80f5032a38bc1ce8e31035b0d8c1fd848b084a08cc21141a19c6e38cc60d81a1075a38d20d0c00307e6108c60d8003034201743c841a19c6e0eac717412787ea0bda02ecc1b00ba37b4001860b0c52187471185a71c760a5c03d86c70d623e948ac8cc080bb000c5af856d00ba107431181270d1501762b6805d005e0e0422f8c0b086e09642cf408f811e0a046f682871c460a9407a80031fad049e21184db070103d60d080f5024d068671a80dd0342306c0d68e33223e1b3443b86ef03bf11ac0898e38835b014409341a1824e38d40178d1702d236c40ab8d590342014471941a181ba00fc1e780970d9a1bbc3fd41279c6a00bc68b803f000638bc1d481ad18361b3437283a71c6e06847cc812705b637b20d0c02f1a2e040c13740f59c6e38d400183ad01e906760a78d5882ff05a46d84149800641ea089c02f1a2e11cc089405181f2014471a83f3009608d46d8405186ba101c71883a110ee38dc028849d070503e600180f9029203d207cc0031c7203e483d817e81f30d741fd90eb005e000c24584ad098603e471a8791084616448bf838081f300bc68b8003080e0f8c07c8d5905e6105c28b840d033a36c466081a3212903e6017847301f243440288382833b01fc0178d170006040c0e58f930cae0a3c37685750d9622ac6d8417f98360524875835d0006122c2d18819207a0e0c1c08e3500ba164c005859105590526001846b1c6e0eb471a8ef90992168c3d7413b87e608d208acd59013f00bc68b8103033200fc3fd86ed1e321b8c1658126813b1fec6ac404b9c620fcc001809d0276306c4e884231c720454660804b013d04ee0178d1700e2037c09d86c50e0a05240c881991982425c8cd414987e6000c21185110a5207b40e08e38827700bc68b807107e6000c265919b084a0d7465a86290b4d027671881e5005e345c6c78105032606ec04e813b0e021bdc0bf8149233504ee0f28e31013a306c06f802f1a2e363c0dd819307e6000c35681ec813b363c1f9802f000627442118e390a5e04ec660804b036202720cac35d00a214aa0a4c4ad1df104d607281ea822b0fcc2888003029236c429a81cf0aea38dc1478135039635640a78114826b38dc03f83f3011a00bc001813501ae036c60d8e2301561bf41ce8e2f06ba3be453d90e3132e0e2209ac3ed00ce04d47bc414980fe0fb4033802f1a2e000c0e080d9033240ac0f6828f0e061c5c37781d70cae356209dc02f1a2e14440cb813b1c6e14d46d882bf1fce1c0209dc02f1a2e04141f68811026b12b477c839d1c5d044e5018d5880a7014c60d4111875205a460d410f874e38da017c02f1c5e06840ce40418222228a017c02f1c62068471b83a1074a058c71a402f821e116c01780410269043e0898e35021e38c40d08e371ed204561d28c1a8227043c71881a1074238da087c1a11c6e043c0a48e34821f0fd402d800303bd014e1d68e368083014c1ad810f1ab204446c781c3022a044c08081a11c6e01042888b5f02761bbc38182bf1b62056c60d83ad1c6a0fd43f9413d832a04f20d0c4a1008100be01780539982014c001809e82c73da460d40f5a0f6306a017c04101ea058c0d080f5183600bc717805b00822d7c0fe8e3708b23b742b4838083fb000c17b84dd07ea077e7f187ab0849068626e853f235e11ac43b416383fa010207cce3518360eb443b84731c6d03d601782891c5d00c671d82971c4500be01880d701b200bc60d4031808203e471b80f51ab2058c021836d032214440018c1b075238d429a8db1037a32cc8cd83f5084a30d40188e2281eb03d407cc1a11ab20eac07c41a1808606440d086cf073a06b404b8e311c6a0f447198e6709160fd4020800316be170c21241a1832201042888f190e0a042c0ef8d8f034236c20a6c60b0c5218747118e3b052e3e9207ac14d1c6d03ce14780d2808309f40b180411c5e000c07980f5233509f60208e2f033b38dc0ce84cc81eb40f471a404184fa03d4718804100060c640b18c1b0702128c1d18e350842108c18580170269004e2ce859b0c52) (ReplayFast.packedGroup 6 0x363c02481910346330401f809701b6026c3538e23040e09ac7638e208093001c6d881cf039600bc68b8103005a38cc1f3808502d238dc1ce83a11c5e38d483e909701f2388c2448cc0808b38c40168e3306b20f9c6ac801300920e4c01b86ed0eba0eec2a485a106aa12b4379873f0d9615c40038db100060754022805f1c42014402b8e2d00ea363c043c89d031d01d62e6802d1c6612cc810866305c23fc202bc4050d2e1822028c19100a230a46c740518322001c6d8802f1a2e02240d187111982388c01f80db012d0116718802d1c660d641f38d59002601241c980370dda1d741dd85a10de61cfc018802f1a2e040c0338085000638ec8cc85df0bba3e646f680450d4e081c0288d8f038604341948e2c80a30c3471681c9065100de0168e331c623564009835907ce00c40178d170206019c04280030582042c6258e391b1e38b47cc8ded008a00dc1dd875f0d52082c16a40378006022437c802d006d01260178d17020600b4719835907ce000c3a687510eba3c641dd82c10216312c71c8d8f1c5a022437c8037861a4662018c02f1a2e306c01c80131ab2040c0168e331c620d641f38067000e36c40428877074a38dc1578e3b006238e40e582c1207e1bb437a82070eba1d541dd83930b4246642ef8f9301c23b1c7114031800e36c4001804a802738c40098e2f2336001c6d8816900ad004e6ac80131c6a38c40038db1000600dc66080491836012c71c81cb0062036c83e8e22809714b43d740318092306c0178d17020600b471983e700ce021400186571f261bbc83e80311c46109465383f91c75012622880d7005e345c081802d1c660f9c0038db1010a000c29a84210f5e38e40e580311f2500de0098e351c62001c6d88b5f212e06ac7b48c1b074a38dc29a8036802700b47198003079e0f3466091591c5d001e00980511982001c030883a800f001c0098e350a2e039c0168e3307d20704042802f1a2e01240cd902a80930124717804b1ab2021c0c18e3b052e01d47114087802638d47188877074203d203ac01300a233040248dd11c5d012e0178d170206001c0098e350a2e039c0e081f10e061bbc1604049802601446608e35075220ea009c0750092004c7178007005a38cc0178d170096330406c83d111561b3436486ef015a1fec046404b80ea01240098007038200b4719802f1a2e021c718804b04761bbc045408780ea01240168e33000e0fa40e0808508e6044c6ac8f1900c6021c05b408f87a21d6a045d19b02ae0272043c0df107501d60168e33002638bc003802f1a2e000c71b80871b1e022404781d7073a38c41fa80d3086a38dc0098e2f005a38cc0178d17000e021c6c783ab1836023c04584ad022e079403a408b9c6e00b47198007002638bc1f483ab18360d5c0a287870eba0ee41e88094810f04140c984b1204e2f7c1934049802602646ac8049010e11cc8cd408783ca00bc0bc4049813235640178d17009204140888d8e809302646ac809f1c4640746f680af0152004c7178007038200b4719802f1a2e000c0458e2105360a741058e2d1c76012480c824f0e0a02240438511177e07b2045c0991ab2027c711828f002638bc04580f31c760a8c71681dd0fae38c41ce80f582ae38da079c02d1c66001c1f4802f1a2e02ac12781d70a22363c0c981b4813f000c14a8291052e38b47108e3b0116406204cc02f1a2e1fec04c8c1b013e025204cc6ef0e0602a400980070382000c038919b07ea109c018c6290c3a00c2009c1e5005e004c7b4816e802702640168e33000e0fa40e08085005e345c5af8f691836018401c80df01ea363c04481d701e638dc23981151c6212b41ac811701f220741a6823b0a221d3c1c985710026108481c8597118903ce030802d1c66001c1f481c1010a000c28a812701e60d3208ac4731c623da407a8d8f022200b471983591ed2306c06f80610132001c1f481c1010a0d3411d86d70dbe14443a7875d0f1e0e4c1de84f10bba08d4210411183ae03e60448003051e034c1fc8e3b05460a7416a8e2c81eb306c06f802f1a2e02640168e33000e07042589059064d02660178d170322066484b8cc0800f38e407a802d1c66001c1f38e3108fa023e01781e502e5001e07a8e3903ca001c0888e34800f001c71d80f51c6e11c460d808f1ed238ba047c0071c7603d471b8471183638e41ce8e31205a330423e8114800f00bc68b80071982036404c8e2d054606fc07a8e371c7200b47198085011e306c03083a50db238c46b5847d1ab1023e0038cc100a200bc68b819901b2026471682a3037e03d471c81e5005a38cc042817308fa38c403386d70d96406c0478972800f001c71780991c5a0a8c07a8e371c72079401780f91c62019c08c87d51c6904660df802d1c66021400180e70a3240ac0c89094800f03d471b802d1c6600bc68b844b0756306c08c8007012a0f440bb4119805a38cc04280f51c6e026471681bf05460eac60d802f1a2e40b466080d907a22e7c36b409981ea07940178179005e345c07a8e37023638bc2258e39005a38cc00181191c76026437c8cc101120f440bb81051b1d04660178d17023638bc0238e3903c2000c08c83f70df638840f2802d1c660a7409d86bb0112021c6c781af0e5633043ff83d11d9904ee0168e331c4216940178d171c46406c6f6820b0da2))))) (q (q (q (ReplayFast.packedGroup 6 0x100a029c041006e453c01285910b2e009c02f8ed1119e098c1308e151c9e014c74e405f80820184102801b0c52010c01b914f0b2e00942c884a70a2201e402f8ed3052e01cc7248261107a25f405b85dd20d901ce8ae8e6106de1c14442405f80c21444467826304c2017c70b8e511d3e014e1808b108083081400d8629008600dc8a78407004a0b342c88597004e14446028c6118c6316c6178079052e021402988730b4a309c8ae8139183e15b40328c4f205606440204053810a318455388c315962af481584b106e206445fa83af008b045c43d404380e630140728c2e804b009c1028043004a011430e862900ae014c039c0e101be36fa02bc05707d20fc476940579da20fac76d40538016009402280890c52010c0308591004e0814288807300ae378c7278e7f0f9a3abc0df880900a501ce0058025008a02240218511040a009c2b6861d0c5201d401e860b00e602c403c82c51cfd022603f8085158e3382039c0e900e60a847404079840a172432981c1038e072c6c28d4904f6045a039c0610f3603a437f88851b7d015e2888205004e002c2b68043004a011430e86290ace006c16685910b2e1724329807322ba45545888573067e005c3c5805705de0bac178864f0a1e3b740b8407380c239246da8e2700e6394203ac0611d723afc7388dd31d820394039c1c100bf0a5c84d8052808b0094021800b0ada009c10285c9235e017c02288710c5640140398e711c82374c1308293038209447478cdc80e70cac438803d00e60ea473d8ecf1bbe0984149808503822072039c3a91c950116021800b0ada164401b861f0ece456c0228e451c960ea47204045840a002c2b6804304ee009c02f81c10089017e75f83a91dad01161028043001615b413b804300c21444012800b11ce00dc3b38541004e187c0228205093e1e6c029c6ff1109011629988711dad009601380370049010e005803700863dac1e44043840a006c602802718c20704005856d189e164401b860b0a22316c0228085008618a430f876711ce456c62e8c63184e2ed42638c1f01ba0a740294043804e006c0228c5b001615b46278c61040a30142e4860b0a2230bc072804318ba18ac1e690050836307c3b68065052602b2021c00b0036316c1028c0501ca010c2c885970a5e01ca020c1c10f160102021c205003630140138c61038215b462782cd0a2214f429c841f09ba3c6c020cbb50086023c09e8bcd00822fd202bccd51d2e0f646e28e9d1cba39ac74583e903823e0a015c31d147d00a64988927076e245a00dc59700521874013833d0c861a6400b8efd0c96006c00e8037019900a601382050d39009e01382050b2213fc015802900bd00ae10280370b9214941a780570c5500a630e8ffe804f172432980290032009c01580b91e0e1a2c5588f050a460e0c2c891db0019017e2e4862b0a4a1eaa028c0511ed641aa02ec9ef02d60ada029c0650d6501468358f0306ca15ba022cc6107d2316a01bc03706be153c2e480370a0a0b9c02284d50b46062c4b7827f04f1011601b8283083a13ec23b83450d3900de2a78361008a00dc141404590c21874022404986620d3a022c86105ce01140fc80b4808b194c173854f0b2e172413d83610b8209d420f90ef008a028c07f8049017a0d3c387830d0e1205840b68079048a3f4423d800b00a219f41bc83a108cd0146474831b11fd0126322843d00f21c4a022c5310a4e091201bc6530b8500c6329821c805b3ad44bc89ed0456295a00aca9d006e05742e38015145e00c451e842f0ca626442c6802d04f61f8c33f87df0e421dcc3be81d106da04fc1118a1f066612ec1d983d1209609a470582bb051900b62c68a9d006e05742e3865314d209ec54e854f0b8e00c451e8015145e29243f1802d1ead00de00a80370fc6168433f87df0efa29245178031147a10bc50f87431ffa12ec5344037806e13742c640378b4200c43a1918f14d2196450f8015145e28f4217858d040219ec3ef87730efa12d40f484e3091e0a9a018c58d00621dfc5244031806e21d40184037802a28bc249867f0fce1e643ef8765143e23f41b8840d108e1da2018c015145e124c33f87e70f3235a450f402f887640da016c42f02bd00567a7858c80270c6c4ad40078956041a001c02d1c6a004c0018e2f002a306c0038db107560be471b402d800638bc00a80ea800700bc68b80151836018400980071b6200b47198085030638ec0018e3501c600c423584731c723564089810303961bbc71e8729052e38b41a28e228063000c71a801500a5000e00a801300060fd481e805d084900560a48e2f002a38d4087800702fd00560038db102d23da40038db1033a38dc71780031f3237b404a802f1a2e040c031844b005a38cc1ab8047000e36c404283d1006e0dec02280150d4e1aac35886ed0dce280c0958e39045e00c2022c02d1c660d5c1e8802f1a2e112c023803706f6040c0038db10452089c09586e10dd21bac3588a03029a3c2c71c4037805e345c0818063089600b47198357008e001c6d880850e961d1c3a486b10dd61a8c3738a03025638e41128031829a3c2a009c0071b62004c0a98031183611447184031800e36c40a780138062004c0178d171ab2040c0168e331c620d641f38067000e36c404280370dda1d743658355077616840228e390962) (ReplayFast.packedGroup 6 0x1d61bb822f00ea18d431b85611bee086a013c205004d020e0358b1a81030d8c1b4858e80ff06646684049830a01240d89149036501f626e878322c609b415381e709fe107c3fc4079802e2402017c07d00f219ec03e865b10b6196432e862f005e020404280830372224c44d818d0666138c84084bd0b9a17e456d8896805f01f401780970cba196410c889a805f01f403c807f0132087c168802f10b5025e03c8096813301f403c8f6701da22fa04bc67b00f901e604c80a10146025c03c807f84a601f203cc081010a01fc0418881063a206c26c818903521a2c5818079166e2cd41e0871e812f1f7c3be807d0102021404e8253012e22b204ec7df0efa1ec403e809d04a6020404188ad11722284779863322e902762e284c500fa094c04e40a380fa094c45d40a1815202842a7807d0cee012c32985c90d16020403f8083014602b406480af0116130c64d40af815a01f433b804b0146194c2e4868b0b72164412680af061a130c23b40af810201fc6508305195102b603e86770096028c2a785c90b76412c2af85f10bde0c3430f81a5069d0286056807d0cee012c2e4800f04ba02840058f250ece42b41a780d105623e6c31540a18b92021403f8083199a164405040ad80fa19dc02586530b921a2c52589b300fa002c7478463034e15041878211106a1304066404b801e012c00b40a990d6222a04fc00b065a17843b38ea0813b206c18e8880813301f412987df0f6202140418099219a3cc485e885b0b9a027443e88be813b01f400582230f6242f42e680831e62216c04290cd013a21f4434409d8f6242f43b28721010a01fc041828d0c1a0c6c1eb886c813301f4129809910b22f14329809d10aa212c04280810fbe1df484f88510eca42ac87c8856813b194c3ef8765109642ac751885681330c6c03e82530fbe2204412872100fa026404dc2230015026603f80831339025e84f88a880fb480c04b40798312136403e8081010a01fc041868b19de190459a8b3716060ff403c87d901de03c43154097911e0c6c43240958cfe123c008c3010021023e3308240811b126c341408b8b7a11542e0408996361a2a03cc285062501d6117837705ba1cc439987a3096d01ce0ad835080cf167c2cd85eb1161017e464840d1199015e44c8c1880ab0c6c01b40538b0e2c42025ca4b0121011e32e83b4808b06fc09a4039825e16b2014c0390051010e07d804a80830054533403b8076210a01fc4af12b100de3928a470086292401b8041007e140c02a800a808700dc020800b0446010c522865b0cf61f9438a8989025e281421c8952807f010c522865b131229340228a490bae00fa022ca470cee094c00b8a42808700dc0218a4d0cb226242c88a4912a60af43c9840f142d010e0fd80418122291a01fc7cb12a500de1298a42805727dc2e789fa805300fc0238bb2804f0d3c15d8264804b0aac00dc20109720572007c6530b923a8c01b8595088616540078591004a009c00d831d0cfe1f7c3ee87b11dda00a416889f31a06041a014c591001e1654012802700360c7c18e867f0fca1eb44c089f30f7e333c22e4027801e002c0138205091e14f420e841f0c5245c424c4025804e08148fb83330241006e8c7800f059a16442cb80170036243c48e891b0b06248a00dc597002e003c00585670ada006c1668591004e081401287790fce3d9c497844f1eb900960128371071a24644648915092a3d743f287ad1072096c4814025805200ac0128a01122100ae227892880532804492402580ce0e3428885490bba009440b8815119612541c8838f1eba114c2268f6d0f7a1f7c3f2842d021207343d887ad09da3f6c2d5883904961e241d9820d120a1aa41b58675006a1622012c3b7004a43247ed400f859a16442cb8027040a00dc25380410d1a005c0078931122e2484493802906e23f6c3d987b70eea1dac012400f806e165c0208591059a129c021806f1f9e00ac556896d001e29ca015c371005617742a483b71fb6359402287b7032e3c4a022c3b70d2644a47ed4043859a165c5488a97085e16442538041006e2a9c2ee854912ce197c510804314da091c1678ff08087006c1c6802704b501060208597002e24cc18e8a6a808308147d3861d045900963bb8fcb080e123c29e401b840a009c00d80250c521a72012c0250b221724028862a804b009c102861d0d39006e013803700360f741e380570c3a162c43883df1dad006e2cb8591004a129c166801b004e081401b80410c3e1874021853d008a021446780530fee017c1a482b70c1e01e40ac816504c20a4c1238be5108a2f3202fc591200a144c3d240538ada41943d28138808b081400d80410c3e010c2e480371f3e187401285910b2e009c2888e7918b637747688ecf00f20ea40398eb91c9215b413082931c1e20f401d881c8083081402080270d3901062cb8591004a129c166801b004e081401b8511080e453c3148043008201840298e791cfe36fc7408085119e01e4022915d1c4e115c12382a10ada39ac36c908502b21bbc0b28d6308323492022c0851d0239fc03085731cb20d342d28191154e2b2c55e84b106e20ebc0228d9480a701040308205003618a40218037229e00942c88597004e182c0298ddd1bc6379404288cf00f20a5c13182610dba36ac6da878d0f9a45746e58db90d1e)) (q (ReplayFast.packedGroup 6 0x14c0358b5a80a700ec3298651086100060168b1716320a1c00040438006194c31d86510caa18fc4f589c902460dd45808b1c807b00140b38002807700140018167007601ac0028003005a194c328816d16e6166c8168c970ae2160458a8b5b04122d9a01dc00500061a1c32986510caa05b40b08b2300de14fc30e859e805f05845914005800a000c3298655007a2dfc01d8b7d030600bc5bd8b8108d605a45c182f50a2e2d0201ec0f707f24642002c2430c3a000c343800500762df423582e880772dfc3298655073620fa002cb7f170200bc0028b7c805f060c1d38b7a800b0e845bf40038006001423e803a800b00bc01e83ab000900ee017803d0756194c32a8043048601641c08b2b000614b45a181bd00e218745c8829701c21004247863b09e610fc5c483eb0142027401d8b6105be014c5aa4059805a1a1431581831899010e01786550ca23d3418d87ba807b00f40748ae0807b00b45758243007a00bc24781370c3a2bf414b806300060fdc31d80430a2214b456884f315ca10fc07281bd15ea0fac05187f5015e040402d8ae2808700bc2238af10ca6194432a806f12fd00f60178243005a1a143158af707420e9c579818315e100be0178aed005e2be4001804315e6111c578839b15ee11bc57082430c3a2bf41f7802d15d60a5c0b5816515ca034456f402f8ca6195401e802f00860e045c6404388d6000a017c03d000600b4017846b16e500be01e83a9005e000c2358b9a805f03841d48003007a100403084e3048618ec021846b168e187423e8ba116620a5c0de80590a222b44279843f17320fac3fa80a3005e2ce4080805b8322063a02cc6530ca2195402c897e807b000c27186530ca219541c0803d000a0ea41cf897f172614a402ccd7f05e900163298655070200f40018243005a03bc5b88b87008618745a18b9108de0a5c1f78b2b01462dec081805a8007194c32a800500b2000c1c0803d82520eac248400380ee090c071800500b2111c00183f5007a194c3288394807b182c31d863f0732121c2c3803d075601ac0a58b1c807b2e345b3803d114d01ee5ad806b162d01de02c802d0ca619545b9838100e1016632a865307020014071800300b201dc32986510caa25fc64b80b280ef05ac5a181c1005a2dc4070863b0c7e128415a8159207a059459580f1163a2c3c3fd86eb00fd016e0b28b1c80b300140718243005a2dd4329865100b209842cd8b690b0e03ac5cb4059805a2dd430e8ba3052e182c2238b8f007a0162001c003000a194c32a805b07022dec1cf847316f9016e03b80050ca619545c083ab074a2dec5be805b02f101de00280030ca619540a98b81075620fa02cc0e100ed000e071800504862e0c0168b2916da072c30e8b85052e0fc4030802d16da038404286bf012e3c64343868500f6195c0508b510112016400140eb8ca619541cf8381171d001631d863f01d2121c0748afb01c62b8457681cb00c600b4575824302d605945728adf0cae1bbc30e8afd07e20012074caed02b2052c57c806b15bd038e079802d04861a1431580eb01ea038c07c8b9b08e603a207cc02d04861a1431580eb01ea038c31d863f075203e40c1848301d3056407440f9971a11cc07740f5965e200c0c1881281e703ac0718ae1125a2be2077cb8717160e8c57840eb826e090c01686850c56194c32888030afe166a071c63b0c7e123c0718137090d038e0718b2f01d601ac59040eb82962dfa071c6530caa0eb41d38c2280e300b457583ab16e1016602c895e805b03ac0a1802d01d6038c31d864105f60d0417f402d81d6050c016807101db194c3288231086101c6075830116a24074576402d8c8203ac0768071005a0c040b78fbb16a103b61a3834521ad00b607185871006138c0758581175e194c3208651086200b46ae85e2809307d402440eb8486038c2b882bb0ca618f432882c7059208e461f861f01d60d041a380ed1ca60e5c069814101de02cc21840ef9676154c5928b5316ba2d341f2829e81db0d043208a71062103ae07186290c3e30fc32982390c7a18ec328865516a22e145bf843104a607cc24a8b8101d6163c5be833b07462bb2075c65304722d4416481d9005a038c1cb846b17061a3c1428b7880b7016c7ef40e996fe0e8c5be40e38ca619442cd40df9d0e0b94742839b073e3a2480d8c3680df125403740dd82ba02dc22e898081af197432d81330fa5034608180a2818f03448c780c7012207ec33b804b0b39031e068866d06661a6c7148653043219dc16c8f231366031c0fd859c81a320dc54e83331ec902660e58098802300444b440cd893a1182064c0fb008640f431840b7801e102a056c297015901160df8295008a1c1404b4087801e292c04340398ce60c0401c40b5856e3b7422440a58016194c2b5868a812b003c00a802504a900460088095028e3d9c7a78106812b00447b38095016e3ba405280b4816f025433f867b0cb63d9c24b8ad480df125c599401180de19fc2478f670cee004430d40b584a62b4a043c66d1cbe26cc1998219012205f4286818f1db2021a058cda31b3e0e7c5fb402f805e0d3201dc02f007502be017902a800b00bc00240ad805e3de2054c02f110d028e0178248814300bc3d0409d805e331a04cc02f1f25025e01780b6810b00bc3cd408381062e02033c99700cd) (ReplayFast.packedGroup 6 0xcd200ac007013e08c2005c00b09ba0294118400b8016031c083400f8ba20edc77986330b51002e102800b0462003c22184b90b19002e00a8f670fba3bb432c8025005a002c437871d21e5002e118800b1ece1f7c3b989b500ae42d4002801904e22712016c33710650056118800f09ba00b400a90b5003100b611880570015005600280150462002c7b387df0efa0c6c4e389b713ea423c0bd802c804b00940638648804b009401f84931eae1f7c3ee87e70ee61df47768799009600142728fcb0fe23f2469b873b17c643943da86f1038a0fac1e682a301ce20a404b404b8096002c3ce80570f5100fe025800b0f3a014c4638057007e001202bc4d9031200b2029c79d007e0014197804b0016006433a82fc807f009424b8f570fce1e64025851109ca095c39d8d69007e017c41089608097014c129804b018e25e2025c04b004a3d5c3f3879900ae001426c818910ea1ed428e832103ca0c540d98fd30165015e0258f570fce1e643ee8eed0fbe1df43b9825312ca20c4012851109ca1cec5f190e50f6a185c2048413037e0a8c01f80970de21fc40f7896a8097009412984931e9e25aa012c05700960094007828a804b015c01280210bc20cb402c80c7007e012c46988cd0822234202cc02501661d9c0498a0a80af012c029c2530bed012e85a8024805b04748124025818e094c0168955006e2574007803f004a1efa016c2530636250418d80c70cee1efc49b881f129224fc02582ab007e00b44a140518bae030c516403d807a0012026ca0b11bd011e5e18004808b00d42cf400180023a8a021c0010c4d00f600091f4806b0004877403380022b12014c00114ed007e0008068803b000405a4019816608c42b68007003202cc33b843313ba04b40009171046e16741098558803308c400e8019003e0dfc019400980021a2a003c2310b2208c433b8007007a031c00b800f00de2a2433c87e50f5a00240ae80b70f2e00a418f8ccf01b900a600b8079107223b2004c7bf00de031c54486790fca1eb418d8303063a23ac471883911ad001e118803d00160b9400082310cee00f406380170b92003c2f4800104621644005854f007a031c7b5890d0cee005c747822105ce10ec0038ac10c9e00a42468483056a054c0a082b707b20e2c1ed8441001218a40cc80d900ce3a5444f83090762011406f402980020b9c284800910c212fc87740098c3a187c02e8464800f08c42c8800b007a031c7b5890d0cee005c7478221115e003c03780071fa2013c004847508da00d430e861f005100d633b8231007a003c03780c7002e002c003800908ea3f4402785911ed624341108861077e00d415b8f9b02dd00d61188861077e003c33b803d00de031c00b800b000e002423684750c8e16447b5890d115e172431880350c560b2437e83410e7900d60008231001600f40638fd1009e2fc401a84ad001e01bc33b80170b22035c33c87e70f323a3c11085c90c16101c314842301aa1a2c1a784c306421c9c0238eef0f6a0fc4026804312e21484056404d8a1613a44834047818e08c433b8017020d010e0f587010e0a1bdc0c082b900860fc404b82970542015a021cd9917f6229c6c9400980023f4402784ad0b223dac4868e8f04420b9c2e4800f001a11244f78629019213d421a88611a5e22cc06980d50d16130c1b980b1037641640c040078462265c30e85cd0cee031c00b859100163dac4868043001a00240aa848509c6001a021c231132e187c30e8591001600f40638f6b121a19dc00b8e8f044222bc23a846d005205b4004c231132e187c82583ff05ce0022014c60b00ba183c3fb82d703fe0d245e882930052040c04c88a711f500f611885c90b2200f42a7800b1ed615b44868043238a3f44045849d1289010e2b68f6b0a9e172426b808b1fa2013c021849d0019010e30e815110c100f6118800f001615b47b580431f3200f43b38f25215a011c1a7834b086a05ac006403d8462172433b8087002e16440058be9034e3dac01e8117031e076c06783170732347a01ec315066200f2023c5910b920144402862a807b00041188677010e005c00581a70b922fa42b68f6b22e200f2021c0010462021c33b80170b9202e405f80bd00163dac0d3856d215a2fa401ec03d0ef6193416980cc807b191c3bd403b838202ba00dc1890009000e2e381d300050016901871904a6095451b800505561c640638e83002e006c01d89cd13aa04bc4cd809b0cb219ec3ee8eed09ce1f9c3cc87350fca1adc3ef872f082a125c0658d9d0f261ce429085db0d1e0344023403b946e095400282ab0e32031c00b831b00371c6412a847f006e25444c3882f1479001612a80050076024438c80c71d06006c12a403b800a28dc01d800f147900ee0488254800b28dc12a80050122003c5b1402f800209ea016cf670fba3bb43f286b70cb243cc4378cbd13fe0c9419180a8800b1c640638e8304aa02443c18095097208fa001ca71182d0006002800302c2325c000848f01da01ea002c02d000600042478073010500061218001005a000c342862b056603dc00186870ca640b4783804d007605b40b3800516b62c540178b4680771a1400186870ca62e045a88089161a05a45a0802f836e0b0a002c00302da00ba000cc97000640b4001800502c205540b6803d00761a1c0db80430002))) (q (q (ReplayFast.packedGroup 5 0x1eea01cc04b003e00e427184e51cbe007201ccf4f009600cc04885c50072171c000802506ee007c10b86bc8097024401e85c700023d3c012803306ee014401a8039003604bc008804f0096001402b801d09c60ecc2da83d5062a214c3b1405d80ba04942ce405d805e07ec048405b86e2419c858877680b3033c06080c505d9010618d80408087010c12f803a8087047c250820109ba0164021834e80b31a5413680f109ba08040f391630509012e027804b000b133c002405789a60012029c4f30009014626c8004809f10ec002404d83ce107c14c40478d22138c27280468097141c0024045808a0092000c0010a3d004e0008012808b0004869402b800200aa01fc001094d00ee00084a4807300040364033800226e2018c001144100b60008a0e804f0004518402580022722010c00113f5007e00089e2803b00044fe40198002219a00ac00114d5004600089a6801b00044c9400b8002251a004c0012089001e00089fb13ee17444fe4001818e0002001c4dd0089000600086770b36000c00081868007002c001812f000d000e2c680c70006041c00080110fca1adc18d831d11c602ec46c4003804a182c08380010166088c54e80110fca1adc38a800b13e60aa450d805100420c8401b8981048e009a000c2310072002c0598f6b034e15b400085910aaa005400189970afe15f482584210b8e0b9c019864d003e0adc00682b5097e0022001c01500160b9c00181f7040617f443083bf04e6034a001c00b01663f4402782110f863f4c00a80010b2210842b6801900de088c00182e70aaa00948f0801d072e10ec018830f061209cc01682bb01fe034c28481e2805b19fc3f2871504ce00b44c783a906f100b62c6891311810076210801900de031c15b800d0ce210ec72982b50b9a138c3de8106802b164400585c70166088c00c800100de10847b5856d004a19fc3f287150aaa222404582111fa63f443e1804f056e003416b816b02b217cc0ff819b037a195c3778703079607ac13380db1121000600c800b0b8e02cc00185910aaa144415582050ada0004282901d1f5e069c1108741184a002426a8bc911121c9c00e800d05ae17cc30780a7068205642918703116a07fc1a486ef05c61062000c00b0166000c00c82ab1ed608840008fd31fa2013c2e380b30ada081415580c7002a2184004851109aa0d3c44483c302a228e418683dd0be6183c3fb842b069201945e882930075005610285550afe15f41a783211de2041a000c00b0b8e02cc7b5904b06fa00041e1400b801600540488442802b002c0128091002a00b47b387e50d6e05d419b85d11b3a0132016c0c70016) (ReplayFast.packedGroup 3 0x16fc02c8e5280070c6c003400180060004011848f005e01f42e54007800e00fc00f80350b320aac0048033005642d4008802109ba0034167800b0a92198c3528247117a0ecc7f8801b085a015a003c01f0086001c15580010066002c098802500ea0032003c01f0f02002401a90b500220084203800706420ccc047801c800f101c00f8033001200d401084dd009200bc1008019069e0aec05580fd14b6469c00e800702f6006c30987c90efa1ec40074035803e13740248201005e00642e480350002008c247804d04d9007e00f8039081a00ca01cc0330072017400e804b1e9e009400f805109ca0dc435e40519e9e)) (q (ReplayFast.packedGroup 2 0x171c005c007002600340038041000e002c007c31b0061002e000800b00520174017803d098a01142178007001e1f243e3877d1dda0c6c00a802d006e468433087b9008d003e00382bd005e120402a400d80ba005c000400b825e00a2000c0010122083c2cd859f0ce215542e28565060e17ac01e8a710102) (q (ReplayFast.packedGroup 1 0xc013803b001600040488689000a002400384a117aa3f0c271800f080e0edc02d4003800600ea002c04f00a6006c002400d9e9e023401d40018002) (ReplayFast.packedGroup 0 0x1203001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30519 : (runProg 6 (evenMask 217) (s30519,get4 s30519 0) p30519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z800 96),(R Z5317 u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u71 Z2021 71),(R Z6783 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,(R Z7526 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5493,Z1082,Z1082⟩,⟨(R u107 Z2235 107),Z6892,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u116 Z3117 116),Z7717,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,(R Z4951 u90 90),Z387,Z387⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6034,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2435,Z7065,Z2435,Z2435⟩,Z3470⟩,⟨⟨(R Z623 u29 29),(R (R Z5193 u86 86) u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6554 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2646 116),(R Z7297 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4123 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z5371 u90 90) u102 102),Z859,Z859⟩,⟨(R (R Z2077 u100 100) u102 102),Z6813,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2914,(R Z7568 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4531 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u7 Z1148 7),(R Z5738 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6925,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3263 u125 125),(R Z7759 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z450,Z5019,Z450,Z450⟩,⟨Z1553,Z6150,Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z7106,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3528⟩,⟨⟨Z679,(R Z5217 u86 86),Z679,Z679⟩,⟨(R u36 Z1823 36),Z6698,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2719,Z7374,Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4187 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5396 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2126 121),(R Z6845 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z7605,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,Z5817,Z1205,Z1205⟩,⟨Z2325,(R Z6961 u28 28),Z2325,Z2325⟩,⟨Z3352,Z7802,Z3352,Z3352⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5067 u84 84) u86 86),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u96 Z1637 96),(R Z6310 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2509 57),Z7175,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3612⟩,⟨⟨(R u7 Z714 7),(R Z5271 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,Z6733,Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z7439,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4243 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5412 u90 90),Z976,Z976⟩,⟨Z2186,Z6866,Z2186,Z2186⟩,⟨(R u57 Z3031 57),Z7667,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4931 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,Z5962,Z1353,Z1353⟩,⟨(R Z2396 u102 102),Z7016,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3412,Z7847,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5138 u84 84) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1695 65),Z6418,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7226,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u71 Z751 71),(R Z5295 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),Z6755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z7470,Z2839,Z2839⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5322 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2032,Z6789,Z2032,Z2032⟩,⟨Z2877,Z7536,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4300 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1090 30),Z5502,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2239 107),Z6896,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3207 126),(R Z7736 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4961,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1484 93),Z6050,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2440 107),Z7075,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3498⟩,⟨⟨(R u93 Z635 93),(R (R Z5201 u86 86) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1763 u102 102),Z6606,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z7303,Z2651,Z2651⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4145 u84 84) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,(R Z5376 u90 90),Z873,Z873⟩,⟨(R Z2081 u100 100),Z6823,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2923 116),Z7583,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4567,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5750 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z6931,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z7773,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),Z5035,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z6194 u28 28),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2485,(R Z7130 u28 28),Z2485,Z2485⟩,Z3546⟩,⟨⟨Z689,(R Z5221 u86 86),Z689,Z689⟩,⟨(R u36 Z1831 36),Z6716,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7389,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4209 u86 86) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z5400 u90 90),Z930,Z930⟩,⟨Z2145,Z6851,Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4910 u84 84) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1228 96),Z5830,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2336,Z6966,Z2336,Z2336⟩,⟨Z3372,Z7811,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5072 u84 84) u86 86),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6338,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 Z2518 57),Z7195,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3637⟩,⟨⟨(R u7 Z722 7),(R Z5275 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1922 u102 102),Z6739,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2809 126),Z7453,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5416 u90 90),Z1023,Z1023⟩,⟨(R u107 Z2217 107),Z6875,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3048 121),(R Z7689 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4935 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5978,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z7031,Z2411,Z2411⟩,Z3418⟩,⟨⟨(R u76 Z590 76),(R Z5150 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1704 65),Z6438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z7250 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3675⟩,⟨⟨Z773,(R Z5299 u86 86),Z773,Z773⟩,⟨(R u7 Z1992 7),Z6760,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z7483,Z2850,Z2850⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5326 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2044,(R Z6796 u28 28),Z2044,Z2044⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7547,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z263,(R Z4311 u90 90),Z263,Z263⟩,⟨(R u7 Z1132 7),(R Z5715 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2253 36),Z6908,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7744 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5004 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6074,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2454,Z7088,Z2454,Z2454⟩,Z3505⟩,⟨⟨Z652,(R (R Z5205 u86 86) u90 90),Z652,Z652⟩,⟨(R u36 Z1771 36),Z6626,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2693 116),Z7329,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4165 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5380 u90 90),Z882,Z882⟩,⟨(R u57 Z2093 57),Z6833,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2941 57),(R Z7590 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4654,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z5769,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6941,Z2310,Z2310⟩,⟨Z3326,Z7787,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),Z5052,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6218,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2493,Z7147,Z2493,Z2493⟩,Z3568⟩,⟨⟨(R Z701 u94 94),(R (R Z5262 u86 86) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6721 u28 28),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R Z2745 u61 61),(R Z7413 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4215 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z5404 u90 90),Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),Z6857,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7617,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4917 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5841,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2345 u125 125),Z6985,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,Z7820,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5080 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6362 u28 28),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 Z2541 121),Z7206,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),(R Z5287 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,Z6744,Z1931,Z1931⟩,⟨Z2827,Z7458,Z2827,Z2827⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4274 u90 90),Z141,Z141⟩,⟨(R Z1049 u29 29),Z5466,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u107 Z2223 107),Z6884,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7705,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4942 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,Z5998,Z1376,Z1376⟩,⟨(R Z2427 u43 43),Z7055,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3427⟩,⟨⟨(R u76 Z594 76),(R Z5172 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u36 Z1723 36),Z6502,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2613,Z7267,Z2613,Z2613⟩,Z3707⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5305 u86 86),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u7 Z1997 7),Z6765,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z7496,Z2855,Z2855⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4094,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z5367 u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z2049 36),Z6807,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2907,Z7557,Z2907,Z2907⟩⟩,⟨⟨Z270,Z4362,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z5731 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2269 107),Z6919,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7749 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5011 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6126,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,Z7098,Z2472,Z2472⟩,Z3519⟩,⟨⟨Z663,(R Z5212 u86 86),Z663,Z663⟩,⟨(R Z1814 u100 100),Z6658,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7352,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4176 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5392 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2119 121),(R Z6840 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7594 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4679,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,Z5777,Z1177,Z1177⟩,⟨(R (R Z2319 u46 46) u61 61),Z6953,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5062 u84 84) u86 86) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 Z1589 96),Z6278,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2503 u128 128),Z7155,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩,⟨⟨Z705,(R (R Z5266 u86 86) u102 102),Z705,Z705⟩,⟨Z1893,Z6726,Z1893,Z1893⟩,⟨Z2761,Z7427,Z2761,Z2761⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4231 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z968 u84 84),(R Z5408 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2177,Z6862,Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z7636,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4926 u86 86) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5852,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),(R Z6996 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z7827,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5085 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1672 1),Z6382,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨(R u71 Z745 71),(R Z5291 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6750,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2833,Z7465,Z2833,Z2833⟩,Z3840⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4283 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1077,Z5486,Z1077,Z1077⟩,⟨(R u107 Z2230 107),Z6888,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7712,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4947 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z6014,Z1390,Z1390⟩,⟨Z2431,Z7061,Z2431,Z2431⟩,Z3445⟩,⟨⟨(R u76 Z598 76),(R Z5182 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1732,(R Z6534 u28 28),Z1732,Z1732⟩,⟨(R u116 Z2642 116),Z7283,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3713⟩,⟨⟨(R u76 Z791 76),(R Z5309 u86 86),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u71 Z2013 71),Z6776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2862,Z7516,Z2862,Z2862⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u76 Z801 76) 96),(R Z5319 u90 90),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u71 Z2022 71),Z6785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2874,Z7532,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1084 30),Z5497,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u107 Z2236 107),Z6893,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3120 u128 128),Z7723,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4955 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),Z6038,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2437,(R Z7072 u28 28),Z2437,Z2437⟩,Z3471⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5197 u86 86) u90 90) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6558 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2647 116),Z7299,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4125 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5372 u90 90) u102 102),Z864,Z864⟩,⟨(R (R Z2078 u100 100) u102 102),Z6814,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u116 Z2916 116),(R Z7578 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4546 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u7 Z1149 7),(R Z5741 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6926,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3317,(R Z7760 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z459,Z5020,Z459,Z459⟩,⟨Z1571,Z6154,Z1571,Z1571⟩,⟨Z2481,Z7120,Z2481,Z2481⟩,Z3530⟩,⟨⟨Z680,(R Z5218 u86 86),Z680,Z680⟩,⟨(R u36 Z1825 36),Z6706,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2731,Z7379,Z2731,Z2731⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4191 u86 86) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z5397 u90 90),Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z6847 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z7607,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4713,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u32 32),Z5821,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2330,Z6963,Z2330,Z2330⟩,⟨Z3353,Z7803,Z3353,Z3353⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5069 u84 84) u86 86),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u96 Z1638 96),Z6318,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2512 57),Z7188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R Z5272 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1919 u102 102),Z6735,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2771 u125 125),(R Z7445 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4246 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5413 u90 90),Z982,Z982⟩,⟨Z2187,Z6868,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7669,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4932 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨Z2401,Z7017,Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u76 Z587 76),(R (R Z5140 u84 84) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),Z6422,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3671⟩,⟨⟨Z754,(R Z5296 u86 86),Z754,Z754⟩,⟨(R u7 Z1986 7),Z6756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2840,Z7471,Z2840,Z2840⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4051 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5323 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z2035 36),Z6790,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2878,Z7539,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4303 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1093 30),Z5505,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u107 Z2240 107),Z6897,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7741 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4963,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2444 107),Z7077,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3500⟩,⟨⟨(R u93 Z641 93),(R (R Z5202 u86 86) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6610,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2656,Z7304,Z2656,Z2656⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4150 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z875,(R Z5377 u90 90),Z875,Z875⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6829 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2928 u128 128),Z7584,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5752 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R Z6936 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3323,Z7777,Z3323,Z3323⟩⟩,⟨⟨(R Z464 u12 12),Z5037,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1578 u32 32),Z6202,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2487,(R Z7132 u28 28),Z2487,Z2487⟩,Z3547⟩,⟨⟨Z693,(R (R Z5258 u86 86) u102 102),Z693,Z693⟩,⟨(R u36 Z1833 36),Z6717,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4211 u86 86) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z5401 u90 90),Z938,Z938⟩,⟨Z2151,Z6852,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4913 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5833,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2339,Z6967,Z2339,Z2339⟩,⟨Z3373,Z7812,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5073 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6346,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 Z2525 57),Z7201,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3639⟩,⟨⟨(R u7 Z723 7),(R Z5276 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1923,Z6740,Z1923,Z1923⟩,⟨(R (R Z2821 u86 86) u102 102),Z7454,(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R Z5417 u90 90),Z1030,Z1030⟩,⟨(R u107 Z2220 107),Z6877,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3055 121),(R Z7690 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4936 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5986,Z1369,Z1369⟩,⟨Z2415,Z7033,Z2415,Z2415⟩,Z3422⟩,⟨⟨(R u76 Z591 76),(R Z5151 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1706,Z6446,Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z7252 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3677⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5301 u86 86),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z7485,Z2852,Z2852⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4060 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5363 u90 90) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2045,Z6799,Z2045,Z2045⟩,⟨(R (R Z2902 u54 54) u64 64),Z7548,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z267,Z4339,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5716 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z6910,Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7745 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5005 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6082,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2459,Z7090,Z2459,Z2459⟩,Z3506⟩,⟨⟨Z653,(R (R Z5206 u86 86) u90 90),Z653,Z653⟩,⟨(R Z1791 u43 43),Z6634,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2694 116),Z7331,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4167 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z884,(R Z5381 u90 90),Z884,Z884⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6834,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4662,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5770,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6942,Z2313,Z2313⟩,⟨Z3328,Z7788,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z481 76),Z5056,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6234,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2495,Z7149,Z2495,Z2495⟩,Z3569⟩,⟨⟨(R Z702 u94 94),(R (R Z5263 u86 86) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨Z2746,Z7415,Z2746,Z2746⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4222 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),(R Z5405 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6858,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7623,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4920 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5842,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),(R Z6993 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,Z7822,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5081 u84 84) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z7208,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R Z5288 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1937,Z6745,Z1937,Z1937⟩,⟨Z2828,Z7461,Z2828,Z2828⟩,Z3833⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4275 u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u93 Z1064 93),Z5471,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u107 Z2224 107),Z6885,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3059 121),Z7707,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4944 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,Z6002,Z1381,Z1381⟩,⟨(R u107 Z2428 107),Z7057,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3428⟩,⟨⟨(R u76 Z595 76),(R Z5176 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1724 36),Z6518,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2632,Z7273,Z2632,Z2632⟩,Z3708⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5306 u86 86),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u71 Z2007 71),Z6771,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2856,Z7497,Z2856,Z2856⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z5368 u90 90) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2054,(R Z6808 u28 28),Z2054,Z2054⟩,⟨Z2908,Z7558,Z2908,Z2908⟩⟩,⟨⟨Z272,Z4367,Z272,Z272⟩,⟨(R u7 Z1143 7),(R Z5732 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2271 107),Z6920,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7750 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6130 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7099,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u30 Z664 30),(R Z5214 u86 86),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1819 36),Z6674,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7355 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4182 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5393 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4683,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5781,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),Z6954,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3339,Z7798,Z3339,Z3339⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5063 u84 84) u86 86),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u93 Z1594 93),Z6294,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2504 u128 128),Z7163,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R (R Z5267 u86 86) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,Z6730,Z1894,Z1894⟩,⟨(R Z2766 u125 125),(R Z7434 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4235 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5409 u90 90),Z969,Z969⟩,⟨Z2180,Z6863,Z2180,Z2180⟩,⟨(R u57 Z3020 57),(R Z7644 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4927 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1305 30),Z5856,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2386 126),Z7005,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z7831,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5086 u84 84) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1689 65),Z6386,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7218,Z2560,Z2560⟩,Z3661⟩,⟨⟨(R u71 Z746 71),(R Z5292 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6751,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2834,Z7467,Z2834,Z2834⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4286 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1078 30),Z5487,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2232 107),Z6889,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7713,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4948 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1391,Z6018,Z1391,Z1391⟩,⟨(R u107 Z2432 107),Z7062,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3446⟩,⟨⟨Z599,(R Z5185 u84 84),Z599,Z599⟩,⟨Z1737,(R Z6538 u28 28),Z1737,Z1737⟩,⟨(R u116 Z2643 116),Z7286,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3733⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5310 u86 86),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u71 Z2016 71),Z6778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,Z7517,Z2863,Z2863⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3931 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u76 Z803 76) 96),(R Z5320 u90 90),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u71 Z2023 71),Z6786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2875,Z7534,Z2875,Z2875⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4298 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1087 30),Z5498,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2237 107),Z6894,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3204 126),(R Z7733 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4958,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),Z6042,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2438 107),Z7073,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3472⟩,⟨⟨(R u93 Z628 93),(R (R Z5198 u86 86) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6566 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2648 116),Z7300,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4127 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,(R Z5374 u90 90),Z866,Z866⟩,⟨(R (R Z2079 u100 100) u102 102),Z6817,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u116 Z2917 116),Z7580,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4562,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R Z5742 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,Z6927,Z2280,Z2280⟩,⟨Z3318,Z7769,Z3318,Z3318⟩⟩,⟨⟨Z460,Z5031,Z460,Z460⟩,⟨Z1572,Z6178,Z1572,Z1572⟩,⟨Z2482,Z7121,Z2482,Z2482⟩,Z3534⟩,⟨⟨Z682,(R Z5219 u86 86),Z682,Z682⟩,⟨(R u36 Z1827 36),Z6713,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2735,Z7380,Z2735,Z2735⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4192 u86 86) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z919,(R Z5398 u90 90),Z919,Z919⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z7608,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4904 u84 84) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u32 32),Z5822,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2332,Z6964,Z2332,Z2332⟩,⟨Z3355,Z7808,Z3355,Z3355⟩⟩,⟨⟨Z531,(R (R Z5070 u84 84) u86 86),Z531,Z531⟩,⟨(R u96 Z1640 96),Z6330,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2515 57),Z7189,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R Z5273 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u102 102),Z6737,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2800 126),(R Z7446 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4247 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5414 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2188,Z6869,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z7672,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4933 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z5970,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z7018,Z2404,Z2404⟩,Z3415⟩,⟨⟨(R u76 Z588 76),(R (R Z5142 u84 84) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),Z6430,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z7243,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3672⟩,⟨⟨Z758,(R Z5297 u86 86),Z758,Z758⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z7473,Z2848,Z2848⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4053 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5324 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z2041 36),Z6792,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2888,Z7543,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1099 u54 54),Z5508,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u107 Z2241 107),Z6898,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7742 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z402 1),Z4964,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1487 93),(R Z6062 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2446 107),Z7078,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3501⟩,⟨⟨(R u93 Z644 93),(R (R Z5203 u86 86) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨Z2658,Z7316,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4151 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R Z5378 u90 90),Z877,Z877⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4627,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5766,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6938,Z2295,Z2295⟩,⟨Z3324,Z7778,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z470 76),Z5040,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6206,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2489,Z7140,Z2489,Z2489⟩,Z3550⟩,⟨⟨Z696,(R (R Z5260 u86 86) u102 102),Z696,Z696⟩,⟨(R u36 Z1836 36),Z6718,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7406,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4213 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5402 u90 90),Z940,Z940⟩,⟨(R (R Z2157 u46 46) u58 58),Z6853,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4914 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5837,Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z6976,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7814,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6350,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 Z2535 121),Z7202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R Z5285 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z6741,Z1925,Z1925⟩,⟨Z2825,Z7456,Z2825,Z2825⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4271 u90 90) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5462 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u107 Z2221 107),Z6878,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4937 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z5990 u28 28),Z1372,Z1372⟩,⟨(R Z2423 u43 43),Z7039,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3424⟩,⟨⟨(R u76 Z592 76),(R Z5155 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,(R Z6494 u28 28),Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z7260,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3689⟩,⟨⟨(R Z780 u12 12),(R Z5302 u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1995 7),Z6763,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,(R Z7491 u28 28),Z2853,Z2853⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4091,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z5365 u90 90) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2047 36),Z6800,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7549,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4342,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5726 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2256 36),Z6912,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7747 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5007 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6086,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2461,Z7091,Z2461,Z2461⟩,Z3512⟩,⟨⟨Z654,(R (R Z5207 u86 86) u90 90),Z654,Z654⟩,⟨(R u107 Z1805 107),Z6638,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2697 116),Z7346,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R Z4170 u84 84),Z35,Z35⟩,⟨Z887,(R Z5390 u90 90),Z887,Z887⟩,⟨(R u121 Z2115 121),Z6835,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R Z7592 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6947,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3333,Z7791,Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5057 u84 84) u86 86) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 Z1586 96),Z6246,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2498,Z7153,Z2498,Z2498⟩,Z3572⟩,⟨⟨(R Z703 u94 94),(R (R Z5264 u86 86) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1874,Z6724,Z1874,Z1874⟩,⟨Z2755,Z7416,Z2755,Z2755⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4223 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5406 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2164,Z6859,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7627,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4921 u86 86) u90 90),Z334,Z334⟩,⟨(R u121 Z1277 121),Z5846,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),(R Z6994 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7823,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5082 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),Z6370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z7210,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨(R u71 Z740 71),(R Z5289 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6747,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2829,Z7463,Z2829,Z2829⟩,Z3835⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4276 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u93 Z1067 93),Z5472,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u107 Z2225 107),Z6886,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7708,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4945 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,Z6006,Z1388,Z1388⟩,⟨Z2429,(R Z7058 u28 28),Z2429,Z2429⟩,Z3430⟩,⟨⟨(R u76 Z596 76),(R Z5178 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u36 Z1726 36),Z6522,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2635 u52 52),Z7274,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3710⟩,⟨⟨(R u96 Z787 96),(R Z5307 u86 86),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u71 Z2010 71),Z6772,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2859,(R Z7512 u28 28),Z2859,Z2859⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z5369 u90 90) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2064,Z6810,Z2064,Z2064⟩,⟨(R u116 Z2910 116),Z7561,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4514 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1145 7),(R Z5736 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6922 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7751 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z436,Z5016,Z436,Z436⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6138,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7100,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u30 Z666 30),(R Z5215 u86 86),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1820 36),Z6678,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7357 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4183 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5394 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2951 121),Z7601,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4686,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z5784,Z1195,Z1195⟩,⟨(R Z2321 u61 61),Z6956,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,Z7799,Z3341,Z3341⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5065 u84 84) u86 86),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u93 Z1595 93),Z6298,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2505 u128 128),Z7167,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z5269 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,Z6731,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z7436,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4237 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R Z5410 u90 90),Z971,Z971⟩,⟨Z2183,Z6864,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R Z7645 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4929 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5868,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z7009,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5087 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1692 65),Z6398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7220,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u71 Z748 71),(R Z5293 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1977,Z6753,Z1977,Z1977⟩,⟨Z2836,Z7468,Z2836,Z2836⟩,Z3858⟩⟩,⟨⟨⟨Z194,(R Z4287 u90 90),Z194,Z194⟩,⟨Z1079,Z5488,Z1079,Z1079⟩,⟨(R u107 Z2233 107),Z6890,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7714,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4949 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,Z6026,Z1392,Z1392⟩,⟨(R u107 Z2433 107),Z7063,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3449⟩,⟨⟨(R Z620 u29 29),(R Z5188 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1746,(R Z6542 u28 28),Z1746,Z1746⟩,⟨(R u116 Z2644 116),Z7293,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3735⟩,⟨⟨(R u76 Z797 76),(R Z5312 u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2018 71),Z6780,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z7518,Z2864,Z2864⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3947,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R Z5321 u90 90),Z811,Z811⟩,⟨Z2030,Z6788,Z2030,Z2030⟩,⟨Z2876,Z7535,Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5501,Z1088,Z1088⟩,⟨(R u107 Z2238 107),Z6895,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3205 126),(R Z7734 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4959,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6046,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u107 Z2439 107),Z7074,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3489⟩,⟨⟨(R u93 Z631 93),(R (R Z5200 u86 86) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1762 u100 100),Z6602,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2649 116),Z7302,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z868,(R Z5375 u90 90),Z868,Z868⟩,⟨(R Z2080 u102 102),Z6822,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2920,Z7581,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),Z4566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5748 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2281 76),Z6928,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,Z7771,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u12 12),Z5034,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1574 u29 29) u32 32),Z6190,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2484,(R Z7129 u28 28),Z2484,Z2484⟩,Z3545⟩,⟨⟨Z687,(R Z5220 u86 86),Z687,Z687⟩,⟨(R u36 Z1829 36),Z6715,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2738,Z7385,Z2738,Z2738⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4195 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R Z5399 u90 90),Z926,Z926⟩,⟨Z2140,Z6849,Z2140,Z2140⟩,⟨(R u121 Z2957 121),Z7609,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1217 96),Z5823,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2334,Z6965,Z2334,Z2334⟩,⟨Z3357,Z7809,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5071 u84 84) u86 86),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u96 Z1649 96),Z6334,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2516 57),Z7193,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),(R Z5274 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u102 102),(R Z6738 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 Z2803 126),(R Z7448 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4248 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5415 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u107 Z2216 107),Z6874,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7673,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4934 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5974,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,Z7027,Z2409,Z2409⟩,Z3417⟩,⟨⟨(R u76 Z589 76),(R (R Z5146 u84 84) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1703 65),Z6434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),(R Z7249 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3674⟩,⟨⟨Z762,(R Z5298 u86 86),Z762,Z762⟩,⟨(R u7 Z1990 7),Z6759,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2849,Z7482,Z2849,Z2849⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4055 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5325 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z2042 36),Z6793,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7546,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4307 u90 90),Z247,Z247⟩,⟨Z1129,(R Z5710 u102 102),Z1129,Z1129⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3231,(R Z7743 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R Z5002 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1490 93),Z6070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,Z7086,Z2451,Z2451⟩,Z3503⟩,⟨⟨Z647,(R (R Z5204 u86 86) u90 90),Z647,Z647⟩,⟨(R u36 Z1768 36),Z6618,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4162 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R Z5379 u90 90),Z879,Z879⟩,⟨(R u57 Z2089 57),Z6832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4650,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2306,Z6939,Z2306,Z2306⟩,⟨Z3325,Z7779,Z3325,Z3325⟩⟩,⟨⟨Z473,Z5050,Z473,Z473⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6214,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2491,Z7145,Z2491,Z2491⟩,Z3564⟩,⟨⟨(R Z699 u94 94),(R (R Z5261 u86 86) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6720,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7407,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4214 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R Z5403 u90 90),Z943,Z943⟩,⟨(R (R Z2159 u46 46) u58 58),Z6856,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7615,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4915 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5838,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),(R Z6982 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7818,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5078 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6358,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u121 Z2538 121),Z7204,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R Z5286 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1928,Z6743,Z1928,Z1928⟩,⟨Z2826,Z7457,Z2826,Z2826⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4272 u90 90) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5463 u102 102),Z1046,Z1046⟩,⟨(R u107 Z2222 107),Z6880,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3057 121),(R Z7693 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4941 u90 90) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5994,Z1375,Z1375⟩,⟨(R Z2426 u43 43),Z7045,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3425⟩,⟨⟨(R u76 Z593 76),(R Z5170 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u36 Z1714 36),Z6498,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2611,Z7265,Z2611,Z2611⟩,Z3696⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5303 u86 86),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z7494,Z2854,Z2854⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5366 u90 90) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z2048 36),Z6802,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u116 Z2905 116),Z7551,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z269,Z4355,Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5730 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2259 36),Z6916,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3257,(R Z7748 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z5010 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6114,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2463,(R Z7097 u28 28),Z2463,Z2463⟩,Z3517⟩,⟨⟨Z657,(R (R Z5211 u86 86) u102 102),Z657,Z657⟩,⟨(R u107 Z1808 107),Z6642,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2703 116),Z7350,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5391 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6839 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z7593 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5773,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6951,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3335,Z7795,Z3335,Z3335⟩⟩,⟨⟨Z493,(R (R Z5058 u84 84) u86 86),Z493,Z493⟩,⟨(R u96 Z1588 96),Z6270,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2501 u128 128),Z7154,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3575⟩,⟨⟨(R Z704 u94 94),(R (R Z5265 u86 86) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1879,Z6725,Z1879,Z1879⟩,⟨Z2758,Z7418,Z2758,Z2758⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4227 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z5407 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2173,Z6860,Z2173,Z2173⟩,⟨Z3018,Z7629,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4922 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5850,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2380 126),(R Z6995 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7824,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5084 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),Z6374,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3653⟩,⟨⟨(R u71 Z742 71),(R Z5290 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6749,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,Z7464,Z2830,Z2830⟩,Z3837⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4282 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1072 u86 86),Z5481,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u107 Z2226 107),Z6887,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z7709,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R Z4946 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨Z2430,Z7060,Z2430,Z2430⟩,Z3443⟩,⟨⟨(R u76 Z597 76),(R Z5181 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1729,Z6530,Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z7275,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3712⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5308 u86 86),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u71 Z2012 71),Z6775,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2860,Z7515,Z2860,Z2860⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4121 u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z5370 u90 90) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,Z6811,Z2076,Z2076⟩,⟨(R u116 Z2911 116),Z7563,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4530 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u7 Z1146 7),(R Z5737 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2274 107),Z6924,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7753 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z440,Z5018,Z440,Z440⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6142,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7102,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R u30 Z669 30),(R Z5216 u86 86),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1822 36),Z6690,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7373,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4186 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5395 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6844 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2952 121),Z7602,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4691,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u32 32),Z5788,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2323,Z6959,Z2323,Z2323⟩,⟨Z3351,Z7800,Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5066 u84 84) u86 86),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1597,Z6306,Z1597,Z1597⟩,⟨(R Z2506 u128 128),Z7174,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R Z5270 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1911,Z6732,Z1911,Z1911⟩,⟨(R Z2769 u125 125),Z7437,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3822⟩⟩,⟨⟨⟨Z88,(R Z4239 u86 86),Z88,Z88⟩,⟨Z973,(R Z5411 u90 90),Z973,Z973⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7661,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4930 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z7011,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z7843,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z585 76),(R Z5100 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1694 65),(R Z6410 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7222,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u71 Z749 71),(R Z5294 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z6754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z7469,Z2838,Z2838⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4289 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),Z5492,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2234 107),(R Z6891 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7715,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4950 u90 90),Z386,Z386⟩,⟨Z1393,Z6030,Z1393,Z1393⟩,⟨(R u107 Z2434 107),Z7064,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3469⟩,⟨⟨Z621,(R Z5192 u84 84),Z621,Z621⟩,⟨Z1758,(R Z6550 u28 28),Z1758,Z1758⟩,⟨(R u116 Z2645 116),Z7294,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3737⟩,⟨⟨(R u96 Z798 96),(R (R Z5316 u90 90) u102 102),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u71 Z2019 71),Z6782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2865,(R Z7524 u28 28),Z2865,Z2865⟩,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30519 ok30519)
