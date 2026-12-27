import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s29170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3489988619) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 8265096193911231774748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040845519) (lf 1053962166686400588) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 119852807847947) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 136347495530536) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 7305577262904345001996) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 891820485338775620) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122309) (lf 139646432772120) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819259547) (lf 9150539918246993887276) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401054597152) (lf 6493992585651732906004) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663)) (node (node (lf 6375596055) (lf 1144040757645852696) (lf 6375596055) (lf 6375596055)) (node (lf 5704818755) (lf 1144042956669141044) (lf 5704818755) (lf 5704818755)) (node (lf 1630363545428901930) (lf 8191120065332397817882) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3416479))) (node (node (node (lf 1204359) (lf 136348770959400) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 8855473069064303984668) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430928) (lf 8486511196778003169364) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147447) (lf 999890383721447462) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 1035947767908483083) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 1144037459110920232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 972886378143219782) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 126450682724376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672815) (lf 864791188308672564) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925347) (lf 855765300040679444) (lf 1925347) (lf 1925347)) (lf 3359067)) (node (node (lf 35736342732825) (lf 6715389547731715719196) (lf 35736342732825) (lf 35736342732825)) (node (lf 663621) (lf 9371900852629469298742) (lf 663621) (lf 663621)) (node (lf 62129856929839) (lf 7969741125347505913888) (lf 62129856929839) (lf 62129856929839)) (lf 9060122648))) (node (node (node (lf 2483134469) (lf 105562176487476) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1144008871808172072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 8855446081551400173658) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161192) (lf 936845486496284720) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 270353) (lf 1117019160754192486) (lf 270353) (lf 270353)) (node (lf 1466515) (lf 1035922479140732972) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 7453340366678639755276) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559)) (node (node (lf 120407060603027) (lf 1008911876090232856) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 1080969471201902644) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 999880488116797460) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)) (node (node (lf 1008911880453079196) (lf 1008892084880834588) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1053962173398212746) (lf 1080969471202000960) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735783) (lf 891800694129475616) (lf 140203907735783) (lf 140203907735783)) (lf 128651921014808))) (node (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1080963973643681832) (lf 3288719399) (lf 3288719399)) (node (lf 16577667271) (lf 9150639029324633423974) (lf 16577667271) (lf 16577667271)) (node (lf 140204243271870) (lf 999913478834339920) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127763) (lf 1035913683047514136) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 7305586274501646270484) (lf 17114603743) (lf 17114603743)) (lf 3473717)) (node (node (lf 88521223397517) (lf 1035944469373550616) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 1117009263874179124) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642343) (lf 882787997316579350) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 15235080355) (lf 864776895462899740) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 8855473088855513284672) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 855785095276511268) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 864776899690758172)))) (node (node (node (node (lf 286731) (lf 100064886702120) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965261) (lf 1117015860944044108) (lf 7583965261) (lf 7583965261)) (node (lf 679987) (lf 101166210678822) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 131948912148491) (lf 139275) (lf 139275)) (node (lf 62125695688745) (lf 1035944469373550632) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120901717) (lf 8191020978444014092300) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 8191291225207982391364) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747794) (lf 954857684640038936) (lf 116558702747794) (lf 116558702747794)) (node (lf 12752142490) (lf 8855419034664868462636) (lf 12752142490) (lf 12752142490)) (node (lf 123710025179345) (lf 6494001592850987663380) (lf 123710025179345) (lf 123710025179345)) (lf 3375437)) (node (node (lf 12819112095) (lf 819740897712603164) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 7822284278442500816950) (lf 14295801989) (lf 14295801989)) (node (lf 131407411962027) (lf 7674728324857902694426) (lf 131407411962027) (lf 131407411962027)) (lf 3441023))) (node (node (node (lf 1335435) (lf 94567328546860) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 9150638988642703196188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933395) (lf 9371954912317672259668) (lf 5704933395) (lf 5704933395)) (node (lf 17114800375) (lf 101166479114282) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 1144040757645852712) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224209946) (lf 6494001588452941152268) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 8781587038866296668234) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 139646432870424) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732696719070564040734) (lf 1008906378532012084) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007363) (lf 7674737328758622568468) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 53328528744465) (lf 8043555121041219354652) (lf 53328528744465) (lf 53328528744465)) (node (lf 729169) (lf 9371927874227233570870) (lf 729169) (lf 729169)) (node (lf 69826438324327) (lf 792721502327144480) (lf 69826438324327) (lf 69826438324327)) (lf 105557411430411))) (node (node (node (lf 13221666949) (lf 9328754740) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 116553870114856) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522401300) (lf 8855491117547673960538) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712122584) (lf 104465953521726) (lf 16712122584) (lf 16712122584))) (node (node (lf 5436088337) (lf 1144042956669141003) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 1144008871808237612) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843413) (lf 7969885229540465754124) (lf 1843413) (lf 1843413)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 1116998268757737496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 119852807847988) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 7674566193072293806102) (lf 131407143526567) (lf 131407143526567)) (lf 3441003)) (node (node (lf 1335331) (lf 1116978477548339228) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 8855392024062220468288) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 972865487422292000) (lf 140203907735727) (lf 140203907735727)) (lf 136347495104523))) (node (node (node (lf 1400971) (lf 1116992772475125814) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1008911876090232872) (lf 4228243499) (lf 4228243499)) (node (lf 14967005335) (lf 9372063010803357253738) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 130854232637544) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 1144000075715018776) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 981879282807177260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 675621314945531924) (lf 140202699612319) (lf 140202699612319)) (lf 3424567)) (node (node (lf 10805813397) (lf 1144030862041055256) (lf 10805813397) (lf 10805813397)) (node (lf 6644359235) (lf 1053962166686400564) (lf 6644359235) (lf 6644359235)) (node (lf 66527500754985) (lf 7969930271034297679894) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)) (node (node (lf 1351717) (lf 8486367050803601473564) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 9150666030031676768320) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 7674737337554715590692) (lf 62129856716849) (lf 62129856716849)) (lf 981870486713761803)))) (node (node (node (node (lf 548899) (lf 116557292929064) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 8855419025868775440412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901350691461298487312) (lf 1117021358502264908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 7305793449980110340134) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 981901273039798283) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 1035947767908483112) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 6272568601973985820684) (lf 6510288921) (lf 6510288921)) (node (lf 3260687) (lf 999906876395864132) (lf 3260687) (lf 3260687))) (node (node (lf 30238650343447) (lf 1116987273641295896) (lf 30238650343447) (lf 30238650343447)) (node (lf 532533) (lf 8634085127377715462188) (lf 532533) (lf 532533)) (node (lf 15101272225) (lf 747678908983590932) (lf 15101272225) (lf 15101272225)) (lf 3490125)) (node (node (lf 14966579355) (lf 981870486713860124) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 1053942375476985910) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139946) (lf 936833391868379162) (lf 130857656139946) (lf 130857656139946)) (lf 100064618266635))) (node (node (node (lf 1597603) (lf 954857684640038923) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 9372062967922403770396) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 8855491114249139077204) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 909828291610361904) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433759) (lf 1053965465221333003) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 1144046255204073512) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967070875) (lf 7453277316283856453644) (lf 14967070875) (lf 14967070875)) (node (lf 3440925) (lf 999913473465630800) (lf 3440925) (lf 3440925))) (node (node (lf 5972893717) (lf 981884780365135896) (lf 5972893717) (lf 5972893717)) (node (lf 17114341567) (lf 1116992771199516724) (lf 17114341567) (lf 17114341567)) (node (lf 15235326117) (lf 7674755343157132083220) (lf 15235326117) (lf 15235326117)) (lf 3375457)) (node (node (lf 87046201075363972919787536) (lf 8855211860285916020764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 972878685319921696) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116557292929048))) (node (node (node (lf 1630343) (lf 119856096297012) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 128649974415400) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 8855473106447699329120) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 972885284000301124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940557) (lf 774704900767711256) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 8191264172823892541452) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 15944730714125) (lf 123151745384472) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 131948912148532) (lf 4362477601) (lf 4362477601)) (node (lf 131407143297191) (lf 6493992586751244533782) (lf 131407143297191) (lf 131407143297191)) (lf 3260783)) (node (node (lf 3422871587) (lf 7822239228152575868956) (lf 3422871587) (lf 3422871587)) (node (lf 12248998395249496195084) (lf 8634058116775067467840) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485263) (lf 828753601907441700) (lf 140203773485263) (lf 140203773485263)) (lf 85764591550475))) (node (node (node (lf 42334217805837) (lf 1008911876090232843) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1116998268757737512) (lf 7449600047) (lf 7449600047)) (node (lf 16577716375) (lf 5903624713299868942348) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 8781541996272953114686) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 5100601368) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1080958476085723180) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 7305631310497920057364) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 2214846491) (lf 1144034160575987736) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 7584161833) (lf 6272613645666841002010) (lf 7584161833) (lf 7584161833)) (lf 3408249)) (node (node (lf 11611185285) (lf 954848888547278876) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 1008922871206674508) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488242360368) (lf 999889284209819684) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1053928081825431563)))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 8855446047466539712540) (lf 3288670247) (lf 3288670247)) (node (lf 123159329751184) (lf 1144050653250650188) (lf 123159329751184) (lf 123159329751184)) (node (lf 135255098540210) (lf 891803992664358950) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9961593105864873607178) (lf 1117009265149542484) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 91882494582086001678942224) (lf 1035951066443415592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 6272586616372495335436) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391))) (node (node (lf 1252030385236402194) (lf 5100699672) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 434205) (lf 9371981911925203976236) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 936849887495585812) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 1080949679992406044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 663623) (lf 8265096208204882935862) (lf 663623) (lf 663623)) (node (lf 1957999) (lf 6494001599448057430048) (lf 1957999) (lf 1957999)) (lf 85771235328024))) (node (node (node (lf 172037) (lf 1080958476085461003) (lf 172037) (lf 172037)) (node (lf 8633859947400709554314) (lf 954857684640038952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569923) (lf 9372026969911710318676) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7305766433879904206896) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 94563100688428) (lf 1499315) (lf 1499315)) (node (lf 122610245066955) (lf 909828289194442764) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 1071975465952804952) (lf 3277089) (lf 3277089))) (node (node (lf 10404368998033204142090) (lf 1144014369366392856) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 981890277923356724) (lf 12819292335) (lf 12819292335)) (node (lf 1605796) (lf 8191291198819703324692) (lf 1605796) (lf 1605796)) (lf 3514795)) (node (node (lf 123708011454621) (lf 864776894657495068) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 9371999931821271629878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 7674728328156437577760) (lf 132507192090855) (lf 132507192090855)) (lf 123154362794008))) (node (node (node (lf 1188972293469110276) (lf 131950724382772) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 95119165653132) (lf 100060658843688) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564352199) (lf 9371999954911015813216) (lf 14564352199) (lf 14564352199)) (node (lf 1720444884026638398) (lf 108864000032838) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 936845490254913676) (lf 85767007469592) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 936825695286984716) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244337)) (node (node (lf 2214830093) (lf 136347495530520) (lf 2214830093) (lf 2214830093)) (node (lf 106115691323553) (lf 1008922871206674484) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071983720075411622) (lf 972878684648833046) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375473)) (node (node (lf 12013838499) (lf 8633895967397272535068) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 8634085138372831739968) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 8781397866791225835556) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 85765396856843))) (node (node (node (lf 95117487743109) (lf 1116998268757737483) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 123151745384488) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621060246) (lf 6493920523659648335884) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3383707) (lf 1071961172301643838) (lf 3383707) (lf 3383707))) (node (node (lf 29139004497941) (lf 126450682626072) (lf 29139004497941) (lf 29139004497941)) (node (lf 16644513974) (lf 8265096202707324796972) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315920) (lf 720657311219318804) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 2080595991) (lf 1117015860944044056) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1080990361923141684) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 56628540203047) (lf 1053928081825824796) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 1117009263874179148) (lf 14966972619) (lf 14966972619)) (node (lf 16175186096) (lf 792724800862027814) (lf 16175186096) (lf 16175186096)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 155653) (lf 9328558120) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 8486457122796149047324) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 119856096297036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 139646433067048) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 7453151215494289850380) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 7674755369545411149892) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 94561490010136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819194011) (lf 9371900847131911159852) (lf 12819194011) (lf 12819194011)) (node (lf 15101321433) (lf 7010501419716539875348) (lf 15101321433) (lf 15101321433)) (lf 3490121)) (node (node (lf 6375858207) (lf 1117021358502264856) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 1117024657037197364) (lf 5704884293) (lf 5704884293)) (node (lf 1630361895557480490) (lf 7453277323980437848090) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359103))) (node (node (node (lf 1335431) (lf 139646432772107) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 9150620974244193681436) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 8781650069469870669862) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 1053962166686400523) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1053968763756265512) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7453205258689818394636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 999907975907491910) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 128649974415384) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 100060658843700) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 7305793440084505690132) (lf 1859779) (lf 1859779)) (lf 3391835)) (node (node (lf 53328528777241) (lf 7084324429206577840156) (lf 53328528777241) (lf 53328528777241)) (node (lf 729157) (lf 8265123229802647207990) (lf 729157) (lf 729157)) (node (lf 69826572574823) (lf 747685506053357600) (lf 69826572574823) (lf 69826572574823)) (lf 9328558104))) (node (node (node (lf 11074117765) (lf 105557411659787) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 100059182432296) (lf 3020251149) (lf 3020251149)) (node (lf 1531272257522515988) (lf 9150593986731289870426) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161176) (lf 1071953475720249392) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 401425) (lf 1144040757645852683) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 1053936877918650412) (lf 3557072917) (lf 3557072917)) (node (lf 1843419) (lf 7305793435686459179020) (lf 1843419) (lf 1843419)) (lf 3227943)) (node (node (lf 14698127515) (lf 1035933474257109016) (lf 14698127515) (lf 14698127515)) (node (lf 140200551833775) (lf 1116998268757737524) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 1071938082557460500) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 8265006124671624773776) (lf 1035913683047710748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1053962173196812426) (lf 1116998268757835840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192058063) (lf 909815092638990368) (lf 132507192058063) (lf 132507192058063)) (lf 128649974185995))) (node (node (node (lf 614411) (lf 981884780365135883) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1144014369366392872) (lf 4228259887) (lf 4228259887)) (node (lf 14564253847) (lf 9150666050922397696102) (lf 14564253847) (lf 14564253847)) (node (lf 140204243140798) (lf 114361558171728) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10134659219) (lf 1053928081825431576) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9150449846254446313516) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 7674521155976508391444) (lf 15101321375) (lf 15101321375)) (lf 3506485)) (node (node (lf 10805813403) (lf 1053958868151468056) (lf 10805813403) (lf 10805813403)) (node (lf 106115221553312) (lf 1144030862041055284) (lf 106115221553312) (lf 106115221553312)) (node (lf 7584161895) (lf 7674737329858134196246) (lf 7584161895) (lf 7584161895)) (lf 3506545)) (node (node (lf 12013887651) (lf 7822284264148849655836) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 882806693040783396) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 85767007469579)))) (node (node (node (node (lf 548875) (lf 105562176487464) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 9371900838335818137628) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 1144037459110920268) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 1071957877524906022) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 131950724382796) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 1053958868151468072) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973385241) (lf 666609717644263436) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 936856481612562500) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 981879282806915096) (lf 116558232961156) (lf 116558232961156)) (node (lf 12752076954) (lf 9150566939844758159404) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179297) (lf 828753600833699860) (lf 123710025179297) (lf 123710025179297)) (lf 3391821)) (node (node (lf 14966595743) (lf 864776894657396764) (lf 14966595743) (lf 14966595743)) (node (lf 116561454579844) (lf 8043645207327418089526) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411765419) (lf 882790196339834906) (lf 131407411765419) (lf 131407411765419)) (lf 3473791))) (node (node (node (lf 1597579) (lf 819749693805658123) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9371999917527620468764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745107) (lf 8634112170965712289876) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 7674737340853250474026) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 1144034160575987723) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1080992560946429992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 828753600296828940) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 972888577166475338) (lf 3277083) (lf 3277083))) (node (node (lf 5972893719) (lf 864791188308672536) (lf 5972893719) (lf 5972893719)) (node (lf 12953575607) (lf 1035927976698888244) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 7969885233938512265236) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 53330676293657) (lf 8264916049926136627228) (lf 53330676293657) (lf 53330676293657)) (node (lf 860241) (lf 8634085132875273601078) (lf 860241) (lf 860241)) (node (lf 69826438324303) (lf 891813892027105312) (lf 69826438324303) (lf 69826438324303)) (lf 105562444922904))) (node (node (node (lf 13221798021) (lf 116553870114827) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 119852807651368) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307530437) (lf 9150639022727563657306) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712122552) (lf 891820490707484740) (lf 16712122552) (lf 16712122552))) (node (node (lf 5436219409) (lf 1117024658312331376) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 819749695282135084) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843357) (lf 891789699013197836) (lf 1843357) (lf 1843357)) (lf 3162411)) (node (node (lf 1286173) (lf 1144019866924613656) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 123151745384500) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 7969714098252183502870) (lf 127008828350631) (lf 127008828350631)) (lf 3457387)) (node (node (lf 2617548835) (lf 1144000075715215388) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 999887085186564128) (lf 140203773485287) (lf 140203773485287)) (lf 136348770959384))) (node (node (node (lf 1663115) (lf 1144014369366392843) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1035933474257109032) (lf 7449468971) (lf 7449468971)) (node (lf 14161600663) (lf 9372063014101892137072) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 7305793463174249873470) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 94560953106456) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1008900880974053420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 7453178241490100633620) (lf 17114587343) (lf 17114587343)) (lf 3522871)) (node (node (lf 10805813389) (lf 1035947767908483096) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 1080983764853276724) (lf 13356277955) (lf 13356277955)) (node (lf 7047274537) (lf 8191291199919214952470) (lf 7047274537) (lf 7047274537)) (lf 3506547)) (node (node (lf 29139809902627) (lf 8633941003393546321948) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 9372026958916594040896) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662138960) (lf 891802893152731172) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 981870490002604060)))) (node (node (node (node (lf 9518817198302440800260) (lf 123154362794024) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8486322024707295297670) (lf 9150566931048665137180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 1144042956669141068) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 7674737338654227218470) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1035944469373550603) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 1080983764853276712) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769369) (lf 6493929530858903093260) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7969903275824812474438) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856673923090) (lf 1144008871808172056) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 532525) (lf 9150593961442522431532) (lf 532525) (lf 532525)) (node (lf 15101206689) (lf 6494019607249497178132) (lf 15101206689) (lf 15101206689)) (lf 3244369)) (node (node (lf 12819095703) (lf 1008892084880736284) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 1080963973643862070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857655943338) (lf 6125057710773940551712) (lf 130857655943338) (lf 130857655943338)) (lf 9060319243))) (node (node (node (lf 7158066364012550996100) (lf 981879282806915083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 94561490010152) (lf 15772000427) (lf 15772000427)) (node (lf 1794259) (lf 9150639019429028773972) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 936849889374634032) (lf 2089207) (lf 2089207))) (node (node (lf 1695903) (lf 1080987063388209163) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 1144050653250650152) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569931) (lf 792710507210866700) (lf 14698569931) (lf 14698569931)) (node (lf 3178785) (lf 8781650092559614853200) (lf 3178785) (lf 3178785))) (node (node (lf 5972959257) (lf 1008906378532012056) (lf 5972959257) (lf 5972959257)) (node (lf 140200686117047) (lf 1144014369366392884) (lf 140200686117047) (lf 140200686117047)) (node (lf 1851588) (lf 7969903248337021779988) (lf 1851588) (lf 1851588)) (lf 3408225)) (node (node (lf 106113677910173) (lf 9150359765465805717532) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829174317131) (lf 9150620988537844842550) (lf 58829174317131) (lf 58829174317131)) (node (lf 110621361578709332567638062) (lf 101165808025632) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 116557561364504))) (node (node (node (lf 335877) (lf 126450682724363) (lf 335877) (lf 335877)) (node (lf 97318390243469) (lf 131948911951912) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295802005) (lf 9150621011627589025888) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640414) (lf 107764488405060) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879587985) (lf 85765396856856) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 8633895976193365557292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 909804097522712588) (lf 69825498701915) (lf 69825498701915)) (lf 3391789)) (node (node (lf 1946378253) (lf 126450682920984) (lf 1946378253) (lf 1946378253)) (node (lf 1441187619047604256) (lf 136347495530548) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 6644097059) (lf 8043600157037493141532) (lf 6644097059) (lf 6644097059)) (node (lf 1495239061920104460) (lf 8855419045659984740416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485231) (lf 7674593222366639472676) (lf 140203773485231) (lf 140203773485231)) (lf 85771235426332))) (node (node (node (lf 80999653353768227677749252) (lf 1035933474257109003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1144019866924613672) (lf 11879702699) (lf 11879702699)) (node (lf 16577519767) (lf 6051198665889813790732) (lf 16577519767) (lf 16577519767)) (node (lf 3482023) (lf 936853183077679166) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 116553870016536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1116987273641558060) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018385) (lf 7453205263087864905748) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 2214846487) (lf 1035951066443415576) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1053965465221333044) (lf 13624729795) (lf 13624729795)) (node (lf 8121032745) (lf 7305631313796454940698) (lf 8121032745) (lf 8121032745)) (lf 3424633)) (node (node (lf 94569074278532) (lf 981870486714155036) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 1035944469373550668) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792259289136) (lf 1071946878650482724) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1080949679992307723)))) (node (node (node (node (lf 1335429) (lf 128649974317067) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 9150593952646429409308) (lf 57727649128487) (lf 57727649128487)) (node (lf 131955422773392) (lf 8634058127770183745620) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023543) (lf 936839988938145830) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1144030862041055243) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 1053965465221333032) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711950553) (lf 7305604284502109274124) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 936857581124190278) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488019) (lf 116553870114840) (lf 100615985488019) (lf 100615985488019)) (node (lf 368669) (lf 9150638997438796218412) (lf 368669) (lf 368669)) (node (lf 6913024067) (lf 972878684514615316) (lf 6913024067) (lf 6913024067)) (lf 3473749)) (node (node (lf 1318945) (lf 1116978477548240924) (lf 1318945) (lf 1318945)) (node (lf 729159) (lf 8634031089679745056822) (lf 729159) (lf 729159)) (node (lf 62129856929895) (lf 828753601639006240) (lf 62129856929895) (lf 62129856929895)) (lf 9060024344))) (node (node (node (lf 303109) (lf 1116987274916986924) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 981879282806915112) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 9372062998708729348180) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 7674737344151785357360) (lf 2023607) (lf 2023607))) (node (node (lf 139277) (lf 1144037459110920203) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 954857684640104492) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 936849886958714892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 1071978764487688286) (lf 3195173) (lf 3195173))) (node (node (lf 10404368998033136959498) (lf 105558217064472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 1008911876090232884) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 936830093333495828) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 123708011454609) (lf 85767007666204) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314768067) (lf 9150666024534118629430) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735787) (lf 882793494874718240) (lf 140203907735787) (lf 140203907735787)) (lf 123151744958475))) (node (node (node (lf 1138699) (lf 136347495333899) (lf 1138699) (lf 1138699)) (node (lf 96768634421388) (lf 1008906378532012072) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564352151) (lf 9150666047623862812768) (lf 14564352151) (lf 14564352151)) (node (lf 140204310388927) (lf 936859785516154954) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 954848888546885656) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8043645201829859950636) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 972854492306014220) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309873)) (node (node (lf 1946329101) (lf 139646433067032) (lf 1946329101) (lf 1946329101)) (node (lf 106115288670369) (lf 1035944469373550644) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108012517094375590) (lf 7305793441184017317910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408241)) (node (node (lf 15235063971) (lf 8855256896282189807644) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 8855446067257749012544) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017710) (lf 828759099465662500) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 85771235524636))) (node (node (node (lf 95118293082253) (lf 1116998270033264704) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 126450682921000) (lf 11745452199) (lf 11745452199)) (node (lf 1108004269683425430) (lf 828743704692031500) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178761) (lf 7674737355146901635140) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 128649974317080) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315872) (lf 8781370836397368541204) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211591)) (node (node (lf 4228112411) (lf 1144037459110920216) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1117019159478976564) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 7453232287984164061210) (lf 58830516477995) (lf 58830516477995)) (lf 3539321)) (node (node (lf 10846928735012546469922) (lf 1080949679992700956) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16040714443) (lf 1144030862041055308) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 855785095410728998) (lf 132507124760752) (lf 132507124760752)) (lf 1144000075715018763))))) (node (node (node (node (node (lf 286725) (lf 100064618266664) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 8634031075386093895708) (lf 127005338427555) (lf 127005338427555)) (node (lf 6510223439) (lf 1117012562409111628) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 126450682920971) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 981901273039798312) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 7674512144379207122956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 909834883848290372) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 864785690750451736) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013887643) (lf 8265123224305089069100) (lf 12013887643) (lf 12013887643)) (node (lf 15101321425) (lf 7674584206371291693076) (lf 15101321425) (lf 15101321425)) (lf 3195211)) (node (node (lf 10805829787) (lf 774704900767809564) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 1144046255204073524) (lf 46734412128261) (lf 46734412128261)) (node (lf 13355938164155175485482) (lf 936849887898239002) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3383707))) (node (node (node (lf 1597575) (lf 139647305891880) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 9371981903129110954012) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 8855446078252865290324) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 1071947978162110502) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 1080983764853276683) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 1080990361923141672) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 6125057699778824273932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 8781650087062056714310) (lf 3162395) (lf 3162395))) (node (node (lf 1677910037) (lf 131948911951896) (lf 1677910037) (lf 1677910037)) (node (lf 11732417495893667069982) (lf 954863182198259764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859747) (lf 7674728321559367811092) (lf 1859747) (lf 1859747)) (lf 3440987)) (node (node (lf 53328528777233) (lf 774704902915325980) (lf 53328528777233) (lf 53328528777233)) (node (lf 860229) (lf 8634058111277509328950) (lf 860229) (lf 860229)) (node (lf 69826572574799) (lf 7305676353091263610912) (lf 69826572574799) (lf 69826572574799)) (lf 100064618266648))) (node (node (node (lf 13221601413) (lf 105562444922932) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 105557411659816) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 8855473103149164445786) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 206716307046488) (lf 909831590682116158) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 663569) (lf 1080992560946429963) (lf 663569) (lf 663569)) (node (lf 1387137825643986964) (lf 1080958476085526572) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794261) (lf 882782499758440460) (lf 1794261) (lf 1794261)) (lf 3260711)) (node (node (lf 14698143899) (lf 1053947873035026456) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 1144019866924613684) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798886) (lf 828750302432985110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083)) (node (node (lf 1008911880453079184) (lf 1053928081825628188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8634058124478159274122) (lf 1144019866924712000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058031) (lf 7969930276531855818784) (lf 132507192058031) (lf 132507192058031)) (lf 131950455947288))) (node (node (node (lf 1155211) (lf 1053942375476805643) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 954868679756480552) (lf 7449485359) (lf 7449485359)) (node (lf 16577667223) (lf 9372063008604333998182) (lf 16577667223) (lf 16577667223)) (node (lf 140203706269886) (lf 118759604682840) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013707411) (lf 1080949679992307736) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9371810775139363586092) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070927) (lf 7969669061156398088212) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 10537361557) (lf 1080980466318344216) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 1008926169741606964) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243881) (lf 7969885235038023893014) (lf 62129454243881) (lf 62129454243881)) (lf 3359091)) (node (node (lf 15235113123) (lf 8043645193033766928412) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 8855491103254022799424) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 972878685588357156) (lf 1974385) (lf 1974385)) (lf 954848888546885643)))) (node (node (node (node (lf 286739) (lf 9060319272) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 8486484144393913319452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096337) (lf 1117019159478976588) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 7305766428382346068006) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 136348770959436) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1080980466318344232) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 8781316788803793485836) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 8191327254005001420868) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747780) (lf 1008900880973791256) (lf 116558702747780) (lf 116558702747780)) (node (lf 11946770586) (lf 9371927868729675431980) (lf 11946770586) (lf 11946770586)) (node (lf 123710025113761) (lf 7010510426915794632724) (lf 123710025113761) (lf 123710025113761)) (lf 3440973)) (node (node (lf 10671579287) (lf 85767007567900) (lf 10671579287) (lf 10671579287)) (node (lf 1468229558850871362) (lf 9150449851752004452406) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 129207851638955) (lf 7674737332057157451802) (lf 129207851638955) (lf 129207851638955)) (lf 3506559))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 9150666010240467468316) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 8855473099850629562452) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 891806191687614506) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880044) (lf 1117021358502264872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765570287405265141786) (lf 747674510937079820) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 8191327260602071187536) (lf 3293467) (lf 3293467))) (node (node (lf 2214797333) (lf 100060658843672) (lf 2214797333) (lf 2214797333)) (node (lf 12953575599) (lf 1053942375476805684) (lf 12953575599) (lf 12953575599)) (node (lf 15772442819) (lf 8191246162823429537812) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 87045020344130017658339344) (lf 8486276978811053899804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 860249) (lf 8855446061760190873654) (lf 860249) (lf 860249)) (node (lf 69826438324271) (lf 909828290536620064) (lf 69826438324271) (lf 69826438324271)) (lf 9060319256))) (node (node (node (lf 1237127) (lf 116557561364532) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 123151745187880) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564368581) (lf 9150666044325327929434) (lf 14564368581) (lf 14564368581)) (node (lf 136905708208312) (lf 909834889216999492) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805715085) (lf 1144046255204073483) (lf 10805715085) (lf 10805715085)) (node (lf 65424633159703) (lf 7822239236948668891180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745053) (lf 7674755338759085572108) (lf 1745053) (lf 1745053)) (lf 3195179)) (node (node (lf 18143888236565) (lf 116553870311448) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 126450682921012) (lf 4362592289) (lf 4362592289)) (node (lf 135805726941383) (lf 720658410730946582) (lf 135805726941383) (lf 135805726941383)) (lf 3506539)) (node (node (lf 2885984291) (lf 7084369465202851627036) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 1071944679627227168) (lf 131407411994831) (lf 131407411994831)) (lf 139647037456408))) (node (node (node (lf 1155085) (lf 954868679756480523) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1053947873035026472) (lf 4228243495) (lf 4228243495)) (node (lf 16577716423) (lf 5534689831825006821388) (lf 16577716423) (lf 16577716423)) (node (lf 3227907) (lf 7674737351848366751806) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 3489988632) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1035922479140929580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 8781343814799604269076) (lf 17114587295) (lf 17114587295)) (lf 3244351)) (node (node (lf 720662262378037388) (lf 1080983764853276696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1117012562409111604) (lf 13624713411) (lf 13624713411)) (node (lf 8121098345) (lf 936831192845123606) (lf 8121098345) (lf 8121098345)) (lf 3252619)) (node (node (lf 10773096719422698307588) (lf 9150449837458353291292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138928) (lf 936838889426518052) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008892084880637963)))) (node (node (node (node (lf 1106053) (lf 123151745089547) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 8486511165991677591580) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 1117024657037197388) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1053958868151468043) (lf 647199) (lf 647199)) (node (lf 62125695639569) (lf 1117012562409111592) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901657) (lf 7453160222693544607756) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 909835983359918150) (lf 3326223) (lf 3326223))) (node (node (lf 1252017190694215698) (lf 100059182432280) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 532509) (lf 9371954890327439704108) (lf 532509) (lf 532509)) (node (lf 123709622460577) (lf 7674638249566820237332) (lf 123709622460577) (lf 123709622460577)) (lf 3375445)) (node (node (lf 14966579351) (lf 1035913683047612444) (lf 14966579351) (lf 14966579351)) (node (lf 581701) (lf 1116992771199696950) (lf 581701) (lf 581701)) (node (lf 129207784521898) (lf 7305649331493499338784) (lf 129207784521898) (lf 129207784521898)) (lf 85770966892568))) (node (node (node (lf 1089541) (lf 1008900880973791243) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 864785690750451752) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 9371999948313946046548) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 972878686393663536) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695919) (lf 1117015861950873696) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 819749693805723692) (lf 1466419) (lf 1466419)) (node (lf 14698569883) (lf 855785093665898508) (lf 14698569883) (lf 14698569883)) (node (lf 3211553) (lf 1071971067906293840) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1035927976698888216) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 105558217064500) (lf 140200686117039) (lf 140200686117039)) (node (lf 1851556) (lf 909808495569223700) (lf 1851556) (lf 1851556)) (lf 3440993)) (node (node (lf 123708011454623) (lf 9371720694350722990108) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979623499) (lf 9371981917422762115126) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 7305766425083811184672) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 119855827861528))) (node (node (node (lf 204817) (lf 128652189450292) (lf 204817) (lf 204817)) (node (lf 96768634470564) (lf 136347495333928) (lf 96768634470564) (lf 96768634470564)) (node (lf 972894631594852500) (lf 9371981940512506298464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1720444884563640382) (lf 936857586492899398) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14027071633) (lf 819740897712504856) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 9371765739143089799212) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701903) (lf 8781559983183671934988) (lf 69825498701903) (lf 69825498701903)) (lf 3178801)) (node (node (lf 18143888187405) (lf 128649974611992) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 139646433067060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846534) (lf 6494019608349008805910) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935)) (node (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 9150566950839874437184) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452495) (lf 8191102056431446442020) (lf 140203773452495) (lf 140203773452495)) (lf 774704907143184412))) (node (node (node (lf 81000833945388945089052676) (lf 1053947873035026443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 116553870311464) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621060294) (lf 6124985642184786214924) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3514795) (lf 8781587032269226901566) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 119852807553048) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1144008871808434220) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7674566191972782178324) (lf 53332690018337) (lf 53332690018337)) (lf 3506497)) (node (node (lf 4228128799) (lf 1053965465221333016) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1080987063388209204) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 7453205266386399789082) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 1368103) (lf 1008892084881031196) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 1053958868151468108) (lf 16040730831) (lf 16040730831)) (node (lf 132507191877809) (lf 828755801064947750) (lf 132507191877809) (lf 132507191877809)) (lf 1080949681804935196)))) (node (node (node (node (lf 1597573) (lf 128652189450280) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 9371954881531346681884) (lf 7046766631) (lf 7046766631)) (node (lf 1080987069898670224) (lf 8855419056655101018196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 8781587019075087368230) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 1008926169741606923) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 1080987063388209192) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 8781587036667273412678) (lf 3227927) (lf 3227927))) (node (node (lf 12282159251) (lf 119852807651352) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9371999926323713490988) (lf 1564735) (lf 1564735)) (node (lf 6913024035) (lf 101165002719252) (lf 6913024035) (lf 6913024035)) (lf 3490133)) (node (node (lf 53328528793629) (lf 1144000075715117084) (lf 53328528793629) (lf 53328528793629)) (node (lf 860231) (lf 8855392018564662329398) (lf 860231) (lf 860231)) (node (lf 69826572574827) (lf 7305658338692754096160) (lf 69826572574827) (lf 69826572574827)) (lf 9328459800))) (node (node (node (lf 565253) (lf 1144008871808172043) (lf 565253) (lf 565253)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8486511200076538052698) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7969885249331675054128) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 1053968763756265483) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 981879282806980652) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 972878683977744396) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 10671595675) (lf 954868679756480536) (lf 10671595675) (lf 10671595675)) (node (lf 17114325175) (lf 1035933474257109044) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616135) (lf 8781587009179482718228) (lf 61029942616135) (lf 61029942616135)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 954848888547082268) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 981897982089117834) (lf 9372026953419035902006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090831) (lf 7674737335355692335136) (lf 132507192090831) (lf 132507192090831)) (lf 123154631229464))) (node (node (node (lf 106507) (lf 136348770959412) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1035927976698888232) (lf 1433647) (lf 1433647)) (node (lf 14967054535) (lf 9372026976508780085344) (lf 14967054535) (lf 14967054535)) (node (lf 140203773386943) (lf 111063023288394) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 981870486713761816) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8265006130714777223212) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 1071933684510949388) (lf 15101321435) (lf 15101321435)) (lf 3375413)) (node (node (lf 10477894764999764770828) (lf 981901273039798296) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624272048) (lf 1053958868151468084) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720617126) (lf 7674728322658879438870) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441009)) (node (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 792723701350400036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 864776899422322716))) (node (node (node (lf 95118293049477) (lf 1144019866924613643) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 128649974612008) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568620961942) (lf 7010429357724455305228) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 131948911853592) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644571321) (lf 8634031084182186917932) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457250336) (lf 6125057704176870785044) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227975)) (node (node (lf 6375596059) (lf 1053968763756265496) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 7453250302382673575962) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)) (node (node (lf 10847144907794660253730) (lf 1116978477548535836) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14966972615) (lf 1008926169741606988) (lf 14966972615) (lf 14966972615)) (node (lf 132507124760752) (lf 882806693175001126) (lf 132507124760752) (lf 132507124760752)) (lf 94560953106443))))) (node (node (node (node (node (lf 155659) (lf 100059182333963) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8855392004271011168284) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510223437) (lf 1144034160575987788) (lf 6510223437) (lf 6510223437)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 128649974611979) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 1008922871206674472) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 7969660049559096819724) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 7969930296323065118788) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 94563100622872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752142506) (lf 8634058105779951190060) (lf 12752142506) (lf 12752142506)) (node (lf 15101321377) (lf 738671709728833556) (lf 15101321377) (lf 15101321377)) (lf 3342667)) (node (node (lf 10805829783) (lf 85765396955164) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 1144050653250650164) (lf 14295802051) (lf 14295802051)) (node (lf 131407411962059) (lf 7305793443383040573466) (lf 131407411962059) (lf 131407411962059)) (lf 3408255))) (node (node (node (lf 1204363) (lf 94561490010123) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8855491083462813499420) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 9150593983432754987092) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 7305703380186586021930) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 1117012562409111563) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 1117019159478976552) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 738667311682322444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 936859780147445834) (lf 3195163) (lf 3195163))) (node (node (lf 2214797335) (lf 136347495333912) (lf 2214797335) (lf 2214797335)) (node (lf 96114251527134608588390430) (lf 981884780365135924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772475619) (lf 882786897804951572) (lf 15772475619) (lf 15772475619)) (lf 3473755)) (node (node (lf 53330676293661) (lf 7822194192156302082076) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047159889) (lf 8855419040162426601526) (lf 7047159889) (lf 7047159889)) (node (lf 69826572574767) (lf 7305703374689027883040) (lf 69826572574767) (lf 69826572574767)) (lf 105562176487448))) (node (node (node (lf 11074183301) (lf 5100699659) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 5100699688) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 9150621008329054142554) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775325369) (lf 972881985465417790) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288604689) (lf 1117021359777448042) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1116987273641361452) (lf 1499191) (lf 1499191)) (node (lf 1794205) (lf 7674737324360576057356) (lf 1794205) (lf 1794205)) (lf 3309863)) (node (node (lf 14698111123) (lf 1080969471201902616) (lf 14698111123) (lf 14698111123)) (node (lf 9371810785588483047582) (lf 116553870311476) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407143526599) (lf 7305631311597431685142) (lf 131407143526599) (lf 131407143526599)) (lf 3391851)) (node (node (lf 1008911880453062800) (lf 1080949679992504348) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388921925) (lf 8265096213702441074752) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 936836690403262496) (lf 140203907735759) (lf 140203907735759)) (lf 136348502523928))) (node (node (node (lf 1269899) (lf 1080963973643681803) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 981890277923356712) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 9150666053121420951658) (lf 14967005383) (lf 14967005383)) (node (lf 1148553160883421374) (lf 122058139566174) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14161191059) (lf 1116978477548142616) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 954857684640301100) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587355) (lf 8191029990041315360788) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 10537361549) (lf 1117009263874179096) (lf 10537361549) (lf 10537361549)) (node (lf 5570617411) (lf 1035947767908483124) (lf 5570617411) (lf 5570617411)) (node (lf 8121032807) (lf 891795196571336726) (lf 8121032807) (lf 8121032807)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 8265006121918684200988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 9150639008433912496192) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 101166076461092) (lf 62129856913457) (lf 62129856913457)) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 9328754728) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 8634058096983858167836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 1144040757645852748) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 855775195645329446) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 139646433067019) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 1144030862041055272) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967257) (lf 6051207673089068548108) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 972885278631592004) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1035922479140667416) (lf 1237015) (lf 1237015)) (node (lf 104465551409306) (lf 8486511174787770613804) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101272273) (lf 7674593213570546450452) (lf 15101272273) (lf 15101272273)) (lf 3457357)) (node (node (lf 12819095707) (lf 954848888546983964) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 9371810780636921724982) (lf 15503777987) (lf 15503777987)) (node (lf 130857656139978) (lf 891797395594592282) (lf 130857656139978) (lf 130857656139978)) (lf 9059893259))) (node (node (node (lf 1597587) (lf 94563100622859) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 9372026939125384740892) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 9371981933915436531796) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 909820590197129258) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 1035951066443415563) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 1144042956669141032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967070923) (lf 7453250294686092181516) (lf 14967070923) (lf 14967070923)) (node (lf 3326235) (lf 972891875701358672) (lf 3326235) (lf 3326235))) (node (node (lf 48930482233365) (lf 954863182198259736) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575583) (lf 1080963973643681844) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 891794097059708948) (lf 15772442787) (lf 15772442787)) (lf 3342687)) (node (node (lf 87046200935750735069642768) (lf 8633850931400998748188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12101532535098593296452) (lf 9150593966940080570422) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 110621361578709332567834670) (lf 936849888300892192) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 5100470283))) (node (node (node (lf 1368199) (lf 119852807651339) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 126450682724392) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368533) (lf 9372026973210245202010) (lf 14564368533) (lf 14564368533)) (node (lf 2089087) (lf 936856486981271620) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 85764591550488) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159933780124) (lf 7969903243938975268876) (lf 123159933780124) (lf 123159933780124)) (lf 3244331)) (node (node (lf 18143888236557) (lf 119852807847960) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 128649974612020) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 6272631657866327261206) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 2886000675) (lf 819740899189112860) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104516) (lf 8265123235300205346880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994799) (lf 6494001601647080685604) (lf 131407411994799) (lf 131407411994799)) (lf 139646432641035))) (node (node (node (lf 42334217707533) (lf 981890277923356683) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 1080969471201902632) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 5682263784414951669772) (lf 14966907031) (lf 14966907031)) (node (lf 3260675) (lf 891817186803892286) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 105557411561496) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1053936877918847020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 828750302298767380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277119)) (node (node (lf 1302559) (lf 1117012562409111576) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1144034160575987764) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642281) (lf 8781587010278994346006) (lf 66528037642281) (lf 66528037642281)) (lf 3375481)) (node (node (lf 11611185315) (lf 9371810766343270563868) (lf 11611185315) (lf 11611185315)) (node (lf 14027448523) (lf 981901273039798348) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792661942320) (lf 972867686445547556) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 123154631229480) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8634085118581622439964) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430990) (lf 1144046255204073548) (lf 131956429430990) (lf 131956429430990)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1117009263874179083) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1144034160575987752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 6125012663782550487052) (lf 15101272277) (lf 15101272277)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 1252030385236410391) (lf 105557411659800) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 434221) (lf 9150620983040286703660) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 792714905257377812) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 14966841503) (lf 1053928081825529884) (lf 14966841503) (lf 14966841503)) (node (lf 5973352519) (lf 1144014369366573110) (lf 5973352519) (lf 5973352519)) (node (lf 1071985919098699946) (lf 738678306798600224) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85763786211339))) (node (node (node (lf 106501) (lf 1053936877918584843) (lf 106501) (lf 106501)) (node (lf 15771984035) (lf 94563100622888) (lf 15771984035) (lf 15771984035)) (node (lf 1728659) (lf 9150666041026793046100) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 101166881767472) (lf 2023655) (lf 2023655))) (node (node (lf 7600842271574581133446) (lf 1117015860944044043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 864785690750517292) (lf 3691421747) (lf 3691421747)) (node (lf 14698504347) (lf 882806691430170636) (lf 14698504347) (lf 14698504347)) (node (lf 3244321) (lf 999917871512141912) (lf 3244321) (lf 3244321))) (node (node (lf 10404098780955983101962) (lf 1080963973643681816) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117023) (lf 954868679756480564) (lf 140200686117023) (lf 140200686117023)) (node (lf 15168209060) (lf 7969930269934786052116) (lf 15168209060) (lf 15168209060)) (lf 3490145)) (node (node (lf 106113677893777) (lf 819740897712701468) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979639883) (lf 8855491097756464660534) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361574202983892762670) (lf 7305793446681575456800) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 119852807421963))) (node (node (node (lf 335897) (lf 131948911951883) (lf 335897) (lf 335897)) (node (lf 96768634470540) (lf 139646432870440) (lf 96768634470540) (lf 96768634470540)) (node (lf 14967054547) (lf 9150639026026098540640) (lf 14967054547) (lf 14967054547)) (node (lf 1720444884563509310) (lf 972886383511928902) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027202705) (lf 864776894657298456) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 864785691555921964) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701855) (lf 7969930265536739541004) (lf 69825498701855) (lf 69825498701855)) (lf 3211569)) (node (node (lf 2214830101) (lf 131948912148504) (lf 2214830101) (lf 2214830101)) (node (lf 106115691389089) (lf 981901273039798324) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846502) (lf 936849887629803542) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703)) (node (node (lf 11476967587) (lf 8486322014807327686684) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 8486511185782886891584) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773452463) (lf 747687705076613156) (lf 140203773452463) (lf 140203773452463)) (lf 85770967089180))) (node (node (node (lf 81000834017446539126980612) (lf 1080969471201902603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 119852807847976) (lf 12819243183) (lf 12819243183)) (node (lf 999917878626533526) (lf 6272559594774731063308) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3547567) (lf 972881980096708670) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122323) (lf 123151745089560) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261814) (lf 8043735273822407524396) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 7969714097152671875092) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 6375612447) (lf 1080987063388209176) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1117015860944044084) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 720660609754202138) (lf 61030076801099) (lf 61030076801099)) (lf 3473785)) (node (node (lf 56628540153895) (lf 1035913683047907356) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 1080980466318344268) (lf 13893198023) (lf 13893198023)) (node (lf 16175186128) (lf 828759099599880230) (lf 16175186128) (lf 16175186128)) (lf 1116978477548142603)))) (node (node (node (node (lf 1138823) (lf 131950724382760) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 8634112140179386712092) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898670224) (lf 9150566961834990714964) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 972868785957175334) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 1008926172627337306) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 1117015860944044072) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 8781343810401557757964) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 8191327255104513048646) (lf 3277079) (lf 3277079))) (node (node (lf 12282224791) (lf 123151745187864) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 9372062976718496792620) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892579) (lf 7674701299961603538964) (lf 1892579) (lf 1892579)) (lf 3539285)) (node (node (lf 53328528793625) (lf 774704901304713244) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047094341) (lf 9150539923744552026166) (lf 7047094341) (lf 7047094341)) (node (lf 62129856929871) (lf 7674593220167616217120) (lf 62129856929871) (lf 62129856929871)) (lf 94560952975371))) (node (node (node (lf 1409392645) (lf 100059182432267) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8634085152666482901082) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264484952) (lf 891809490222497840) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1008900880973856812) (lf 1466531) (lf 1466531)) (node (lf 120410684874907) (lf 101164465848332) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 10537361555) (lf 981890277923356696) (lf 10537361555) (lf 10537361555)) (node (lf 17114325167) (lf 1053947873035026484) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616103) (lf 972858890352525332) (lf 61029942616103) (lf 61029942616103)) (lf 3408231)) (node (node (lf 1008894837821505680) (lf 981870486713958428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1053955576127045770) (lf 1008911876090331200) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090799) (lf 7969885240535582031904) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726488))) (node (node (node (lf 221195) (lf 139646432870411) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1053942375476805672) (lf 3288719403) (lf 3288719403)) (node (lf 14967054487) (lf 9372063005305799114848) (lf 14967054487) (lf 14967054487)) (node (lf 140204243271902) (lf 972891881070067792) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812111379) (lf 1008892084880637976) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8633941012189639344172) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321423) (lf 828744804740546580) (lf 15101321423) (lf 15101321423)) (lf 3391797)) (node (node (lf 88521223397525) (lf 1008922871206674456) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 1080980466318344244) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870067985174806694) (lf 7969876227838769135638) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393)) (node (node (lf 12013854883) (lf 9371765730346996776988) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 8781442902787499622436) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 864776894657298443))) (node (node (node (lf 6346382602072256233604) (lf 116553870311435) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 131948912148520) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568218308758) (lf 7231790286609372577804) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 8191246189211708604484) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 136347495235608) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259563) (lf 8855392013067104190508) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738332016672) (lf 6272631656766815633428) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293511)) (node (node (lf 4228112407) (lf 1080990361923141656) (lf 4228112407) (lf 4228112407)) (node (lf 5167947843) (lf 1117021358502264884) (lf 5167947843) (lf 5167947843)) (node (lf 1630363545429098538) (lf 7674611231267590848538) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)) (node (node (lf 10847144912193109426215) (lf 1144000075715411996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16040714439) (lf 1035947767908483148) (lf 16040714439) (lf 16040714439)) (node (lf 16174940336) (lf 891813892429758502) (lf 16174940336) (lf 16174940336)) (lf 9060122664))))))
set_option maxRecDepth 524288 in
private def p29170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce63ba87408dd31dd4374470b8f021c2a369c7810da519b63b6866c8d7b1db435e468b8efa1a2a334c77d0cd11be63be874e8def1be437b46e58df21b9239bc7390e6d1ca639c87288e3b1ce438e47118e721c42381c7390e051d2e3b0874a8e871d843a1470f8ec21c3a337c7850cdd1d163c287448e7b1e1439e46f38de61d5a397c6f30e5d1cb639687548e571d4c39546b98ea61ae2335c77f0cd51aee3bf86ba8c171dac305466f8eca182a009c66f002519b633680128cd719ac00946698cd2004a7b8c0c11ee13f6e0bd826906493d4e0708f5281bf05c406f4f7f809e3dfa781c0691e053c060348f00877b01ac1de408780ca021a041c06501053b3e0278ece8417013c10543bf80d60efa1e1c06b0785084e0278212841f013c107420d809e0832108c04f042108e60348238872701441c94121809a048203fc06500fd021603280849d8b019c762414980ce05227ecc62b0c913afe0278ebe9faf0a147ba4f719ee201627eac1871e9701347a540df80be037c0a681368a5b14b40194f6d81863db2040c06501013f4e026818702413f467e8814f029a320a7e8cca302a233ca7e7c263018e0d3c14b4f8d82f60b2c7c64fcd804200bc1c94fcb8a2a107a7e4cf630de31cb437847078de61c1a352c77d0d493f1e0c380b69f8b09fc2f146918ac63bfa04cc69101313ea606b83f1016d3da606b869d87e602da03bcf6900ed1a3e04c868f0eda1a747d481129eaf3d5c04c4f3b84ce3cea382c0d71f851bee37d877f0e093f0e0348273016d0f0603583c09f830a9c05b4fbf86b606f27acc0991eb204527dec49707150f1603583c49f77013c13a80b69f6f05ec02f8fb69f730b2c3634fb781c20b2c7b74fb581460ac27d9c67f0d9d1a5634a80989f6319441944faf88a2127a7d6c12702293eae1a482aa9f530b1c1054f89824e3e22345c68b01313cf679e81fc8ecf1e043b3860a9f4f085c01d80589f4b19fc36c4fa3824e030410c82610d8d3e861a7829a9f3f05bc04f80b10ca216d419385e51e930d2415846c79ec61cb436381fb001a00147a44f638d061a847b14f579eae07fa377c7530ddd3e7611d82aa9f373d6c35446d18e5a1b427ccc2790bc51c0637987009ed33da404c4f97808609447cac1d703e51a3634680989f2709e42fb4f719ee206b27c8c63d05f13e3e33f86889f1b0384089475f809e1d7a7c5c425088108a603082289f1303040b981ad02263e1e7ad86b69f0b0a940f94f83819e094c1554f6b80ca033c1298f6a9f033e0407c80fd14093e064b180ff11c53dfe13a820a9e5310942468f288ebf09d43af4f7d8c3a1902391c7810e453dee7ad86ce9ef3108432147738eea1dca349c69301311c5e3c087169eef06e41b047838f0a1e0c7924f7587ea02da7b9c40109dd3cfe02681931e7d1b2e3be86ca8d871db43614f718d6e19fe3b6867e9edb08647b64f6f81323d6408c4f6181aa14540e246cd8d9a3d8414c4f6d80720162343c77f0d0d3cde79b82989ed7010c03f4f579eae1b0a7b4c68b0efa1a12512c59d14493d9e34780988dfb1db437e4f65839e07f27b1c0590006044a7b0c77f0dad3d7e03583ef016d3d767ac80988db71b6c04c4f5b8eda1a727acc69d1eaf1db434746db8d223bac08946718ce21b6a7aac5a915811a663be86989e8b00ec06081271e6b016404c8f350cf51aae3a986aa8d7f3d1435f4f5382f2044a7a8c77d0d7d1a9e3bf86a68d671acc0d74f4f818e06b404c8f350d653d3604f82aa9e97038c090469f8d3e1d4c3624f49822601647a3c6991e8b1df433d46978efe1a5a7a1c6710d8d3d063c387478f021d1a79fc2dd02413cf636380990ce21a4a79dc1cf03f53ce614b8f3781321b5479ac77d0d153cce02782810ebf075410546738ce61d7a798c61d0caa3b26764863e9e5f0074796c03103e53b3630e8ecc9dfb170433046eb891e10342b68efc8cef19dc3754f2b83be078430c4f29888619d638e86430cea1de233cc6790f053c9e30f85670c7d3c9630e86568dbf1e0436f46798cf21dbc3214f238c5e0bc43264f218c3a190a78fc1db00653c7638c84429e37189432b4f198e6213ea373c7850dcd3c5e27c8f158e2e1e043994f13884a110a788c2b703ee0b3a3b4c7690c151c663ba87189e1f18a43304f0d8e2a1c863c287209e17182c39287750ed13c26184830b057e08e2783c3611e0b0aa415080b69e07079413f82389e0309ec11c4eff8ca617ac3c187850eb13bf631f873589f210863b987750e69105e20b80a308413bee00c802f07153be60ec81d706193bde184830d1deb01a40eb827d04713bce19883089de311bc23380f288fb0dcc23e4eef80d60fdc1b983c49ddb028c05981be9dd71d4c34f4ee9815202bc01941db83b2076c30c4ee78c5a1922772c5f70bfe09e4771c401016d071e306861308f107060e3809f03813b86069835b05613b7e13c85e088fb01ac1fb83bc88ef11f430784768a0f062c28381be9daf01ac1b68ed69dbb0fc476dc05106d60e4a76cc18b0a1a0fcc2774ed787de0ef276ac6210926190a769c3b50b013b461da84aa9d9f154475f4ecd8c823b2e32a8ec98ede3b1e3c287829d8b03c40a44ec38c26183c2ad85550506082a760c573091e1912218c6210c8510be217843100653afe0ee827b04253af6204840d1811) (ReplayFast.packedGroup 6 0x44062cd85190af943fe02280869fe701ac0348ff2a1fb37f41ca8dfea1f723042b28820a1f31b7c1624efd8c623bf287bc4090bd543d6315864aa1e700a410550f1880e0e0c72750ef89a21664332460b8c161c7422050ed80ca01a412b50eb80ca01a41528256a1d31cb434950e7898606fa872c56f0c81438e1da857ca1c3121c78947e78fce43843d180ff0f65438607d80f910991f9e3cc87db01fa1f9a86fc3b50b051e060328027002e019c3c0816ca1bb005c01481f2a00b00dc02c477b80d601a480246778c420b4432186770ef5436e38e90d98ef210c286bc4d3094d435613d81dd0419434e7a38112a1a309d486541e5808a020a0f1c1e303ca1862867c7230e6613ea866c06104be1a4a865c1d504191bee1f18365071a1bec1dc50c981ae1072334c1cb0cd1431e069835b055543160708f58a187018c1f2868aa183089470450bf84da060c7b344f389e6136a85ec0cf049e020a85dc6230ca942e606990b7831202da85ac0d3031602da859ce510742397a858ccbf007e34723c1c7830edd42be21284a6a143013485050ada11a02dc033830c8c9b193417d50aba08a15fa854c5ed214f19cc3bb50a58e321d22326c62d03121932851cc87025631b22cbc3bd0b2d19360e2849b05e61932850c05108ed427e1ff865ea13b03540668c84a13711741bb865f0a8e0e4a84cc3571f6d425e11e8228a12b00dc1e48074a127011c08550918aa2084a7c7cf8f00e5423e2868418a11b01a413e80b6a11703740708c6e9f673ecc1145089847e421e0e78228a10b012c01950838a52420631c861899cf028c050865d0bbd214e1fb885299c33394673845d19c13d760b98f5d022d41fe2bf9051863a089c18342b38e521e34393874b0b3a15f43008652855b0acc05082ac91870cac15c8306915f3b1c329410d8c5e192a084c10d00320422450c59d0ca9224e13e8346910b034420e485386e60e4a3f7c8531186017c031805d20a222bc3f78893098a221483f88a0a0b3011482bc36d071540f630685348fdf416445790570986132c392888511421fbc38c8383084a40f4223505980c60174241908120b21fbc442840707060f443868719207a1122840c06300ba1c9c3878885080e0e0c1e8507f880e41ac393870f07a541f626984faa0f7123c32150798c7611fa3a2c7450b0111562158454a0ef184c29a853300960dbc1c5507584660c322c0c59d0b0141ce290858ea0e306e41af506f8a4614ca3a2c7450e1141b639984f8a0d7134c254506980be018c81a84251e3b3c74392506783561402832c5250a4600ca429c853115e41462659050a0c7018c03085809f830a7c7e050618b9202da82fc773086141763198662a0b710241e9505780be018c26184c920ad416602f8063099a131c82bc8a1206a224a45ec2a506c121ce119859090a7214c3a6871100c6017445f888490a721cc45e863300c601842c0859910a6198282ac5210a694126119830690a7214c188904890e7017c031805d10e61fbc26684c71126228444290350e4e1c3c45fc40707a521ce45f831510e522fe31983310cc216ec45f905520a341443f7505580be018c26684c71126228444290352096414e3878726a0a30c64429504f854a17ea826c1d70471412e031805d208541261988872a08f0cc43318661060e09fc20085dca08b1dcc3a4504388160f4a820c28703360d8281fd03b0e4940f607f8852a0771dcc32150398662198281bc3f3082a02da81ac42509551bfe37f86fd1e863d9c00481fca067018c1f3868a8d6b00640f941ad835a1ad40395031808a02020e1c0d503851a760c580d50d3940be0aa8072a05b098c1a78324a057149c2c7502984c60d3c34986f10649409e25d8ec4a04b18cc330502380e61ad40d75021831a048280fc17f0596044a115c23d039a08aa3bac267039e0b2c3ba452d8a5e14b280ec5470a9a186280dc37706ea186280cc2cb1f1a1a7c0fd501786e20e2a80ac3f107253dee7bd822c8eeb1dd411650138b8e197a808c4250949402e067900a8d7f072c7d386bf03f5403e33d83df0d15403631984e10cc53efe0c38fbea017094c0218082a013065409050078a4214ca802c5bb0b25400e13c82aa9f8f01347e35001816a10627ffc0d30a2610620e1c50d03853ff61a38ffb85720c327fcc32f016d3fde13b81971ed13b8e0cb8ee29feb17842ef8ff38a4e16527f8c5bd016d3fbe025838a9faf064c0268fd69fdb14ec1c946b58d0e1ad27f3c4011fcd3b8e1428ee29fd714842ca4fe98d2e040a7f3c65d1fc5004e08a8eeb00253f961f884189f0f0dac1c544f589ea06bc7c381148d671a2c3594fe3850a17827f0cef903e53f7e01181f29fbb0ffc76d47758eea1b3a7dbc2c705e53eb61ab82f29f5318cc32f46cd87fe02da115c25f0d9a08aa7d1c65d050a0d1a09bc6850d4a04da7d0c0d5037d0dc61b8836f0c313e7e02c8f471ea53d1631984e10cbd1e1639b84f88f031334085477f81aa10623bec425070611023bac6c31e751db631d82e88d1f013c347476b87da3e7a03bc05d00ed1da60b98f448ecb098c7d0476184da3eda3abc0511f511d560b98fac8ea705cc7d1413780be04da115c061045504ee02f813a80e70174039413980be04e203ac05d00e91d3e20583ce845b018411643b980c60ee23a0c7750ed1)) (q (ReplayFast.packedGroup 6 0x57e0288e7b07be03140268d5b02be22b427b81270f71057e028804f1c2201346ad80ab013a07140df835702be1d8226cd14300a245843e0915b009e38440268d5b0a2a36dc09384d9043a1e6a3c8c51f0a6513668b087c100a23a02222c181090213c424d84970f8e1ec432287710e2e11142148425022a136439786a2801f0304093878f0f8e1e4400787cc8f830e741cc839522c2456c057809d1a4e3a2c3e08418a2d33ef420c5167802a00948af51658e5e13628b1c1cb03f51c0e028804d0c26183423f43af8e060eba8b0c025002a456c8afc44d07154576308847ea2b70b248acc4d12141455e061821904c23a863458f590cf6000c02c400f801e3cc273fce7f07360e6472f4e7f9cae0ea472a4db99b7239f41d68e809b730e8c1d28ea0916b0e541ce839b1d1d0b361cd8399073a3aba164c2cd059222d473f8399072a0e6c6dc8e8d0a0a3a1a8aac1cf1e7939fe45a80511cfe0d9a7b2c2671ec939fe16482cd116a141473f46bf842e1afa73fc0511d3e0e8c6dc8e7e9f0b05fc7dc4f778f063df2752c6290c9136e6012801508a60e2a6a0c143227134b61958f76916b0b343e082c8915b36dc1cc8db88f83125c3e0455d804a00541c543698c763e121b3c36707520eac75043679d2e0eb474d42c98aba0b22166c2cd00a20d9c6948051075634ba1b3c55d059a01446968d2f075a34ac2848023116a159c75288ac859b02bc04e8399073a0e6c69f8d3b1a82142420c42c98f72015c40941d389920e2a0e8c1d303a219ba007c54304de3d9c37e838d001e0da41b38f6f059a0b2431f8f278cde1dba2aec4f10ab9186e3e386431e4e186c89f87bea2a7147c29a51518c26183423d47038e061de28a7c51f0a6d3ebe15c910e8f4f09b47dc455d8aba1e9c057809d00a2453c8a883ad074a3ebc20c8e969f5f008c0288faf228639ea8a8c05122863a6a8a7c7a7015e02741ca839d229e1064745514f8736008c2ae8faf073a02bc04e87a708323aba2aec7a7015e02742ae839d083234ea2aec7a7015e0274028914e8ab315743068558a29f1064694514d815602740e250c598e205cc6364e6b9cd63d761d6839b1cb139ae72b839d1cc935ce6b983a51b0f0e5472c4d739c960e747294ce1872a393a0a8cce11ae605446504ce182aa053464d47ad8d32044a3d3c3a107520e640118051009a1eb46708d870f4e3ebc6ad81271b6d361e055809d02d206fa3b0ce6b0ec2361a670c7ad07520e6401180ab013a01440268ce119e206fc86281251eba3592862c3990f5a01341d48ce119e202ac04e81bf004601446958f5d899a127a670c12d024e3382678c051009a351c0928cf09d4b18dc89f4e238c3a194a408c631102120160bc90c48f230b2c13687911eb9008e40280231c4602ac04e81c51d493aee78a84489d4b014402683ab0732359c0938dc0900b2014711c7b90f5a008a70bc2a506c51eb620387ac9b7f0e641d08e4a9a8b18bc178864a900b3b9c01184ff07320144027804d0756015c70c88051acd22be07e84488f4f014402683991aca049c6df41f99f4e19ec0fc868a804718b432487a700451ffe3ff8127025a337a3ffccef024a35123e2c2010d3e04623e0c021002a042a3d3c4992286015c3ff47a58f4a388470b853d1c451e963d28ea30a7e3a923d2c5410a863aea3d0c8af0e61008e01184ff8c5a192a011c7b909fe1f3424086470f42008c3d2914d227e1efc31187858f0a195a011c7cd0046189489f87bf09f21cc476386530b32453a011c625058e014402784f90e623b1c32985990aba1efc01185a30f891e8627f87cd0f72191c24087a10f4e0bc43d286250f82194c3c2c7850f191f06028804f0b3215743df85a920aa1f028a6c04f009a45328a7c5a30bf21f128a6c31d1f093486093812d19c52046028804f0b82157227fc4ff228612643ffc7ff0f36014401080151022042c07e880b9a520e7469d480585e220143cd8021002a049c09282cb0932042c67c83571a4113fe8a2848109fe0bc402b8629009e1e948a18d9f227e386c0fb87be89ff02bc04e880b09fe453c02b87b9034e1e5420c8051004a00546cf8e9b072a3a2c266838a9b3f0144027839d043a384a27fc0ab013a07140578d9f083e453427f914f80ae1e9a8a6c0570f7113fe6cf84ff0e761bdc02791511b46453410c914ea2a3013c1128d99229f0d4c2fa831d1e1d202e40583110ffd45360278da89b3308741128d98a2970934155514986620d8268bcd17043a34223d0c3110f413e1615c82ee9b3f013c6cf821d1b8d008e00a80231f0a0bca8a3c21d1ba54516314864aa28702bc8a0c09d0831376e10c82171bb544fe028804f227b147c2ad502d82ea40b289dc2611e7944e615c8308a26f09bc0fe51358216133408251339dd20e4a898c3ff072536a66d482191b4544be05980a3038944b61b683bca25718d433051299e56082a893c4a302753ec60c182711f6144960bc80e10231448e0c08692a24310d41bd8618a23f099c100511d82fe0462874d0e90b61446e30c911987f6161c1bd83bea22f1d2c39351158b82444e318865ea223187c31f510f8856443631d8618a21718d41998662a213062484642b389a60acc30286030afa3d0432942b389a60acc88151078c3a18fa82bc5350a66012c82b51058c7611d2881c4d30949) (ReplayFast.packedGroup 6 0x1d8a693c6312071348e199912a99e309d41084cc985ae083a662c1d5041d330e8228642994318542ad48ad824e1e9a409c5f3214e1912326c3570c99203606880848f9b08f47e747c787f609fc2c585dc8f7f10040cb865d09dd1ee60e7911e8f63397473485791c511e6e18c831b158d0d9e186824d1ded0b3616683668cd300dc33447618d3e045a381c52b00651ba630e8ec90ca519ae0ee8f008cd302ec7c780588c370fe425e84ee8bb7058c87381488bb3034c0de84cb03890b260c9834683a7176405a85da83a308cc12a415f8b4619543c486e90e720b3c3038544815f3e6c09d40759e4e1902026c543226d003e057800f00ea01341cd83951abe0e644068d68815f003c03a81d1015e027401280150832457c0af41d18a1e01d4007879b02bf01341ca83991ab9003e03a839507320e740078e8b03a20b24057809d0832057c0928075073a0e5400781d101ba13c42848dbb018219ac0e9400f82be04940e8861b093219a40e8861b0c8e003c3e6837d0902014402687b109361ee401184d108fe108c22087170e66140230dc00f0f9a074424088ad0f72186c4098778801f32840af812303a21204661861b0ef21cdc3e384f1093e112c0b987cd00ea02bc04e8051009e013420c84f909a20fa4381847f0ec218ec31987bf0ace003c70d4cc383a2009400a8499071532860af81230f7222b60e88025002a3ef233cc6790ca51f361cc80748f6b12f40a4479382e61e4a3c7c1f30a6d1c0611486d121991a8e0aa81ad817a06b20e9c17301ba074c7ad86b7035e0554662466b89e205cc060809d002a20340e98f5b0d6e06bc0a5808083a701fc74841d1915a01d41cc839b072a07443cd8e8683a322b40af812500ea0e5401c839b01ba013c0e9878f22b2328426484e109ba1ec43e687b5084a110438a8721094a129c1f1836502f2045434d86a30d4e19ac380838d0c46074406f8da0994301d41cd83950f363a32456c0af013a1064166807490271cdc2804793818e3d6237ac7370de919a603a839d0732398c0288d73015e02740288025002a45a4735455d82e60e0606e811480ff060408a40758702014403f8075015e027472c83ab06fe39521c0c05100fe01d473f81d3a2861434850407f80ea02bc04e8051004a005403f83810aba19a471e83a903a638ea334c55d070201d40af8669024a030c057809d00a2013c1b38813115a0eb470c8e9504c23db433d908f0f263a8a456c125018602bc04e8051009e385474982611eda19ec84787931d3d204e01280151dae13141c5480d815e0274012801503a7074c20c47938302430a334c051009a35941d68d668abb057c03a82c900fe0144027855d024a03743c7866906ae453428587930756384c71d8e991eda06043cac67b0d3204523c9c12500a2013c70c8e9b1c7e3a8c13080c51eda060480746698aba014402786691c323a6c71f8e6f04c2031410c8f848cd3014402783ab1b3e384c71d8e6d04c2030c7c2455d80a20134661438180ea01446dc82c902a10dfe28a841882a305441d083a51d35054673d83ab1d0101fe02880af00fe3ffc1b3407f86b601fa056c0ad07520e8c73d40ad9cfa0e8474b407f8a22453203ac15f00a2013c3ca8dab1b3a01fc6d38075015a094c6ca8217013a00540408051015e203426584191026101c6de40ad813a0054041407580a201346a380dd009e367407a8cf10072009400a8ca100ba02ec05681510d1201cc03a823b1ab636547d381cb0cfa19ac34b837f020636dc21e838a82a3014465080bb009e367407a8cf100720e02056c051194202ec0268d4701ba013c6ce80f519e200e4056809d02a219a46da817f04da0b2c80f8fb90d42085c3788d95064a0d24155823b049a15746d24669815a02740288355060636947ce855d809e01446ce81cf04ce02ec11486cf070319fc02c821d1b8101fe0af8051009a1e546a380dd009e367407a8cf11eda098433d86cb0d32407c6da838100fe32840a883032112369203fc15f0f2a01441c0814b01ea33c40278d9d1eda1a0c33882610432030c04e801500fe08ec18a8296870301440268d4701ba03d4678804f1b3a3db433d867d0d2e1a1c0618039020610f42ae8db707060e0403a88ad194236947cb8d950f2619a2661cd630756359a3cac795099a330c1d083ab00a2009400a838b1d01330e6618d2702be01340288d6301ba04b40608039004a005474d83a51b3e39ec02c838b0cfa10f47f447959986057c09687949987349c0af812d01820274028804f009a00540a58155029a330c7098d63198e36340b9807f047633247b5824f1bd238ac7d381cb04ce3eca664c04d00a2358c0278e131c7638447b682191f7219ec73686cb0606421c7154cc382be052c1d083a902aa01446918cc322ce3322708c05104c209b41338e390606389a693c0af013a10640af812d0996349c3ca4d5b802a3f7a693c0ab02960084028815f1a4e054426181489a4f052c691c09d002a0202456c061039e19aa3e0c63b05dd1e6e012801503a51d86028804f0c6e156a222d0a70bd5057e8ad815f0a1e02bc8a0815f82be0e843e0915b00a2111469444d985961d4a222c021002a113c08542c98a2a450a0afc7c122c2456c16480511c96348c26c8e7b0756057c22285111b6d11160288e7b07be01346ad81270889))) (q (q (ReplayFast.packedGroup 6 0x1e3e018801d0f1d3ba628c85a90af9365606b82aa93d30c544f44cfb862e269a56cc311062e2b62661c31b15852b7e18b8ade93d30c6c55b478f86f60db43c749cd871614da259c04301010f5603584c7096646dc1ea84b706160c3430a82b9139a27a47e783bf004a3f0405b91b304ad27a68db91b5068d2736059916f077d0f561ea84c7096646d44f143d5898e0f548d489cd0fb9279e1438254939b131c1ea84c3235244541d889cd198627b44f389e9090a146430f86430ee21d1c2be85991f51330e25984c7236e0f548cd8341098627348d491a500d60bd425b830d0c22404c1df802506da3f0405b825701a20c444e090f1137527361ea84b32352469488a84c7236e0c5410884b7061a184480983bf06da0c6417a8b35167a2c8452281f7070637f21eac3d5098e12cc8da89cd09863efa420d10510812736261831507aa131c25991b519f521068ae8475068e36521eac4c7096646d43ee84b3098e46d427891b72362467c1ea8cc313de27b44dc898b0c3a1214321876f1d8e1b9c42089cd056e45741a383070c220afc160847f1dd2043c81389e8a36f028405a829f077e095c00e8080a36b0a9412a8257008602048d9c0d10bfd46c630b84bf061921064f6861d05720c3418384bf063a19542d4884113d1330e66183111391330e242831113961874321876f1d8e330c4db91790b3216a44e1851f2341330e15c830d060e12fc18e86550b5221044e143d58966467c263831519860c6424283b1168a2cd452291b1164210c43b8838307a946c624282b923620c343c484bf0ee62104883856922d546c630e82b9061a0c1c25f831d1082195488dc5a916793efe4f38311138133ee18c8b3a99870c645a148418c723efa259c4c7098633ec25991a913c61f748a69115234a089c1d8911b198621028d7c31111ad21064db89c11082270a88dc319234a445411383b1062a45ac59d8b2110831464242884099f708c467d4a05940a2d7267dccfb2236093429a837b22320efc8d6c3ef0bed33ee7749153005e09347b683be99db33b467d814f1919330e6618e8d862227a2661c5190c3e330c7464ee98a3e14d429981f106da3ba41df51ab93760c5459a4f6d87de3db28d4c3310cc612dc779c6111de5469e1f783be87ab1c2c38b83d4a23717fc2fc83ef1f8912ce3148e690cbe0bfc259911aa34b0cf48d1c6350cc50f56224815b07a9468631b8554a1070ae4841519f86e60fdc1df519d82923ff28cdcd950cc545768cd818f03264574186519b860e0c2c308818d08fd466615c833b060d465e1868307031e05228cac3190fc9325e02f805d192e1fba8c9c0ff20d1325e86a8543192d45663198618a29b45648a65191834e238a8c7c72320d94636188894aa3170c445e951898e921dcc8724cc3890a330a8c3c40d0ae217aa8c2c0fd23070adc162518181fa3ca28bfc3111799330e6618582a2fb0c445ea517b86222f428bcc625063e19528bbc02f003a042a8bac33d22e901d628c861f00e945d631a86669d2b14643118e94a2e7445c255517186f645be1b68532a11f2d5c8478b5ca2db1874242903f201d45ae4e1831516793a5e74b8788a223158488851698c26183423a51678ada18fa8b0c2eb22bf063407481489e171464785515b8c12110a3e3c3310f8d456618c831113d945364e483151685450e18c8a06a28304d489bc32b2271447e18c8a28a1cf1dc4320508fa11e2d8a852d0a5088540be89083c49d3f40bc74f50b9863a04d418450a18a3e392a84dc135063a1d0415a8308a1231d1c3ad85eaa11f2d7c1598b58a10f421c618508981ae0ac2725c62b0aa91f7672587dca08b0c6482250878b4630aa822c31113c940be18c831113dd409e0fb82d298a316742d48c50a04716742d48c2ca04303fc07e88e8a03f0de4017862d08fe448415c8120a03316742d48b78a01f10948814fff80663fa61608fdf886e18627e7c62920253efe24f84749f7b109481a8f0d08811ba62d486e89f6710dc08e90789f4703fc07e88d69f3b0c644e64f9b8e421cc27cbc0fb1e513e3e39090349f0b06141b04f6d87f617ea793c48508913c6e151825a9e0702c40e24e959d2a1612617c59b185d1e0e3c186428b0b14642d485849e03075c29b4ec98b3a3cc2751c9c7062a2d02420c84108613a7e4e5831516893a660f885369d2f1dcc7be4e958e821d22749c5a321753a3618c831113cd3a0607e80ff11bd281618c8a049cff41142c049e39cfe0c6418889e29cff26f418a8b368fbb271418a8b3e8faf1f743eb4e7d8356234a735c27f0bf11f1e33286630c621f1a734c6290cc539663a591008fbb0c6418887dc9c970c4418c89ea9c7f09fc2ef4841a08a160a3ebc7d7062a210271ec461213536a605e902289eb05dc27a4d999b3236a2279c3df09e538ee13483289c7309b480c4db98c2a0c222edc1850bb522d645a8db8856716741594e2b82fa449a713c2772171385601f902e9c2309a41144765818e1d92664c1df1991186e0c8861a8f6b06443da4de9850642426dbc31f1e3536d60cb8fa29b5703a481041c38316070a6d3c0d31f7d36960c890269b4316247814d9f8a32160a6cec40b09f120b618883171059365630883069ae70c643f84d69866241726b2c64908ba15526afc1d50415357618b88389ab70ae41744d478e22) (ReplayFast.packedGroup 6 0xc5c2bb8b0b16362bcc81f8b1e8aef0c4418b84850aee2b3c5748b0d0c420e0c20386430ee21de438587170e6e0f5c79384f90a0200fc07e8ad589ae06b22bbc485062e15dc81d8ad5163a18841c18407076a476a81dc485163318742698b188aef1094242831715962bd457782b70c4245b4269903b0c861e243b886530aee1d9a8a0c4cd17020c5c5898aeb162a2c1430e8489070619d633a8f8a970349ac8f9831716062b9c580861d09a6123c58cc4070e6b1cd43214ae395c648bc93c920495cb2d1c5ab8b5d24aa2d62571c4cd15c6498c15c8ae516322e045a98b8716da2dfc81fc3b50706101c8079053079d2e065c08ef7923a015c5254b819dee1c945c08135226e47444f491bb076a403a77bc7730e323e2c1be86430c3a187c3c88b7c9703435c81a8b55076a2e0258ccb4b16ca2dcc1da83831f7a45048eb4ae5899a2d1c5b18b5716ba2d641da84d3080e2c647cd4ae395ca3bdc93f8ae29def13348fa8ae3226e04d4939921f062e2c7c5858b1b15e6134c92a4b19826a3bda572cae524ea133489b927f026a230c15c9281062e4a1405080b504e609fc20c85fb251641dc840928f207e159c58c503f890a40fa947c56d16114a2e24286450ee21ddc391867325162c7457a8b0d251b1094768528ba1ae2c1c5848ae92513102c943c59d0bd54a1678082392507006c018838aa07f187481f5281a26e04d4244831715d62c1493e8b10a4eb2b9493a927f918649e49175275899a2b9489b813524d60c5c57e8af716062b9c26983b5080e123c7cd4ae595ca482409a9275062e0c4456e8adf15ae2b6c242927d876a49ee1c18fbca4f318d419e82b9234a44ac6d084690c313bde9338ef70a69420628f908095cb49d4572831706222b7456f8ad715b649de1da916ca07f40fc86bc42521ad49c62b39270a4eb133456c52738916497a855d0ab0c812d0e5718b42a4e315cc544526f95b24992614cc29092625a2936c28f242149ae18b8af882bf18940af526989062eba933c6150a4a47fa5e3c48f178d499655d8313166d498e9308b7709062d82930c48f09122d625ccc4891731497e4bc848312cd4976033801f2485496e7578dc909ee3ada723d23b060d38d66ac8e051c6a36c426c8e46976b1874310861f176949665c084d316d1495e1da8f9aa4ab0ed42038f9aa4a70f041fc83fb235146ee8dd8ab8a4a31294920c1352481493e28c859b0afd3e6e27c8f9b0951493620385ea888b1024222524b948a0c4c5195249958a0c4c5a0524784e6033c15752458ada15cc529524386120c2c034923aa4831344779523f80ce01a418541e5819e079291ec09b014a07143c0523b857e0b0401952398a4a079a91bc30b061201a43088f08a46b02d405182ae9de73bcc914523384e608e2784c3311e120c2c918c27f0cc148be15c833d0c6a480c177522d88021982915c3071b421862914c3310cc5489e1b683bea44b16747115223857e149430c5221876a0aca90fc317162548762b68644a437111488352198dd62bc283fc5190b5241fc85d5217836e0d8290ac5250a3e44ca909c533236e14e2908d0a91ef9483e2d185610bd54836206856d088a3df2905c1db03e52b7618b831115b9482615c833d0611481e113920585720cf4183437b86f614ca8f6c36d07851f1e3e391c0977318743108bb895bf0c4456f49c5a3da2712661c5990bf1271666189c4a3df09d42fc4b43a3b22d0a8e2c6390a56186285cc31914450f5685c83c123de42e48e283d4a37346e456051e395920c6c4e543d587aa133485c83c1078600bc8f180b3016a46741e1836d06f60f041fd83ef0a6e09342fd51e3a172478a901c66b060d48061898ac8a3ff0c34184827d047147f620384f8a3f7086470151f98c2a0c1a3cdc79b139126ce18c89b2a17313141ea4f418c6e186219cc2b906720c1a792d0b91e493ba62d48ee91e8242ea80fc3c31dde407a8fbc2b90c5e1862780cf01047147c65ab8b6316b247c45ad51f5862e2c028f9c31715ed47c62698ac2a3bb0ae418751b185820c1a8aec5991e892b0e7748f4123b927a68d88ac29347268c4f4915c93470c4418c89a2a3df18cc80951ed862e47ae18c89aea3d30c5c577455f8416157a8f3ceef07820f0c059901ea3cb03f42214f018a4a3c028e7c3171621161621285190b52188c77485850e921e1c3a091cf0ca92b8e1888ae2a3c71e3c1e151c7862e26a22c2c519084a1c8c3a38767206a471c2c251e1844e0c328efc78d23b9475e8eb8b3aa3bb16a4311865287ab0f541e1837b20ad476e81d870d079d2b8e18b8ae2a3b30c4c56351d786262afa8eacb3906262af28e9d1d115cb0c4418b8ae4a3a32b241898b44a39f0c7415a8306a39b0c445ee51c7844e471a8e5c02d0471472607d8928a38f04d415a830ca38b0f041e183ef07f6413c3c7519d8292467418551c395760c6c4de51c18662466a8dfc2b911860cac31782f10cd60ba28dec31b136d46ee1898b34a3730c6c4e1473d8e7a1dba337c2b70c4e19ba7c9cf930bfd3e667cc85fea36f185477b51b58a2e07a429a44bf897e18628d9cb1b062e2dfa8d8c313167d46b613f8306a237446c5a24f559eaa2b228d4c6290cbd268e18b89a2a2bb267c18989b8a1e316642be502799f626f24d9c31713650f561ea8fcf8f1e3efe1df83fb2359)) (q (ReplayFast.packedGroup 6 0x46368c68928a3a304f40b380b704f2095a7fcc32d1ff13bfe2ce8efe96df2dbc56d51cf892a246a8dfc489092a24228ddc489092a258a8c7c6370aad402623d900908e9462630e8621177945f6050809f068d456613b83469fc30cf48064ae19fc22b8288bc59d2152441a888c2f30c9543e61888b62a1e30cc480650ef868204f418450e1867e172433050db867e48c418350d98afa445c25450af8c6e1864381c5290e0528d6188831714693c9621287710ede1c8c7638f25094d1e0e30e8782a0bf098c0658f389617417c585508fa2fa2db2520ca57062e29023a0c2b70c4a1d02836c4350a523d0282fc31716d941062e091150bf23fdc2fb470184be1c0281fd217016d40ee113858298bb0ae49018d5a98a30bcc8a24ad198a22b4462e502f8c06129a7f0c31124912b865708b409f370c5c59c47a18f4213ea796d0191e4f166c5be4ae1862e2b8278ec1f71c353c3628c86270b363c2e0fb85449d973c3c2008e689d770fec8174bd1a06a445c2be46cd80a21b321e7c3b5079d2dfe24c8fd896df0c4455e4b0f8bb60d82583cbd106262c1a572c47908f60ff42774ad388120f3a565c283225127a629985ef809607ca037c4c700dd0ece765864280eb1034409406f80de01d45b7862907662c3c198922900ce3c3c200800f15a50ece5b783b300dd13f60598418876745145bf82f280eb133403783b316de13f45ac91d7123e122c03a44fd8c5227a45718331245204d478784d10b3217bc27e8aca8bdf246c2488ae489fb3aec20684fd215e3bda27ec7270e4619cc39985ef208213f275dcb6b23ea2d424f4c9e924ca3aec8ea4d658a3e359275dd1f523753a5630f91892201180639287270ee61d2c32086010afd2dce56f84f896d302cc20e429185220a3c5334b5d96120c4c5e94b4f8bda1d6c56e87588dd30fe41e0406f8dd201ba58ec4350c312bf62b7828f10252bde2ce921095db04d49464add8e8e3b1c83f4ad7968e2d5c5ae83b5211d2b2e5a78afb16d11ba61d984cd0dd22d2c5ac8b6507062b2c2408ee695972dcc1da8fbd026a2c3a374c6e916aa2d242698b4f168e2c3c74a8135169a2b7486b46e99dee1ba45ae83b51d2a47c2374c4830dd10ece2638b6f15ae0ecc2668acb15da18a47528ae32452120409a84d1062e2bdc20384f91f361ccc1da8723215e2bf257bcaf712160e0c20380fd1d7613e2576cacb099a0ecc18b8aed160e2bf458e8f0989a62bee1c1840709062bd678b8f8a95db2b2c2668b6f07660c5c5768b0315ee134c1da8ac31d2a2bea576d1f5062e242c02b8a3a959713345b78ad707662b2c3148ea515c648a4240813509a20c5c5738ae9120e109485780fd1e392b2e8f48b0f026a3a546a2831715ce2b2c57a8ae921ae109431282b71e162bb274ac62b0f223a548a94adf8e6e1d8a56bc4c70766133456b4ad9852628ea56bc31706222b6456f8ad723ea2b6a783c40b0bdd3a56025907724152e060258b119e5a0e2a575c2db060d224e186889306112b7639491de87672dbc26683b315ba2b8c09a81431d4a120418b8aeb16222be493e8b0496ff0ae419e922f240a46947878da108d245621d9c3b3161d2c5687c8786961f499c909853500963f82568c59b18a90ece5b784cd026a050c56e91bf239e49ac18b8aeb162a2c1456883b5084a0adc81a83b30e4a2c3c38c862b0c9212048f2890c96df131c0374b2d8b3a18943294ae3866248da426c3f9077d19de90790a7222119d62cc865e8b5b03f487045858506082a2bbc1d724650ece2128585044e3a52168c2b705a1090e25290250c0a43c203acb4b16ca2dcc1c18425076a3e2c78684a480df15dc266926315c619d40378b5316c22db45bf842523b501be2bb84cd15c619d4931884d00ea2d245938abd16d2101c1898b3900de2dbc5c0843080df2d242038383109e436c2208f270c0a18242148b2d0766188432187710ef21c2c3a3873707ae13e4280806f0486135c2bf85ad0ca219dc0918f58965b0e0c1e7905f0e1901d603a8425070647447c583b50e3a436459646e9884a0e0c20391d11f160ed438b925920d901d62128b4f164618848dd86e916aa0cc432187770ce601d45a8840d0ada1bac87785ea80eb0cc45a78efd169a159c03a82b506120c1c0b1928504e60d82252c4a5248212aa374c4d321b63e2c1be8791169a159c374484d8aee1334571867524c62d1c5ab8b5d1576101c1da884d0c0a40ec3b8870b0e8e0f4c1218582909b2d741da8abb109a3c1c5b1863320761dc43918ed1062604d47848b36a07710c45924f0789a6463c8814675a4c62d2c5948b7716b219d45b2457795c615da569c13d15a52c6e8a0844095a7058c7834577829615dc81d903f062e2b4c5858b1b15e647d621283b5090647461c1840723a12b4e1888317090a2b4c5748acf0c420e0c20386430ee21de438587170e6e0f5c79384f90a0200fc07e8aef82ee06b2569c48506220c5c2128aef0cea2b4a8f9c3b524a23b42569c42515a6476e1c18407076a474622083cf22831c3c38d4aef95962b5c57782b70c420cc432187710ece146457686311dfa48a42689218a07f0c5c5898aeb15a22c1424486758706188433a503b8aee13349358ad9062e2b9c5808acd0c42123c203864317031de4586c7370c6613e426892288aef13340a58b812282) (ReplayFast.packedGroup 6 0x25ea96cc1ab034e23a22d2c3ed07c213e226ac5a509aa194a96bc28304214b5624c8648a5a703ec22452d18a520e3c2ad52cf8c66197c27383f907794b36966890d090a2422966c493091a2be2908cecd20be4842956c8a120bf0c749564e9787be060c82f43af875e18fa380c59d1efa3b3474b926d0ee21ddc0c187470e8619cc380529981960f7c79c50918b3a4a641b08287242115f6848857ca597012c94652c99e2a1102963c69d07e211d211ac235045e01ba962cf2b041d0e060c08380a5870fbc4068081003a010c0e883bea583142492c52bf8a42164295ec5bb0bf14aee2dd8590a573149c43952b78762163a792c4d31e49429e8538640a56b0ae482452b38b7641ca958c2a50bf14ab6143835ca41f21cc11991f88e03168c30f91010a3215fc907921107ca15140e78700a4db15bc936470181961c028e8c55124a938ee0bd8e3a8abb048c2ae4e158c5a474205ec0bd1c291dae138876aa05305d48144d658c56359292ec6c50d02016400281fc900b017c402523d8b720efa91bc4cb00dd47c6151829d016d474624d8648a23718c42eb8660a0c344542e08efd1fee17e27fec04907153e6606a8f749edb198413f90db061603bc0a44f1b8b8e4182781c27921690cde19b8335016d38d67cc85f69bf712242478c229ab3346c0928d589bcb01ec78d4de1809205b265ec11d08f64a0423c4cb5a4be49ca5eac06700ca026c05291f0978f019c03480a5014e3ff492e4b9f8a460e1c2994b998a7214d4291838a93d3185430682ea8b871a9c33e44778a9e186218fc6390ab507965cc8b9e804b14940f78534802b13347b6831f22a607bc0f8851f0f2200540f2907720ae416417e8efb07160dac26384cb093e009401590830b86095c92885ff045e027c051917d01aa082c277812108ee38d22e1c2a7049a1d7c2ad85590c22170c8e8836690830284781431f89963db48b7929d1eda21040f881ef063e45bc00a84cb247a14cc291800f2559210629c831f9eda45bc265849f002a079418f81f1071641dc94e836b054e0a7c1268de110810c7e77d921f098e132c24f82fd0476096412d90d5196a0c7c5ea8c2713d24abc7028de51a3603f410b8a54863f4354265831f02da176427e8bc6996b127c6149236978f4354265849f063e05b42ec912f030e062c76d847722350c7e265849f0296058c18283030eda36ac3ff8cbd196a0c7c5e34de1a4b217dc20085e2996b378465a8dfb0cd14abe1888b609bf7085c6fd401b8a4a006a956d23b006604fc1b34e1f806604fc921431f863e2e6265ecde5197a085c7024b1d8c762c726f7cdef042e387a5b2cb591f162d92955c48f14994aa65248383148d4a9e2dc85909fbf18dc7ef52a580ce01a4186528d80d64a32951c19706110aae04d80a705554a862b9856715514436219910c99cb02d4672529f84e609e42c844fd813e13f294ed2512537499c2fc5299863a3b3272bce5724d7148429a928f24d542ce24492709e9b02c47a65003a4ce400a7b6c4c7099601bc82a90b31df23e525e7cf8b179d3be6290928e99cb028c15540158996133400a49e999ca25e20ecc61503b227a200ad299036e0054152925099cb260c4b7896715cb47d44ac4015a532058c6728ef9036606dc263806f03e642cc00b801515ca08d405b85bd1eda41ca572d137093e0d6418486170c220b040908ae4962b0adc58a46b5805a1ad294cd293252f0a9470b836106560be294ac72120d54a4e0378521098e339485992919f2a4a3e0258532a51b0db401949cd801e02da00dc01b00622732672c1e51a964154037425384a633dc0938ce4a16714842c885950b7a395e3c783bc9a970a9412d4253824a04b46a541e584a605ac72b8e1706c607949464e5784a6059c89b82f886f30de41de4253899a094a5ccc48f1731094e26591e904a53946203838307ad094e129928d00f6132c8598fe5093e0bf472883951cad42ce12984cb093e0bf4859528d899601bc2908537008607cc0b38ef8a5170a041065285850a178a940c3fd072511de2408476a4ff405489885fca4fb10dc0794253899a094a89fc611227e48ea82cc5b920e5094e265825300de4164022926aa4f3127c8824253808a0e2c265807b0a4614d41299251a4a217fa93ac49f201148be31c925f0c31376e9178ddb1ba1484e17e9212a4e718ec7ef526b8a4216547ca8534a4d33e2c582525f8576497a933c0a10146178a932d1bf184d48be10f922e9d6f3ae473b86511d6d497e15e8032a4b30fcc20c525585060832928c41907ea17e21d9c61d076519e630e8678a49306ac920c4070a0148de17e92371c0a085c6f24c27a4e6497c2488c26a237397c1cc8e56967f446c59f523795662a3c5548a9714ae240407e861f1e5138de71b82191c1148c631d8437057a18625eacbd517b9317e1888a709853317c2448c28a3d32f1c1889262997b19a465e4b9fa4d22e7a5e3cbc71796120c5ee4bc789122f1a62fcc3b0906317a5eacbd523d148be6ed8df6a43f01240855219823e41e25eacbd509a62f72073c0e501ce1862909c2bd05d1482e112821d1bed480e17e82e8a3e307140b651e997862f5457d8bcaa3cb2a7c0fb8c52a3bf138c08f847ea2df131c29082330b2216541fd916f0779476e2038b50962b2c5432a4e979d2e388a8ebc65b0c31)))) (q (q (q (ReplayFast.packedGroup 6 0xdc0a7813700e608ec7d58f888fcf0b1c1658e411c3504de07081368eeb17fc0a882cd04920a9c24c84058eea012c82a424982a2041c1ce8399072a3a2a0a8c45d08da1922083c107001e17dc2de8f930bfe0b340a8931b0b7210147e08499263602dc0678ccb0fc238643ba804b0092117c6f58d2f1ace085c092824911d51dd65889054880b041c74d80c502a217dc2dc8f930bfe06540cb818b0322359c7378dc11b1e049c3f08e1904da0b2c20286bf009637aa202c0c502de39bc6e0812701c2017c13682cb0eea3e3436d8ccb1eb610140a792fe8eeb39bc04f857502723e0c6f58f4d049e38b410b8774827322f40414107859a003c2fb85bd1f2617fc00f90b50b72008c0a883ab1b7a030422685030fc2384c10e810709de1efc0b781951cda22b46b141078182128426384b11df6363482a817100963dac6638037029e04e4354867f00b204b40838d288fc3434482a40239d4a1dec2dd90ab235217dc268850900451f562158f408f03029c04d806500d20ac412b41bd8816140200fc01f0faa06f441d42f7884a03ec22141bd837a1e040de87d5003e1f8426287db0fce0bdc42290eb063620a217bccf70f4618f41a481a119de3fec17b47e18faa06f401380172636041442887db109221541da87e08fab0c643ea47e180d601940338fd110f635d40aa8c9c8fab1fd40de806500ce1f840b687d48fc306f40138017103d1f5618883170fc243ac3ea487b80d601940338fd119d51fd600f856d0fe9207e3c081048feb06f418c87810fe906f600f81bd10f615cc40f487b8ada007a41dc8590ade200a0dec0a5013606f40e281bf103343ac952806f0c2a4c823e5c06500d209620dec1bd247e0d6428985fe837b029404d84cb0379007e052809b1032232c00f88b9107622a443d87cb098e06fa3e5c7cb098a2264243806500ce33dc0b6888d03461fe267bc4c5004e005c085488d80ca019c0b68cf701f61fe243dc06b00ce116422e84c09077007c43d801f111a1fe441d8781247e0d64876483b803e20ec18b885c911b007c446931b118d223600f87cb119622e40d180a50136052c0df8d01076a2232680c14b00d60194013801700ce35d40828fd0803f20640158027002e00a4899862b0c96007c7fd82f299db08741128d08803f00ac053801f002e00a40338d4521ea082c921835706aa1e0487681f31b9e200c18c87d29943090411f8d009197385426590fa904b184430a8554903b3fd42c9481991963fec40e881905e5207605280a7103201a40339145068e192c308830e9033007c05280a90136029c6a290f300ca009c00b80690052019c91f8331061a184430a8ca10c964c841aa83570bc61e0408290ed03e6373c40e88251032200c3ce87d30b5203e46764dcf843a08941118dce919702a405380a5003e026c0348067263643ec43d84cb00de3fec18690eb21e6328446550fb8ff20c6442e487b90ba0c4443d48cba1f6232a650c611194147760348067067a47727fdc06900ce3fea990c06b00d21652936c59d24d94c7e019814724854c76290802f04660b044398feb061a0fec0a383bca63701a40358fea9d330e2474c53198466074498bc259019e020298ac4e71f514c4e2518b6ca623050c89b503fa3e240fa987c23311854c3633d8058a617075c965501389d6404a610cc2109262582984c485091a25ca983ca0901fa2722982c5c51f3145ce31c82eea1b343641da8ed30c0a45ca86cc3b521b14c0629385909e17189c78550ab8b7641862fb93010bf1390696b8cf10bf1250628c859b0ac242aa182c3051b4a48aa3dec22713cd078e0f18238856b254400787bd20c225dc20482b50a3e23dc2b8894112f217cc4098489260e257a4a0c2b512a2003c3de906112ee102420b88f70ae239043188ea5228a35942eb9305055a454c126920505e50ad600787bd20c225dc15a857111ed0ad628f800f0f7a41844bb930912820a1c4a88409082e0ad43ad870b11ee0a3c48680250a66454c1be804b07ae247c18c806d0432237c12b8e1b099a0cc470f89ef20ee420a984c29311ed4c166a2891f062e2434012879122a61134105804b25a20e2a15ac00f0f7a418420b895112ee102428f86310bd616642aa8d65260a186415a8d6512f218c428f855703ea398c16b89330c4219043b786e7059e0c743304d659aca46a2982c979260a116475753078eba1dcc97c8faf126532d665a8032a0c3170483085f69e0710047815305891210ac4af52a38c6613b4331502b88020fe48154df983224a8a6eec43306f1375e6eb8219042e37726ebcdd7043e37e2981c45b22513e96971821f1f494c068d48ff71e1d388e2698e22a5ff1adc0d752fd8986132c0a452fb8b3a15fa25fc4bf06194be631090e4a5ef08cc18583070c2a03bc3da8594a54f149c95352f584da07fa979c1d30bba1004331502f89a63b1c390902f0ca54bc619b8662a14f429c2f950f3a1e602da977c21919594b8e01d92e2a5db1ad408252eb84324972974c211041a0b8479552e787360e7469f52e5894205227d2cfa5052d4b8e10f8058a5c309b434552df813e02cc20d522787de489a96ec07112214b6e7e188c305f14b66030805f1931287663e8c6d18ea1dd463b49ef83ba09ec105400b8016004479e497b92f62f7c4a581a313dd25ee96c8a1d0342) (ReplayFast.packedGroup 6 0x38ac09d8fb11906128475d8c8c9153322c8e8868e8f2b06540cb818b18da0664638476b82de0754639803b03fe1dac63e81890326063c6388c6d211603043ca80588ed707740ef831d0ed631c40c2830e8ed7077463b8269063a07540ff806118e600ec0b780c11e6a1dac6448c8b032a0664636476b87d222a464041ff98e6088c64541e1990e428c099818718e1015664581e118e2061c851805518f507860998c7b190e01563648599016207fc63a805518da0b7c105821103c2118c8d046c987d60fb4640845d191107fe29f821d03fe31b41ce8463190107fe137816f024e31c40c2818b031231bc6448c7d00be0b2c0ff8f570d8a1b2406186ef0de616d63b58c7880ab049c6388c7b021e428c02a818918fa09c40c58c890ca20fb40c28c6f00be05bc05880990d2a1bbc3798ee10b6a14ec10890d5058e38ec63b4ee18166027c05885e51dc231e42f48fcb1909223616380b1041627bc0ea8c7718e60184135888d1f4b322c0ccc199191a3eac1118fa518e53eae0cc8c8d1f560b1c96b85510d1d3eae060816f1f5631cc01d80590cf61a6445c4fab833232347d2cfab0d1d1da6378902c847b31f41a782630182357c6398fa5047a31dc767868e8333030463e816f01623ee40cc8c6f03223224328876918f2179c11283270eca0b1c36c8d5f0cfe4b8c63947698182066463781911f7202c405580a50ed2088c6398c7b03aa357c1ce90d105c20b5c640854b0c3203c47e9cd511ec70e9463f476999120fb47b182c70ebe31cc3b48fc993de018463b4f6398fa322432883ed0b3203040b78f630de21cb43b5853b0cca4344411876918e50c9e060834f044a3f241934fab81621544865419983321a3e1ce8c808333066c08781350332119c7dc80b101c20f841f38c8519061a3c7d54fd18bce0a6a347c373016202ac00f8d5f074a31fc0258edd251a497c2a5927281c3038402f816f01621a3a7dcc0b3013e02c4055808d04d609c41328c7718fa31e40ee91090326063c6388c6d18de049c19d8fab98e600ec1118f9f1f1b0b1c105433b86761d7a70cc26f0a7e3cf43458005261922360c4819718e2223464446bf84d6323412f8c791c321afa7c4c26304e231e464680d707ea3eea7c1c9ef18ed3dae0698fc68e570e941c9836b18fd12f664685e907c2032c29d825d016a1cac636817f040231d413d8c77219a1cb42d885b50af219446418c89097a11f2100c17f05961f147b38f6f0d86003410047c5800e00243e2472b871e1caa26ec061039e086489d44bd871e089c2cb8c8d0a76018412e80a108de137425e8c6d18de05e47b58c7924b2213464285750bd2032c8744f6b84ba09d413b8c7518fa073c16582010d3e44922cbcc8d016a02841f083eb07da0f9c6428c811912320c1c7919f0a4e4a9c2cb84dd083d38de1d48c869c5b379c0d84e198aa2373a35fc0b901ae32140698c710d7e31d43d3c0a11c3232043d3820c9c33035c6f5c39919091e9e01880a307251afe030812702e6099c10b86bf0ed21e9c16383df07c231ec63e8c89191a0d546da4de7824e375e0908c6c9ba3097c84b4dcf9902364e1ce8c8a9b1f11bc6444d8d801a07f26b3c399073632142848c869ac701841348f668e0b09841338c790e0a31da6a8c371210934be1cc909c8bb306242ec4d1785be31ea684cd5f18e5340616d8c7a99ef01848aa4cef8bce14fc10d8ceb19db018402f8c77060631ba675c2611e7a1a4c79b81c9039e1cb411d8c770b620c0c2ba82ff23fd33662378c6c998f31b48518fb89967087c6394ca988be1d461cd8c86872f1d446388fd301d603a4637817d02f6322463e8ef108be19346408c87072e42723a8c1711b5631ba395c27107c20e4c23784630a7632246438651030616d4279872b0ea1324e1ca83991d0d309e6138c8f89121254247895e915322a42a8828307fe214c1c9803106ee084c2ca83450bc52f7e46d88df090a239a5e6d02f0e2911b623084590c31119e233846d1e5522a62a88853115109065e68bdf090a2fb211fc23f048208f4649423f991e08fc6a849a7909225a24cfc11f0c7611e2465c8cb1952269c07e899e995303e407d8aba9197242446880ff120522a614188a89173049c08b48a98aa20ffc8e892a303c216542f14899a1aa434412c488d87da1da243dc87b1bce085c704487b843a088c6e84855861a063c183484591c2280c07e89c2907720ec10e8225195120ee9778cb28fc3482c71b4249820e14143f387e1049212be1198256849318b4324845f0fc217e4124905508ae12bc2df883b108a4442424d0212392272a422c1d905dd20ee0118197068e14848fb47e781a249623f0c1070a0a1f9a3bac7e10ee920a611187f5843a364a257c023020e1414316864908ae12bc2fc87e781ae4962257c5050c5a0fcc2fa87e709621dfc1b0881f095e1fd240fc6150b120c323fac61905fe16523f3ced90f7e0d823f0c7e10356068c4c547e194d206844c9477591ee23bc0d388ce8493192432585bf0b72115c97441519a2e33b410c8d10829f373c6eb41398a42039a09bc62d25a9041e0a88107073a05440838399001e17dc2de8f930bfe16e4124931b216a371c06087751dca3b8c0b78195032239cc6b68d91024e1f9c7a98eeb0d0204dc66c804502723e0c6f68fa70fc2386a09bc0e10182)) (q (ReplayFast.packedGroup 6 0x99c64483ed02fa03a4637805f03be3d9c37e86931e860d946408543002201321b2cc8b08c60b9e1d68c8684cf11bc6548c8082fb05c405080e918de05f4644846f19020e646b39259190905c60748c6f0aa632040b8817d1b1d05c60138021000a0e5c05b817118e242741738c8d1ed631e42f483e10d0202e41dc8c7d04ce31d40748c6f00be0f14675417185ce32341b28170878b154c6408397005e3fb20b8c0e918de05c41cb8553190200bc7f6826718ea03a4637805f03be009c0108005072e02dc05c80990d56154c640847119061a0407680eb01b600bc67b8c77027612841e2858d08e618622a9c2e7191a1a040138021000a0e5c05b80b904ce31d40748c6f00be077c2a183eb1a5e31c40b886ff1e7a0046008838c88e30b9c64683e7004e00840028397016e02e40748c6f00be03ac0ef80db0b0e3204778858919110b9e07480ed01d6196c173881f0c310b9e2a983970e0a17842f2800501d203ac1dc8c7d0cb61abc6418681004e008405b80b918de077c06d82e7068e0d247828c7905361b5c3538e2b08e23222382c0e901d603b432d86af190640742c38c808d5f162c186465b8aa60e5c1dc8c7d01da03ac0179285203a32042c383bf1905161e0138021000a0e5c05b80b901d231bc0ef80db07c6161c6548c888b0f017c2c44553804e00840028397016e02e41dc8c7d01d231bc02f80ed01d6077c06d802f0cb6197430c8c8902fa161c64183e50aa51a0613385c398ea11de10e8c8a872f11dc1cb458982fa154e04c86ab1c5511de1dc8c7d000a031464283f11902030c0608c7918e20d647b08750872f0ee463e847718f60b741cb44778aa60fdc1f784768aa703a4637805f03be0f6404c86ab01b6320c7158c8907fa0fcc23bcdeb19010ee6074831d01d60c221b2c0eb01d20fb41f58c891de23202133cd1704cd09be2a585530c31099e016820a83bf099c12e802d0416099c1378c8d04e2077a137c02704ba0084133802f003200b491d8437041a09b62a4847684cf023412e80db005e00640108027005a001463a826f04da09841338c8d18fa31e463b83651c4e02dc638923b060631bc1dc823906ce3f046398ce70bba32242c480ed087631b41e2812719063e9c2e18e2a8b1340746e743b998ea099c63b826d18fa0c0c01780270042006491d826f191a00b42c483b9191210dc7ff847101e50ee663a826718ee09bc646858b190609b463e830318de098463c802706ca00847138c710cfe321404b809301b613dc2518e2b22ca1aba1b2cc7504de32341fd8c8307fe32041b28401191200841338c7704c231e41368c7d012e024406d802f0032009c91d830318de128c71586a90d5e1c1c1dc857506ce31cc0e5803b0cd919fe1378c8d000a0fd438245878b0e0efa20fc3e107d60f9c6428c81190601ac3ab43278c9e31c40b982c7013631e4002812701b231ec16d8c7d1f120c9c645437382fe19fc0628d6318ee19ec003868b04da31d486a855106770e6464041e182fe031400080030076044c6398f5b21a20e646408551191a0f841388f66831f09e47ba418985961d8497a4005800a046e64280e18756322a055c45d190d01567758754800b322c0708c75043a02ac0608c71030e06140c48c6d18de31f41658055023638e43508eeb000a3d0c340833b0a764bd202ac0ab018231c40618c790166027c02a81e1191a14540b7c5f5083d02ae34780e118ea08743e68c8906e605bc4468c8300c602ac0f0818f18fa42fc36188a908c631b2454c26d059607ec0068f6e831f06240c98c71024e31b2055c88d1906018c0708c75043a1f34644837302de02ac0528e19191a0eb4643818f074a016463f803506d63b7431b84590a8e1a9691d8618831f018c0708c7502de19ec33f86a5217e31f40c9818f18da31bc8459126911b214c27e919f0992149c82b437381c231d410e80b3013e023c4468c8d0f9a32241f483e51902320c1b98853247a106a3e6c0e118ea05bc0ca8197031631b43e68c7c911b023c04b80e118ea05bc1f686c9191206540cb8cc718f91f364568c708f2b214c641476b84ca3f4219dc059018a0e941ce8c85033331fc76e8c808237061c0c28c6d1ea631ba070c0e10162046c02a81e1191a31ec16f82110a9e4c0a08dc11b01c2061c63880c1032a32240c98c7d033205bc04f80b100b219ec341867f0d9619c419d820b13de07240ea8c7718e61f346b18e1118f20fb41ef823b055e32342fa8c848677345c070411b81c202c405580a5007600f46398c7f03aa0834105863905ca046c6a841df9a0231f2070c1df191a31b402a80e1067616d664383ad1915077e45481df18da049c3b540e198e2062463e818b1912061463780b103be083410588a90a760b1c6468f5307da09c435080e10de21cb406185b483bf31c40c4818503be0774187433b83320304093833b191a22a40ea8c730076016433d86991f4a05bc0c7908b02290cee09380c1033205bc364888d0f2a0004001803b0db631cc1328fa5067631e23cac12703322234060816f0f2a016400390d28f2b01540cc816f018222347cf8f3518de09c40c78c7c8333015c645816f013e02c43ca8223044a32246398c7b18f2357c86582df05b60b5c16382e118da31f40cc8c71030a0d6c8638c6f21160ac41268f53254e1a6c35086a70de2) (ReplayFast.packedGroup 6 0x31fc025803306d61a3a170c41b254e489a137c26f1b9d09f61128c8a84df0384642804f000a0fc405780b6847b099428a8f6106920a6c2f28416845b0b2c6eb42298af208b20c7c3a118fd00860108c7881db09cc8a5408b9bce31c2010cc8b003e022c29d80ed18ea063c34780e1004103b6045801f000a14fc2a08c8d190209e4366408b81160144347408b803e0044045821d044631d46398c7b0ebe075417082d71fa5022e0768c8d003e001411e826f18ea15641148fc3016e31dc045827700c23d9463e86c3075a321c22e86c9217e3222137c23d003e00147dd83910d1d099e795820c847b08a4395868e8453007c00280b5073a32043ab822881db007c00280ed04530eac642421386d60e7c63f41df99b232220ccc2651ecd063e00287a71f750626636817f198d04561cd83a30331043e76e8c7e81df148429b408b8d1e030c63c827518ea087413c8c8d0a7e09cc63b8f650d8a1bbc13b8c7d01160044002812108de0b1c7d88c888117030463880c318f20314642800518da31ec1ad808b1ec2428a045c0c318f209d463a827718fa087413c8c8d0a7e022c0c4404d84ea0132076c0d7031d023e00780af000a023c13c8f68815f007c645408f98e231e406d83d9000a02dc0478c7501da03bc19380af0a1240dc2f0855125ce3202057c2c718e2036c04a83d9000a13bc08784a1211631bc05788b881df036c093823d191503b6638808f18ea036c32e80ed01de043e30d8c8307c632042a88467041903be84580ef18dd03b608783d9000a142481b8fe70aa2153c64083e31906377423d408f81b6049c0478095012e0044002875309b20b1c63e8db5069203b48458c6f01de13c481b8e2d1fce1ae429d92ea81df02543df84a1015e1d52076c65d000a004418080ed19060f8c64080ef09621efa077d03709963f9c6d2901c81db186c26587b481b70a0c1428c7509b231f2008c0111b9d002e00585411915002e37f800b07190136680820a80430fc46424011802231b40108181191211742da4021809a31d423b802f004e008400c801118da03b41658c7d03be03bc29d80db022a00141098c7924761d5c64280c519ee31dc181927c842703bc10985470a9a3fa2109c0c301b6004463680ed059631f46468cef1915045613b827d18f231dc061821919ed013607682c7005a3dfc4f7820b18f231dc14080c3009a31f206dc0ef002200bc00c8021004e00b408a80db21461b24646854d0a8e3ffa08ac3d901da0b1c013802d000a04540508c8b044a087463c8fbb18e9045610585c281b7023c04a80ef0a76004463681df01b60454775925d18ea15446468c8b02fb1b24173411998fa423463b40ef805e0e4c07682c7002231b40ef80db005a02d405183d907fa0fdc1f882131912320c6428c750302018c06282cb18fa31ec7ac864d024e31c2076c01118da077c06d80ed07b20ff41fb83f11912320c642818100c603147b740ed81da31e40be8c85005e10dc1c9801118da036c2da845d1912060408c8eeb01de049c638909d06fd03be061853b002231b40ef92eb18ea09bc2a880ef191a31bc1f6880482fb05f40e1cc8908ba38da0bec0c5005e0e4c29d8437002231b40ef80db03020f7c7b7805f0f8a31bc63a80ef04dd03b60088c6d01b600bc076827504ee09cc63a8c7d18ee0e4c29d911d0d3e1ee2076c027000a1d5c08d404d80c2004463681df01b6009c016800502fe013463c80ed18ea09d40be8fbb01a631c409381c30db6107c64685510419070e13a802d1f1905f60268c7901da31d413a801118da05fc03081df005a0f641fe83f707fe02643498c8919063234377872d0af23ec432882c70b6e14ec10940ed802231b40bf806103be0b2c07683d907fa0ffc04c8c89191a1bbc7d840ed802231b416581cf009a31e40bf806103be036c0108027000a03b436786ed1ece08b419485ab191a09e405b814181a631c46458127043a1b1a026c01118da05fc03081df01b60134637817d190608a463a82cb01da1bb47b38325065240b41ed83e50692193c6388c851912070c0a08ed88453013463780f101de0044636817f005a09bc11480b507b20ff41ff8213219a322464682c70de23ec2114c04d18de03bc078826f1f9905f60268c6f01e203bc01783f702fa31d4137839282fb0044636817f03be036c0e782cb01da1b3c3768229064a0a3479d86c51dd64472076cf5b023101360088c6d02fe0c7411380db009a04ec25080ed18ea05f46418eef0aea287410d8c8a82fb036c0088c6d02fe013409d81df00c212840768c750596073c7b79125076e3dea0b8c3fd07ee32242518c8281db01840ef801118da05fc09a817101323bac866872d005a03b4646817d0a7611f46458c830bce15e42d8417d802231b40bf81df01b600b47b782c7041d03b6141855101d905c6008802d02e237a415e927c82e332341f3847d190501360088c6d02fe089c03081df005e1aa43558f5b01320f640268c7502e20e4c141859682e30f640088c6d01b60084013802d000a02dc0768551191a0f8484e875518e103b610982c72249013635686f10da21aa436181cf059638440fd828d1fb500460b88011191a09fc0748285009900460b8801118f203a413b8273009b03ac187401181da03ac016801118ea364c640826f023a083a008c2190186))) (q (q (ReplayFast.packedGroup 6 0x35c638875318f1023e1638095045631b401080b9011e31cc0558c85213a035c6388c79024e4b8c33d8699022d02ae0088c8107be070a047c021014200446408c8b03aa08342a8817d191900461158c6d00420f741f583e9190a4274005cc8d011e3222002c1d500420284106800504fa31e2002c0210142001406b841f190a32341ee85511901001e003800b18ea0044028cd011e6607fa008c00b18ea001c1158c6d0022049c63d8c7105b63eb2008c0ab0021013e0e68dd08023001c0058c7519da08ac636802101723cd4001803b0db631cc163810e8017002c63981cb004202e40038477002219ec7a881fb00a21b2c0278c791ba231dc0fe822b18da33b418181f902f231ba028c00b18e6072c23b80110cf63d440fd8007004202e40888ced0d1500460058c73039600ec23b8007045631b401080b9014601640938c7b18e2427406983a1073231e463f8c8100a23b6c29d913b21321f12005c22b18da008404e8011015e049c638909d074231fc0058f4301b601840318c772616320a06dc021045631b40938c71213a428c05c91231912117419d400b88ee00841158c6d015e049c638909d074231fc02580db01a631e400380b903fa07ec29d81110016322c6408cef042644c464640db874231fc010809d013600440e4803307320dac64040af800e33b405580ae80a300841158c6d02e631c4028909c815700841158c6d02e631c484e818119120e641d480ab190102be0278c790456455c636404f88ee001c676822b18da00840698c7102e602e47504007800e003663c802101ae046a003c007001a087c10c80af18e6075463a400d804202e41158c6d18fa05fc0278f670d863d6c0708c750596036c006911c81c3001c070803b18e6043e0ea80210142082a070c007045631b463e817f004202e40278011000a3cd46f38c710117038484e403d807a022a027c00718fa08ac636802101420274008806100c600040048c771906013c63981d7259631fc057808b0cf63d4406d8d5f18e9036e16581fa815f00840508219041631d2045c0210172004400283a100b24274045404f800e08ac6368c7d043e013c63a82cb100d013e7e48007845631b463e817f004202e404e8011058e013c63a80af00c2018c0038c771906077406d8c7f259631cc0708c85213a035c6388c79024e044c7a392e281b7008406d8c7901ae0e8464240db815e001c163822b18da05fc01083a1213a31c409381130ed21a82057c2c701c2008405c8c85213a035c638902918f1013e11581f506d1002e01080b90015008601080db190a364c640804f18da01460c081c2809f036c6428d931902118c71b402181b632140c7810f18ee01a406d8c85015e364c64080510042013c63a8261018600141b581151ece018c64183f7211a02dc63e827f097a364c640806319060fdc76d4115821e31dc03480db190a364c64080510042001408a8393211a02dc63e827f097904563618021018602bc0278c7504c2364c64083f71906018c34686a704320ff464490c30daa036c64283ff191a17a414d8349016a043c63b8005022a31f408c864f068e0b1c18181fb18de00340b8813a823300840278c7504c2030c0578d9319020fdc64180630d2a1bcc397821901b632141ff8c8d0bd23cdc11d83fd191202d40878c7709e616cc643857508b211840f141158042013c63a8261018602bc6c98c8107ee320c03186950e5e08641fe8c8921861b5406d8c8507fe32342f4829b069219443b284db18e213c4897410f81b632140578d93190200840278c7504c2086406181cf19ee433429d86d1074231fc1b588532262320c1148c8c81b702bc6c98c8100a200840278c7504c20864061800507e2036c645801f016e09fc63b811519ee14ec1d2810e822b036c6c98c8100a20fc40028c8b003e02dc142818881b7364c64080db1fca045464481770a2631c208ac46f0a1a431206dc0db1906018c6c98c8107e202bc0288021009e31d413082190186001408a8cf703be046208ac021009e31d413080c301b6320c03180af191a40cc36a8d9319020864002853b1dba045463f8c87007a118c79a8c6d024e08f463841df815e00840278c7504c208640618011000a3d5c163822c831331f40bf818303bd036e6c98c8110a614ec0278d931902008406d8c7d015e31d413080c304020d9463640db9b2632041f880af00a200840278c75018600148468c7710a614ec17084dd18fe0e8c643846308ba31b40c08c88815f364c64080db190a02bc13d8c8d07ce1e5206dc26f191200840278c7504c2030c10c822b01b6062463e8d93190201441f083db191a320c0358ee284f700146c98c8100a202bc64683e719063d7c1ec8021009e31d413080c3043208ac06d818918fa42342cb40af84de3224010804f18ea098406182190456036c0c48c7d1b26320402880af1dc509be010804f18ea098406182190456036c0c48c7d1b263204028800507be0fb41f28c85191a320c1428f5e81b708ac63683d91b2632040288021000a1b24646826f19120f7c1f28c8519063d7c42980db0b8a3f2c638426f9b261174640422b9b260d946404111858e004400281111bad013e08d826f04f631dc1418c8d0042030c64582250bce013c639822b0aea15e464192271ec5013e64581d504de029c0278011074a) (ReplayFast.packedGroup 6 0xb0415f814907764c7c03c81f1022916fe2e785bf0bd317a4751446181b6268c11986150a4e0c1c42a85e9068e3a8c142829f0b2612bc23085fa8b6b00441fd887281b7268c11982b9060e0c7474f852110e616d42cc914d0c3a19543c4877301b63a8c872898681b7268c06d89c30a8a261a2f4c9c30bca195c29085e88caf15944c345e9934600444d189b904663a8c290858d0b32261c14985ed0eb217a476385cb1d3e45e44db82b9233218e483a9081097e3b122f4c9a30cb616341fd852100d61f5c32b83bb0bd1196e0e8811501de033c81846578b1a148411981f103de48ec723803320ea3f8c07891d68bd3268c00885e906da401a2f4c9a30b8721cc27a80108b6f11f423f45b5802208cc8fb862f0572466425f8ec520e9129e8d58311094d16ce04f8b6889b30cc418341c789b2071a2d8c08f11ca03fc49245af9942000a2d5c193030e0d7c7a645978cc23c0c331426784de099a2c6c233257d162631184d30cad161e2c3849109162d622c3c91f0906246a2bcc2650b4a3ce22aac63306d611bc1c94553881617ca2a7c4851e2515362b38573149d151630f85690c8114a605f80768a2b146478544f587f60ef2279c3b904b5137642489a7141603e45b144db89920422079c11d01e51366940915087b702ec802407787920f6c03b44bd897a4c1c07d80f916c112f64b388e701fe249a258ccf9024a3532253c31913c111de17e81fe86d30da45ec8a17034225d2239c2f50fc111c62dd931488df13ac84f446786220a6a1d7c56d075d09f606a827c847f188c11f40e1857a0382230c0d125850e7e1cf8efc88870864860416f81ae05ba20fc24f248d02be31b80ae883714143f343fd899620621f5c2a504a90f8e31b92d087c30fbc442439b80560e6a1eec63320250f1602e92d88773034481843b7867e3db21cfc81120810e6e00b8bc6872f18ec8ef43918a4648521c6c2bb238908b61f8822c86ff011c78f4129825213d2056c0ad0736324a1b9cdbf1ca90a06140821086d30da40d181ab13d50da68c8894486cb083486885250a690cee88582f88653134c3c242078c56428489e91530506357a0f3c20703cd0c9e8af8308861f18d490482b9067a4582173d0a90c810b8620085de8537294402b8922853312243be427d87ea002a13dc0ff0891041e0838e3484df09bc63185a918cd09be2ce85a318c1099e6328c6b0b3631a20b7c3f502dd097e31b847a847f14642d48544847b16542c7827f0bc108b628a877e839f073c11f8c908457147c7a0422988f6038c804421384220a0418342018aca3c32085c04908a23bec08541ff85d60bb4140826683fb366c0938d5283f73cac92a41f98622240a0eec33103ba48a20f1c4e7245106be3ae87391e1505ce0b981ae83c30cdc9518f1a83bf175432f41dd86be0d747818660839f01b411f8d4f048a35520e6c845039a03ec07f8920839b258407c8b5a839318c433141c38432098479a419984664c748b79196831f3f1494283068313068c9204181857242020bec5170a6505e64bd81c11b6105c62dd90248283134c3d0413b89a6433c253411b89a640bc78c4119881a101c601411787f644b208ac23304b1044e77c90548223044471282171be5044610e82231bb1043e08782230fea044427b9146822308746ea410f821e365c6f884f71bd9043e08782171b4613dc710410f842e386a082c3311d9503a62dd866081c344dc461832b01d2435417740db8b724ae206cc2a50bfd02e62df8ff0815f14a41c785548157147c7d7409d8c06110a04bc333201902563359172812700bc00e8104811f023c07d80fd138d023e50380f916bd022e9848c2080b3355c0928d1880ab3564095813119bd014692a8590809f0a941ae404d8b36158c2f5403d827e0c34128816c807727bc8c74021863a0eca008c2330b29003630a860d05d1002e14290b6800f031c0cc400583a617841fd85948007001c163800d18ea08ac6368003004200143af8c730d7e3e0a003c007000b31e40028dce800f003463a8003045631b4010801118fa001c63b86bf18e607540264007802231f40068c75001608ac636800718e2049c01080b903ba0c0c6378f9f006a00ec639824d03e5004601080d7190a003463a800b045631b40038c71024e000c04b8093017209c40f08c8d00b219ec1b987ac801b000c010809d0cfe046a005c5c30006014463e82630019001e0458020800b000c1318c7d04be31dc1328c8d04c231d46808ece800700840038005000602ac84e4005812a31e410c800518e9000e0038095004203640058c8318e20044640822b18da013c63a80030cf61a647a888530a7636343aa400b845631b41f383e50015000e638804f18ea08ac6368127012a008406c8c79011e001c0088c810172016401e800318fe3b7429d805525d5013e0478021014234241158c6d024e025463c802101724b8c33d86cb015e013c63b40af8d0619c433d86f9012a31e404780070022320401080b91d7e3b3c29d8c8d1916179c3b582990eca0d2411d8c7d22fa19ac32785750b5d001604a8c79000e00146594095800e008406b80ab1909023e0038095045631b401080b9058e023c63a8141000e0b1c0478c75015e0f7c6448011190202541158c6d004202e463c82190d8e117485140af845631b40108c85213a)) (q (ReplayFast.packedGroup 6 0x18f400a8405254241dc29c853520aa3bec7ee8e35016610042cc84c3220a052424080211b710e5e129811f0c7a005420292a124e20ecc0128a1d20ee007c20a84130a1217e427981f109661a9c7ee876d072e02e23b6cfc504ad1a9e00f8533200e18343c49285242513ce27985388a13094c209811f20ee007c37c85050a1e267a1d9c2ed136212341d987d6880b41dc28f90830895047e08f80310809047e534811f0bee17fc22585211b42230c801411f84a61a9c941811f080b00740f98b98823f18f400a8253080a29a422584c322be1a9c30a9283143a047c20a801f0826273428485f91fae36e2353ca690a66148c80a850f0a0a45a2284c2a104ee11ee17e876c880b094c53492a108f617fc2fb85091fba101423d8e3509be1a9a284c63b0a66401c29c8941038e25ec8018481076511ee31d841320ee11ec284907907263b748374a69a2a63cbc28f844a80a3435402845bd8b7a44b2528ca690622293250ec20d24aa47ba4f0c525041a00322e2c27504a9082631c85c50412155a23dd077038e11ec299836b0895223631d8cbc889714cc7f7853485d3112c30c4253815e094c31e888c85c715cc2b38a4f04e70c644ca425f8966095a129c0af0c7a005412f825305d2278450e82dd117a09cc1714a1d838e007c5cf85330712269e395910e85d302bc12982ed134e0b8e29a81d9221d094e12f80af13624a8431e801520ee309c17483b30212278412988bd05c60b6430c82738a4a148413988c293d702cc27e8e3484e708e413980a124a127861ad8eed0efe17fa174c2ed13c24a0c2f789e1250602bc29a86150c1a0ba24f0c0af0a66269e30a860d13c1097e05792a10c7a0054240849f173e18ec12f89eb0766269c262915f226d269e00f897b0a66012c39589a705dd25ee30a897a87670c741aa8cc3076527ae226853884bf18ec176825f023a11344f582ed03b214cc4f0c52505d30cac174425f84be07644f049418c2a25024f5c01f0a7214d41c4878893c314e429a844b0c2a18340ff49238c2a248a4d8c5730ace23e2174c2e9041a0a841ae49a78bd2495495881f292f71494177925521a217e24a0c60d04bd248e0ec853485db385c00f82eba562036413e804e84bf0bb412f82ea838f148c0e3488d802a223245cc27525d122362b98567111a265223ac5730ace2a6212fc5e9251502be31e879122a6012c28f801f015e2e7c2158794815f18e41c59077093e0f8c057838f04be11d2456c4ef1ee60fcc2fb48a994d60c44527488d862a29aa041c01901052216215847e86c709f41b1409585720cac037809490930ae41958094908b0cac45e4095a26e230c8af80949077267418c8a56905310bc3ca46f394ae0c44539454b8de617da2a4c315062215cc4c342e58c26152c23f425f8aa2152412f811f05ca44347b948258c3a134c39a47b9a2161004691435f86560d7a193c32705dd175e20087a08bab175c2ea89cc886b10d43dc481f86320a6a40cc2f91cc9173e2e685cf1399204615c84cd060e0c2426290d5100b457c1774305866218d48858d23060a230a3fac63309ce198a3f3d2f30cc11f6e26881c88b2f04f43a944eb89d627321acc3590b2d0f363ed83cd07920f1c65b43cd9c9a0f3465c47db9976396c1e58e4e83bf18cc27581de819f095412c80cf05611f5e45e851301b10786198923f242e0f740f047cd9b4a0524160922a8f8b033c042443980de268a007c00f08710cde007833683bb003c0ee443b801e10ea352c00f0d490dfe007837e8b2f003c2cb427d801e09f2381c00f0e051ee600790ae8173003c05c41e1801e07823dac00f1ebd1eb60078d508f4f003c965400b801e002a3d0c00f207d1e56007922e8f13003c832476b801e3ffa3b4c00f25b51d9600792f08ec3003c8304757801e4c123aac00f1c8d1d4e00791f08ea3003c7cc4741801e4b1a39fc00f1e351ce60078e1e8e5f003c946472d801e3fe2395c00f24bd1c1e007923a8e0b003c92146ff801e3f0a37ec00f21591be60078fc08d3b003c34e46f5801e3b8a379c00f1fed1bb60078f048db7003c7724033801e00ca217c00f085d1b5e0078ec28dab1d1c39f46d182864822367c52d10e5157e2939059205611f41de80310abd1b362058e5a8d97134488946c99d223a142518d8a8d8f185415c8db50b21021e11991f90021010e04390ff008603ba296c00f0a591b162e592b88d872b7c92646bf8b96444a2ecc3590bb11ae68b3856d08891abe3a087888d5b4a642f546759b3a4934268867482bf07dc2b2815e8d530ccc17746a7a0ee41e2350c8291b2e085c6d1469f9b32055441d46958ac21a5234cc4a107791a5630f859b05cd1a3e37a83528d1b114490f46838b3617aa340c9b106322b120eec331247e077233fc61f0c42297233dc6150c22185c2ad8acb104919c686a8d5a8caf172c6b245e98a4a075429a4345868a4a8a19bc63321c240942fb85f90cbe0d047b441e183c20cdc81240e9867a03a22dfccbf02aa36ca25cc05d00c632721bcc4b907f20de221dcb1d196910e630c843b087200ca230cbc906222d7a04ec7170139036e30f8940816f148405b89a3046621cc95d85cb0bd102de4d18233016e215415f82c108c200443eb865b259614ca05bc9a308c221cc2df80db0b6a004411987db0fae0d1c05b83070616) (ReplayFast.packedGroup 6 0x11e2654c38f0cf5328606b8fe4993b138c26f86ec990331f455644b19b8e0e646e04127896204b40938ce88d3f0b347c383a387460eb464041518d3e054264bc46d0ab5324e0fb88e0886b3f7c21a803299233cfc23f43a399020e8c1d48e8a991b46fc580848b1221322e0598f4a94f329e4203840d14fd29e654e840914f132266dd81271ac12a7e24a8491153d320664083a1074a3aba01dc5b900764a9a643c5250a6d32162ce8a8292a332144bb840912a10bae1758e16990b101c2068956825738140958d52990737fc1cc8e02800b00142c845938b22164c035852c99033a3c1d58e8698ff144c7d042eba1d60baa0dfc0a1016206fa2bbc24d0aed2dce2068b7286e70dcc6df8ce098fb2a041da8a9498f7101c60a4a258b3628925b9cb730be531e613c85dc98ef05641eb41af835e49324d3c789134d1086247924108423b02639c4890d712f26205924d037a36742f985a504ca05dc7a74b8b8a3216a47854b8997922f0414c8bd28cdb167487b40078cda001a46fc48f11bd06265c58c7303122e245c584cb062231c6247891e971712540c44b8983121334636418983122e24495831112292e265c58b89031231c25c5cb8903123e745904b8983122e245c5831116452e2e1398b89099619143bc873703120c449248b289713062413984cd16422e2432280fd0ee2027479484c7171531ce17b8c7896770c444c34afd881a2bf259bc51f0fa907e618981f888ef015c52240e7a2ee039c7fe90930a6d0bde1888c72831331dc139818905ee0c44639831100ae11da4f2c5991e8a272a17bc6210c7e1dc438b89e51372245c2648b3705ee130c59c49e58992278c18c8fa31e26130c4f244a79f46278a0c4c6210c7e1de439b818906220c544698315094e49244e048d7862211de18a89868313188431f84770ef21cdc46b89b91676245c0c48b3491af0c6402b88d698f3235c18c891698ef132c31e827305f6133424f8e6498eb07dc59e4c73862a234a638c315062226da2d8c59d222e3b249128e970bd5023e2d8808f12c92f8620686828e8341fc5f044eb89da13aa380cd3f025a372225cc3171e710ede05a83b688df11bc71e41c78a3e071a172c60d05c911be319846e8387017c25c40c38186070a1dbc0a90e810d9605883b684eb09d41b2403d858200f22b4c5690e010f1664b83c48eab48fc3aa4c6f862a39f44e04c6d8912125449e4c6b891212544b44c21891212544b242b5891e125415a46fd86820cfc37e4a35946a492a5e3d1e10b052da631b833103be436c3d040df9e2641f406f90d6959736ac18541c986620722552c319131d29a618c8cfa94c30c6c56042ed86320bb44d04a33863223924edc31913b528060d1850093c31a741b049b196ea12145af499fa2d60c6474645df87ea177a4c2c1950326198a4bdc341254525063eb88b5930a0c5c4c347d7863215323d6c9870a9b0c6c5194475891a28021b1c5f906ba0d8c2ff42ed862e46f2171c4fd0ea109ce176854d05c6133413941e1854a078212fc25f04a90b8e176847509960b8a23ac2ed0f5a11d493847cd84b601f45cc447585da131c2b3857308ea2a8c53d91f515211eb617682e284e70bb42b9856704e5142628485c4819b033412b476d85f20772397c2f920e11aa6318833115c6130c914866103221f32259c0d109650bb6176879107122e7c28f801f227e1f52176c51f05da49142b9856d151a14d40f4802114c2188439788fc8d033e2c5b545558d021db418d89c68a9318f48f442ed85da18f400f839f002a15cc2a48477948a0c644c54469802a268a176ca6905da00847c842e98a620ba21cbd0d5072d0e3615c9016823f10ac00f838c815f00cc3c48b1c8043008419e8021015e18d43318477023e14c491887ad057607540ed846905dd047e010811f0c6a198c1ee85330a4625ec1c9845f116911de01080af023e0d0c1ee83450c7a14d44f082fd0042047c1a1801f139a1bb490b82e2815f02bc010801f073e49121bfc437111902be05780210c7a007c08f855508562e7c1bf83890e56443c2928789143a047423b437f815e047c2aa8b9f0856008431a863d003e14e429981db0c2a287423b811d06fe00cc22a84cd03e2117c88589a288ef18d435484768aab00847f080af00421f5c2aa92710c7a42cc9418efb0f5a2e64024849f136203f41ce8d2a8f5b008431a801f0f591f5e0108fe1015e047c01083dd0a66148c1c9863d093e22d21a1c3430b9244aa057c01f015e10ac1c6c38d0f2203b61c380ec815f15b405747ad85721eb2057c01f00420e7c18887d70f720ccc88590252546446c27385cb012e02bc3d084ce8faf15cc537476d862e1a02397c0fd091a0eca353c2b920fd1716560831b00de270a284c317063201bc4d644f389123094249896487ff2d4414d83b516d502be18b806f0d01008605784c90042101408f43b38c861dc438b86df22b60b121b7c36f210502be01080af023d0abe058809f055d0e5e2e2820c84a7294c18c8998823f15cc2b68567154903b628f83891051008612984c90c7a0054129811f004a1014950927107660e5c2ff8f93054e00840f880ed07fe3bec3978feb1c6a130c059919c87ff047c1298397004207c42fb863d080a4a8493883b3004a287400f85330d4e1e241ff84011f65008612983970bee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c31086410ee20c640ce87770e861c5c82a819f131a27e410089f70a3e130c29b89f306fa34220cfc15b1a060c646a8819d20aa067c4cb867521e226720cfc15b0c420c640ce9055033e130c5078677a302238a33ac63d0b43167425cc2f92421067e0ad8d030c42190418b8319033a1ddc3398d51034a43c433689b4833b18840ad819d0632030c4c789f1034a409a0cec15b1a06188432083190eee1d0c82a819d131a27e4100915313ed06760ad8d030c42190418c87790e6e1ddc3398d51069206743e883eb090a49342a981bd1b3a2f241f68265018e067c25c419d82b6340c3108319018641546a883490c7a0c5c0ce837d034a26ac932859f862e36620d2cd030cfd067668186210c820c643bc87370eee19cc3a18d51229e340c0ce8a17143e121420585370cee183433a8a2a833b340c1008a15090a493429b8d9d0b322894306833109a2199a0adcd030c4219043bb867320aa35441a4829b1b161aa40ce873d02b626ec4e089c30816493494484850e6a166436589ca82b7415414d8d031aa20d2431086411b161aa40ce873d1a06190482a80c3063635441a4819d0c7a498c560851f02b60df429b415b8ef21cdc3b887170e1611240ab815b034a2d2c2068500834b10241eb419d85361de439b87770ce620044c383eb148e0c6c242924d0aa606f42cf85a1034a067479c46a98d5214e2356c3b5026a2f1a354cd511b16415414d8d030c4219043bb86730ee21c2c1be86ad0e7a1aa44dd840909121ae433683cf1ab316644e59315137d1aa61be8d030c824154061831b0ee21c5c56086a90912130c6ac46a99a06190418d87770ce6354433f829b0d5219b45644ac19a062d3433f8ac08d5b1884320876f1d8e1ddc33983491002261c18d90f114ae22845968af70b3a0c8419186ac9b17030c681862114922d1c33f8a6893b7276c59749d1863227424d4ca6906320c5c2618f8b135135665a38f8b169134be55e831b137d32ce2618d2e93eb0bb42bcd1bd15690fae6c58a4c818718f46a88d6701860fac4f78579035b0a946cb40c3818613240d689f5091e0c644ea49f5835a030c2648cb3091e27d2659c1ad1ace030c2bc84c9091e32ca1f4c40b07d132ce68186210cfe35620d6c1ad1a06359c29c8389196627bc2648417018615e46c78d93063227ea6c9c40d1026087c10c8dd29b1f030c0d684c913eb0c644fa41ad9a06359c6a8853906fa030c2bc84c90692364c6c786450ef21cdc3b8870b047606b26c7cd8f1759364e6818d670a720df406185791aa208ec1a48d931b3319143bc87370ee21c2c0d6c421080e47f41eb817700a6015c18c81ac9b2713246b380c31a063564310867f0af1356618c8a18818715e426480c3164626dc5948421034624526aacd031b1a2cba061c4c90af235446b3863d0c42030c6cc8d551a06356433fc40907d319fc85340c38af235446b3863d1b32364c68186210c821de439b87770ce615e46a883490186271c4dd87d900ae2f22061cd670a720e2465989ef06fa132420b8d931a06188432087790e6e15e46da8b51108e103437583af0a0205dc1f481a300a6204c061821f1ba536d66c986210af2368e29c837d1a0619043b8870b0842101c63b4d93899215e46b38d510c7a364c6ccc3eb054a27bc6cbc2f91bb5364e5a58d0316ea363e2048d8d902619fe143825513de053a2bcc5791b1a123c2bc8d8f1a06454c33f86410ef21cdc6a884c50af236346c98991080e47f441284d11ad226726c9c3190af1363e18c898c9b1b13246c5c319132515e62648d67047635441a48d032556293440089871486291c3228621080e1de439a873709a249040cd819d034a15e452983eb098a22f45258303104a3bcc52b45798c8a1de439b8407102615e435c4d679282015c4684171866205c26b1c8d1091a29a653491c29ac312245af4d59891e2dd26abc49511a3355c18c831711a1355e481831b11a535562478b4a957f0c6c18c8abe95730c6c18c8ab883c718cc0f14d51831203bc4d18d4fa632011408a4d4d8c6e1daa697cf8b04f6292a695c9911f16263a101c74f249a0ec469540cfa1aa080c0674d2b8b3241ca68bc18f0df217f2686cc2f0afe2e6c6158f0b15152bae86a8aea8f8b021493387c49a1312247c54d03a0aa09ca680cd0d042e340a67fc789001d33ee2e592be82a312cc0a84cf78c6a0bbc22f866299df25bc1da89588ccb0fd41f9866499db103447e428f851e092a2e9c5d30ba22732675c4eb0ec933a6399875b0ce9308e611840b17e90cd619a911a88eb2f7c249847499cf166c1da840b0af91b561da91010daa080239ed2f90e7a0802406c5e9041d1f163e2880d0bf5338606b841899bf06fc1b04adfa00e09ca361c6c3037917c620684f915be17c266cc40d081227d2663c71b076a39625f7cf8b17ed25262d78cfe834306844a481ab14352ba67c58ae893db2fc44128bee929325240d089ec998702c411c8854912736ac4498193061132f61838855068d32ee4298fdd0b1d073e09281ce834f069c4734cb9893e309c73b4cb79cf20e747384c2f985e408c8434cb58a7e14f47064c358142028c2f04c2f987230bc61a4ad195a231621ccce73073239ba659d31704a9322e7df84c08343068c0d08bdc834f25e40d3894894ef2ed4320494f929e015c53b44799916) (ReplayFast.packedGroup 6 0x2e9a003c071099a01c40cf80c30312188468181a5000e0cc40ad828700d9056e0ad825a80db0b9c2cc9024800f06940038201033e030c31085390bca340c32087770ce61dc4385837d03be01b453c85eb07ae321453e41df8bca340c32087770ce6096c1438a790be50696681862100e2001c0cf80c3031208fc32087710e4606940f08a8d155629fc549842523e5069603880070402030c11f863d002a2a345558ab114fe2a4c93b8a9c82b705ac8a440c380e245bc0cf400780e2133403880c30c42056c26580071a06069433f848f17e10696244800682b706740038071099613ca003c2ed031206740d285370c2a183428f90470186069429b851f0a2e090c68186210c7e1ddc3a187710e8e0bb40ce80071a1a30bc11389e705cd001e68186210c7e1dc40ad82b7034a14dc28b87670a3e08fc17680710486132c21282c3000e300439e8bfe800f10a42138621056e340c31f87790e6e1ddc33987710e2e1c2c36f863d03be0e1421f82c503d606f42a9924d1b3a412c0bb85a5000d0b0e61f873d1879077e22482c305f2378a0d2c24300e20bb40c480c31a06188426581a503be19fc5fa8bf10e7a0cc437587db17e5077e03882ed031206941be8243047e030c6f28d030c4218fc3b887171f160b3c60088830c661cf45ff833503be33aa167cd030c42090c33f80c2834b090c11f807105da030c31084cb1a06069433f8bfb17e210344f641a586fa340c31f87710e8e1c5c2208f8b0c0a06946008c07222e1ef497d424380e20bb40c480c302b608fc265819d1a06188431f8771056e090c1be85370a2e1854306851f0ece411c68186210c7e1ddc3a182cf084a30e41f48bf6859f313c6248b8b1889090e68186210c7e1dc43a387230e2e0d2411d814b0af20b3c198859f186230741da82428b3f22bc7c5896c8af32fbc60142cf9a06188431f87710e2e0b3c3bc87370e160fa445784491f160404620811923fa10842a6cad507ad0fa66128b1918390bb6038916f01850b3e6278f8b187108fe2638070818701c491b8071033a132c077837d02b6340c11f84c7018508fe18b92cc8187188431f83170ee21c5c11f82cf01862ba457342cf95fe3e2c584423fa4d22be20adc071099a415414d819d00e218840cf84cb098e49840ad8b510e7a454c5a6415b9a0618fc3b887170a72056c1be83e904071a045af4201899601c20cec07120aa062431e819f1a9600540b5819c835b0fd47e2419fa0aa48dc038415b96b22d2c1c18b6481871ddc33987710e16080a038c15b018601c400d8201033e454c6a881ad131d067e18c819e835b0a940d64201818601c4534419f82b6030c038801b1aa229241008a6880e3067c061807102b6454c00d820f1aa218f411f82a50632365c4c4423f833e01c4176419f80e2056c52180c3003635441008578833b0cc445e407181860674310815b22a6340c03892610c7e1dc43bb876f0ef21c5c3a186e70e6e067c077837d1a9e11242208f8b0c0a1824697823f1382270c4dd898723fa07dc7858471059e19444e5423f8a9a2afc55c81570841067e68186210186454c0ce807124c218fc3bb87430536067c4e089c31376261c28c8b8b1e1647d46ac419f9a0618846a880c302b6454c00d819d00e2498431f87710e16067c6a5806d0402291c7288a4c84030a948a981ad841e18f46cb419f8a9a340c14d8a610402340c310863f0ede1b9c3bb87430ee21c5c0fb85191e1616640d68599088218240cf82ce84030a6c310863f0eee1d0c18d85c517162b22038c19d00e241544c39153138607dc3108d030536122431f87770e86145411f89e480e3030c0ce86211a0601c4077837d1a9e358c31f87710e2e3e2c2618d2e80e306743108d03091218fc3b8871700e2291c1c18cb280e3340c0ce80c30912188431f87710e2e1ddc3a1829b22a601c4100915d0a2908065a68383039a11220d6c37d0a6e183481c40719a0635440ad819d0186006c2449153041e18f40d686210c7e1ddc3a1829b0c7a1f140388b8b14c101c65aa8ac916fa01c40fb82f919550676061819d0c42056c8a9801b041e35441a48d03091218fc3b887790e161c5c39b8319040226344c98383080e22bc224924123fa0f5c18b810115dd08061a48d0304020c5c18c89ab134a0e0c2cf4201854a053a0cec4891aa2030c0ad8d030c4218fc3b883190e2e454c00d820f0c7a130c0ce82a51b2e26341c18d2a833b0c5c4d483831349056e0ad89db0186056c0ce914316bd067631080c302b6340c0ce8b511ac218fc1c187710e2e023c224419d82b6067418c89c7056e188468186410ee21c5c2618a11084a1d9c28b853706fa1224220419d8c42067418c815b16ea2d446d18a52833b18840ad90551aa20d246818a271432271c4cc8641090a0adc3bb876f062e1d0c373819d144207dc28a8b8b059e1664517819f863a40920cec9c713f62864681851f0a6e0df46cc415ba0aa030c0ad819d033e19d418c8a4316460a6c18c84c3164e10941da82011d2a2caa33ac9d9139e262426189d3084a0ed41008e9513ad080628f853706fa122458d8ad2833b056c061819d033f2744592419d833a056c18c8b2913ea2c8c2428a43081635520cec15b1a06273c4ea8989090a102c6c689f482b7056c18c80c3033a340c310898f13e219fc813419d82b6)) (q (ReplayFast.packedGroup 6 0x3b1c0bc47c58162027c15847c1816a3ed23decc9311a91ee689083bc8edb034c1584769998605248ff476781424002140c28125ae3c3a3a0ccf5024a352239ec0211d991cd630192c88e571ec446341df8462077a365d28b24aa3c3a363c0a104bd1afe86a928b060d1aa6309852301d318ec39580e900651a460f883890a711a0629281ef0a6d10be3098e99085d0336066825e8cff134c78b8f12857b41f478a8f1281e70af407946758ac60802338c06f047d19ae290800485d31cac17445d78b461a422e2c5330a6a012c21d40b9817217da09dc425027516be00185af048a344a2dec8cf063223b22dcd1210785169624588ae82b70ae42a7815a8b3f47345bb459797c60c445bd458fa55e2f2a2bccbe906222e0a295c6350a55157e75e8c7b18b5153e15c833d209114b624a8c70886f406414d400b8b2616541fd800a81e710dc079452b867a356a01dc527007513ce1d980fd1209110619890ef21b648a42eb866085770aec257443f8ba6483a214c7790e6e1ddc33987710e16412c5e44427a20e1dbc763861d1142417c88b441f995a150c66543e99cde150c707438f86620bb21c2c5992571013e17c804e82f3388c0bc910286ff34bc18c91c71a5d05362a790d7029a41f205bc315016d0de6250847c847f08fc8f1436f8912473a017c02f06fd077e29581de86d316e42af4305860a44da1afc2ff0d8d0d6e45c82ee866b442c691863506664c3c46182b9226e08bc6d292f304da0674193430f89c21afa176c23325ee466a167c63d058718cc3b6411583a204546f2806500fa0aec39685b50c2a14b409f9074857708cc043830b241e0fec2cb4243863227fa11fc317063226d2100c5a321ed07ae24791fc83cf0c5c51c41e185f20d7200dd153000d00365f2874117d5001e003801b001a18f40cfc2fd033d03a608e81fe80db18d4074401b8036133400681e10a9214e482a903d0c7a07840068d030c8a1ddc33987710e2e001c15c801b002a10e4263837d202e01f412d828703ce01b42f68813062230bc2068bce83cf080c1888b88819f033c1cb41e18996006a0bcc599256d056e19e912b235a1f9a00dc0070036056c31a833d1021056e0ad800d1d3d056e003815b001a340c0bc41a58a4216542de92be833f18d419e8671240905e60cf8f7c8037006c006848913c5006e00381a50036133c038c4e72349006e00681a50382006c038815b072e18f417e8109000e18ec6818d5b063a127c0bc8d1b1b623cc40e685a906d1069631e800d05fa001c261830f000e056c0068d030c8a067e3b8876f0e8e3b1c3ee8e9f0d4e267a0adc0ef1a9e01c2061c58f06f2199a038c00d134501b614d869515ee2df2006c63d001a0694003806d0f72348c00690550c7a079c0388c2703c231e428f80c3054614dc818819e81871ee469180c318f101c6003807122a6056c6a541e7800e025c036c00d0c7a01b40d2c4cb099a309a036c06d001a1204003863d00e20a8c29c903104b201a40d28c27033e03120d2c4c9001a01b403882a5050e41546818c2123762bdc63540c588560e1c446807787120e1c4d340719aae0036003806d001a01c431e81a505461ee431a9137027a1da40ee400d80e2133431e8071002a001c82a806d034a14e4265837d050e340c15c832b118644dc988841f026a47b40069081084619143b887170e46110403b88131846102488b8bfa80ef30c45fb8ed11839003620b8539250608ec0e983970a6a2e64006803506b6127c65c8cdb1d7237247558eaf04e203140ba8076834b01c482a806f099601c20cfc25900d2147c29b8e9903cd01c68a9806d000e067c03882a30a7240c41c4853504b2183403480e10f1101c682a819f000e01c415c832b18ba18348874071833e01c4003419f80da41540038d030c7a069415282a3053a067c12c88990a6a1854306832b226e0bbc6ad83271b4e063426186ff033a1394979849f082e496c75b8def1541079631a87e6834b01b482a80071186006c919406d800e01b428f81e1034a096c29b807d099a07920d2d055034a0786003806d0a3e078412a825b0a6e43b402281e503cf0e1c118882883cb0dbc1c541e1800e415403680c38a3e030a0efc2bb03cd06d621a80330c2e0e3c23f40c385724434424406d80da133406141a5800e34b403740c3800e030c003806d00e318ec15c832b226e2bac262880480db01c43e6806d20aa01bc038419f8a7201145cc415ba07a056a038c06d20aa001c31e8070833b139c88540718c7601c412d815b918608c40708ffb06560ae41cb832719fe011429c40718c7644dc461832b057219ac177849f22be10cc88692230a4608e405080b507261064166406d80da34b4003406d80e2001c29b86150656130c036835c80e3132c0038efb00e214d42618615000e01b6575806c81870cac1ae4071a26e0d7c0da92fc80db0ae4195913722be1f02003c071099a01c482a819f000e06246f2833102b648fc14e903d09d648a2003c007040218f40f2800720aa08040ce80710312131c03683490296340c32287710eee1dbc3bc87170e8e19cc76387370186069457b92251d921674131818320c617ac19280cb07be1bbc04c41a597622e845998b9710d62ea42d68bc881870a6c5cd886517222ee45d28bab23022f22036cb9d176e2e4c5d68bbd24ee) (ReplayFast.packedGroup 6 0x2cba123c59d243508b60fb8038843f39043f041fb80de23420d8ce1511da1e8c48f85871aca0e7c2cc8925081a461c5868762830f07e448b4173852623b20abca8700ae257a095c7910253454c103804b1f0d040e16181888183053c0fd80c1044a087c6f940c19c86088c6ef40bf9c363ad42a18e9a817b38742a08e9c8073177401c8d9b1c12110c70183ad045a3812046d1b1029101fe200865d250901962869258807304a401c8e03017e32ac0468dfd017a019481883811c020dac26683b680cb091c01c8e0309ee03241c08e0107ca05dc03181871a1604ac03281570d65019601c80bf195602346fe804500ca01fc6a981290182382c13281031bed04a601c8c8281830dac7ee86370a8e11ac352407f84ba00e41238e0309ee03240bb812b017a01fc6fb80c10bca04a47ad86b71e9206c2094c1870aba342a081c039017e32ac0468dfd008a09ac1d440c1830e342c01c82471c0613dc06483811c020f94060407f830e342c12380391c0613dc06483811c020f9403f80c188221c4c7ad855c80ff061c68580dd048e00e470184f7019205dc095828b03621adc7ad807e811b0f6c01cc687048e061c685812b07720efc6a980dd0aba1a6c7ad86970d6e0304046812902e638142788039020610f427f849e8183091c1df8d53030e342c06e83811c020f940bb8063025603047ac43bf9c120eb41ce872d1c090ee60c38d0b029605541dc8caa848f0efc1238e04877f381c22e8c831c0e02f496043a9a17a37d205fc1871a16055405f4381870202f42ee847d09863f921c0ce0307ee19f205fc0bf1c0a0ea470140bf9c060e846fe80bf19060efc22e8e011c0e42543448f5b030e342c09584630702354a1fbc5dd077f214c1b683f7077e149c402847c8793128476b43b787920e2c0228caa830f0edc26d8186876f132c0c341fd880227320c3c1fd1bfa0f6c0fe80bd030d07f61db81fd243d0ede77d81fd83fa380c2ed81fd1c06114433e41fd817a114c0c3cfe521f904ae05e81fd1b36110c701872f1c0a04ac09881871a163f5431d87a1038a3c8c613842b076e1dfa3d0c1fd1b36110c2898e028e5f07f46cd84431c0638241ce822d1bfd125e24b81088e5b118c6ff41fd833607f233ec3a11bf9176e1d48e04817b02f47018443875638221edc3a11c0502f606b8df701a232ac2ed80bd08860f6a05ec0d51b36034465580d71bee091c70280bd1a16177433e86879bfa0e94704467d88a20dac7fe45dd9bfe0e747044247875a382205ec67d0d0e091c05e45db81aa366c0fec1331c0a07f40968d0b08c6038c34690fc8b0b17a42c24597a5061a02257c89308fd10fe4c78a4901f223ca14ecd07042e3442137d29f04bd00162cb8b7b000a42e2027c331054a036495883f50e5a4a1406884ae800b001402783310029013e4d480050bb6013a002cb7b000a42e20cac233241e021c97b87c707f630d40b0cedf04bd001613789a9000a08bc14e830b032a058412b419584de26a4002829d06c100161378c6313520014059813d0612132c185861118a616cc119840d0bba19844d4826f027a0c2c11985db1d7e132c6298bb318ca099c70e8e75059635bc0ca84c71d66134c623400584de26a421f872f18c24124119861500091cbe21f89b30e5e31946318c530566131c623472f84de176c397443f84de26a446087a1014610fc31987e6936709bc4d483b1010e131c6308c47076a30324d5c62509a63bfa137cc631352176c5d9831d065a0cc463286251356318413788a10f1619cc4d98a230996314c8c38aa693670c645bd49ab846619aa2edc63b0bb51a7e03781631179176e5bd90b91352176c631823d18c20ae446093110882132c6238c6518a6488460645db865617945bd85db117a1a7a2edcb7b0d3e0ae419588c318c6435489b863b01c20bbc0c6823d02c6176c0a48c7f014606740c7904e93532dec34fc317162d0e8e88c8532859b0b3400d84c90746012c34f49a786de0c4463642cd934e3f641d18fdd0599269e265914d01b21e6a4a4c933125a102c49b45af967a24840d58b70839f073c2d78948896312c41ce83ab1b7912d611e806e855f06dc4e6423da61e49ac11e832b078508f698782af26220c1489b84b7028e12d419582b90a424204839823d186a48d458742af865644dc98782af02c60d8491a8e56855f44dc987832b055e052435a9054855f0abc7c2479b93661e6a471c02b195210d245ccf7d0ee21d1c39184d3076a3ddc881906b063a181409a903b0615196e8b7865a913318a408292290a0e223622e82068a0f0cc438286612452220c63c80a104fe0d8412b816b0a0d220e38287e6909b07a400d4705a2de0bb21c6c189240e036a076c63901da0e321f7c27315ed0a36584828d15250f0e03583ef22e21c141e183bd014602cc05c484983e207bc019482985e618bc17e4705896e1c121adc60d0c2a0d6c4f44705905214d43828829a2e2184c290884d19151c168b8853300961c12409c3ef0bee44641fd8533098644b2408cb3b13150fbe1bd83ef200e44b42908805898a415a1bdd1a7244e0dea141c79110a509b614192e904da0b5c33d426184c208548b147dba26240542fb42bb86620aec17647d1a0ea1854008438788560e1c1c486a48f9b1f34249848d150d1f36479848511ed05e63b8876f0e46))) (q (q (ReplayFast.packedGroup 6 0x105c1c18e8b1c364a0c36541b182b2249c48c81510cae0a6c0d889171c2a07d20f5c159124e0544752891903d6195c14d81370362245c24d81f59236247c8fa891d098e0bda0f5c1f502b2249c49081eb04f9097e0a8849b1d4907ae0a88ea502e718a48d2833d0572117c17740ef91da03bc48a41598ada07ac0a884e102b218848d2891482b305447a2859905ce05cc878891682a30564100892709920542100c62d25aa05620a8c15103d624920acc15906de161c70a892682b324640a8892504be056449488ed064e0b3419d820112410b36494891f02a2249448b83150526234c1668b72867705646a2812a864f38540ac425f82a224942b888ec82b3249c494861d12320544492840904be15b435c824711a21664134415182b20544013814f20aa0a06290811320ae3fac1198f9482a3056448c89290f46249c013801b123e498400a840711a60c6c0a88903053620941d4891c82b324640ac832684fb24540fb88ec82b324a41bd8159026e249a0acc61d1ef247f4269839882a3249c013891b0676247c2ba8273220e24643b887790e161cdc1dc414f92360a6c48f814f123247d448e84c711a60c544688917054a351495892510256499a0a7c91b0536247c48c814f23ea24720a7c6290f461d841cf84c711a6042417b89171a8a23b414083a3055217fc0a7815904fa05421d1c5c70e7e13a43b24399898a24721bdc48106763b9c493433b891e0c9e013891e859b134c263891c84f7245429d89270036331407788ec8403158c20486230402175c3ad87630e161cdc70a891f09a6247426384c511a6246c2c383b883d715b448f891903d649343ae848f0ee648720f5c9190b32097c2b6848f243a1ddc3bc86730e6e07ac2688fa91252234433682698b1a0a6a12fc2690eee19cc12f4269a43a0dbc264852c84bf2464204856d0be605cc48b856d02960d24265852d123e076e214921c826710b483b40278986009a042c93b06222462013ce150732076c0428399004e17dc12f84cb03b6132425e81090265097e8f683a2826734d41d58d3081f3239c18c8926804f132c0ed80270732021612f808500ae31f2042c0571559009e1cc837b03b60b3401384c9021212f467940278732076c201802706f602140968133099204242878d32810b260c4ac896f11ce249c1d283ad079e1c3438c827b0992259a013c32704d20b341cc837b004e370c265841503b60be4422808501f2334a193c2fd04d103e61de812d026634d424b8eaa804f0e640ed825f004e0b3419d80f5025a049c6e584cb22be0c9c6bb80f926250cee26582cd0676136c67c433b8732076c12f81330996132428781091a7d0c9e5148a13076a27f2134c39906f6076c1668db31cba097c0968d1d0996136a12fccef1305076e01382cd073213c400d827303b608ec265929705fa36cc733817704be204c7248e5d04d212cc19384db1a390c9e65f80371b6616fc0968da884d3399c1668db302ee0e642ff8e63099215dc80581091c5232fc85882690a51097e0ed8399059a09cc265929705fa097c18e83270bee13242cc81091d9a137468e43278036076c1cc82cd04e64a5c17e837b064e15dc2fa84c90a1e1ec48dd8e64864f006c1cc81db099612cc20982cd252e062412f81f10bf24a143c886390992095c17f901684bf076c1cc8027059a0c9c19d8e1683b70e6401381db04be0c9e8d2818884bf006c1cc81db004e08e48e041db8036005412f8015073209cc1668327024e13240ed8d630e01076e83b801522be006c23281db0bde46dc2994327802a234212fc04725d9085e9478534815b329c10b8cac80530ae41934027804e00a4056825f193a0b341cc850506c201fc2fd425f89c2009c0148e1508d102b63c8915309922e02014c4df09c61be41db84df09c61be426589cd04be09fc28285fa804f00a400b802700561324282850307161e4489980ac859b144c16685f6877b256496e88e6873314841cc84c326360ef405180b3082602e21ded17107790ede20a85fe873300449354381865e0d82166c511059908e60eb8239246639aa135c189229909762e792b884970e641d5839d1cd905662738e6881df0be41164051876e2dac0ac8b5f04d60a6c077916f138e01445c2861d077d0146077826b0536196c52981ef0a42004431e86c50a9e2de40288b2f03ee0e0417a820386621c12077c26b053605645af83b716d6109431e8ac50aaa0f4c26589b104ba1dc436987170e46080c1be80ef03d22d44570823d066212941d883cb1fd6089c0f0828704950f4e2aa826b05362e142658521076e2dac0ac8b5f16ea26c40bc8f2084d7056413589b10aea09cc32287710e460f4c5ba8b5f076e2dac2128b5107fe49dc2528b8487a7056413589b10aea09cc32287710e46062415c8b75076e2dac5af8f25170a2d44576920884d70f4c5a084cb04d50f4e26589c7076e43c45c2861d02b22d7c5b583bf9f2e24921dbc3b709862dd21dbc4c702b22d7c24283b704e619143bc87370ee21c2c5a889c707730e0c2038c7724810ede42c801b0752131c2aa43a98a4200440f781f1263a0eec019428b886642020bcc42502f105662648b7516a2491424784cd051619143b8870b14a6108420389c702b20f4c1d884c507fe08cc7f5428b899a1552135c315138d097632284310042) (ReplayFast.packedGroup 6 0x7f607e906906321fa20e7c15d03463b9c24e91951095068e0d181fd0fed068e265815d82ba068c0e787c902ba068c0e788a710b60c0416c8896860303f4243906885b3068c0ae81cf10b60c6426687f6839f073c16c806300be0c04254906b09a23b9c24c862d2452226a180cee700c60174393870f093222fc43f42d985b2211c773848100c6017c93d42d980c6017c81a87250e323b9c2408fbd0b5a0e0c3d741cf9dce120442787b70932224407e888100c6017419641a382ba22dc44e8ee70902126417381570f7603f4834415d85b2057407784c70f2d0576773848100be017418084c7039e0d0c0d180fb02ba1ac438c92d306320e0c423434380c601743ec87e301fa0cb62038383089245041e841cf839e0b9a180c4c510960c6426387e485db0f6c1e942d983fa131c3fb41ff80c601740308745208507f618c885a839f0c643f641a786222d6a0d0c32d19bd047618a87d880d701a403580a701522072081cd210e8103ce0798103099a0e3a081c4cd01e61314081819901e60c041764103818203cc2628103046618cc83a87d1061611f41af8884820708cc8af907506160b041a0812081e704dc07980c1020503ce26680c105f2453431981dc81d301a400f872a81c320841168868818b18ec08e80f306060bba060c2b9085608ac88780c50182149403f863b099a131417e83970051031615c910f0182148c215822b00fe0bf40628ffb1091031631d80e081830ae48878525085608ac291863b03fe047426480c10d2203a2060c017013602a43e58391083214c41b9407f893218ec32440778b2213d42ca407185ce008c63781a3137101b60d081a6805f01c48ee802f00da0ffc03f80d701a207f41a1801b073e18d42fc85990a6a184c6d080c105b204dc03b80c5147e04741e98451039d0d0e0258f2f0d6a01dc1c541fd84b607bc29882b90b8901fe8ee834507ba01fc37c85fe80ff17fc8ee83dd068a1bb4017807f00da0e7c29a852505b204dc1c481fc85b301bc267407f868a0f7402585310bfe48c437c8077162101b61ee8471225a4aca017c06d0a720d0c8ee839f086a00bc1c9834507ba18d403f833d05b21bb437c81d924050b6601785fe80ff0e7c31a8761026e0b642ff853320ee0d6c03f847e85b3043477382dd05b233da21ac20d2196321a017d1dd240a0ffc06880d7073e0d0c86a806d1e0218d412d868103e20ae419e91a5015e0bbc22f802e872747741cf83dd0c6a0e4c15c901a83fb0bf4354418b831607f2056c0ad04460874652443193de33c412a42298bce094a049c093045110b61c185a48843132c0ab441f898e292a20ac3171195024e049810907264a042158478845308a4084415f863a057a041cdab1e960484041816c84273afc664821288271bf41834229885608a2208c98d080e264a137c5210b2219ac61a826e87ab0f5426386e887ff0f741a2834313990fde010864083f7008c1ff841103f60c648d741fb8aea09cc7be87790e6e006c1e981e907ee07ec385861d0c7a13c41a484c50632236446d8bdf076604048fe840708420e0c2a64411804615d4139831911b222e446e43ff8c7a0ffc327801487ff0ffc2ce920c87ff0ffc4b684c71466008a1ffc57504e6134c7be876f1d8e489445c895687ef18742ba827321cd07ee2ba823b09e207ea1f7c31911b504160828506809f009c02743e585260ef21edc43f01f603f44c343d38046076c18c84cb119d076e2de81db120223dc1e988f311e23c241ed41db83b60f4c83b862d11e223dc4799145098e23d48fa8afb11f613442908657200e32ec82e8efb19210f6e26388f483b7076c1e9c0230632133446741db91fe23dc3e688f107a6094c67681db1202209447a80230632131c46741db91fe008c18c8311062e23bc475820304e6076a1e9c8ff11e21f34479879d07a624041cf802311f20c6430f88cf0c861dc438b84c70efa23d21e9c64f002a16f21e5c31114910e8e18c8a4484a70e8c266825287472a341d18a9d0906294c47e80fd0796068c4cc83d31562131c5498a790cfd0f2e1e5825307a72a3452983a3153a0c445378d69098e134453f8afb15250f2e55883a3153a2a342418a5311fa03f415e8a93098e094a1dfd14925461d4a168c62105a107d698d81f4877b15d41f740d58ac62f82032c0d500c90ee60288b82836b18dc0da43b7a54a2da2061c60f018506be2b281ae85af0b5c5754095847a02521d1c4cb04a50e6628f8025042e353421a82b911c50dee3628f9519f50dbe0108f7c835b09342fc81ad0bfd0cee2908011263a1e9a175d1e5175d04a6094804fa56203641fa90eb0efe013c45e412985d61e4417c8b7f02510c9e28c90e285ef04946b642e7949a0b3602b802284fb16642c6427b85e643d212fc3310c6219840e485cb09ce0252014c32b005107d61d4865a83d71f043e280d721121bfc19c41b19e5a17b20c3c41f19b905c625389b882b3174c36741518632239a0a7c317122103be18c802382b224943d18151073e2484011814f030e0bf40128a1d0a5603ba0a7c0230f4605440ac8925073e2484493801b02e2053c13d80d9054a0d0c19989e12215053e0a881d904721362011c15102b224940138023026e053a0acc159124e04dc0f58159124e179448c81b11242097c476891f0aca102c48d891902a2)) (q (ReplayFast.packedGroup 6 0xd248d1818882bb00040048349067a0622094c311001101de00483130622209a021c00100120d240c4827307ee191430f87ef00860ae40008b37191d010e000800906923f840c440098086009c004800100b601dc3f7839f025204bc76088ba825f000430e836f02b904a6000882306de04a203bc63d0c3e15143218a9f03b5010e0218009025e00041298077119a43c476088b280ef002400085731ef9010e0008009033a000430f87ef0c3a18843018043025e017c031806100ee218c43581c90662134481284ad0b32172c139860110c901de000861f0fde1874004812f0042191415c80770f9e123459b889a80ef000431e809704be03046134043825e000403b80430c4218740f1886a808700040218009033b15b4320404380ee0004021800904a6219c31086410ae6000203bc00100120dbc03b88230a8a0ae414587ee80870024000804306de01dc4118ec1004e22ea021c0090002009c094819d0c421874021419d8012057600086410a8a09cc01d87ee8253000440388150c4241ea03bc19d025d010e004800100b621ac1cf85450fdd002609780090ee21c2c0ae81a1004e04a40ff8521000218f40e1805f00ba0184021926b0f1e085403b84b71931085693580010c7a070c021801b046e162c35a87a70f220a0c10a83030785085602f805d19360f1464f41ff8002009c7e781ff00363bd42bb904d06c202d413f877f0bf507fe000827300c6018471741c3804e4a4a0d0c85700c6017418c87f30996222445f88b282bb016c15c88c30656057442b8317107208c40e781f106321fcc39c8523163905761959137047a0004013869f02ba006c4618577034241320aec027226e08f4195869f054a22f40c28c7f0bfd056602f806303fd00263b8812f02ba070c14780090406045e391870b00c6017408b88a30986085208bc05f00c640d4079889480131dc4385800902b2211a004c2690012070c3b8828f0e16018c02e8117099645bc10ac2151161045e6b985990eee19cc000805b0cb600441d4811715be0c642f584090fc50a5e0e9826f846609ba134c00903861dc4147829704d100260008771051e1ddc3a185170a42147c43282730fde0024785881a852f0a5c2658300852f1dc4385806300ba0a5c821832c86030c64180432d90e6221a180c58d0fe10a5e2c688b0851f1d1c03180610b02160c92790630c0a1fbc2cc8d2710be1c8c02f8063095622ac18c84c70ff5070e0e1828f106620bc031805f0ee21c8c81a88310e16412c2648834851f1dc4385882f2096130c41a41c3862e1dc440086d3000221340e141ff909640d4427415d825e1dc40ff87710e4608f414788b109860572147c23d0e16018c02e8215a086221a0ffc7470e46000402d805f00c6018406d816b20c61fbc2cc8d2310be0c5c41e82b911860cac1189081085e226c18c90350ff6350445541c380ba0184147412f908620b409781c282d7000403180611cfe0dba097c1ff02d621dc000806300c208543b8876f0e8e3b1c14b887d0b0221d495a831d0e7a3a4c0974297842a1dc439181ff02d621dc000805b00be018c15c854f240a1b4443a838d046221bc3f7903510da10bc8404215800207fc010864509960304438848510d907fe421882d000206248b783190fbd05ae013816a839f006c000416b90e2073c3b8872302d61f7c02f8063099a21b481a84c710dd073e3d4800109263b54322802110c1057602f8063114640d4264889482b3018c02e905a800300040ae815903871f7c0b5c319108505660008311023904be1c287ee8003000442d815d00020c4443c400182ba132c000409190560c5c41f40899c8a36b41a78e3080170c4c3fe40018002002c189882d104d002e000882d108500262d1859b119100062638009000245bc92940018002131c004800b22de479a005c05f00ba0184374861b04663262004c00100ba002400184c700c6018465781c3060608cc6608091001644bc65181cf025e3344044834d0f5104be031805d0ca233541fa8ccd09ee0d34438400b8002017403181c300c232bc1818cc1027a08cc263805b09de002c66886f9039e058c6588ca3069e21bc26988708123070c02f806300ba01847348f0f09a216640b18ca301121edc3d790d90f850226031805d024604bc64a845f199d002e02e806300c232bc71f84ef19aa334432881ff11990026004800102ca070a004c4c7001202cc1fc916f203d00268b783c08003002c0b3807b00fa08ec04480090002024402d805f00c601849048159098e494c6be8251049e05ac6bc91531b0635d475f8d7b042a07b435e86d906a20a5a0acd07504660b04185834102b1002e0b3800b099a01f402f806300c245bc1ea8d7d04a22e6216cc311109d002e0b384c705b2002c0ffc05f00c622ec455888f209613343848f8f1135002e0b384c705b201ec03e800b10e20c44173400b80b6017c03081ff20ea1f44119861505820f842c98d7f0616002c37a8d7109ee36020ffc06303fe2204159888685b3017c03188b310ee2334452906b09a61ca43c68db710ce0ae489c830d063a09442c491530fdd07fe02f806300ba410c0ff8709252a228a0fec31110ad073e43e81a38622217a0aec15d099605740d18ee70902073c0fe80230fb203ec2619069109d07f67738481098607f43cb91930f6d) (ReplayFast.packedGroup 6 0x94027829f049a32f430b86110c2a14cc052836b08fe0b2456540a5997a1854308876b0eaa02941a34001815a15ac00c829d02aa0002044c06318b231541938c0a805f009c08e81c3005e184c30a860d0a46147c9529013049e022433183410dfa1be43ed85ff05c6034412d825710920c0c079847f099e038c0b64089a54a00940138df90f7e1be42ff80f30836133c12d81f10e7100be0e1804f005e062401382f312f60f748a283c101c203a42e087bf247e1be42ff821f00ca0222074d14501d20cda070c02f009e0bcc8a283dd0c6625ec08e80250416085c2998663222a001407082770df21dac2ff837101a20bfc12b424f8bf219842a5865e838700bc263804f18a209aa0d6c2b90875069e0458a76830f09fc52241498ede3b1c3b88747133e3a7c83f87dc811329c46408088809f43ac1cc804e8177123c2418c1e80fb13f47d04073804e142201bc5210466415c7f540018bea365467087a5030e08ec1ec8183006e02ec0398685038600041388e24803332d41f4400f801e0ae40308ffb051e00bc013815713c604fc0129077002a47dc31785230d7e4a740b386491092096418083ca801f278c20282b9061a44e418e9209001e1e1c030828f0996006494e81ad049e176429c8de105b1006661790f92176069a007c00f098e278a007c2b9001e00640f882bb10aa0c3412c807d02910aee15d8517001e07c429a42bb844e0ae4030874705760a3a180c6130606058c1ad845f021e1a842fa81ab0222258c4b485a912c1003e7fd800f0f12145c15c80610e8e0a3c4f1813f061a089c15dc31105750b6603081ad17310aee5a3829b21be2d5a007c2b900c23fec007801b03de10ea007c00f0c5e163a007c4050e8e1c8c15c8ffb051e0c4430c8423168e2d6c14d85970a32003c5ab86ad1da10ad6188828e8413077c28f82b91ff6082421d42158a4208520d1c0cb07be068a152c4171c350a36146818885231d1c76386a6851f299402b893c851b49bc145d16f13c509fe63a8b2084ef404c4e6873f0bf209dc330425f804e097c037830504fd0a0e04f8f4d24a109a6134827f84be04a2134c027011a097e959878f0b764b3a128c42f03bf07bc0ef4215846616d400884bf0f71078e20682e68187172c28f82b9067a030c84040ab89960dfa04bc2931689022e04584c9012e02ac0454097812e008432283f70c3e3df40f14097804219141fb861f091e125415a897281170084322808b0a923f8404b420983e2006a04bc0211efa022c3228097091a463204bc0211efa2d8c0108f7d22fe022e04b83f70c3e00843228f7d0c7a30a4045833324c24a8c18b9265063211d415c83b6812f00847be809718d619120f1cc550926260203ac021091e01d2046c6331ad22b8c19881e300de0d942768149239602320ffc6150a69000600092e08027000400941fd800216c20f0c0011791073e0009298839300043c94099800202620e1c0010d15068e00086928343000479c419d9b0e394a0ccc40d23b505ae662843082bb4c04002415983b20c1a0a8cb67063228320a7c49d1dcd04be1468bd2825b45ec14d4129804e10e208ec5c9053e17e208bd18b16d503e607e83b281b7078431a82b90881033611380cc80bb0cc402e86c5032902467f084b5060901de1488ad915b5018e54b805712e100fe096817702aa19a401f83131ee1017e5168a290b3a28c202dc02300b60c6426688e680b7259c07c805b12f2017c4c184c715ca25ba02dc05b0045017e0118151004645bc0a7405d86620aec119919b241e01ec18581910ba5016e18c84cb11cd010e2b28b4e80170d5c0e04009802a272a000c0090626000402f877100160fdc30f87ef004219141b7804300b620f4187883509261e7a02dc00b0086153c000805f0ee20024031800b80be1dc402180010016016c31086410ac21fbc2938d03042e0dec02e807710450176004805b00be017403b8787008645e42cc858d0ff9016e03b8806801701dc403807700be1e1c021800900b645e42cc858d0015016e000805f0ee21884320805b0ace1fba02dc07704a601dc02d839f104501de02f8771000201dc31085730c8101de048807700be1dc4435812f10cd024603b800100be1dc42b792f91efa21aa03bc00100be1dc42a287ef00861b1403b92f9012101de03b80430002017c3b885450fde1b146ae805080ef010c000805f0ee215143f785cb0c624454870931506d1018e1b781a280bf04a402f8009099a0472030c1f50331017e03b81cf00120c44391804300b60ea40ac405d86260022021c04308ce0022021c043000200241a4818900be018c02e80db0e921d343b987110e520dbc1fb86030c3e1fbc44780611da223344559043098622ea06dc043000200241a4818901b605ac0d140db81b61fbc08b8061800200241a481890c7209cc031805d00c2147c8a98209057205742dc8e2f19a60944826415d8a3e085c3c89153000200241a481890c7209cc02d806300c20ae41b8800f1f7e075c717411783fa002206dc06300c2367a021c15d0fde010c3b8874700020024030819d0626036c08b8836833b067403180611b3e23120cec00100120d240c4802f804e00ba0aec0430ee20004004834903120574904800100120d240c482b92102108c391805f00c6067426884bb095a0b620cec0010012)))) (q (q (q (ReplayFast.packedGroup 6 0x344031818704e63df43bb867302ea036c3368c3e81b7061c0ba805301a2018c1398f7d0eee19cc94487790e6e054400d81e90c3a0d240a584cd183637ec06d83b2830f45bc0a8417582a245bc029804f16d6054400d81e901a2018c30e8c49099631042668c1d090a0ecc07e81fa818f3df43b78ec70eee19cc30e88a1077a4a1c59683230642073a05dc61d1efa1dbc76384d50ef21cdc247840d241a1bac85385010b4e135c06381a081570544055806e80a72c2c0a8916f0002313462581750b3a301484784cb1886102c1a4823b152a061c943875b0ec61c2c38b8737099a307c05d838300ae1b0c6ce83d70892135c02986a2830f2a54585815122de00042b88c4c82eb2c2c0a8908f0996310c8b78001189a018c266833100ca18cc05d83610cc248a4143859909a22a542b885f082bb16642d1815c825f075c35a876880ef01dc097415182ea0c6418a8b3906fe013c5b5818716da03440318a4b0c3a43942b787770ce6054414d858d0b3243dc5a4415182ea0c641bf83151672061c5b680d100c6013c5b58a4b0ade05442d04187809e2dac4288d451dce062c1cc8b271132292c14d81d316ce05ac031859d031d05d61bf89bf208a05d40c38a131dce274c3f580171132284403189910316283c2ce839903a628340b5818f83ee1594712418b802e3b9c44c83990239061e0ba89d306fe18840158a11030e283c2c689910b3227cc872856f0889061e1bf8175005628444df904501a2018c4e986210aea09cc32087770ce619b44f94175937e411411e8d45141e284c068806302a30dfc045876f1d8e1dc43a382b920fe08240a840cb819606a4280416d8f22454c0278b8082ab27bc980413382ae3a04173411da2de09ba089c1f71a2104460cc82e6819b2bdc2ce90911da60a1c06640f387de008a05fc315074502de05b80d1022210e43198111022602fc079815a822702fc000825e8223044406180d10c660afc10a89a282230344061852120aa14cc19d89a2821f03444d1410d8a424a4482a40f38186034407985cb0b1a268a079c0b701a202fc10484388187030c07980bf0c6614848039055042e248c93586b51f2a164c25f85d1225903ce8b780be81b703f40f040c381b6481405b823505720cf4068863d0036030c865847a81b702dc068843901a218f4104819e816f132c06889a31fc2034405f86c5101a036c06880bf0d8a203431e82f5007202dc0c340db862218f417a8f9d0632267c116898a817f03440c4408da2920196198923f00ca130c0dc81bb0c6648a433083650315019605f806501e60232032c3310fea133c05f8331247e18cc1ac808d01b618a49148ee70a1602fc0328ee71a8a023406c8898820f47ec71940e985ee34ea05fc52104060cc482a82171f2a0562007c00f017d034616780d1009e18d419982b921b6082444140e184e60a6c03985151569034631981dd01223e42056d22d0cc5029631e8818803300048ec4017802e351431786490056248c1348027050600640688ce5026642040524017802e00ac1348ee7111a02b406880b30149034600b8027115902b600b8ee70056223413484e5014b005c0838249004e020e20c8ce12535005e0688d451dce00ac0528923004e02b40708083040e126415084ff218e191c1548269078641dc935801681c30d5427f40838fb61164115401788fe36ac00b84cf13d6020a068c02b04d202b40138ce505560344317810d0c92248c074810f022214840704111805603443178649014a1264225410f8a3e325a074c2df04ea17a417285c481c3338471a40d181a202b40158ce5004e3382068c27b015a00ac7a685f704d2456480183c324d502f68978fc6815b3b9c01582690bfe17e41fa8027014a02b405e844d0ece04ac1c581130bc502f60158269004e1e44803929c815b18bc00cc02b00321e448a98499170100662ff80270ece00ac052892304d217e41fa85e320aa401c0898019202d029600e8f2f173e2e6201ac4cd006900ae0158035806e0002015cb9f0002131429085c280334c6c1744017991645c4260400f817a14fc29e8e12800300940278027005e003c00086170c22185415c82c10a66085c17983871f0e192c93a4001800237e40278025005e003c1cc801707e61be40c785f8802f0094027802f0002003c1cc8df91a2e10042fb400f80d2005c01580a71ff60292000c02501a23fec15c85c50a46147c00080e91091000601280d105723fec2e2851f0d7e148c28b8613004e030431d802f009e08ec29c837d01c20a9c14f811d006a01140248259001e089c3ed921922d211fc93c81c50df2120408682dd227204d400c816d0d4202b40ba810f07ea044400081c303562cfa000c027040200040aa417582ea0b9c0e183191b51070e07e816f853a08741118cfc82db009c0ed81c30e2a1c84528816d02de12c43ba81ab098e29cc86b8a6682db17dc201816c838716947c592d3083e261a0b6c71b0e2e1d2c399906714d629cc53687a50ca215fa00cc02702da092c1fa8cb7003222a20b6c6a11a02092c1fa8111003216bc07e81558622250a08ec0d11ff6009415c85c50a3e148c3c480e98fb63eca070c5390a3e148c12d927f008a3ecc3c440d1809e00bc06891530a6a184c30a860d0a461f6c25740d1805e03448768399005e009c94e40d183e2) (ReplayFast.packedGroup 6 0x2fc08888108043094c063823d1186089c08a811701a20d24063808b0ede3b1c3bb867300420c6c18c8a57053629241e9848d03f9045e06882530222031c04587770ce61dc43a38717004226744cb898f25f64a1c2c08605131a0f1c1768446822b089c06882530222031c04587710e8e04544ce8997098a160402683b513190456264831905cd04462658a51018e022c3b78ec70eee19cc010834901a22a8430e81111536045411d804f04a6489445083bd250e060c13181ce822b12d40634111847a031e088811705ce031c2658940818f291c0138253148618840688a57069208ec0558a49022a09cc063829a822f0c6418b81171282132c51e4117822203441a4804f04a6045c265916f14b62a8413980c71535045e088804f04a603441a4899d13121874055898d131e045413980c7132d045629088730b3231ca088c189146a0444522831922de262a088ca35031245bc46b40ef898e013206ec0e101ba0bd2070c51f009e14d40ec8b3681bb147c08f8f87063d0226568808881b70cc418540cf819e030423080c10572351461b808b041203443b8876f185a2b7461c40bb857202ea067c0c1186102ee0f782312472230c06740a59ff60ae41289080810b04e434640639b3a49342a983ed04ca018a03ac48701fa19fa039c0ab0036001c31e807500e615cc04280bb01b6015c052849f0ae60c6431e82f90996037446a853b198a08b206ec319016e132c47288e90c8a18743b8870b0e2e109c07088d881b70b3403940bb80e60b34055800700e6006c0f48057016e25944b4892f01ba10840794085815612542448c8f099603ca039c073092a0f4a039c00700e601d4055801b000e021412980b703d219143b886df0176036c30e83d301f229d206dcb9717f646144ad40bb83d219143b886df0eee19cc38b870b016e02ec1e980db14c6461454740dba1ee166430e866d0cea03842c68a8a817719143bb86730ee21c5c38586df01b61874336867501c20c5c56683492306232c05d842081c310241c18299013a1bec1d740db8c8a1dc438b80b7062e2c0c2168912818705e40264085800e02ac03a863d077219143b78ec7016e0be45218a5714921884042829b255a2bda042c6450eee19cc3b8870b010a166483983b1148e02761c18ad2810b43dc5234075815602dc00d81e9000e062403a807301861914042876f07a63b1c04e8a4314ae291413e9178813b19143b8828d01fa02741d940c38156269a042c0c3000e01d403981890c8a1ddc33980570b1a166487b80848187006c03a863d000e02ac05b818903d20ee48c48c21018603e414540c38622251a03ac0ab016e030c00d81e901c20a3c03a80ef062e036c01140ef89e62ada070c1f901b7015c51a40c38c7a02ac6368313191902ae26484cd0156125407788de8157001c03984cd000e19143bc873701860c6405589990197015c47240c3800e008c08882e71402015c4c340ab8c7a0be400384170632336473140778ebe17a44f7820b0d8e07ca039c5730ada094a004c671138a41fc284400780ee0624003816d0c7a01dc0008273000e02dc00a8027191e2ed431f87770e8602ac14d80730f5a002418d8f5501c1002600a8009171626da055c941191e09cc05b8bb50c7e1ddc3a1831723d60c644da89ad1716268203bc0070502006a003c02b12462cdc5cf863d0056001c03b82730fb602ac29882f9033902ae0158269000e01dc0c480ab04722e7c3ed8273004e14cc928815906aa3d742268e6481570aa494d40778a42401c10b8f95098a069203ac61d0c422e3a031cd9d037a032c0bb81a080a716140aa404d80ee014c7738499022e253c026838300ae2a12026c0c3009a014c77384990c5a045c4a78481015604ac03a8a8504a6292c54888af0ac61c6c38b867319d219d4031407580ae045a026c0db00a63b9c24c8117129e1204055815117460b9c0ab82b701fa0e0c224871b0e3e0c5c33986e5160a0b140f48115187e01d406d889f129e102402683991879045e08b80531dce12644ae41178232045c1e94119815624c208bc43d01b6014c0558017082e2544011896d0ae20c5c485812b02d63c744b540db9c2a014a061c01700a502ae0298d4500ef01dc5338057127d01de1888ef680eb31040158b0480a7054402980750186018a03ac64f00ea00540a840758156036c0968077015601d408b407780a602dc031407580ea014c0a8801b03e207bc055878101b60624045876f1d8e1ddc33987710e8e0b1c139861d15ee48944509287063a01dc1f282b920fe1ce48368a9080ef098c0c183250de2068a03ac1230232036c055817500c601dc02980ab031201d418b8fe1160905d606d811900a6061c139817515ed061e0558b0682eb02ac03b41238156475208cc0ab16b9036e0a8916f01562dbc1898f9b0157054405584cb01b6014c0688063002a04640ba8a3b160a2c2411e8acf109a037630e90e50ede3b1c26a87790e6e1b9c3bb86730ee21b7c206848f0ade460c8c390a70dd614042d3865105a2037409181c882eb036c0a884cb00a6034400a83170233014c29682e714962af457e8b6a815702ac06dc05301a2018c0c382731efa1ddc339817502a2132c06d82e705364a245a440db80a60344031818704e63df43bb867302ea013c06d8bfd1802046494340db80a6)) (q (ReplayFast.packedGroup 6 0x45bc0ac408b8e4607d4026808b099a037c80784cb05cd022e391870b03ea0134045809d05ce41ac0a990430259027638584c901be027409640d789a603ba034d2fb20a22282017c269034e00bc2fb85c70bfe25ec37c402f805e009c27e402f804e1d9c03480db01ae00bc09440d7a57a4acc06b87b481b70cc403291490cca1bb2034c02700ce01a43bd80db0872069e3bd802e834b00d4027815882bb057409141a38622031a0d0c3190149067e18c811482bb0c440964001800205720cec00118bd0066000801880bf000402f405b8002016a0c7c00105d501b6000806c800b00040024189800215e20c3c0010b1d060e000859e82f700043cd41798002157a0bbc001097905d6000826682db00045a14159800245320aac00110b9054600087f8829b00045ee414b80022fa20a4c00117f104e60008b94825f0004579412d80022d4a091c001178504660008c14822f000460441158002266a088c00113f9043e0008a1a821b000451640f980022cc206fc00116c103560008b8c81a3000455940cf80022c02066c001162503260008b1e818f00045f640c38002306205fc001187502de0008b86815700045dd40a5800228c204cc0011501025e0008ac6812b000451f408b80022722044c00114a901ce0008a70805300044ee40218002282200dc001186d00360008c110052013401084cb18ae0034634829b00b6006c633840b00ea1334619401b803600d40104029898e0086000881f1451006e00091b2801b000414d911f0996000400d800d0146231c05a84ea80370004037829b118e0c445f3806506620efa006c00105360c446b48be680130ae430c4001816e0002003c4d302ad0006003800d000218f4290916f002a0024086866b257e085c1428754800f00340008007016e00ac13740079346000400d823d000d006e2aa810f003608fc010856f001a069c3bb8673062e0c644d686751349006e010823f001a268c2b780010c7a46e42d1823d09710036000852700e618e400687d520ee1862006c2b900e50026797801a800300242668009098a003400480c1001a000415c88c3025e006a006c0ab001301cc014800100120ae428f8209221a0252004c00111860ae4952800d005202dc86a801b0212022c3b78ec70ee21d1c0eb800903e20314057400d805200340004051a49a4a24793400d80de0ae44619137254a08c409f801b03e202ba000c00d0052000421c400d816e00a40108099001a01440c482091d3e1f742b4899e80a31334263804d0312022c3bb867304e60144173829b15ae082415c8f25012e06c2028c4c70312022c188828f009a052c10482b901123c940288bd881130a3c026818901161de439b87770ce61dc43a387170c7a09cc04480a5048216b40f040518ede3b1c3b887471e4a41fc5eb400d813202dc0c4808b0ede3b1c3b8874700a20c4410482b90019026621c80298986026401380b7004218f402680290996132405f80c707722ccc14d80c316c5031e04c80b7004e132c0108319145e28ac4ef8a0b01870ed497c87710e16027205fc24316a9029604587710e8e304c60b8c0f0d2a493c149822711862f12014c01b014a07bc04c84cb0c7602dc74f82b904121afc01440a5a46e026405b823e8133026405f84cb134502661a480bf099609cc7be876f1d8e1ddc339861d004e008431e8555014a0a6c1de88a1244a4a1c143829505120c740c183df01320d7437782f9058e0c92052c4cb017e0c6405240bf8996187401380bf0986013426480c3018e0a6c18c8676818f02fc01384cb0986013426480c30c3a031c18c918111ca009c26580bf0986013426480c30c3a031c8c082730632008431e85690b3a484417c820911c1031e0138273099602fc261804d0992030c30e80210c7a0ee42b4859d24220be401182091f2e270a061c2731efa1dc43a3863d140a030c18c83b9019a2d1a061cf7d0ee21d1c50380cd13e102fe0c484cb04e63df405b82b904120522052c0270aaa0084052926d138902961398f7d0eee19cc4d7866d1349018e81790d70b3a033a010c0bf00c6008452040638042034451a4021804245bc05f80b71075008605f8021016e2aba010c0630156022c3bb8673014a000412980bf0042035405b8aa880c700041298273047602fc01080b70186295c24283190c8a1ddc3bc8a83062219cc39b80630851030e05f80b7151d02fe01080bf018e07d4000825304e6030c247840d048e2a2c06080aa818f02fc30e8021009a134c06380010dd6094a063c04d09a616342cc848f0cf1030e05f8021090a3c84063852103ea030a063c0c7003607a401084851e421de439b87770ce602fc30e82730002094c064829b14fa03e418881e08193187401084851e421dbc76380bf0002094c26a82730eee19cc11d9225250e22841de84d7081e0d2c13181a0818f006c01084851e421ddc33980bf0632031c4018a47009a0ea4139800105364a2412940c7890a3c843bc87370ee21c8c38b814c817f008405f84851e421dc43b787790e2e1c8c7638737018e013426980df21ae45b44128e2320fa1e0c355817b07ce09c40648098818f1f5c26388b4817f1f5c0638987098e02fc02640c78fae02fc02684c503cd02fe010848f1e421de439b84f109a620948fe8411099a29d2010c1110042009c1f540218042) (ReplayFast.packedGroup 6 0x1e403d81450102007434c407b8466483c04383fb025a058203cc233060e0b041858087013e01e497281950e0d01a63ad87590e8e3b1c034407580360562036c89301d6048202ac03300b6015c044403380e605ea018c18525c900b66c88eb109463a9a00ac137005a0be400a402f9a6e0eb469d4019873a34a200ac13700b600c4264801502f2105c7318d1900b204c41ce8e5f08c6395200ac031099200b45cf801508aa14e43c88533200e006430a860d0152028c05987db24a200bc4428dab06cd00be96086da802b113401884c9026e00b400a4019805e020c05b4015802a0064027803322a60be4720887b0129006617d80188067016c02782f900aa1ad486e81210b560d8a00cc1c100da36cc6d88019074e00ca023c40901c100ee18c810c80670bec0e0806d1b5d00c601684cd08a6113c01885370c1a147c04940318062011c07191348063113c0e384530a6500b603f84cd018205ea013c0310a42006c013803b01de415410b802d03e500c600d9236805b00b4018852f006501ce18b8050806700cc11b85930b2a01961fd869880a3132c00d80cd00a2101c0974051803604bc00d8027019203bc26680cf019a4994269838315e900ee1cd84cb07fa01ac037403983660aba013c01b02da18cc0ee802705f100d600d816c804f006c0ad816c803745bc01a80110072006c1cd80ef004e13340d18011001a0e640028175000e06c2013c0ef007200d400d839b22de003400881b1004e0c44063807301b6102407084c90706061a00dc0ef006a132c0bc84cb007213348b7800d0022006c1da81170292030c03a805a8037132c01c803b099a45bc06884d1006a006c461913705723fec05d822f027a04fc17081a7015e0fcc0f88ea922a605d200dc00d00a2019405f801b2442055a032c3832022414c1e7405182f2046404c857100a100ee266803a807f105c0bc81a91d69001e1da8129000e2b0a01dc03b099600d420b8179007d014608c8117027226ac061403f85f2309c24f8e5e8077132c01a913702ce05940b1805b082e05e4613849f1b8a335c7568d3700ae00fa01cc03901de18cc0289228807303bc02891a505ea023401a80ef00a20194265801122de003401d80a301661f0412a807b000a3afc01c407b8baa444a01dc08d0076028412d403b81de0144046809b22de069401a8065099601ec20e89cd027a05e401d8e5a814300d4077916f034a132c008800d2192057418883b502961b340a6409b8996028411a833f04aa104c13c86110ccd023607784cb006a45bc0068011011a02d411a8339034a029a046c1f103de00d4077805100ca132c008916f001a023405181a50136147c0d680a785ea0c44091814d076a052c20584171cb5026e0f780ef00a20044002820d234a0bd40ce822d06220352046c1ef006a03bc0288065099645bc0068011011a001410691a500730bd40ce8039045a04e2046c4cb011a0ae48ba90ef0ba9023615882f5033a082c20b8179020d00e617a8039000a063c28c814f045a086c67380aa80cb019c04d80a721da3bcc1584051806a0644028837d09a2132c008916f001a13340d883b50312061c808872703061c3c3a74051a2de0cc404680650c6648fc056875300a2047c0ff4191806a45bc0c88331011a0194319923f015a40943a98c79023e453a0c8c191015202d405184ea832345bc00681b5076a03442658035032201ec20e81791d060e0c2668186832306d48b780d1099600d417e8190836b00440d8c3110245064620b83cc829f053c19387470eb606247838182829f166c0c4411f865e06441c08577061503b62458383089103861e78d47250d037626484cb1c2a05da068c3f90349025e027817a807739842518d848057005c20b401989920062013c3b90632132c0864019882e00ac00a80270032013c04a401980e6047c01d83110031009e013802b0ece454c1c4809701c2034465080dd0fc103462ac85f501a103861c4802b003e07540768d5e81a3147c18f8472812f0384015c1b5000a00ac0d8802f0ad60342015c1b5000a053c015856b082e025c0278072812f0054002856b012b025418d8114805706d4327831100560c4c04b41b5802e06c60a784168353158c2b58252829f053c00285630ad6009c12940098c7600220d3c4a109dd069625083c0809b13040264145828a01320cac3bb0099051e0a3804c8287050c026418b898601320afc4330099056e11e923682ab4c6c0c540bd908202f205dc1df0175054e3138f10825b3fcc12e405380a6203207cc7030369037e0178334816f00bc71a4051a54a1102008c011016e0012008c12d011200ac319802f07720044006859b0a32014407c86d5035e013426182e680a314ec017815a805700ac1dc8051016f05541cc4051800a04b405b85e50b460474006808900a20b9c26184c9009a04a406f4051800a159428c80b70b4606bc02880f90eb60a443ac41298a32188c19383b5084a1d245e8909b1dd1036e2b2809d8732001200ac02f00290176008800d244204b2008c011034a0ee2008c1550bca45bc0ac823d00ba03e405b80890022022e2f2800502be0652008c2330bca05548b7815900ba02dc000823d01f218940fa92b90a4e173400883b101161e1c329865509a20c7418586371bba457c2db408b8bca055404580b700ba))) (q (q (ReplayFast.packedGroup 6 0xf4c06e80ff01ea0bc477384810692003401b837d1f161c6c38a87170ce61c8439981550022159436a81e112e900de01380250a7214cc0f886150a464a943c4873906ae00f2006c001009a009c002803301fa0f4c06e85e505e2252449a85650706000400280fd004e037417889331dce191c2408f8b15ea1c5c674800c801f001401980fd01ba00dc00283170002009c178890d120e102c037926b00a6401c077804d06f20db41e48065001e243a01bc015082a0012019c005063200cc01b805700750136000802705e20054095403b80760144026898d000a03bc40785ad084a0e6438a871f00aa29ea028c0011dce120402884cb01de205c2128f1307321c5438f8a9900ab1b9401c4051800238544c9404d8076179400a84f10816013407781090fa60e644ca8417035234ea026c0050b5a109438d87150e3e1c3c3729183007207a429c915320aa0df41e78aa28077000401382f1000a262440484cb22de03bc1cc8a5b14b2297c2d68cc714b900de0008033006e00d40138ee705e2120400a916f01de1094789871b0e2a1c7c38b86730e421b94399803b025600460008ee70902254c4b9897d1b3a0ed425280108077000401383d3000a0c641788ee709020d242b28039126607844964039800a460c8da866e806f0004013800507a60c64178801502121e641cc82130f7a23842b28d10806b38540004033800238540028317006600d402b8a3c806b00cc01a8057128100d60198005062e01bc02b8a37070603b438d870f0e9e0ec493540338002001418b85e51dce009c32383d311a224342b8806f081a105c4838d3b07060214745402b86320012013c4ff00010016000801700023b9c24d82e70332001200ec0011dce120400a84491f1603bc04740058002351400082cd1dce0014231845b004e00745274027800200ac14d8ee7059a005c12980051b560054524802708be116c240859b0a321a0c2be875b07621c5c02680391f1500ae00082cd002e3b9c002846308b6126c31680530a42081c30c8a4f01d6048405880b3130a16cc2f0800e804f00046a28ee7000a118c22d80470056007633d822a800b00043168035004e007c6a2864b000a06dc0d9864d00a200cc01d83f31d9611fc00e803680a300040138005006a06cc0db801f1dce126c02880d9017201ba028c027002a014401c857116be0e0c5a8405180023b9c24d82e7000a066c24080350a021ccc38b802300ae00047738015090229247c580ee800b00043168027004600540028103002e00ac28f80e6808f005c000403b80023b9c24d8fe4806f005c01540278046015c0138037002a45dc01180391ffa322201cc015255100de01381690069009e000862d0c96008c0938027016a03a4019c00100663b9a013c00100463b9c0938357006a06cc0db82f110060054524849b05ce18b424080391d96295c01b82f70d3a1d441f8847f004e057c00e84d30f4a293a01bc19b057a03ba01ac02300ae00040118ee7093600d401b800b037e0bc400a81090c5a0bb4521807d1a3e202c67182cb08b244a46874037804600540848005020500a601482ec800b0004773849b000900d600a81090ffe000400a81091dce126c776877f00b100ce24d877e805b015c129402b83522de42b88a4e805300042b88017011d009e00082112252184c7254021872a3a6a00ec0010c261b5c2ad8e4b040a1d5c2e785de8037006c00e83ab074a3a0c2518d88803b0eac1d28e8880371b241d0802c802326042698972801b24e42698932800b00ac000c01500aa0044000807302ed000601d8035006600140398319005200340878151004e179400d80a50466000401082a3022a022c95c85cf065e00741858259026a05140f4902f0dba460a010c033004e003400d8073014a08cc0008035000a00a431285e504ae074400e81e9063a2c52006c03b0066009c03983190042054405281150222062c01b800d01b60e0c023404f89f21cd43c24027804e00d404b83b906320c5c028810c806b00d40ac403f832e069a01dc03b02da0244161403b80ea001416140318706120c7c540059a8a001402e8d450476014406f803b226e00fc972801502120634027803100b64b7c081805704a6102404c403f800a44dc0788180800b351419588c30476014489b82b9000a435400a81090c760314177818d25c900166a2804f0656230c117823d03ca05d40e98005031600fa02ec075118608c47fd82b903e2147c21d401b80ea013c00d80a500be043c02e9137026a0054010805b0022018c0f4803b179a16b202ec01b014a00a4312810f00ea013c02f800d002a0084034822700ba01ac32a831d00ce0c2a035c78b0ce601aa02ec2b309a610942bd8b2d0d5e0172034c01b02a201a43a3875b00d7006c0a8811501b610342f54069a49e0272031c01b00ea013c052800d057244dc4618135044e01a437086dd0e961c84031924f00f20012034c8c3044e0054010805b02ee121c16286070c12429497d406780ea230c027801b00ce051c01d884903e2148c034806b06d614ca035c03f00ee1564002406980ea230c027801b052e16141f1403b831607fc03a804f0022006c01d801100d60184034807982be08aa034c00d0b3a006c00285190c4601a40cf8319230e043a035c0110036068200ec233241e021c1fd830b00d6) (ReplayFast.packedGroup 6 0xc2402c800f170a00ac149800101ea0174028829b000e2df401381d30aca0bbc2cd8e4300623732003c035073201ba002c015006a0b9c001831d0002010426e8007011e01a4176800901f6121c89c82b92092001409a829b05261674021811b00f20732001c02d002a000401a82e70006001c17680fb090e0014149840d00c9000e00a8041006a0b9c00180110017103420b800a80070054020803505ce004c5b1802b001e121c149800300c9004e01a82e7002e004c00d832901dd006e01a81e28027188c00b801b0025005e00e8053002d006e01a80d705cd004e00a803505ce004c0d5804b003601141c1804e80270b9c27d87310e763b1c37b86590b32167414d801300c600e2009c35305264ae45274009802a00844654001806a01240098041023a005400482e70002012421b805b149200bc5278315090e06ac3118987028203ba02dc0150012012400082e700ce2d6c02f8487057a03bc02d4067805a002414d80410092074c0008437003a009c15c80578aca010c10c8e24800300540248013005a0024020800f003a2df401585650526047414d81d30b36350c721810900ce132c000800305cd0126009801d1ff60e6200bc48100a9004e02b8012801300d400a83110012105c000400980120124204801680cb06ac34790668083010400e402785ae009a006c027058e003200cc02303f20062031c015004e10140064019862e006202cc1350276050a00dc01b0089010602c802700c6019416d804108ae4172031c02708ba11bc23682d520b9010601382db04da4092010c23b1acd006e20580368013103420380408007102c5aa4001800600040858009004201aa004c027001a0004004800308b2453c84980e5210100060008009804e018c02a8027000601b40048071000601b422e801510a604240778165003500261bb837500120032038c4511ff901b6010810b00d500861d2802080d73a2c1ce8e7a800b00140b840019fb20002034c00500e1019e00281ea80cb05cc0004063800a20a202fc0050b5d01760028bd480b700144cf40599d4a000202ac6490001014e317800080a318b4000404d800a1eaa025c005051d01260028bbe808b001459a4041800a2f0201fc005128d00f60028944807700144a54039800a2cf201bc005168100be0028a44805700145a24025800a250a00fc005125500660028904802f00145ed40039a7600640018d150002005c01240038006089401d4003800a000c68283a51a4a012c1b5801f004e3f742a3802f08b21e54179400380060e946924003844200ec7ee80390aa201146878003039600ac01b403b850e17f41148d3c80730dac00a838a806f00140138fb704c100ae02082450d821aec0f64025800234ec015862b0a3e00942ab913d1a1e09e4017821d08c600143b6810307a50096002802b0a3e34ec00f82ad005e202c012845d042e3dfc231923101f100ae0028d3b10160e9469287c11db500a600282b4801700ac0118491000a00ac005801d005200cc011828f0356001c278864f1b8a44bc15c8309027a050c26981a71d5900ce002828f000e12041898abb05720c2495a8b47026a050c14d84d324ad00a6002802308ee00ac00e8023090e002c01984f10356419c399872300520ae41848135006d00a600281c119ea00a46e3400b800a009c005864f05ba064c0364037a1ae050a005c037006600ac27880270016040c0114037806600ac2788023007203bc278864f09a600fc01b4039800a44bc08140379a7204946b54033804600cc0158491021203d433f80ee8067015c5244031800a034c05e402b806a0b9a00ec00505e6009a003c0071379004e0028a34802300148e9400f800a1bca006c00505e5001e0028315051d00160008017000a0c6400680070196000470a8001002e004400786dd0dc61c74000802705e2001c49b801512ca0014077804d003a10944bf837d02fa19ba007c001004e0bc40038011126e25dc00a8965001e03bc026897f00261c5401840138c4e00340fb8425000a0adc37380390cde054c16980f70202146c28e817f0025004602b800c801f000400a80071dce0014240804717ee255c07e800f1e2603ba007c001000a001c01382f11726255c00a8bf701fa222c006871f0dca460c18b81e915e200941cc8b990a72083c024816e801b0004003801704a5001e000802705e2001400a800d000e004418b81551471001e007800d002a00d42f280ef009a00ac617801114ea2a2c5448007151d00ae0008ee7004e003c01a806f009a179432381048023015c019400f801e0054006802b13e1003e0068015000a00440078aa4802300040068015004e0bc44e88004801f003400a8a690002009c178804d0022055400a804d021200340028f81185641dc0074011801a005401a8157000a0c645018519002100ce006801501e600040138005002a00344a687b305e224bc1e9831712120e640aa80ef12c21b544b1400f80023b9c01382f10c8e14ec2b292c50225003600085e5004e0bc400280150066037407f80fd07a6003c026816b001a04cc46c87bd11c2102c2b282a48023166c0d7400d801e00cc00280fd01ea03bc006801106fa00da008c001004e0bc4496804d12a6189c00282b7084a3b9c240860b0a3205544aa400d8002003c0778425009a009c002803301fa)) (q (ReplayFast.packedGroup 2 0x16741cc8027004a074c02b40038032000600a8003000203f40144003803a005401a82e70082000c0d58037001600aa001c015000a01045b18b5f006a0b9c0288003063a10340198054800b00d41738487000a000c18e804105720c1c18480590056001c1199200800f0014001831d0572010401a82e7090e) (ReplayFast.packedGroup 0 0x11c0008023062200340018041000200fc026803b003e0f4c15c8061007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29170 : (runProg 6 (evenMask 217) (s29170,get4 s29170 0) p29170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h116 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s29170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4127 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u3 3),Z5014,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2023 71),(R Z5728 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4523 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5146 u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6894,Z2242,Z2242⟩,⟨Z3355,(R Z7801 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z460,(R (R Z4767 u76 76) u84 84),Z460,Z460⟩,⟨(R u93 Z1485 93),Z5275,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7084,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z4897 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1714 36),(R Z5414 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7340,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4184 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z5048,Z983,Z983⟩,⟨(R (R Z2082 u100 100) u102 102),Z5769,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),(R Z7630 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4631,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R Z5177 u84 84),Z1217,Z1217⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,⟨Z3428,(R Z7828 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4794 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1571,(R Z5314 u90 90),Z1571,Z1571⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7143 u116 116),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3733⟩,⟨⟨Z770,Z4922,Z770,Z770⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5472,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨Z2829,Z7419,Z2829,Z2829⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4262 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5072 u84 84),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z5820,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7725 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4704,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5203 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),Z7003,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩,⟨⟨Z632,(R Z4831 u76 76),Z632,Z632⟩,⟨(R u93 Z1595 93),(R Z5349 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2623,(R Z7170 u116 116),Z2623,Z2623⟩,Z3787⟩,⟨⟨(R Z807 u76 76),(R Z4945 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1921 u102 102),(R Z5605 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2856,(R Z7472 u116 116),Z2856,Z2856⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5099 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2223 107),Z5864,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7760 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5244,Z1376,Z1376⟩,⟨(R u107 Z2433 107),Z7046,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3568⟩,⟨⟨Z680,(R Z4863 u76 76),Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5380 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2671,(R Z7270 u116 116),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z4980 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z5644,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2876,(R Z7522 u28 28),Z2876,Z2876⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4132 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,Z5019,Z961,Z961⟩,⟨(R u36 Z2042 36),(R Z5736 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2947 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4543 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1189,(R Z5152 u84 84),Z1189,Z1189⟩,⟨(R u36 Z2256 36),Z6898,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3375,Z7809,Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4774 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5289,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2485,Z7096,Z2485,Z2485⟩,Z3671⟩,⟨⟨(R u71 Z739 71),(R Z4906 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1758 114),Z5433,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2758,Z7372,Z2758,Z2758⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4192 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z5052,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2093 57),Z5773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3045 121),(R (R Z7650 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5186 u84 84),Z1228,Z1228⟩,⟨(R (R Z2319 u46 46) u61 61),Z6960,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z7836,Z3445,Z3445⟩⟩,⟨⟨Z553,(R (R Z4798 u76 76) u90 90),Z553,Z553⟩,⟨(R Z1579 u29 29),(R Z5320 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2547 121),Z7153,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨Z776,Z4929,Z776,Z776⟩,⟨(R u36 (R u4 Z1836 4) 36),Z5487,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨Z2836,(R Z7442 u116 116),Z2836,Z2836⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4272 u90 90) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1093 30),(R (R Z5078 u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5832,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7739 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R Z5207 u90 90),Z1355,Z1355⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7018,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3506⟩,⟨⟨Z647,(R Z4836 u76 76),Z647,Z647⟩,⟨Z1606,(R (R Z5365 u90 90) u102 102),Z1606,Z1606⟩,⟨Z2652,Z7197,Z2652,Z2652⟩,Z3805⟩,⟨⟨Z811,(R Z4950 u90 90),Z811,Z811⟩,⟨Z1928,Z5614,Z1928,Z1928⟩,⟨Z2860,(R Z7484 u116 116),Z2860,Z2860⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4364,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5120 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2228 107),Z5871,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R (R Z7768 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4750 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5260 u102 102),Z1389,Z1389⟩,⟨Z2443,(R Z7051 u116 116),Z2443,Z2443⟩,Z3575⟩,⟨⟨(R u110 Z691 110),(R Z4867 u76 76),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1675 1),(R Z5393 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2675,Z7283,Z2675,Z2675⟩,Z3837⟩,⟨⟨Z864,Z4986,Z864,Z864⟩,⟨(R u7 Z1995 7),Z5650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,Z7547,Z2888,Z2888⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z5033,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2054,(R Z5748 u102 102),Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z7605,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4559,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z5167 u84 84),Z1197,Z1197⟩,⟨(R u36 Z2260 36),Z6905,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3386,(R Z7815 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z499,(R Z4782 u76 76),Z499,Z499⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5294,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u110 Z2493 110),(R Z7105 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3677⟩,⟨⟨(R u71 Z746 71),(R Z4913 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),(R Z5460 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7390 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4215,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),Z5056,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2119 121),Z5783,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R Z7691 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4659,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),(R Z5191 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u110 Z2325 110),Z6986,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3454,(R Z7846 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u4 Z561 4),(R Z4805 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u93 Z1583 93),(R Z5325 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u114 Z2596 114),Z7158,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3758⟩,⟨⟨Z783,Z4934,Z783,Z783⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨Z2848,(R Z7449 u28 28),Z2848,Z2848⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5084 u84 84) u90 90),Z1108,Z1108⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨Z3231,(R Z7744 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z364 71),(R Z4734 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z7024,Z2401,Z2401⟩,Z3524⟩,⟨⟨Z657,(R (R Z4852 u76 76) u102 102),Z657,Z657⟩,⟨(R u30 Z1620 30),(R (R Z5370 u90 90) u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2658,Z7204,Z2658,Z2658⟩,Z3822⟩,⟨⟨(R u1 Z825 1),Z4956,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1946 u46 46),Z5628,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2865,(R Z7491 u28 28),Z2865,Z2865⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z267,Z4443,Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5125 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2234 107),Z6886,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,Z7781,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R Z5265 u102 102),Z1427,Z1427⟩,⟨Z2454,Z7075,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u7 Z707 7),(R Z4882 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2685 36),Z7295,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3859⟩,⟨⟨(R u114 Z909 114),(R Z5002 u102 102),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2010 71),(R Z5710 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2903 u64 64),(R Z7564 u116 116),(R Z2903 u64 64),(R Z2903 u64 64)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z5039,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5752 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7616 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4584,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1205,(R Z5173 u84 84),Z1205,Z1205⟩,⟨(R u107 Z2271 107),Z6920,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3422,Z7824,Z3422,Z3422⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R (R Z4788 u76 76) u90 90) u102 102),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5306,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7132 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨Z754,(R Z4918 u84 84),Z754,Z754⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5466,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨Z2825,Z7412,Z2825,Z2825⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4243,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1072,(R Z5063 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2126 121),Z5787,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7698,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5197 u90 90) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2332,(R Z6995 u28 28),Z2332,Z2332⟩,⟨Z3472,(R Z7851 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z623 u29 29),(R Z4812 u76 76),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1590 93),(R Z5344 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7164,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,Z3763⟩,⟨⟨Z800,(R Z4939 u90 90),Z800,Z800⟩,⟨Z1897,Z5505,Z1897,Z1897⟩,⟨Z2852,Z7463,Z2852,Z2852⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4304 u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5091 u84 84) u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2217 107),Z5849,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7752 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4740 u76 76) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1370,Z5237,Z1370,Z1370⟩,⟨(R Z2423 u43 43),(R Z7029 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3547⟩,⟨⟨(R u30 Z666 30),(R (R Z4857 u76 76) u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1640,(R Z5375 u90 90),Z1640,Z1640⟩,⟨(R Z2662 u116 116),(R Z7253 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3826⟩,⟨⟨(R u65 Z845 65),Z4962,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z5634,Z1977,Z1977⟩,⟨Z2872,Z7500,Z2872,Z2872⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z285,Z4463,Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R Z5141 u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2238 107),Z6890,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3341,(R Z7796 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z452,(R (R Z4763 u76 76) u84 84),Z452,Z452⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5270,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7080 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z4887 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5409 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7314,Z2735,Z2735⟩,Z3863⟩,⟨⟨Z935,(R Z5008 u102 102),Z935,Z935⟩,⟨(R u71 Z2018 71),(R Z5715 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7586 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z954,Z5016,Z954,Z954⟩,⟨Z2030,(R Z5729 u102 102),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4524 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5147 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z6895,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩,⟨⟨Z462,(R (R Z4768 u76 76) u90 90),Z462,Z462⟩,⟨(R u93 Z1487 93),Z5276,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u110 Z2481 110),Z7086,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3658⟩,⟨⟨(R u7 Z725 7),(R Z4899 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R Z5415 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7347,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4187 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z5049,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z7631,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z5183 u84 84),Z1222,Z1222⟩,⟨Z2310,Z6940,Z2310,Z2310⟩,⟨Z3430,(R Z7830 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z547,(R (R Z4795 u76 76) u90 90),Z547,Z547⟩,⟨Z1572,(R (R Z5316 u90 90) u102 102),Z1572,Z1572⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7145,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3735⟩,⟨⟨Z771,Z4924,Z771,Z771⟩,⟨(R u36 (R u4 Z1833 4) 36),Z5481,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨Z2830,(R Z7421 u116 116),Z2830,Z2830⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4263 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1084 30),(R (R Z5073 u84 84) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5821,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7732 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4707,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u30 Z1305 30),(R Z5204 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7009,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3501⟩,⟨⟨(R u93 Z635 93),(R Z4833 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1597,(R Z5350 u90 90),Z1597,Z1597⟩,⟨Z2632,(R Z7172 u116 116),Z2632,Z2632⟩,Z3789⟩,⟨⟨Z808,(R Z4947 u90 90),Z808,Z808⟩,⟨(R Z1922 u102 102),(R Z5606 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2857,(R Z7477 u116 116),Z2857,Z2857⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4339,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5101 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2224 107),Z5866,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7761 u28 28) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4747 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z5245,Z1377,Z1377⟩,⟨(R u107 Z2434 107),Z7048,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3569⟩,⟨⟨(R u110 Z682 110),(R Z4864 u76 76),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5381 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u36 Z2672 36),Z7273,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3831⟩,⟨⟨(R u65 Z854 65),Z4981,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,(R Z7523 u28 28),Z2877,Z2877⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4138 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),Z5020,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,(R Z5737 u102 102),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7596 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4544 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,(R Z5153 u84 84),Z1191,Z1191⟩,⟨(R u36 Z2257 36),(R Z6899 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3382,(R Z7810 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4776 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5290,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2487,(R Z7097 u28 28),Z2487,Z2487⟩,Z3672⟩,⟨⟨(R u71 Z740 71),(R Z4908 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5435,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2761,(R Z7375 u116 116),Z2761,Z2761⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4195,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5053,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5779,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),Z7668,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4647,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5187 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R Z7838 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z555 4),(R Z4800 u76 76),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1580 93),(R Z5322 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2548 121),Z7154,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨Z777,Z4930,Z777,Z777⟩,⟨(R u36 (R u4 Z1837 4) 36),Z5490,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2839,(R Z7446 u28 28),Z2839,Z2839⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1099 u54 54),(R (R Z5080 u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2164,Z5833,Z2164,Z2164⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7741 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4724,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5211 u102 102),Z1358,Z1358⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7020 u116 116),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3517⟩,⟨⟨Z652,(R Z4837 u76 76),Z652,Z652⟩,⟨(R u30 Z1608 30),(R (R Z5366 u90 90) u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2655,Z7198,Z2655,Z2655⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z4951 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨Z2862,(R Z7486 u116 116),Z2862,Z2862⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4367,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5122 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2230 107),Z5872,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4751 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5261 u102 102),Z1390,Z1390⟩,⟨(R u107 Z2444 107),Z7062,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3579⟩,⟨⟨(R u110 Z693 110),(R Z4878 u76 76),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1689 65),(R Z5394 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u36 Z2676 36),Z7284,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3840⟩,⟨⟨Z866,Z4987,Z866,Z866⟩,⟨(R u7 Z1996 7),Z5651,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7550 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4162 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨Z2064,(R Z5749 u102 102),Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z7613,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4571,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R Z5169 u84 84),Z1200,Z1200⟩,⟨Z2261,Z6906,Z2261,Z2261⟩,⟨Z3388,Z7819,Z3388,Z3388⟩⟩,⟨⟨(R Z514 u3 3),(R Z4783 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5296,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u110 Z2495 110),Z7107,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3691⟩,⟨⟨(R u71 Z748 71),(R Z4914 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),(R Z5461 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7398,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1058 93),(R (R Z5057 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5784,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),(R Z5192 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u110 Z2326 110),(R Z6990 u116 116),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3469,Z7847,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z564 4),(R Z4806 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1586,(R Z5326 u90 90),Z1586,Z1586⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z7159,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,Z3759⟩,⟨⟨Z787,Z4935,Z787,Z787⟩,⟨Z1874,Z5501,Z1874,Z1874⟩,⟨Z2849,(R (R Z7451 u28 28) u116 116),Z2849,Z2849⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z157 4) 36),(R Z4295 u90 90),(R u36 (R u4 Z157 4) 36),(R u36 (R u4 Z157 4) 36)⟩,⟨Z1114,(R (R Z5085 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u110 Z2180 110),Z5845,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7746 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4735 u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),Z5218,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z7025 u116 116),Z2404,Z2404⟩,Z3528⟩,⟨⟨(R u30 Z660 30),(R (R Z4854 u76 76) u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5371 u90 90) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩,Z3823⟩,⟨⟨(R u1 Z827 1),Z4958,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5629,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2866,Z7496,Z2866,Z2866⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z268,Z4451,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5126 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2235 107),Z6887,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3335,(R Z7789 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z436,(R (R Z4758 u76 76) u84 84),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5266 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2459,Z7076,Z2459,Z2459⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R Z4884 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5399 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2686 36),Z7300,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3860⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5004 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z5712 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7566 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4175 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z5040,Z977,Z977⟩,⟨(R (R Z2079 u100 100) u102 102),Z5764,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3018,(R Z7625 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4587,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,(R Z5174 u84 84),Z1207,Z1207⟩,⟨(R u107 Z2274 107),Z6925,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3424,(R Z7825 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z531,(R (R Z4789 u76 76) u90 90),Z531,Z531⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5308,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2521 57),(R Z7133 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3712⟩,⟨⟨Z758,(R Z4919 u84 84),Z758,Z758⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5469,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨Z2826,(R Z7413 u28 28),Z2826,Z2826⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4248,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z5065 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z5788,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7713,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4671,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1276 121),(R Z5198 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,(R Z6996 u28 28),Z2334,Z2334⟩,⟨Z3489,(R Z7852 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4827 u76 76) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),(R Z5345 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2613,(R Z7165 u116 116),Z2613,Z2613⟩,Z3764⟩,⟨⟨Z804,(R (R Z4941 u90 90) u102 102),Z804,Z804⟩,⟨Z1914,Z5506,Z1914,Z1914⟩,⟨Z2853,(R Z7466 u116 116),Z2853,Z2853⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4307 u90 90),Z194,Z194⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5095 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u107 Z2219 107),Z5850,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3255,(R Z7754 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z387,(R Z4741 u76 76),Z387,Z387⟩,⟨Z1372,Z5239,Z1372,Z1372⟩,⟨(R Z2426 u43 43),(R Z7032 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3550⟩,⟨⟨(R u30 Z669 30),(R (R Z4858 u76 76) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1649,(R Z5377 u90 90),Z1649,Z1649⟩,⟨(R Z2663 u116 116),Z7265,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3827⟩,⟨⟨(R u65 Z847 65),Z4963,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z5635,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2873,(R Z7512 u28 28),Z2873,Z2873⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨Z287,Z4464,Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5143 u84 84) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2239 107),(R Z6891 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,Z7798,Z3351,Z3351⟩⟩,⟨⟨Z453,(R (R Z4764 u76 76) u84 84),Z453,Z453⟩,⟨(R (R Z1445 u76 76) u84 84),Z5272,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7081,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),(R Z4888 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5410 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,Z7326,Z2738,Z2738⟩,Z3864⟩,⟨⟨(R Z938 u3 3),(R Z5009 u102 102),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u71 Z2019 71),(R Z5716 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7588 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4130 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z5017,Z956,Z956⟩,⟨(R u36 Z2035 36),(R Z5730 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4535 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5149 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6896,Z2254,Z2254⟩,⟨Z3372,(R Z7806 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4771 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),Z5285,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u110 Z2482 110),Z7090,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z4904 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,(R Z5416 u90 90),Z1730,Z1730⟩,⟨(R Z2745 u61 61),(R Z7357 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4188 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5050,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),Z5771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z7632 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4639,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R Z5184 u84 84),Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),Z6946,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z7831,Z3441,Z3441⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4796 u76 76) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1574 u29 29),(R Z5317 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7147,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3737⟩,⟨⟨Z773,(R Z4926 u102 102),Z773,Z773⟩,⟨(R u36 (R u4 Z1834 4) 36),Z5484,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨Z2833,Z7427,Z2833,Z2833⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4264 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5075 u84 84) u90 90),Z1088,Z1088⟩,⟨(R Z2160 u58 58),Z5829,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7735 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4711,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5205 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7014 u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3503⟩,⟨⟨(R u93 Z641 93),(R Z4834 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1598,(R Z5351 u90 90),Z1598,Z1598⟩,⟨Z2635,(R Z7192 u28 28),Z2635,Z2635⟩,Z3801⟩,⟨⟨(R Z809 u76 76),(R Z4948 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1923,(R Z5607 u102 102),Z1923,Z1923⟩,⟨Z2858,Z7479,Z2858,Z2858⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4355,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5117 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2225 107),Z5868,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7764 u28 28) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4748 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z5246,Z1381,Z1381⟩,⟨(R u107 Z2438 107),Z7049,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3570⟩,⟨⟨(R u110 Z685 110),(R Z4865 u76 76),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u1 Z1672 1),(R Z5390 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2673,Z7274,Z2673,Z2673⟩,Z3833⟩,⟨⟨(R u65 Z856 65),Z4983,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z5647,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R Z7527 u28 28),Z2878,Z2878⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4146 u84 84) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z5031,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2047 36),(R Z5745 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),Z7598,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4548 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5154 u84 84),Z1193,Z1193⟩,⟨Z2258,Z6900,Z2258,Z2258⟩,⟨Z3384,Z7812,Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4777 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5291,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2489,Z7098,Z2489,Z2489⟩,Z3674⟩,⟨⟨(R u71 Z742 71),(R (R Z4910 u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z5441,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2764,Z7378,Z2764,Z2764⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u29 29),Z5054,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),Z5780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7671 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1230 u84 84),(R Z5188 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2321 u61 61),(R Z6969 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z7843,Z3447,Z3447⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4802 u76 76) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u93 Z1581 93),(R Z5323 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2550 121),Z7155,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨Z779,Z4932,Z779,Z779⟩,⟨(R u36 (R u4 Z1838 4) 36),Z5491,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨Z2840,(R Z7447 u28 28),Z2840,Z2840⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R (R Z5081 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u110 Z2173 110),Z5835,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7742 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4727,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1361,Z5212,Z1361,Z1361⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7022,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3519⟩,⟨⟨Z653,(R (R Z4849 u76 76) u102 102),Z653,Z653⟩,⟨(R u30 Z1609 30),(R (R Z5368 u90 90) u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2656,(R Z7200 u116 116),Z2656,Z2656⟩,Z3808⟩,⟨⟨(R u1 Z817 1),Z4953,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨Z2863,(R Z7488 u116 116),Z2863,Z2863⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z247,Z4431,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5123 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2232 107),Z6884,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3321,Z7777,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5263 u102 102),Z1391,Z1391⟩,⟨(R u107 Z2446 107),Z7067,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3609⟩,⟨⟨(R Z699 u94 94),(R Z4880 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5395 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2683 36),(R Z7285 u116 116),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3854⟩,⟨⟨(R Z887 u50 50),Z4989,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1997 7),Z5652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7559 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4163 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5037,Z971,Z971⟩,⟨Z2076,(R Z5750 u102 102),Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4575,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1201,(R Z5170 u84 84),Z1201,Z1201⟩,⟨(R u36 Z2262 36),Z6911,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3390,(R Z7821 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4784 u76 76) u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5297,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2498,Z7123,Z2498,Z2498⟩,Z3707⟩,⟨⟨(R u71 Z749 71),(R Z4916 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R Z5462 u102 102),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7404,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z35,Z4227,Z35,Z35⟩,⟨(R u93 Z1064 93),(R Z5060 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5785,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7693 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4666,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5193 u90 90),Z1235,Z1235⟩,⟨(R u110 Z2328 110),(R Z6992 u28 28),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3470,(R Z7848 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4808 u76 76),Z599,Z599⟩,⟨Z1588,(R (R Z5341 u90 90) u102 102),Z1588,Z1588⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z7161 u116 116),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,Z3760⟩,⟨⟨Z794,Z4936,Z794,Z794⟩,⟨Z1879,Z5502,Z1879,Z1879⟩,⟨Z2850,Z7454,Z2850,Z2850⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),(R Z4300 u90 90),(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5086 u84 84) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2186 u122 122),Z5846,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7749 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4736 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨Z2409,Z7026,Z2409,Z2409⟩,Z3545⟩,⟨⟨Z663,(R (R Z4855 u76 76) u102 102),Z663,Z663⟩,⟨Z1637,(R (R Z5372 u90 90) u102 102),Z1637,Z1637⟩,⟨(R Z2660 u116 116),Z7227,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5630,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2868,Z7498,Z2868,Z2868⟩,Z4056⟩⟩,⟨⟨⟨Z269,Z4455,Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5138 u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2236 107),Z6888,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3337,Z7790,Z3337,Z3337⟩⟩,⟨⟨Z440,(R (R Z4760 u76 76) u84 84),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5267 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,Z7077,Z2461,Z2461⟩,Z3618⟩,⟨⟨(R u7 Z713 7),(R Z4885 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5400 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z7301,Z2719,Z2719⟩,Z3861⟩,⟨⟨Z917,(R Z5005 u102 102),Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z5713 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2914,(R Z7568 u28 28),Z2914,Z2914⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4176 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z5041,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2080 u102 102),Z5765,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3019 57),Z7626,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4623,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R Z5175 u84 84),Z1210,Z1210⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,⟨Z3425,Z7826,Z3425,Z3425⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4791 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u57 Z2522 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3713⟩,⟨⟨Z762,(R Z4920 u84 84),Z762,Z762⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5470,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨Z2827,Z7416,Z2827,Z2827⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4251,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1077,(R Z5066 u84 84),Z1077,Z1077⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨Z3071,Z7714,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),Z4695,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5200 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z6997 u28 28),Z2336,Z2336⟩,Z3491⟩,⟨⟨(R u93 Z628 93),(R Z4828 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1592 93),(R Z5347 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2619,Z7166,Z2619,Z2619⟩,Z3784⟩,⟨⟨(R Z805 u76 76),(R Z4942 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1919 u102 102),Z5507,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2854,Z7469,Z2854,Z2854⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5097 u84 84),Z1129,Z1129⟩,⟨(R u107 Z2220 107),Z5851,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3257,(R (R Z7757 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R Z4743 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5240,Z1373,Z1373⟩,⟨(R u107 Z2428 107),(R Z7036 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3563⟩,⟨⟨(R Z674 u46 46),(R Z4860 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5378 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z7267,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3828⟩,⟨⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2874,(R Z7520 u116 116),Z2874,Z2874⟩,Z4070⟩⟩,⟨⟨⟨Z290,Z4467,Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R Z5144 u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2240 107),Z6892,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,Z7799,Z3352,Z3352⟩⟩,⟨⟨Z456,(R (R Z4765 u76 76) u84 84),Z456,Z456⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5273,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7082,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R Z4894 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),Z7337,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩,⟨⟨(R Z940 u3 3),(R Z5010 u102 102),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u71 Z2021 71),(R Z5725 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7589 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4131 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5018,Z958,Z958⟩,⟨(R u36 Z2041 36),(R Z5731 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4539 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,(R Z5150 u84 84),Z1182,Z1182⟩,⟨Z2255,Z6897,Z2255,Z2255⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4773 u76 76) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5288,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u110 Z2484 110),(R Z7093 u116 116),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3670⟩,⟨⟨(R u71 Z736 71),(R (R Z4905 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1746 114),(R Z5417 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2757,Z7370,Z2757,Z2757⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4191 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z5772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),Z7636,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4643,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5185 u84 84),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6957 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,(R Z7835 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4797 u76 76) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1578,(R Z5319 u90 90),Z1578,Z1578⟩,⟨(R u121 Z2544 121),(R Z7150 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3738⟩,⟨⟨Z774,Z4927,Z774,Z774⟩,⟨(R u36 Z1835 36),Z5485,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2834,Z7437,Z2834,Z2834⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4271 u90 90) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1090 30),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5830,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3107,(R Z7737 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z342 7),Z4716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z5206 u90 90),Z1341,Z1341⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7017,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3505⟩,⟨⟨(R u93 Z644 93),(R Z4835 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1604,(R (R Z5363 u90 90) u102 102),Z1604,Z1604⟩,⟨Z2651,Z7195,Z2651,Z2651⟩,Z3803⟩,⟨⟨(R Z810 u76 76),(R Z4949 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨Z2859,(R Z7481 u116 116),Z2859,Z2859⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4359,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5119 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),Z5869,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3263 u125 125),(R (R Z7766 u28 28) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4749 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z5258 u102 102),Z1386,Z1386⟩,⟨(R u107 Z2439 107),Z7050,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3572⟩,⟨⟨(R u110 Z687 110),(R Z4866 u76 76),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1674 1),(R Z5392 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u36 Z2674 36),(R Z7276 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3835⟩,⟨⟨Z859,Z4984,Z859,Z859⟩,⟨(R u7 Z1993 7),Z5648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,(R (R Z7529 u28 28) u116 116),Z2885,Z2885⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4148 u84 84) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z5032,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2050,(R Z5746 u102 102),Z2050,Z2050⟩,⟨(R u121 Z2956 121),(R Z7603 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4551 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R Z5156 u84 84),Z1195,Z1195⟩,⟨(R u36 Z2259 36),Z6903,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3385,(R Z7813 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4779 u76 76),Z493,Z493⟩,⟨(R (R u93 Z1499 93) u125 125),Z5293,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u110 Z2491 110),Z7102,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3675⟩,⟨⟨(R u71 Z745 71),(R Z4911 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),Z5442,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7381 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4211 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1051 93),Z5055,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),Z5782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7676 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4655,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1231 u84 84),(R Z5189 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u110 Z2323 110),Z6976,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3449,(R Z7844 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z559,(R Z4803 u76 76),Z559,Z559⟩,⟨(R u93 Z1582 93),(R Z5324 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2551 121),(R Z7156 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3757⟩,⟨⟨Z780,Z4933,Z780,Z780⟩,⟨(R u36 Z1839 36),Z5492,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2847,(R Z7448 u28 28),Z2847,Z2847⟩,(R (R Z4007 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5083 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u110 Z2175 110),Z5836,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3211,(R Z7743 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4733 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7023,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3521⟩,⟨⟨Z654,(R (R Z4851 u76 76) u102 102),Z654,Z654⟩,⟨Z1614,(R (R Z5369 u90 90) u102 102),Z1614,Z1614⟩,⟨Z2657,Z7203,Z2657,Z2657⟩,Z3818⟩,⟨⟨(R u1 Z823 1),(R Z4955 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5625,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2864,Z7490,Z2864,Z2864⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨Z263,Z4439,Z263,Z263⟩,⟨(R u7 Z1148 7),(R Z5124 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),Z6885,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,(R Z7780 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4755 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5264 u102 102),Z1393,Z1393⟩,⟨Z2451,(R Z7072 u28 28),Z2451,Z2451⟩,Z3610⟩,⟨⟨Z705,(R Z4881 u76 76),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5396 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2684,Z7286,Z2684,Z2684⟩,Z3858⟩,⟨⟨(R u114 Z897 114),Z4990,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2007 71),(R Z5709 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7562 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5038,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5751 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4583,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5171 u84 84),Z1203,Z1203⟩,⟨(R u107 Z2269 107),Z6919,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4786 u76 76) u90 90),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5305,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,(R Z7126 u116 116),Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R Z4917 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1823 36),(R Z5463 u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2771 u125 125),(R Z7409 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4239,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u93 Z1067 93),(R (R Z5062 u84 84) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5786,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7695 u28 28) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4667,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R Z5195 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2330 110),(R Z6993 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3471,(R Z7849 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z620 u29 29),(R Z4810 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1589,(R Z5342 u90 90),Z1589,Z1589⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7163,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3762⟩,⟨⟨Z798,(R Z4937 u90 90),Z798,Z798⟩,⟨Z1885,Z5503,Z1885,Z1885⟩,⟨Z2851,Z7461,Z2851,Z2851⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R Z4303 u90 90),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5087 u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2216 107),Z5848,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7750 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4738 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z5236 u102 102),Z1369,Z1369⟩,⟨Z2411,Z7027,Z2411,Z2411⟩,Z3546⟩,⟨⟨(R u30 Z664 30),(R (R Z4856 u76 76) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1638,(R Z5374 u90 90),Z1638,Z1638⟩,⟨(R Z2661 u116 116),(R Z7252 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩,⟨⟨(R u65 Z843 65),Z4961,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5633,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2869,(R Z7499 u116 116),Z2869,Z2869⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z270,Z4459,Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5140 u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2237 107),Z6889,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,(R Z7792 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z450,(R (R Z4761 u76 76) u84 84),Z450,Z450⟩,⟨(R (R Z1443 u76 76) u90 90),Z5269,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2463,Z7078,Z2463,Z2463⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R Z4886 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5401 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z7305 u116 116),Z2731,Z2731⟩,Z3862⟩,⟨⟨Z926,(R Z5007 u102 102),Z926,Z926⟩,⟨(R u71 Z2016 71),(R Z5714 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7578 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4180 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z5047,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2081 u100 100),Z5766,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7628 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4624,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R Z5176 u84 84),Z1212,Z1212⟩,⟨(R (R Z2294 u76 76) u100 100),Z6931,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3427,Z7827,Z3427,Z3427⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4792 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1560,Z5312,Z1560,Z1560⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7140,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3715⟩,⟨⟨Z765,(R Z4921 u90 90),Z765,Z765⟩,⟨(R u36 Z1830 36),Z5471,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2828,Z7418,Z2828,Z2828⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4255 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨Z2145,Z5819,Z2145,Z2145⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7716 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5201 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2339,(R (R Z6999 u28 28) u116 116),Z2339,Z2339⟩,Z3498⟩,⟨⟨(R u93 Z631 93),(R Z4830 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1594 93),(R Z5348 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2620,(R Z7168 u116 116),Z2620,Z2620⟩,Z3786⟩,⟨⟨(R Z806 u76 76),(R Z4944 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1920 u102 102),(R Z5601 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,Z7470,Z2855,Z2855⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5098 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2222 107),Z5852,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7759 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4744 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨(R u107 Z2432 107),(R Z7043 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3564⟩,⟨⟨Z679,(R Z4861 u76 76),Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5379 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2665,Z7268,Z2665,Z2665⟩,Z3829⟩,⟨⟨(R u65 Z851 65),Z4965,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z5637,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2875,Z7521,Z2875,Z2875⟩,Z4071⟩⟩,⟨⟨⟨Z294,(R Z4515 u102 102),Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5145 u84 84) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2241 107),Z6893,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7800,Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z4766 u76 76) u84 84),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5274,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2479 u64 64),Z7083,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z4895 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1713 36),(R Z5413 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7338,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R Z942 u3 3),(R Z5011 u102 102),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2022 71),(R Z5727 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7590 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29170 ok29170)
