import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40118 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 10773348927599370608674) (lf 1008889885857628184) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436416069) (lf 8486511180285328752694) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 1130507969470382092) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 164929764360204) (lf 8855247897879028072492) (lf 164929764360204) (lf 164929764360204)) (node (lf 1827023) (lf 1117021358502264890) (lf 1827023) (lf 1827023)) (node (lf 110620845065368920025317422) (lf 1130496975964553252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925139) (lf 1008906381418037302) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 9150666019036560490540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 9150566955237920948296) (lf 14967038103) (lf 14967038103)) (node (lf 16577650871) (lf 7674584199774221926408) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1035947767908483083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 8486511179185817124916) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 8486511200076538052698) (lf 6510338139) (lf 6510338139)) (node (lf 3490065) (lf 828755801064947750) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 7896107267041817853976) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 981890277923356730) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846502) (lf 1103466581167652886) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 864774700667502616) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 1116987273641410604) (lf 1433767) (lf 1433767)) (node (lf 15101206729) (lf 1053947873035190336) (lf 15101206729) (lf 15101206729)) (node (lf 202317723713616) (lf 1130525563401519142) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279781031942) (lf 125351036928007) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 981883680853540916) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 981902372551442516) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056381) (lf 8191291192222633558024) (lf 2056381) (lf 2056381))) (node (node (lf 103364428988556) (lf 1117018059967332363) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953575585) (lf 100061195747382) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 8781559999676346351658) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 8265105198911463276568) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 119852807913530) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 1130525562327777302) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187981) (lf 94561892663307) (lf 1187981) (lf 1187981)) (node (lf 1417361) (lf 8633977040986658373676) (lf 1417361) (lf 1417361)) (node (lf 5839151123) (lf 8486511185782886891584) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 138002669437008) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346057) (lf 1035933474257109003) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297241) (lf 9150449850652492824628) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 1080987063388209236) (lf 136903762043033) (lf 136903762043033)) (node (lf 17248952545) (lf 828753600967917590) (lf 17248952545) (lf 17248952545))) (node (node (lf 53330676293657) (lf 8043555118842196099096) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 8633941017687197483062) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 9150666053121420951658) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 1071975470918910040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 8486529178191163850776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129755929673868) (lf 1053962166686400570) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726061) (lf 1130494776672829472) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 1026919677798285323) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 8855419034664868462636) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 1008916274136907848) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023543) (lf 1130522267282505802) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 119856096297044) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414164371814629402) (lf 1080962874132299828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 9150566962934502342742) (lf 6107586587) (lf 6107586587)) (node (lf 3178761) (lf 1071957876719599642) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 8855247886883911794712) (lf 2885984291) (lf 2885984291)) (node (lf 13893181635) (lf 1035927976699134006) (lf 13893181635) (lf 13893181635)) (node (lf 106993846205060452603936802) (lf 1130507969201946632) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 1080947480969297944) (lf 11611185315) (lf 11611185315)) (node (lf 4899512329) (lf 8486529194683838267446) (lf 4899512329) (lf 4899512329)) (node (lf 9003074083391570215076) (lf 1130534357749841932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915460059301) (lf 7379517379178834346028) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771784) (lf 8043681241621995257920) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192058063) (lf 1130514568150859812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147925125) (lf 1053942377691824182) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 819754093865517108) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8855446071655795523656) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805797005) (lf 1117012562409111563) (lf 10805797005) (lf 10805797005)) (node (lf 12886466742) (lf 8486529193584326639668) (lf 12886466742) (lf 12886466742)) (node (lf 6376054863) (lf 8486529214475047567450) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 936849888703545382) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 8486403077401597247512) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1053947873035026490) (lf 1663051) (lf 1663051)) (node (lf 8121098343) (lf 1103472078725873686) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 83572212531224) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8265006130714777223212) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 8265105220901695832128) (lf 15101206673) (lf 15101206673)) (node (lf 16175177937) (lf 1130507971483648042) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782145171) (lf 128652189450298) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1053941275965210676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 1053959967663112276) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007277) (lf 7453340366678639755276) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1080990361923141643) (lf 4228128799) (lf 4228128799)) (node (lf 17248559265) (lf 1026920777309962294) (lf 17248559265) (lf 17248559265)) (node (lf 53332690018385) (lf 8855491120846208843872) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 1071961177267748926) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 1515687) (lf 8855401009271242670104) (lf 1515687) (lf 1515687)) (node (lf 15906513099) (lf 128649974677562) (lf 15906513099) (lf 15906513099)) (node (lf 131407546245347) (lf 1130494776270176282) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1319057) (lf 1026915279751708683) (lf 1319057) (lf 1319057)) (node (lf 16174653585) (lf 981879282807242796) (lf 16174653585) (lf 16174653585)) (node (lf 14430134419) (lf 8486529200181396406336) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 138003608961118) (lf 2023635) (lf 2023635))) (node (node (lf 48930482233353) (lf 109956800512007) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 8265042163909842763828) (lf 12416622745) (lf 12416622745)) (node (lf 136903761928345) (lf 1080989262411497556) (lf 136903761928345) (lf 136903761928345)) (node (lf 3162371) (lf 972878684648833046) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919787536) (lf 9150359763266782461976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868501719538221060) (lf 7896107283534492270646) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1013431976446263456) (lf 1130485978969063432) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309867) (lf 7969903271426765963326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 129204227498147) (lf 8634112137980363456536) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 1035951066443415610) (lf 6376005711) (lf 6376005711)) (node (lf 1941733) (lf 138001058627616) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 819754100241744018) (lf 8634085127377715462188) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215151126) (lf 1080973869248577608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 1103512764549021776) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394313) (lf 125353654517844) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559221) (lf 8412679166894570913844) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 8855446079352376918102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7010528447911373914144) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 7379517368183718068248) (lf 11208532131) (lf 11208532131)) (node (lf 15503843529) (lf 8265105215404137693238) (lf 15503843529) (lf 15503843529)) (node (lf 15369789603) (lf 1103496267042521096) (lf 15369789603) (lf 15369789603)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 7896071238244798824472) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286921) (lf 8855473083357955145782) (lf 5973286921) (lf 5973286921)) (node (lf 6913024039) (lf 1130491477332590612) (lf 6913024039) (lf 6913024039))) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 8633895976193365557292) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8633977051981774651456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1080995317913796814) (lf 1130496976098770982) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 30238650343447) (lf 105557411708939) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 8412535051706494795828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 8855464086054305038408) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284664) (lf 1071957875511640072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684845197) (lf 1026943869671735392) (lf 12684845197) (lf 12684845197)) (node (lf 1581121) (lf 8634112153373526245428) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 8855473103149164445786) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 855785095679164458) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 963853888913047576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 963880277192015930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584129097) (lf 1130496975025029142) (lf 7584129097) (lf 7584129097))) (node (node (lf 2214731789) (lf 1035911484024225803) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8855301941074556616748) (lf 16040583343) (lf 16040583343)) (node (lf 132505178546321) (lf 8855401031261475225664) (lf 132505178546321) (lf 132505178546321)) (node (lf 974899) (lf 1130525563669954602) (lf 974899) (lf 974899))) (node (node (lf 117659959230615) (lf 136348770959418) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416639157) (lf 864790090139303988) (lf 12416639157) (lf 12416639157)) (node (lf 103971162662587912732344344) (lf 1026940568519524436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7449862207) (lf 855785094202769428) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375596059) (lf 1117021358502264843) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1116992771199549494) (lf 5570650179) (lf 5570650179)) (node (lf 6510223393) (lf 8855473108646722584676) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 1071964475802632260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 8486484142194890063896) (lf 12416491657) (lf 12416491657)) (node (lf 15906463885) (lf 1008923970718318650) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234498250) (lf 1130507970409906202) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1543675923) (lf 819754091852234763) (lf 1543675923) (lf 1543675923)) (node (lf 16174817425) (lf 1053936877918912556) (lf 16174817425) (lf 16174817425)) (node (lf 5704933445) (lf 8634112159970596012096) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 1130517868430622782) (lf 2056371) (lf 2056371))) (node (node (lf 101715094462613) (lf 981894679258415176) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 8855337974269622157364) (lf 16711688377) (lf 16711688377)) (node (lf 1117012018962432152) (lf 1117019159478976596) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260675) (lf 8781505945485701529622) (lf 3260675) (lf 3260675))) (node (node (lf 12953329809) (lf 7379508360984463310872) (lf 12953329809) (lf 12953329809)) (node (lf 13490495683) (lf 8486403093894271664182) (lf 13490495683) (lf 13490495683)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8191327250706466537534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900803498022609028) (lf 3359091) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053937981860438154) (lf 9150638986443679940632) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449862223) (lf 1035953265466703930) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 1130514567882424352) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29138736029715) (lf 100059450884107) (lf 29138736029715) (lf 29138736029715)) (node (lf 1387137825643986964) (lf 8634103141776224976940) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384979) (lf 8412679177889687191624) (lf 14564384979) (lf 14564384979)) (node (lf 7986798679) (lf 1130534363252768862) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 136347495596043) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548469) (lf 9150548929844295155764) (lf 1548469) (lf 1548469)) (node (lf 1126021967331803290) (lf 8855464093750886432854) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260685) (lf 7674701306558673305632) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 8486322012608304431128) (lf 11476983971) (lf 11476983971)) (node (lf 15503909071) (lf 9150548930943806783542) (lf 15503909071) (lf 15503909071)) (node (lf 15772442819) (lf 1130525561388253192) (lf 15772442819) (lf 15772442819)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 8633941001194523066392) (lf 12148056197) (lf 12148056197)) (node (lf 14564335817) (lf 9150666024534118629430) (lf 14564335817) (lf 14564335817)) (node (lf 15504007335) (lf 1130507970007253012) (lf 15504007335) (lf 15504007335))) (node (node (lf 1417357) (lf 3539327) (lf 1417357) (lf 1417357)) (node (lf 4228243495) (lf 94563637608492) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 981890277923520576) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317645164718) (lf 1130514568285077542) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84022336846697872777953286) (lf 9328820282) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 9150404814656219037748) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 9150620998433449492552) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 7969876220142187741192) (lf 2056427) (lf 2056427))) (node (node (lf 12684796045) (lf 1117015862219309152) (lf 12684796045) (lf 12684796045)) (node (lf 175926223028256) (lf 9150639001836842729524) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269373654) (lf 9150666044325327929434) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490073) (lf 7231979454286396899370) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 1053925882802634776) (lf 15503581351) (lf 15503581351)) (node (lf 15772278987) (lf 1035937872303685690) (lf 15772278987) (lf 15772278987)) (node (lf 1621361844068057160) (lf 1130514567211335702) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 5436088337) (lf 1080947482781679640) (lf 5436088337) (lf 5436088337)) (node (lf 1581231) (lf 8043681230626878980140) (lf 1581231) (lf 1581231)) (node (lf 6107603027) (lf 8486484164185122619456) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 134703329247300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 963875882702389312) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 8412580087702768582708) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904298930391) (lf 1117012562409111636) (lf 136904298930391) (lf 136904298930391)) (node (lf 210014103650366) (lf 1071957876316946452) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1318945) (lf 774702702684110872) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 8043645207327418089526) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 9150666049822886068324) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 972891881070067792) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 8412724187497681911832) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906414733) (lf 1117010363385823290) (lf 15906414733) (lf 15906414733)) (node (lf 9224444022773874507946) (lf 1130534358689366042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5570256915) (lf 98961684070411) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 9150548925446248644652) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 9150639008433912496192) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 1130534361105285182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307817394327) (lf 1035937872303685643) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576115755) (lf 1008905279020630068) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087635) (lf 8265123247394833252438) (lf 6376087635) (lf 6376087635)) (node (lf 3482023) (lf 882806692369694746) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454617) (lf 8264952076524132401176) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495621) (lf 963870381587464246) (lf 13490495621) (lf 13490495621)) (node (lf 7181492323) (lf 1103475376321282056) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7969930296323065118788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8043591158634331406380) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1053968763756265530) (lf 16040730831) (lf 16040730831)) (node (lf 7449960527) (lf 1130522264463933472) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836929063844724740) (lf 100061195714571) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 8855473077860397006892) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384919) (lf 9150548940839411433544) (lf 14564384919) (lf 14564384919)) (node (lf 16712130775) (lf 828747002958528520) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 8634058110177997701172) (lf 4362592315) (lf 4362592315)) (node (lf 745557) (lf 8855491115348650704982) (lf 745557) (lf 745557)) (node (lf 3211535) (lf 936849888569327652) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 900803493190123544) (lf 1351717) (lf 1351717)) (node (lf 126458200178888) (lf 8634058111277509328950) (lf 126458200178888) (lf 126458200178888)) (node (lf 6778806309) (lf 1130488178260787212) (lf 6778806309) (lf 6778806309)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1026904284635545624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 8634085132875273601078) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820260036) (lf 1130514566540247052) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 11611234469) (lf 9150395803058917769260) (lf 11611234469) (lf 11611234469)) (node (lf 1958095) (lf 1117024657037197370) (lf 1958095) (lf 1958095)) (node (lf 132507192090855) (lf 134702523777060) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268876933) (lf 1026920777309929479) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 819754092120686644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 8412724213885960978504) (lf 16577650839) (lf 16577650839)) (node (lf 1117028512710705334) (lf 828753600028393480) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14698111123) (lf 1035947770391609434) (lf 14698111123) (lf 14698111123)) (node (lf 96111964126363120197550110) (lf 8634085131775761973300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 8634085152666482901082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 8043681219631762702360) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 1008911876090232890) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584145509) (lf 1130488178931875862) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695889) (lf 900803493189844999) (lf 1695889) (lf 1695889)) (node (lf 1564847) (lf 7379562415175108132908) (lf 1564847) (lf 1564847)) (node (lf 16174948553) (lf 1080969471202066496) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 1103512761730449446) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615582834835) (lf 125351036928011) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 1008905279020417076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 1008923970718318676) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105589) (lf 828753600296828940) (lf 2105589) (lf 2105589))) (node (node (lf 103364831641740) (lf 1117018061242564708) (lf 103364831641740) (lf 103364831641740)) (node (lf 17248559295) (lf 963870381587251254) (lf 17248559295) (lf 17248559295)) (node (lf 6510338137) (lf 8634112177562782056544) (lf 6510338137) (lf 6510338137)) (node (lf 3326235) (lf 936853188446388286) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 8412679151501408124952) (lf 1368229) (lf 1368229)) (node (lf 129207314768067) (lf 123151745450042) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 1130534358420930582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 94567328596012) (lf 10805715081) (lf 10805715081)) (node (lf 1974445) (lf 8855337969871575646252) (lf 1974445) (lf 1974445)) (node (lf 102157552558725185994768402) (lf 8634085138372831739968) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007219) (lf 134704671424600) (lf 2007219) (lf 2007219))) (node (node (lf 18143619751945) (lf 1080969473014235200) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 900818887158333492) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 1117015860944044116) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248952513) (lf 7010528442413815775254) (lf 17248952513) (lf 17248952513))) (node (node (lf 10625612834976808763408) (lf 8412490000317058220056) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 8855301946572114755638) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441441) (lf 1130480481410842632) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162411) (lf 1071978769453793374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 8634103130781108699160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332327052) (lf 1080983764853276730) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177957) (lf 1103475377931894816) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 1035926877187244043) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9150566939844758159404) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1026930672914825288) (lf 48934106587159) (lf 48934106587159)) (node (lf 991351) (lf 1130525565817438282) (lf 991351) (lf 991351))) (node (node (lf 119307817394325) (lf 123154631229524) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814563866) (lf 1116991671688134708) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6107521051) (lf 8412724221582542372950) (lf 6107521051) (lf 6107521051)) (node (lf 3211529) (lf 8781505947684724785178) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 9150395792063801491480) (lf 2886000675) (lf 2886000675)) (node (lf 14430052547) (lf 1053942375477051446) (lf 14430052547) (lf 14430052547)) (node (lf 15504023779) (lf 1103489669972656136) (lf 15504023779) (lf 15504023779)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 1116976278525132824) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 8634103147273783115830) (lf 5973352521) (lf 5973352521)) (node (lf 1099008066820014244) (lf 1103464382010146836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611185293) (lf 819749695819005996) (lf 11611185293) (lf 11611185293)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507192058031) (lf 1130525563267301412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810731505810817156) (lf 1080963975456096310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 7896026217641687826484) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 9150593976835685220424) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775325369) (lf 936849886690279432) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684894363) (lf 1117012563684425818) (lf 12684894363) (lf 12684894363)) (node (lf 12886466734) (lf 8634103146174271488052) (lf 12886466734) (lf 12886466734)) (node (lf 6376054815) (lf 8855464095949909688410) (lf 6376054815) (lf 6376054815)) (node (lf 3326229) (lf 972878685722574886) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 8633977029991542095896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1080969471201902650) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584145481) (lf 1103473178237517846) (lf 7584145481) (lf 7584145481))) (node (node (lf 113261375783050) (lf 981868290979348504) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040452267) (lf 8412580083304722071596) (lf 16040452267) (lf 16040452267)) (node (lf 16174948497) (lf 8412679173491640680512) (lf 16174948497) (lf 16174948497)) (node (lf 17248952529) (lf 1130514568553513002) (lf 17248952529) (lf 17248952529))) (node (node (lf 100065759912082) (lf 131948912001035) (lf 100065759912082) (lf 100065759912082)) (node (lf 9076653869361651826838) (lf 1080962874132086836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1080981565829988436) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007229) (lf 828744804740546580) (lf 2007229) (lf 2007229))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 1035927976698921014) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018337) (lf 9150639026026098540640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 909834889216999492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 9150548914451132366872) (lf 1368201) (lf 1368201)) (node (lf 14027415693) (lf 131948912214074) (lf 14027415693) (lf 14027415693)) (node (lf 130307900137643) (lf 1130496975293464602) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027071633) (lf 1035922479140667403) (lf 14027071633) (lf 14027071633)) (node (lf 1581201) (lf 1008900880974118956) (lf 1581201) (lf 1581201)) (node (lf 14698569923) (lf 8634103152771341254720) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 134706147819630) (lf 2023603) (lf 2023603))) (node (node (lf 10330573011789929414664) (lf 109956800512011) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622837) (lf 8412616116499787612212) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 1117018059967332436) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075))) (node (node (lf 10805780625) (lf 6715425574329711493144) (lf 10805780625) (lf 10805780625)) (node (lf 11953940559313576148996) (lf 8043681236124437119030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564909216) (lf 1130488177992351752) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375405) (lf 8781560010671462629438) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 129204361715875) (lf 8855473066865280729112) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449747535) (lf 1053965465221333050) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 1103486373048336416) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1116991671687872523) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1117002666804412488) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974951) (lf 1130534362313244752) (lf 974951) (lf 974951))) (node (node (lf 119309428072601) (lf 126450682986507) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953559213) (lf 8486466143189543338036) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 9150593984532266614870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 936849888300892192) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 7896026202248525037592) (lf 11476967587) (lf 11476967587)) (node (lf 15503909065) (lf 8412679167994082541622) (lf 15503909065) (lf 15503909065)) (node (lf 15772475619) (lf 1130517864806744072) (lf 15772475619) (lf 15772475619)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 8043645190834743672856) (lf 12148121765) (lf 12148121765)) (node (lf 14027399365) (lf 9150620988537844842550) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 1130496974890811412) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 8855256905078282829868) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078722576) (lf 8855337980866691924032) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1080995317913796782) (lf 134702523793446) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447000599) (lf 105562444922938) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 8486322028001467220020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 9150611991234194735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 7969849198544423469064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805747853) (lf 1035951066443415563) (lf 10805747853) (lf 10805747853)) (node (lf 21475369022) (lf 8855473082258443518004) (lf 21475369022) (lf 21475369022)) (node (lf 123710025162959) (lf 9150621008329054142554) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277079) (lf 972878685991010346) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 1008889885857841176) (lf 12282290339) (lf 12282290339)) (node (lf 12175328519692063694858) (lf 981894675969933370) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121000009) (lf 134702523662358) (lf 8121000009) (lf 8121000009))) (node (node (lf 5435957261) (lf 1035911486507892760) (lf 5435957261) (lf 5435957261)) (node (lf 1433773) (lf 9150449846254446313516) (lf 1433773) (lf 1433773)) (node (lf 8855446076609906933904) (lf 9150548936441364922432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 117659959222418) (lf 900825487919087680) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107974297) (lf 7896071253637961613364) (lf 101717107974297) (lf 101717107974297)) (node (lf 103972048106303450790821912) (lf 1035947767908483156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 210014640652382) (lf 936849887495585812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4228112407) (lf 1117021359777448042) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 53332287299617) (lf 9150621013826612281444) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 936859785516154954) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515657) (lf 8634058094784834912280) (lf 1515657) (lf 1515657)) (node (lf 15906513093) (lf 1026938369496236090) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234498218) (lf 1130514567479771162) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812111379) (lf 98959939239947) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475363537040) (lf 1080958476085788716) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 5704933397) (lf 8855473088855513284672) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 1130522266477199422) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507029) (lf 1008916274136809479) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184537) (lf 9150485879449511854132) (lf 136902151184537) (lf 136902151184537)) (node (lf 9150593986187843141784) (lf 1080992560946430036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293443) (lf 8781623039076013375510) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 810731501447970840) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 8633977046484216512566) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130493675550572552) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 8781623061066245931070) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 1053936882281627786) (lf 9150666008041444212760) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448523) (lf 1053967664244621370) (lf 14027448523) (lf 14027448523)) (node (lf 7584211051) (lf 1103496268653133856) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801122323) (lf 100064886734902) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347742228) (lf 8855464070661142249516) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967054551) (lf 8486466154184659615816) (lf 14967054551) (lf 14967054551)) (node (lf 7986798647) (lf 828743704423596040) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822186296669536392) (lf 136348770959444) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548461) (lf 8265123228703135580212) (lf 1548461) (lf 1548461)) (node (lf 1126020317460381850) (lf 9150611998930776129622) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 8191210140623480274976) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 8633895965198249279512) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 8265123229802647207990) (lf 117661570236610) (lf 117661570236610)) (node (lf 15772442787) (lf 1103512759717183496) (lf 15772442787) (lf 15772442787)) (lf 3244351)))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 8855301930079440338968) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 900825483422728250) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 1130514567077117972) (lf 16577847527) (lf 16577847527))) (node (node (lf 647215) (lf 774702701744422923) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1008900880973905964) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 1008911876090396736) (lf 123709085573321) (lf 123709085573321)) (node (lf 1076488969238724782) (lf 1103496269055787046) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517438318590189256710) (lf 119852807700491) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 864790088797077556) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882073) (lf 8855491107652069310536) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056411) (lf 8191237149027105013768) (lf 2056411) (lf 2056411))) (node (node (lf 87971266199692) (lf 1035953265466703883) (lf 87971266199692) (lf 87971266199692)) (node (lf 21475368992) (lf 9150666023434607001652) (lf 21475368992) (lf 21475368992)) (node (lf 123160269373646) (lf 8486529217773582450784) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162395) (lf 7674701312056231444522) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3244383) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1080947480969510936) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 1080973869248479290) (lf 14698504387) (lf 14698504387)) (node (lf 1925227) (lf 1130517865746268182) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512712200) (lf 1116976279800709144) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1974447) (lf 8265042159511796252716) (lf 1974447) (lf 1974447)) (node (lf 5704933443) (lf 8855419045659984740416) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 134703731900490) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346069) (lf 1008911878976176192) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184567) (lf 8486367063997741006900) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509721) (lf 1026943867054456916) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018097) (lf 7231979442191768993812) (lf 17249018097) (lf 17249018097))) (node (node (lf 35736342749209) (lf 7084324427007554584600) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 123710025113761) (lf 8855491124144743727206) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 999913478834339920) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 8486511163792654336024) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756332376260) (lf 1008926169741606970) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177963) (lf 1103472079396962336) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 98965375320116) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 9150666030031676768320) (lf 5704818709) (lf 5704818709)) (node (lf 2040053) (lf 1103500669115629636) (lf 2040053) (lf 2040053))) (node (node (lf 119307280507017) (lf 1117002668079775816) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 1026919677798547508) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087627) (lf 8412697199984778100822) (lf 6376087627) (lf 6376087627)) (node (lf 3514795) (lf 936849887898239002) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453030032) (lf 8412526029114077249560) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907571875973) (lf 981884780365381686) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 1130496974085505032) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 8191291225207982391364) (lf 3473717) (lf 3473717)))) (node (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 164929764409380) (lf 8264952087519248678956) (lf 164929764409380) (lf 164929764409380)) (node (lf 1695947) (lf 1080990361923141690) (lf 1695947) (lf 1695947)) (node (lf 7449960495) (lf 1130525562998865952) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981044251920580612) (lf 100064886947894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 9150620983040286703660) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 8412697192288196706376) (lf 14967038163) (lf 14967038163)) (node (lf 16712130743) (lf 7231817306008113594376) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404224882845061103626) (lf 1035945571368353878) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362592311) (lf 8855419039062914973748) (lf 4362592311) (lf 4362592311)) (node (lf 794709) (lf 9150639020528540401750) (lf 794709) (lf 794709)) (node (lf 3244303) (lf 972878685588357156) (lf 3244303) (lf 3244303))) (node (node (lf 55528894275619) (lf 83568521330712) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200178882) (lf 8855419040162426601526) (lf 126458200178882) (lf 126458200178882)) (node (lf 6778560549) (lf 1130491476795719692) (lf 6778560549) (lf 6778560549)) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 1035911484024504344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286981) (lf 8855446061760190873654) (lf 5973286981) (lf 5973286981)) (node (lf 1099008066820260004) (lf 1130517865075179532) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 11611234445) (lf 819749694074175532) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 900825484228100160) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090831) (lf 1130507971080994852) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147957909) (lf 1026920777309929483) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 7084369478396991160372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 8486511190180933402696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929))) (node (node (lf 119857170497674) (lf 1053962168901124186) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691372719) (lf 8855446060660679245876) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338135) (lf 8855446081551400173658) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 882806693175001126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8265042148516679974936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 1026926274868150330) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121016421) (lf 1103469879702585366) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433739) (lf 900803493189845003) (lf 1433739) (lf 1433739)) (node (lf 1958063) (lf 864785692092792876) (lf 1958063) (lf 1958063)) (node (lf 14027399313) (lf 1116998268757901376) (lf 14027399313) (lf 14027399313)) (node (lf 17248952559) (lf 1130534359494672422) (lf 17248952559) (lf 17248952559))) (node (node (lf 118207768879251) (lf 126450682773515) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 1026919677798334516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 1026938369496236116) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105581) (lf 855785093665898508) (lf 2105581) (lf 2105581))) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 12953559201) (lf 981884780365168694) (lf 12953559201) (lf 12953559201)) (node (lf 6510338129) (lf 8855473106447699329120) (lf 6510338129) (lf 6510338129)) (node (lf 3178785) (lf 972881985465417790) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 8486466127796380549144) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 125351037141050) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545428901930) (lf 1130491477735243802) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187977) (lf 900814488306286599) (lf 1187977) (lf 1187977)) (node (lf 12953428113) (lf 9150485875051465343020) (lf 12953428113) (lf 12953428113)) (node (lf 14698602707) (lf 8855446067257749012544) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 138003206307928) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233365) (lf 1116998268757737483) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703129) (lf 7896107282434980642868) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 1035953265466703956) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248821441) (lf 855785094336987158) (lf 17248821441) (lf 17248821441))) (node (node (lf 10625756950164884619280) (lf 8486276976612030644248) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1103463281693196296) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195179) (lf 7969876249829001691198) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143287027277830) (lf 3342703) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8855464059666025971736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1117012562409111610) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1130496975696117792) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 1053941275965161483) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1035937872303784008) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280490633) (lf 125351037140999) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414162721943142426) (lf 8043744285419708792884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905947) (lf 8486511197877514797142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 7674728324857902694426) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 819738698957897752) (lf 3422871587) (lf 3422871587)) (node (lf 15503794371) (lf 1080963973643927606) (lf 15503794371) (lf 15503794371)) (node (lf 15772459235) (lf 1103492968507588616) (lf 15772459235) (lf 15772459235)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 7379562404179991855128) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 8855464076158700388406) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455))) (node (node (lf 1206988890263601156) (lf 3359103) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992653) (lf 8043600165833586163756) (lf 12684992653) (lf 12684992653)) (node (lf 12396716465226540187664) (lf 8412616123096857378880) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 131407411994831) (lf 1103512761596231716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1116992771199516683) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8043600170231632674868) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882133) (lf 8486529204579442917448) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956054201) (lf 972878683709308936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403094669) (lf 1026943867054456839) (lf 10403094669) (lf 10403094669)) (node (lf 105565935550638) (lf 8855464075059188760628) (lf 105565935550638) (lf 105565935550638)) (node (lf 105784551419033653416149022) (lf 9150612001129799385178) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8855337958876459368472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1116998268757737530) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121016393) (lf 1130494776001740822) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187857) (lf 1026904284635267083) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8486367059599694495788) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353737) (lf 8486466149786613104704) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 1130517867088445482) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117657945956498) (lf 136347495383047) (lf 117657945956498) (lf 117657945956498)) (node (lf 9076653868811560468630) (lf 1116991671687921716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 1117010363385823316) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941693) (lf 7010438369321756573716) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1053942375476838454) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 9150666047623862812768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 936856486981271620) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 8265123213309972791320) (lf 1515685) (lf 1515685)) (node (lf 15906463941) (lf 136347495596090) (lf 15906463941) (lf 15906463941)) (node (lf 131407411962027) (lf 134702523695130) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1712273) (lf 1116987273641295883) (lf 1712273) (lf 1712273)) (node (lf 1974465) (lf 1026915279752036396) (lf 1974465) (lf 1974465)) (node (lf 14698569875) (lf 8855464081656258527296) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 138004682702958) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929301) (lf 109960491597896) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614280857) (lf 8486403092794760036404) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008925627905540248) (lf 1053968763756265556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1071957876451164182) (lf 3195139) (lf 3195139))) (node (node (lf 12953329817) (lf 810731499703140376) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115941660810297348) (lf 8265042165009354391606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 1103469878763061256) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391789) (lf 7969930293024530235454) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490069641) (lf 3482023) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 9150620972045170425880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1080987063388209210) (lf 6375989323) (lf 6375989323)) (node (lf 1941677) (lf 1130507970812559392) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 9150593961442522431532) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856315822102) (lf 8043744296414825070664) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 974935) (lf 1130525566756962392) (lf 974935) (lf 974935))) (node (node (lf 6789122479188201341064) (lf 128649974677515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581245) (lf 8634040095779488186420) (lf 1581245) (lf 1581245)) (node (lf 1126021967331868874) (lf 8486529212276024311894) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195149) (lf 972878685319921696) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 8043600154838469885976) (lf 12013838499) (lf 12013838499)) (node (lf 15503843523) (lf 8486466144289054965814) (lf 15503843523) (lf 15503843523)) (node (lf 15504007363) (lf 1103500665089097736) (lf 15504007363) (lf 15504007363)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 8412580072309605793816) (lf 11611185285) (lf 11611185285)) (node (lf 14564270277) (lf 8855491097756464660534) (lf 14564270277) (lf 14564270277)) (node (lf 61029808365607) (lf 134702523645972) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 9150485886046581620800) (lf 14027448521) (lf 14027448521)) (node (lf 8855513644349823500462) (lf 138001058676774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832446984211) (lf 109955995090955) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503480342) (lf 8633895980591412068404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287348761) (lf 8634112164368642523208) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521802424) (lf 7453367386077380771848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12684894357) (lf 1080987063388209159) (lf 12684894357) (lf 12684894357)) (node (lf 175926223028256) (lf 9150620987438333214772) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099727) (lf 8855491117547673960538) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 999900283755282474) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1026904284635758616) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 1008916274136809530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098313) (lf 138001058545686) (lf 8121098313) (lf 8121098313))) (node (node (lf 2214731785) (lf 1053925882802143243) (lf 2214731785) (lf 2214731785)) (node (lf 12953444525) (lf 900814489111822380) (lf 12953444525) (lf 12953444525)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 105558753935371) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 8043645206227906461748) (lf 136901614297269) (lf 136901614297269)) (node (lf 103972048137830297449857048) (lf 1053962166686400596) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 210014640652350) (lf 972878684514615316) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375596055) (lf 1117024658312331376) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 864791189650931766) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 8855491123045232099428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 972888582535184458) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73735) (lf 3342697) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 8855419023669752184856) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027366541) (lf 1035945568885194810) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234301610) (lf 1130517866014703642) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 98965375107124) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 5973385285) (lf 9150620994035402981440) (lf 5973385285) (lf 5973385285)) (node (lf 1859763) (lf 1130525565012131902) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 1026930672914726919) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 963869282075836468) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454455960) (lf 1117021358502264916) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 7896017195049270280216) (lf 15101075617) (lf 15101075617)) (node (lf 15369543875) (lf 8855337975369133785142) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 8781650082664010203198) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 1053937981793255562) (lf 7379508371979579588652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712335) (lf 1080989262411497530) (lf 1712335) (lf 1712335)) (node (lf 7584211047) (lf 1130517866417356832) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801155093) (lf 864791188308672523) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 9150611975841031946284) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 8634040106774604464200) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7010429355525432049672) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576584) (lf 1008923973604081750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 8855473100950141190230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 828753601907441700) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 8855256894083166552088) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 8412697182392592056374) (lf 126457663258818) (lf 126457663258818)) (node (lf 8634112179769926238370) (lf 1130534357481406472) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 9150449835259330035736) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 105558753935418) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1130517865612050452) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590002182) (lf 819738704393715736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595529) (lf 1026926274868314176) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 1130517866820010022) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 119856096297018) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 900818886352912436) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 9150639012831959007304) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 7674755336560062316552) (lf 2105595) (lf 2105595))) (node (node (lf 103364831690900) (lf 1080989262411497483) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953575613) (lf 864791188308705334) (lf 12953575613) (lf 12953575613)) (node (lf 123160269340878) (lf 8634103170363527299168) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195163) (lf 7969849217236121141290) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1116976278525345816) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772246211) (lf 1117002666804314170) (lf 15772246211) (lf 15772246211)) (node (lf 61030076801067) (lf 1103500666028621846) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9731940489) (lf 810742494416699403) (lf 9731940489) (lf 9731940489)) (node (lf 16174817455) (lf 8412616112101741101100) (lf 16174817455) (lf 16174817455)) (node (lf 6107619411) (lf 9150566950839874437184) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 138002266783818) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768329) (lf 1026926274868150283) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 8633941016587685855284) (lf 12416639129) (lf 12416639129)) (node (lf 136903762043081) (lf 1035951066443415636) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018081) (lf 7674701299961603538964) (lf 17249018081) (lf 17249018081))) (node (node (lf 53328528793625) (lf 7379472332187444281368) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 8412580088802280210486) (lf 1728707) (lf 1728707)) (node (lf 141302345490593) (lf 9150639029324633423974) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 1071971072872398928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8855446045267516456984) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362766885004) (lf 1026940568519524410) (lf 114362766885004) (lf 114362766885004)) (node (lf 15906726117) (lf 1130493677161185312) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 981883680853491723) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 8412697176895033917484) (lf 3959840787) (lf 3959840787)) (node (lf 12544182333624451366932) (lf 963880277192114248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007269) (lf 1103503967650562116) (lf 2007269) (lf 2007269))) (node (node (lf 119309428007063) (lf 117653516222475) (lf 119309428007063) (lf 119309428007063)) (node (lf 32439015923739) (lf 1035926877187506228) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087579) (lf 8486484176279750525014) (lf 6376087579) (lf 6376087579)) (node (lf 3547567) (lf 972878684917268506) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 8486313005409049673752) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 1008906378532257846) (lf 15369543813) (lf 15369543813)) (node (lf 7181459523) (lf 134702523547656) (lf 7181459523) (lf 7181459523)) (lf 3506485))) (node (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 164929764409356) (lf 8412526040109193527340) (lf 164929764409356) (lf 164929764409356)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 7449927759) (lf 1130534359092019232) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876947) (lf 963870385144250422) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 8855491092258906521644) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 8486484168583169130568) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 7674539163777948139528) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368998033136959498) (lf 1008926172627337306) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362592303) (lf 9150566944242804670516) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 9150666042126304673878) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 963853888912834584) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 1130496974353940492) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473729))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 10773348927599370608644) (lf 1053925882802421784) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933166948361) (lf 9150593966940080570422) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099004218327990436) (lf 1103500665357533196) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218155) (lf 7084369473998944649260) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 7896107289032050409536) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 1103489671851704356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 1035927976698888203) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 7379517383576880857140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 8634085142770878251080) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 855785093397463048) (lf 8121147481) (lf 8121147481))) (node (node (lf 10805797013) (lf 1080983766665396314) (lf 10805797013) (lf 10805797013)) (node (lf 105565935550638) (lf 9150593965840568942644) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087639) (lf 9150593986731289870426) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873787397950750852) (lf 3473749) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368103) (lf 8412616101106624823320) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 1035933474257109050) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 6913040457) (lf 1130491477466808342) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695883) (lf 83568521052171) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 7896071249239915102252) (lf 11745452199) (lf 11745452199)) (node (lf 16175079633) (lf 8043744292016778559552) (lf 16175079633) (lf 16175079633)) (node (lf 16175194321) (lf 138001058709546) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782161559) (lf 128649974464523) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 1035926877187293236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 1035945568885194836) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105533) (lf 936849886958714892) (lf 2105533) (lf 2105533))) (node (node (lf 2214846487) (lf 1080990361923141639) (lf 2214846487) (lf 2214846487)) (node (lf 12953526433) (lf 1008906378532044854) (lf 12953526433) (lf 12953526433)) (node (lf 6510338081) (lf 9150621011627589025888) (lf 6510338081) (lf 6510338081)) (node (lf 3211553) (lf 999903583229689918) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 8634040080386325397528) (lf 11208532105) (lf 11208532105)) (node (lf 14027415749) (lf 126450682986554) (lf 14027415749) (lf 14027415749)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940553) (lf 94563637493771) (lf 14026940553) (lf 14026940553)) (node (lf 16174817453) (lf 963864884029325356) (lf 16174817453) (lf 16174817453)) (node (lf 14430134467) (lf 9150593972437638709312) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 134705074077790) (lf 2023651) (lf 2023651))) (node (node (lf 48929945329673) (lf 1116998270033264704) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184565) (lf 8043681235024925491252) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930329) (lf 1053967664244621396) (lf 136904298930329) (lf 136904298930329)) (node (lf 1157561459784024256) (lf 936849887629803542) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10625756967207516225552) (lf 8855211858086892765208) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 900819986669961270) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564909264) (lf 1103464381204840456) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260715) (lf 8781532989073698357310) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10268778629) (lf 3375473) (lf 10268778629) (lf 10268778629)) (node (lf 129204361732267) (lf 9150611964845915668504) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 134702523744288) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1053941278180196404) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 8486511174787770613804) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315822162) (lf 1053952271081701448) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147479) (lf 1130525566220091472) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007061) (lf 125351037141003) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834533905444192282) (lf 8265105214304626065460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909840411) (lf 8634085150467459645526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 828753601639006240) (lf 3260681) (lf 3260681))) (node (node (lf 6644097059) (lf 7084369463003828371480) (lf 6644097059) (lf 6644097059)) (node (lf 14430101705) (lf 1116992771199762486) (lf 14430101705) (lf 14430101705)) (node (lf 15369789635) (lf 1130514566271811592) (lf 15369789635) (lf 15369789635)) (lf 3522871)))) (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 864774696976515096) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416009) (lf 9150611981338590085174) (lf 5436416009) (lf 5436416009)) (node (lf 7449927779) (lf 1103469879568367636) (lf 7449927779) (lf 7449927779))) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078771728) (lf 8486403099391829803072) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411994799) (lf 1130534359360454692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238247673875) (lf 1116992772475125814) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 8264961099116549947444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 8634103157169387765832) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284696) (lf 999900281473581064) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12684845205) (lf 1026943867054456843) (lf 12684845205) (lf 12684845205)) (node (lf 12819284142) (lf 9150611980239078457396) (lf 12819284142) (lf 12819284142)) (node (lf 123710025195735) (lf 8634112174264247173210) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 9150485864056349065240) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175256455500754599946) (lf 109956800512058) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121098341) (lf 1103475377260806166) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 1026904287253135384) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 8633941012189639344172) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 8634040102376557953088) (lf 123709085524113) (lf 123709085524113)) (node (lf 974947) (lf 1130522265135022122) (lf 974947) (lf 974947))) (node (node (lf 963870386017198226) (lf 136347495383051) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288719541) (lf 7379562419573154644020) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426767385) (lf 1008926169741606996) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058959936815292) (lf 828753600833699860) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 4228112411) (lf 1080992560946429963) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1080963973643714614) (lf 5033730115) (lf 5033730115)) (node (lf 6510288929) (lf 8634112179761805312100) (lf 6510288929) (lf 6510288929)) (node (lf 3178789) (lf 999906881764573252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 8412697165899917639704) (lf 1351817) (lf 1351817)) (node (lf 13624713357) (lf 981902372551442490) (lf 13624713357) (lf 13624713357)) (node (lf 131407411765419) (lf 138001058578458) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 1204243) (lf 1204243)) (node (lf 1974417) (lf 1035922479140995116) (lf 1974417) (lf 1974417)) (node (lf 5973385299) (lf 9150611986836148224064) (lf 5973385299) (lf 5973385299)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 963880280748900424) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 8633977045384704884788) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867454570648) (lf 1080990361923141716) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907))) (node (node (lf 15100813465) (lf 7084360455804573614104) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565910847266820) (lf 8412616117599299239990) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1153045214162190496) (lf 1130491476527284232) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3440941) (lf 8191291221909447508030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13490135177) (lf 3539313) (lf 13490135177) (lf 13490135177)) (node (lf 8633859947400709554314) (lf 8855491081263790243864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1103489671583268896) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 100059450884103) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 8486529189186280128556) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 8265105225299742343240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974903) (lf 1130534362850115672) (lf 974903) (lf 974903))) (node (node (lf 7969714099905612644488) (lf 131950724382804) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058221) (lf 8855401024664405458996) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868826) (lf 8634103164865969160278) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 999900283084193824) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 8412535036313332006936) (lf 15235063971) (lf 15235063971)) (node (lf 15503909059) (lf 8855401025763917086774) (lf 15503909059) (lf 15503909059)) (node (lf 15504007331) (lf 1130522262853320712) (lf 15504007331) (lf 15504007331)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 8486367048604578218008) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 9150639002936354357302) (lf 13490495625) (lf 13490495625)) (node (lf 16040911075) (lf 138001058529300) (lf 16040911075) (lf 16040911075))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 900814488306401324) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 963875879145603136) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317913600174) (lf 1130507971215212582) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447049751) (lf 5637619723) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 8855256909476329340980) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 8855473093253559795784) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410180837560) (lf 7674728314962298044424) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12684894349) (lf 1080987065200279648) (lf 12684894349) (lf 12684894349)) (node (lf 175926223028256) (lf 8855491096656953032756) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708973774) (lf 9150639022727563657306) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 1071957877793341482) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 1035911484024717336) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 1026930672914726970) (lf 14698537163) (lf 14698537163)) (node (lf 1621357445350457416) (lf 1130507970141470742) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 5435957257) (lf 1053925885017407512) (lf 5435957257) (lf 5435957257)) (node (lf 16174669997) (lf 7896107278036934131756) (lf 16174669997) (lf 16174669997)) (node (lf 5839167571) (lf 8412697187890150195264) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 138001461477438) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 105562445086784) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509769) (lf 1080983764853276756) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640521278) (lf 999900282278887444) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375858207) (lf 6715389545532692463640) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7896071254737473241142) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 9150639028225121796196) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 999910180299456586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 15906513037) (lf 1080981565829988410) (lf 15906513037) (lf 15906513037)) (node (lf 9224435015574619766954) (lf 1130525562596212762) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812127763) (lf 864790088797028363) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8265105209906579554348) (lf 3691421747) (lf 3691421747)) (node (lf 5973385237) (lf 8855491103254022799424) (lf 5973385237) (lf 5973385237)) (node (lf 1728691) (lf 1103512763341062206) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349911) (lf 1026930672914726923) (lf 101715631349911) (lf 101715631349911)) (node (lf 9150449853405433594008) (lf 981883680853753908) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1794139) (lf 1117024657037197396) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 855785094605422618) (lf 3449251) (lf 3449251))) (node (node (lf 123705863905425) (lf 8043591147639215128600) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369576645) (lf 9150485880549023481910) (lf 15369576645) (lf 15369576645)) (node (lf 6778806307) (lf 1130494775062216712) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 7674755369545411149892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 810742496564248620) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1117018059967332410) (lf 14966989007) (lf 14966989007)) (node (lf 7449960551) (lf 1103500666699710496) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801122309) (lf 900819990360948790) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740181) (lf 8634112148975479734316) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 8855401035659521736776) (lf 16577667287) (lf 16577667287)) (node (lf 16712130791) (lf 828744803935240200) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 1026938369496236043) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244535) (lf 8486484157588052852788) (lf 35738356244535) (lf 35738356244535)) (node (lf 794715) (lf 9150621006130030886998) (lf 794715) (lf 794715)) (node (lf 3162383) (lf 855785095276511268) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 864774695634288664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200129730) (lf 8486484158687564480566) (lf 126458200129730) (lf 126458200129730)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 900803493995544600) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 963875879145439290) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1130534358286712852) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 83566776221707) (lf 1187979) (lf 1187979)) (node (lf 1433771) (lf 1053936877918699564) (lf 1433771) (lf 1433771)) (node (lf 132506252353743) (lf 1035933474257272896) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 1130522264866586662) (lf 7584211025) (lf 7584211025))) (node (node (lf 84023517546408279848181766) (lf 123154631229498) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 98961684119604) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 9150666034429723279432) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 7969930263337716285448) (lf 2056429) (lf 2056429))) (node (node (lf 103364831690892) (lf 1117018059967332359) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953575609) (lf 900819985864540214) (lf 12953575609) (lf 12953575609)) (node (lf 122610177982670) (lf 8855464099248444571744) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244315) (lf 8781505956480817807402) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 8043744270026546003992) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772377291) (lf 117653516222522) (lf 15772377291) (lf 15772377291)) (node (lf 61030076604459) (lf 1130522263792844822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 1581229) (lf 8486403088396713525292) (lf 1581229) (lf 1581229)) (node (lf 5839151171) (lf 8412724209487914467392) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 134704134553680) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233367) (lf 1026926277485690944) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622839) (lf 8855301945472603127860) (lf 16711622839) (lf 16711622839)) (node (lf 119311441666201) (lf 1053965465221333076) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249018049) (lf 828750302432985110) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342700049) (lf 774702704428941336) (lf 35736342700049) (lf 35736342700049)) (node (lf 1859779) (lf 8486367065097252634678) (lf 1859779) (lf 1859779)) (node (lf 141302345441489) (lf 9150666050922397696102) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 999917876880851032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 9150593950447406153752) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756332376204) (lf 1035947767908483130) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941739) (lf 1103473178908606496) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 1026919677798285319) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 8486484153190006341676) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 981894675970031688) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 1130517869235929162) (lf 2007221) (lf 2007221))) (node (node (lf 88520954912905) (lf 117657073008724) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 1053941275965423668) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 8855419057754612645974) (lf 6107586635) (lf 6107586635)) (node (lf 3383707) (lf 999900282681540634) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 8633886957998994522136) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1026920777310175286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181459491) (lf 138001058430984) (lf 7181459491) (lf 7181459491)) (lf 3522869))) (node (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 8486313016404165951532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1080992560946430010) (lf 16040714443) (lf 16040714443)) (node (lf 7449927727) (lf 1103473179177041956) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 981884783653765174) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 9150638997438796218412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 8855419050058031251528) (lf 16577716439) (lf 16577716439)) (node (lf 16577781943) (lf 828750301493461000) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426501148682) (lf 1026940571136852058) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4362592287) (lf 8412724202890844700724) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 8412724223781565628506) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 8781505953182282924068) (lf 3293455) (lf 3293455))) (node (node (lf 55528894275589) (lf 981868287690752024) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 8412724203990356328502) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 134702523580428) (lf 125909316706469) (lf 125909316706469)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p40118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde43c2824d212a1c8438d86d10d8a1c7438c87b68f0b4254390871b0da21b1438e87190f0a1ede1938bf917820eac0ea857718051e1636887190f0a0cc48178bc08f0b425435e86cd0e3e1c643c28b1517820d441a78c1713e61b8c3db8e1983fa181460547b78e320bb43ef8803110a1c242938be28f0b1af436886cd0d8a1c7c38c832d066e0cfc11d8cd90c0a33443128cca85bb0d841b182dd05b60b6412c87850f6e44cc6e582531c9d06f605c809d037a122a3dbce511bc2425471b87b71c0206340c48e191cda04dc84a8e37031239b40d3818d1c32015c08c878d0f26221c43087830f7a44ec84b80391d2e091c74247b784f2093c74247858e3644dc728807f212a38dc3db8e6d030a062406e8e011c3202bc09c87848f6f425471b80b5027a1e1689c805500ba1d843b1888711121edc3c290971d2e44ec700827904863a1289dc18d01f2386289cc02b005a38040c68e18a26f0a8c899838b0e32393c89ac33706862c52899c2a30716425489287210d7a1b443628719059a0ae41cf838f06020ca411d8b970d262e44898c6751d9944be16d838106c137de09e81391c2206246fb488d911e2234839512d8f0a22243b1512b9c9618fc7294df19be2372a894c4790155449e18d838ea24b037484251239ce2069c71c511185b24442880d1011c46069471351219cca06940d38e4b212a38c23e1c8870f85447e38d871920623aaa88ec8790f75446e7188e131bb6446609c8118a22f1ea43b2c8790ec9445638d87192062379a882c71b0e3211bc882511380ae027486c8120a2230bb48298360a21f223c3f4510d87160cdc1c7510b882e01c2884c0cb0b82076a883c719206144168188e98a1b71c64668867521b5440e1a7833d071144060d381ad1c89057e020815e8edb22243b650ff8e321c6c81850fda1ce3b9a87dc41b21e543b603c805903c643b413187b921f322243e24d8f8c42363a86bd0d70f7543de02c90eca1eb1ddc443876aa1e71c84879807102aa053c0ce50f38e4200fc02081a0a1e31dec04e50ef88fa167a876c1e3045943ae12e8c7aa1d3008413a509580fe4252873c4810e364396280859ea1c740c472950e18106437e23980aaa1bb21e43c850db8e32335c33b8cd2a1b31e4486bc8790ef5435603b80791c95434e23a8ec0a1a3221c3c650cf80ae00bc05a813d00ba424e04e90930ec1433643087a0a1970e7c18c8388a16742cc3db50c9835a0462863c2ad0651431644387b6a18722243ce4ecd85463b341c550c18f3a22243bc509b8546426a85fc7a5038942f61c580ab072211940e1809d21261e9285dc2a3071d1d2e3a5876100b942e606d812aa16f1e4c43087bca16b1e34859c8870ec142c63d390af91121e12856c41b00e142ae23a80aaa1531c6484ec0812139429e03e807f033d3b36151838f066e3b32852c1891c111d563ca81e304561d543df508f8e361c6484750a383aa1732850c89110b3222c42c509f8f7e02743aa877ea12b1c6c84a509d855209c284dc3a10715426603f9094a12f078c115509581c60612849c8870eed424638d871908da423e8188ee4a11b02841c7486b8e3a1b1435e833f0e211d663ac886aa11715f42e64ab9957215e455a50898d9a1b1411d8620a10f086c81750858e36420e03f8184a10312042cf507f8d9e1b141fa83f70902141283ec3b30e3a40141fa84810b8d41ee25086ac8fcf0ac41c5475d8eba1f9a829d0530fd121d643a8ae4a0f3416c3afc75f111941de0938328a0eb023c23150738dc61cda826d04d0fd141c616c906f8e120bbc836c87d0faf222c3eb50698dbe41a2416c82d0ebf1d7c43d8708a0d70dc4397506985be0c02833c6fb0db61cfc19d8712a0cb1b6c39d8710a0c71b6c39d870ea0c31b8c384505f83da009a82ec75f0fed416e3778736a0b31d7c3fb8394a0af0e5418887e18fee1f6644787e08eaf1f641ca87570ff541564469053911e1f52828c2d705dd413e089831090eb15ec566479990ea1ae23adc75b0f314136447887aa0971b6c387504983aa173a823c7570fca0c42822c88f1059410e44087d885a30b4415e80aaa083023c0e9819ea07f044c274503d8d9a1afc7fa503b837e0e6a81cc2a704dd40de32f843f08b5219e446888f10cd40d6377837b061d0a260f5828904d940ce24084f30b2d40c6041847b07761112817c6df06860da417f47178e7a1c5a1b5c36b0e5d40b61fa86fd07e5057e061815f00e140ae430879283df029c01341ed83da07bc36c502988f60fca813c0cb02d2109403850258d5a408e1529021890a02aa80fc6c70da6141280ec73f0e2d406e37b8714a033030c0b4842300e1058e0b18554a02f150c38b50158db61c5a809c5bb202311dc259500f81920b4a806c2a50d31402e2e2872e8b7316e43974df19bce159c6f850098dbe086c30550078a0a1bf4802c47508260ecc1fa4ffb88ea3fea801c5bb08ee166a800c47508360fd27ffc0c7084201c27fec47508360fca7fdc41b096508461118211004d3fe61b9872e9fef1b3c3608ff586da1cba7f9c1f104d9212644588489fe31b5c364833d04760ca27f7c49b095e02aa7f6c7351fd721ec7f4c88f11193f9e373851b0e113f967f28d410a1a35a27f2c5130a3e34aa7f1c6e90e113f8638486b105d93f7e16d837706bd3f760f882a70481) (ReplayFast.packedGroup 6 0x18fc21951578e62455a8c8cef10ace423a8c7ce4308de38e28c6d14122b246228c5d18b052a0a5c8ac8ed8a3174504754915922a9462688f846f1d6546168aa9184a30f1c6c38c8ed52062159c76751859d520a5c76c5183813a46063bb88870ec201828bfc055027a046a8bec2592256396221ac63f0869455614a9154a2f71d9440d51778c7e45da8acc71922b145e614a835b001a003c0c0842d04c945de2b18c60a2eb04f46fb5173827a44328b8c777013945be1ad8c5aa2db40c4767516ba2d60a6c14e8e96a2d73a9414c8ed8a2d340c477151638ec2458a8b3c63f18c1427e84f822ca2cb18fc754516387ea0ff40304873911621cc35c515386f6454a8b0c71b17720e04610515b80aa456a1c1c35b0705457e1d983f2a2bb02d4032c05500c9456e017805c9d1f3acc89c8e8e8e9701543a551598c3a1a6a8abc63f1dc5455614e8eb2a12311c484850d7a1ae08ba8a9c71b06f22e923a5c74b0eed454606b81ad00f20d6c185817b221a453e86e879ea29b0a9434d5149a292396289cc1eb2271452e27a812ca2930d6c759480990f220228a3c07d0e320a141385145a1ea0272860c35b013a43040bd5143854a1ab28a0c0811c9144fe73c839aa2731c64040828304e544ce88b81c2985338fc6144e858d9a1b1438c8e84a2630154057808700be449e3b2876ea21b035c08c426186b60982881cb29167a43b61bc8392a1b70a7c13a4e498e323922867d095224a05b2854c1b5036641cc1b08e0d91221fae44587ea9bef015405a81a70386046486e87a88f8f21843e347c98e42421406e81a3010a42546fb8e0d0286389a3b9c7c9107e1dca82cc1d90b9d39e643f87fa9c9307c415382749c7f38fc71381491b9138fe0a0813f1b9d30a671f8e79027a37ba57ec6a70d2d1fa682c87e890ff220443f4af7a12a393a578c8331086225a412c88b10492abe09b82ee953f0b6417742dd87221c6489990ce84b3096436886c50e320b741518a9f212a42ec886838b06520afc166823b15fa1a4c8988af6953f096416e8a9f07120e7c7274a9f84b20b7415186bd0d8a1c7438c8a9f057e0e7c16690a915fa392c557823b0e222bdc3148afe955f1c64724829321da18348814a9f84b20b74548c2a307150b7616e8a9f1ca20de416e8a9f1ca22a4415f913305660b0c36886c5155e08ec6148324955f1c6434990db1cb12a4654f8e5105ba1af436886cd0d8a1c7c38c837907022abc54882cd066e2bf419282430476181457b862315e12a7e16e86d10d8a1c6484a8a9f04920cb48939133057e0e04548513387021c641bc8bc0a24f2a7c84a86d10d8a0924196871b0e3230a48938bf90af22f8a893c2dd20bb0b6c63f836098531c6436686bd049a1c7c3028c2904921b145578ccb05860acc66b86231d0a334263fc39318f341743f44c29857e0d441668afd15e218bc57f4a9fa12a0b7436886c50e320c9c54f82bf18522a4254fc6d10d8a0c9c16e8719153e2f04614c3811d6d2a7e16e83791d6d0b7636886c50e322a7c16182bf056631fc614838b05ba425463c8327226531e638c8c7f0d7a1b34362871f049209343028c730c4631e4742c62109061a5a16ec6bd0d9a1c7c38c8e5106f62eb4727824d067e1814640862f18e5096636886c50e32096474282a305ba425485d910d07160ca4166823b18fe31e4881c69322610b7674282591c9e426c72282a30e32440c129912705ba281a742c2590d7a1b44366871f0e323a147288e4f049a391c3028c7303fa2ca481783311852433e1bd8bac9d0b1b443628719212a433c1938bad22723a1461451398e3224a438d8c610e421c7438f83ab05720b2c0c480ab03aa31ac2c08ec908ee11f422f50cfa12a1af436886cd0d8a1c7c38c8249049a0cb43028bad18e6433c6148351059a32043178c7ea19f09dc70c837b1d523a5c14990cea0db41b41765133975a3a161bd8eb685bb388c09e8dca84b31b4436282dd0fd2223c3ea82591d0a44e484a90bb065242ec11d82a307161af4366871f0e32090c16686050d263b34899913503fa36bc89ec6751b6944e67428e4ea26f1bb42c287369d0b09641acc2a32219096612c835905ba1fa444787f7227209347428393226d44e61ac8eb6a26b0b64176425986b209dc1849135217638647548259219f0c2485d82771c323aa403c8eb7227209e470082531bc2030484a8e3700fe1c6c38c81850312008c73681a7219e11940558445054a44ee767846f1db1386603f87191c3144e675b824d1d0944d61848359217639421acc38106b1386613987b7804242121acc35906ea0b743f4888f0faa09dc36886c50e3244ec1bc87b7227201fc84a832717820ae41388ea68f6f1af4366871f0e32386419b8331167a0bb40fc86050f6d386635e86cd0e3e1c645e0913505da07e470c513b86b20dd436886c50e3244ea16ec6d10d8a1c6416e837506b20d9416d913b85b244e484a8379227644f41229135065a2f0289ed09500fe1c8435e871b0da21b1438c8327162a0c0406e8184a2771b443628719227644d48178327162944ee39086bd0da21c6459e8bc106620bfa89cc2770e32392c3c2c081053e09c21acc35907020de43c28e471c9e44de35e86cd0e3e1c6430287b71782302c0fe91348f6f0cdc1988b3d03fa332a3c2c24d1c9d0d661c0835906ea)) (q (ReplayFast.packedGroup 6 0x45a20c0cdfb186645ac0c091e8886b032405541818e321c6c8188077035e015404e87791112204416e8e89081a467c7458435035e01dc16e877911121e741ad8181019e45bc8cd8eef23cb05648efc4f902593a2e3bc888910220b7403b8e8aa33f0ff403b81af00aa0eb40079197a33e0fd2744c77911121e740d782dd00ee4794744835b02fd3a2638c871b20621de44448811035e0b7403b8e8f232e0a7c2178e88986706bc16e807700aa1c6c38c82a50d2e1a6c34e860d1dda477c7508e91081e0a541ad809d18661ddc1f58887189e205c2c28490a3bf06bc03b8299081e464e02a809d0eee221c3b080610006427a776c719010209c4164c2c9015537ee16e807700aa1c6c38c80a7015211946fd8ed5036240c42418ecf22d63b6404e87770ef2221c444876b102210bc0028eed2303464c7544eed8e32451c13891df1c0137ee23282dd00ee015438d8719035e120c8b5809d0ef22224408903123ce37ec7458435886a1cc47714e8b890e1c7c2179181223d37ee02a82dd0906119403b81af22d602748f3877911121e748f48e8b081a0ff43bd88790f760eb40078dfb09be0fdc306822c9bf711948d787311c823bb427c8dfaa3cf1de444487c50f3a06bc03b908f1d1e45e48f351e99d421cc47524e8b8e321c6c8188779111220448f291e70e6206bc23280a9014e0b7403b8e8aa3cf1de4444881108ca0b7403b842f211d3a2e7458ee3086a3ac28f2c777110e1d848c451df84ee022a8b7c4870e3a173416e871b1de239f474785ad22dd476670091471d51470e0ac812ca303451c22f4dfb8da21b146fd8133025a05741924dfb835e01dc067817c85bb460416e91c3015a02d405780b7239a37ec151909b00fa39d48eac4770155470e8ec91d50e3646048e1859b0b3e0b740bc87212392477c06691bf23c701f40cf51df8e3a477a8f0c7a50391477606b917ea3b3476438d91812386167c36886c505460e2c1c7839f0a020ca28ecd1d90cde0b7438d871923ba44ee818913aa3b3475438d91812386166c2cf82dd1db21c7438c82a5239213cc34b86a70b9d47568e191810e36167c2cd91d5090e1c7415091d92136477e27985cea3b30b748e191d523623b64235918b23b14756243918123860b748ea8ed908d6476c8eed16b23b1476e38d859b0b3e1b44362871d0546426c1c5838f0b9e0e7c27a8328a3b3460438d91c30b3e137c16e807700aa3b4e87384f31c6e3b4c06b81ad0282475e04e90d9023547568c091d3890e1c6c38f8719054a40c48e8d15b239f01f422f51cd8e363b448018e6ca39705e40d291011cda0c841c751c98e36400c84d8ed0a38f1c6c38c91c5810611128e1c48123010b768c0871b0da21b1438c837505ba02b405a80af016e47041ad8dfb00fa12048df90ff2386400c7388e6121ce46f41968e271cfa0c2c31f8baca3870dd42be86d10d8a1c6476f90fd236a3a74196830b237a2eb431f8eea9bf71c6c70290031bf5470638d91b9200639948a38dfaa37338148a38eac9c133acc8a38e0885bb1c6c38c903105b93b86201848a9253020c38d8719088a0ed438f82a1235641d405542dd85ba0d6c0d7918100ee015438d91b908ca167c26f892921ce13cc71c8ee101ae050408d91b38f2221e43cf817a9253460416e91b90e3611942cd835b0e3211bc233842b125246cc8d88eeb095246fe15080aaa3671c6449483750da21b148de91b31d4a439c185832d175946f6152915aa377445c0e451b985ba0a540d7918100ee015438d809d0ef621e43c8856321ce120471c859f01ae137c279811b02823b828dbc71b0902167c26f8055236613cc06b811b02823bba8dad0fd1c7546ce8738e42a35f06bc03b91aea343015438c91a0a31301540028060a22711dc2428eea85bb1c6c38c9031230246cc16e918901020a7c8ad42dd85ba0a740d7918100ee015438d809d0ef621e43c891132282439c2408e310b3e035c26f84f302360504757511385ba0a7403b81af00aa02743bd88790f22460438d8e9f0ac6439c24091131c713a7e02a871b21ce1204716859f01ae137c279811b02823a7a8adc71b0e3a12042cf859b015613cc06680c90b9d392614e8077035e1c6c74890e70902444c71842dda30246cc1ba871b0da21b147598ee501023924752915b08ce10ac8738eeb065a390c80182dd01ae0c2c8ba8e7ca2b73acc0408e491d4a0dd48b581af00ee1c6c87384811c86444e2cf80d70616137c8894e8f8ef621e43dd8777110e1d8475980811c923a941ba916b00aa1c64747829f03be456c13a822b026a0084184830b0256390a8d9c485233a46c61579158a33b1c6c242859f09be166c0d780770e3a1c6415286970d4e439c27985cf019202ac0408eab1d224674718829908ce46be06b830b2225451e14f91469d930a8c764838aa357020c8d551ad876a41d28d5c473019a02aa76ccecd1db1458e05a909b1ce13a2602a87190102392413a8e99004a07740f5829b1d1202740178777213e221c3069162a3031c6c38c90310aba158c7714ec9873e3b22745c0550e32392413a8ea103d60a648c08e8aa35316b448f51a78c1a4696241869aa34712ac05551a18d36467e306909ea30302740179180a33b1a9c756519b9c863b6406b835b0301466671b8e3922f210d28cbc42f223d46568188ecf2327) (q (ReplayFast.packedGroup 6 0x390484a8e5683030b740c080b51c7d0b7616e8181015e02dc6fd87790f8a0a84437847518511f163e282dd030202bc05b8dfb0ef202b438d86cd0d8a1c644378e011db201f42258ecf0c7e11d405582bb1b2a19d46c7486f8f8a095c16e8181015e02dc6fd8779016a1c6c38c835b18c240c443787310c7e20448018e7090df1c6c0c080ad05ba1f141ad891d016a02dc6fd80af0ef211d405582bb0572318c61086a110de200c400839a8f8b060405791d9030202bc05a80b7238237ec70487c505ba060405780b71bf611d43bcc71b0e323b4477591b906b6318431f87789bf737ec57ec47915f937ee0c080b7015e02b470282a500fa37de24180aa97f3454c8b049858e361c648b44929867a0c923bcd0311dbd19e61ad830b1749060616e871b0e3206048a082a10ef211945fc918d22b237dc76c846f125203340558679130937de84882dd0e363a2c408492992523b7a5fcc46508d6119c8d8908e8ef30604150877917f206bc8e5909b23921e725fcc77903020a848a0807702f201543908bf921360e2c1c7839106120c8471d91591d9a37dc14b809d0ef621e43c88dfb019a478c0554df79cca38c409e80d71bed38ee03b80551cc23a3c14b809d0ef621e43c884751bf7015473a91731c752fe63bc81810542450416e807700aa1e348ac918b013a1dec43c8791185237ec5fc8e9c98533b4476c80cd235630a40554bf98e362fe274eceb30e623aa23c6c48109063a3c3c6873110213a3e24184751dd5398623a8eac97f30d6c48e873101560334775477983020a8438d8bf90ef206bc0d691cb21361e748728e368ef31de40c082a1071e0c8418490cb21360dd45fc91411cc246c476c477997f2060415082dd00ee015438d8719231602743bd88790f221de48d88dfb1db23b54818915b185330a47674dfb8542450416e871b1022167c6fd8e8b86b624748ad4dfb89be015428084f31c623abc06b81410235204638d87191d623bc4818835b22ce3b8a3bcc07700aa2fe40c082a1231602743bc88891022450416e871b0e323a3c7458dfa9d1f2fe48d881809d172fe40c082a122820b740bc871b1d160324055891d0e624522745c57d0e6245ba734c07d0106117a5fcc181054245045fc837521360e3c86591cb06120c842418ecd1cc301dc02a8ea7052e02743bd88790f2238d4886813d1cd1313e38d8c5b0b0a313a5fccbf909021e725fcc1812282120c8c282dd00ee015438d8719013a1de4444881117f237ee75491951db12fe60c091410906461403b8055013a121c16e871b0e3a1c7c38c91e70e622fe41ad8c610ce61ab46314bf989023ac23cec1af03623b520c0c6d10d8a0604151838b071e0e7c1948bf91bf63984873879c9cc30a8c766909108de43f48d590e71dc537ee232848723b630ca5fcc18105ba3a2c5fc8dfb1d9a0a8c1c5839f0e361c647609031019a3af40558081130a18fc7534dfb85460e2c1cf8afd1d812fe6745818105460e2c84d82dd0e361c7438c848723b617345fc8e611d4216b46c1897d05a21a5c6c286731d992fe684d8bf905460e2c1ba87191bf63b6416686969d173a2c0c082a307160e7c8694e8b814e0604151909b1d16456c5fc4e8b8302120c76680a705460e2c1cf8e950546456c6fdce3f090e0a8c1c7830921361c742e68dfb1d9138fe151838b073e426c7344dfb80ee015414d82dd0e361c642d68d830cee435c04e4bf98362069473d41c98526425a0c0c71b0e3206040e48ed117f2119457e913a97f306040e48ed100ee015438d8bf91daa473423b81a515fa167c8b584df013a1dec87388791c6e1e448ee4bf98302072476880cd05ba01dc02a871b0e3206c45fc8afd22d63b6404e8779111220448188ecf185202ac14f918098531c6c38c808122ca261257ec719054a2bf25fcc18103921e3623a8ed08393060416e871b0da21b1438c81af03921194614859f0b363a2c2d0903121ce13cc196918f22a61e34882830b0cf22fe23c6c05b0e363bac8db8eef20061e3471f8e7d110e4782614c71b0e321e748488ef108de45a23cec4650e361c64152869720621a9c773846d1dbd07260d782dd00ee01543ce8e8b22d602743bd88790f223a7c3ce8181090206bc03b805505ba3a2c8b5809d0eee221c3d2871b0b3616842cf84df0afa016c36886c5235e46d480185b521ce0cb47138c2922a607223cec1af00ee06047698e9d22d60b7438d871920621e743e2835b22ae31823e2c7311dce3ac406691888f3b06bc03b8055013a1de444488110f8a1e7416e8e8f1bf6423a74ec719054a1a5c3538eed1d3a3ab414c81e323413b4e0c0848308ea3b9c3988eea9bf745e42174181830237ec235846723a6423a6fdcdfb030201dc02a871b0902167c8e984df22d63b4a724c889102137ee0c082dd1bf611ac2338e8b211d37ee0d78181090e0b7403b80550e361c7438c8dfb0b3e166c26f8e8b22d602743bc877b111221e43ce87c510221e448db8e9f2062439c27991af2332173c72480c92313020414f80aa9d171c6c38c82a52062456c8ce8e8986b624726fdc48103030b7403b80550e361c646fd8c3303023b5474b81b120623b3c744916b013a1ddc3bc888711121d84408842f075a003c8c483fd232d3a2638c82a50d2e1a6c776860d1d52103c149919298671c6c38c846908ce) (ReplayFast.packedGroup 6 0x12042cf84df02421e4c43087bd049e3a040ef822a864304741528afd0e962bf4152825f0e3e1ddc24191d115fa0a9438f8679018a0c823c4c2531d6d19e636886c5065a047438d8dd71b9237846f886788eef2bf4152811d0e3e376c06284830643473c055425f8e3a097c190917d0f121e3406290e70f2205543bb881109f2076c87d85c68f23097c190917d21ce1e2406287911d9e461c76c863f21f63b54736871b0e3a1c642e68ed10b5a360a3c8d0e722fa1e444c2835b0e361c648bb4791a1ce03148c890fb1de21c743c8481182aa031436886c5074e0c94095801b0f930ae405547c5857602aa3c8c5cd0f223baa3c6c0a30642097c3c4878d0eee0f9c879478d84be0c8487384750f1a3b3c77187311dc91e3638e85cd0f1a3b542b188108f1b1c6c38c85670f1a1e447368ed90b5a18fc6c147918e360d6c3988c5b0b5a39f23c4c11d0e361c646f08de71bea0d6c31f8c6121ce37c2190c25f023a1c6415283210192120c34d80ab21ce004c3c887891b951e4606481550eee0fac0384789823a1c6c6f88e891bc11dde0aa86d10d8a04c4129832486432bf4152811d06421d2e6e580c509063654055432195fa0a9412f825b21aa1c64241869b21ce18341908ea11dc639ec773805903c6119c05c909e86432bf438e90e70b9a0a9408e83211be2461c2b380c506b63b7c73891a901550c8657e871d21ce1734152811d0e360c841ad8de11da239b406285ad12fa02aa190cafd054a047438d891d18b6313c05584f9018a37bc2d48dea855b04746e780b91bd5097e08e8ddb04a63a9a12dc25b052a0a4c74b425b98523aa20c0ce850d25047608e825b0eee0ab41c5838f07220c2419081812136440412f847d18650606437811d0eee0ab41c7832106120e2c1c89141213630cc0c0825f090a3b3218cc8610f11060612d818104b2448431f912284bf1c6c03f8185019e425412d825f22ea06d473d425f9c4e06ac720425ba1fe04740c082590e361ddc8a082ad07160e3c1c883090642096c6c791630f8a01fc0c280cf21362bf46fc863f1d99096e08e8777055a0e3c190831922821d2c38d879100fe0614067811d224a0e3c184838b0722060412c805b0e42426c3e490cf1bf2068c12f825b013226e23c8c11d0716060412c87190f22392c12f825b09061a5c16882c711851d2e3bb886f0e3601fc0c280cf023a4494156838f06420c241c583912282015484d8c330f9237e4051846500f242f404e8e11005a1d2a437c11d0eee0ab41c783190302393a3bcd09515221de485d47c5816a04740c0909b1c891de61cf83288eef04740c086d10d8a0a8c1c5838f073e2bdc19447558312117a16ec1b305ba439c71144459c0a390a08ec18104b21c6c38c886f023a3b64222863f22d9111608e8779053e3aa208ec86f0e361c7c38c8777023a45041508c330f8a1e442438083088a46b48df411d8e361c64818886f22d61ddc0c0825900aa1c6c71d807f212a061461980cf01ba0a7c6fd859f09be1d54704863f1d3238e470d81e3061604e408e879310c21ef430982309c1342547558e310366384a3aac0551c863acc75281b306161d547044dfb853e060416e8dfb130a384e38d807f030a037406790950302096402a807b08de18fc7488e131c6204e418581190f2621843be809d016a02bc73281891bf937ee0c082dd0e3601fc0c280dd019e425402a8eb31de2382403c90910f2621843be8dfb013938ee38c879101020a7c1388e1f858202aa6fdc0b5015e37ea619c7210e3630ca3c8c18122f91dde0c082590e361c643bb879122823a3c730863f206211d476f4df99c6245d473247c58302096472a8e59235644aa3c8c1810eee1f1416e80a9014e21bc38d871922d637e484a81850042033c06e827520621e4423a8d8e9bf311d472a47c58152029c0c082590e361c6423b911308fa395476f81850c7e008413a8eac8eef029c43781810e36120416e87c5228245546fc9095030a03748a0915503020b7405b846504b2015471d8079013a1ddc44387611c3e18fc4c2c7311309387e05b80551c86387c0168139081e017a71dceb31c031cc475847c58302120416e886f22d602dc05480a70e361c646fc9095030a008406780dd04ea40c43c8c4650302096402a87c500f202743bd88790f22382431f8e991c72380470d4e0980aa390c70f8e011d491f1623280a9014e015402d87c51d2238c403d830b013a436488d4df9816e119405480a70302096402a871b0e323964818912b1ca644e48a3827100f6391c6fc8277013a00bc87a808a9c0b18fc7184e01861644626fdd0a51cf9365638f8e6898530a64748486f854a0604390871b10de394403f818501ba120c614486f95fa0a940c087210e36120c4378e55186701fc0c280dd185330a4055486f8e322bf438d871f2062473c38c8afd1b1e120c152869710de0a5403c818100aa46f416e8c33013a1ddc44388170d3a2bf46c7840f0919363e0c080b5015e02dc73a8e0503123952437cafd03021c8438d886f2282392c03f818501ba120c8df8c29818203240d1477983021c6c38c8e511d5201fc3bc486f90de0a940c0871909061a6c34b860d1dda447c7568e4b1d2201ec233807f0532103c8ad82dd232521be05780b723711f160c0871b0e32394c7558779a1d2061216ec1b3036e)))) (q (q (ReplayFast.packedGroup 6 0xb641af4e1d87be19a422f4e1b88ea0fca709c2ed1c231f5c704c7f9072538162d981c49c031a5c30b86569bf702841c54df9807e02f48564df5a1a21e0a6f8c80f217d37be080820b004d37ae26c80fa9bcf046c8a7817c89eb13d40984de181f60c643a84ddf8cae17942f982249bb70ecc1fd41ed83da08926ebc0612166072225dc76500c103e607c84bb01f5374e36f86db06ad12ee89a84bb1b9f1d4c3ea4dcb804204b26e4c47507f5370e32f872e9b2b008407283010449363e1eb8669207a180a630c2b10155223e3ae86b8911703ec285811a911320041ca43b987720edc36c488780ba42d463048818fb21f5243cc73b202921de195812c90e30134085486d8ec621963b6808886571c04192432386461b2c195486380b2427a430c1ad2151098603c826090bb02dc770485780ea44c20c2c1a7030921560d3917e90a71b6c80b406180aa018202ec05500b9018e02a806280bf015402f417b80ee05ea115c0590455023603a808c84c701e4131417d80ee05f2043c075010d10c603d843082ff01dc0bf422f80b208ba090c0570241046e02b811a823f015c08f411980ae0462217c07b085d10ce03d8432811301d4044426580f20992215c6db08551e6644087989063220441847e591021f92425c88110951f3644587cc898721e4261474f90f21d3a421c87910a51ece43c87b28f0f21e43c3480f910e45c23a4c8870e91200e443880e9003200c40047f190061fc23efc8030fbd1f4e40187d28177210c05d4833908620ca414c84310512136436885c908b21b44264753911e1d4a3fac88f10ad17863fa85e090831fd4432483f8fea215241ec7f5108120de3fa883690431fd4410480d8fea203241ac83f10c51ed641f87b49047218441e480790c220d23d5c8610f551d36444874c8f632224403478191121ec235cc8770d711d4e43886b88bc321142f044c39046130a05dc781017500463a980108ea31d44008474f8e9e00423a6c74d00211d263a480108eff02d402a877e839301640e44c6181ae015c8644779834a1de2627c08120711c5e36d871698671b6c80d428981020a22614c6db20392fe60638ffa95fb032c80946058dba1812181c6df06050c1636f83048ca71c643294275810209d2136c08104d909be040826e84e302041384af781023fca139c08104e515be38d856e8caf1c6432b45718e3615c22b9c71b0ae515b638d856c8c071b74301460b8dba182a303c6dd0c0d182636e86088cab1c6432a46598e321962328c7190ca10c0636f8300860f1b7c18342ff8dbe0bfa388c6db0e211c5636d87148e271b6c38945758e3615d212fc42904bd06f604081bc823b047488a49858dee418a40ac3bb20511fce02290188fa304746f747c7823a379a3dfc11d1bb51eee08e8dc88f4304746e5479d823a37823cdc4570e5d1e56334872e8f2305240e2478d81b6042a3bfd13300b91dee0a690b88ef301dc3c6474b8be2009a387c27f08df1f6c216c86d0fa110ae29e86f90e1d0e0e2db903286b3166c2ce84c50ae50c863e387a0855b0a6402c81af0706425c3dd88790fe5097e04586d10d8a1de404582a3071e0ab412f8321018a022c36286d106520a8c03e80ab0f22125487943218116426c3ce42dd8fea2052156c18104bf0d64045425b910e1e6a118c47908bd061606881370231022e08e808b0492092c6ef409d80fe1112045c25f011601fc38d8185004206f40c4817904b21af4366871f013a0604127860505ba1184011801508420f7a04ec253013906f638c90da830304746ef409d823a1c7c6f38ddb0c7e0c846fa408b823a1d2c12f807f0e32022c14f87b704e9022e12f808b04a6060412780c5013a1b34362808b0c4201fc38d8185004640020c0c25f011603141528afd04a6093c0c082c31c320276390871d0756097c84a86d10d8a0cb412d8ebd0d9a1b440fb8bf9212a08c40bc825900fe1c7c03d842b085a3a9c71a81b3055a117c22d818d007e3a540f190970f7e20fc3bf8753103e027409a807107fa0f4401380cf002206f470880391cb906f60de8ec0813b1dfc3ca809d0232034470880b91c39060638c8180855b0c2c74a423180ae0164716408b82f2096484a807f023a375c6f38dcf1b92016414c807b03520c2c1188df508de18fc6ed8e192272451c13b8dd31b8602c401a808a846301ec02c811d0e320a9457e8deb055a119c04e877b10f21eec4c2823103ba078c13a8dda930b0a9438c91a684bf097c125811d0492377a477c23b2009230e1d983de90df01147ff481197ee2fec3118bf4845b0164116477d8efa02723cec721033d1e4e29d853700e11e4605e871f21e6105c22d478d81a605ea3c4c05922a11dde2a285ce84bf097c040829f228e0b7433cc0cd2155111606691d486432bf422f42dd8e3e117a045d1450115097e12f832105ba3942190c1af035a1e748738e3684bf435408e825f064245f433c874b0da21b14196825b0e361c641ad84451d3238e4772805903c6035c1858bad0e6219dc77182310902167c3df84df107e1e54090444586b61b44362832d0e361c643bb856318c2111431f830b1d491dde1ad871b0e3223bc5d28bad0ace111431f80d71de212042cf84df236604823a5c7891bc119e6190917d04be096c08e871b1bb63aa47488e311d66016406b830b1c02) (q (ReplayFast.packedGroup 6 0x244c1c389330e4e23521c3c01b0256029403e807f070e46361b681cd033d462e37482db05de2204188506b92c2147c4be493392660db47bbc1cd0755235646a819e92771b7c835493780fa01fc0e7819e92673ddc8c6918f126e147c291893b231624ca8c7c6e905b60ddc72e8310a31b23ec28f8523120223dc8c5c1cf230f12842e74f77810201fc7ae8f9306b63e92489c01b025605448c088b102660294489872d0e4e0dcc1b68371070e3dda0a8c07d00fe055c0a8819a9eef020c03e8013010246144878947119e0ddc7c88f2504ba09e44d98ddf1eed244e03e807f214e23563bd81a09163006c095813300fa01fc8c0918702a21dec4588931230a1c9c0cf48b1a30e1dec03e807f033e006c0959187020a235447986e905ae03bc086836d05de244c3ea87d91161461e00d812b123201f403f819b039e15ec48f51858df21c4a8c0c07d00fe054c0ac819aa2ff1e64449517d8df2150439f8712a2f307cc0fa86d8a2ef16dc2ce517391c647128b8c07b08da203a8b7c107060d45b63758734a2d71134397516989060fe28b3c29f050645960f5826ca2c70a8c8b0c3a1070d3f863fc87fb0fae21fc7f0515b808601c28acc6330c5e345a8abc6290c5a189468851559b26454e2bc8d50a2a315e46cc488d911a21ea8a7c5791a0145262bc8cfaa28b17542fe514180a20ee2896d0131fc50c5637c912c861b0c343588314a277159c217513990da018230ec61d048144ce3b88088a263042c0d0512d8a724452893d127010d44ae33486029bd700ec6f551238cbe194a88fc40709b2447c02f512185460e1a88fd12d01f5446e0749082a233015c8eb417b835a05ec8a7811aa22b1cf48255113818605a4038510d8bda1bfc36c51058146028434b510181c604ca87fc4f321fb12041fc4ee588f63b9287dc2df06e20c0287ad0430ff543ce12e86731f3d41e61c09078a1d302640d1434d869a0c0280cc5470e2d3fee22285ce9ddf151c2e54eeb86a230a272ac105060126ae10982fe934b1cfc39748e3898a15ba465c6730e6901ce7fd807313561b6c38d88e31196406439748cb8cda232c775807500f2266e42f87d304f9249636d873b1ca9238e03b807b00ea01e4396837306e2232c471892505b20d943f7842d109a09fc0fc81fd13363bbc30289a50ba2191a144c2ab0511439e32d872ea1cb0d4c38950198e7a4062772c3bb07e926a639d872e85e30bc44c9c6b50bf9260682586c70c0925e63ef82ec92d71b5430442c98372172a039c96b00e626942bd85791326260416489070a1a25e2483c43f1d610b26483887d20c101ce039899b0c5e26a4773885f0fa601d403c82c3059101ce039887d120f1fac77289071325436e1bc8362a17f1b8c2f2843f0ada42fc32850d98a521c2286bc701064d01ce03989930dc61c2428f896aa1ab0da410d8306a1a7032481285c6a19f1d0439750cb80de05da864c741095a173a85fc66f0afa1cca4acc2d711630dec1884073a0c201cc4ac852312d501ce83085070cd201cc25083d708b625ac286852712f242fc45850c186d21cba85fc4270c06182c02183e707c617942f491c5004e163c092901ea17b0b7c18150b5894240da483c907124942ce21f8572a15f15f483950ad839e1722854c7ed20862a7a852c57d0add427e33986448123024422f49418bca1942483c07700f20d94897836305b2241c1ba837911c6250419783710e8a425e0ea83aaa12b10fc2b650918bd2009a847c72d0e4e1ab281cc06f084d40ce1eb846285530aa41c5502990fa1c22810c6dd0f2940763a1872ea03717a42f38026a0333b944c942c984fa232a15bc2b70591405e80185cca02739e41ca500383a602aa7ffc27d085a1fba7fdc9810af225aa7f9c7d304fd3bc60b3819c9ddf17943024eed85b20d92775c65f0cd226944cd8ee780f601e47704ee58af625aa771c87f0e113b862ea864686cf0b6c1c083669dbf1cb422d4ed5876610541f94ed381964752768d0d10ed53b3e2f586508b2b1654764c4c50ad93af633684609d6715142e44eb1898a163c2b6488b876614044454e3f8cba38fa757c3a103b50c5e27c8419025e0c5c70d4ead88ee1672755c099033d3aa601780608e9717cc3a54ea58046037c07083fb0c2f185c30d86d89d43155c2cf4e9f8cbe380274ec2a305a53a66396845e862f0c5c18e8e97877e0ef436c4e9180f20a548604e8f86e20bfa0e4c30b01a2072485b8118874b0ea41d2872e9d1711d41fa4e8988320fe2742c6c70e213a0616f82fe9cfb10740384e7b89020fea73ac469101d39c601584031cdb21b402f4e658d721d7418846a5854a0b4c33286a50e5d398632f86569cbb1f841c946ab8bca180a354c6ab0d521cba72cc5d30bf91f0e1ad829504b61f0c72b800b04c9395e1ad81af02f5111615184449cab19943974e019c021a62729c5eb0cad394634280aa9c9f21043e040298052018a725c12d00460fca723c1c51c8b02243b687a687730ee41ef4e4385624082720c4810a020fe271fc5e50cad38ee3c3876e9c73196c32b4e37a2f6122a71ac0db23bd38c620685b300ca38b688b81c4911712041f945db8eca1e1c86e888b00bd03e6069802b015e078c03b829300b201743b08763218a1f0c3a490af039243dc13182650de6176c13c835d01f1389e436805c9c47) (ReplayFast.packedGroup 6 0x16046cb52bb8af235fa4d4c6db13514ae635d872e934b1b6c4d252b79dda414c89a488d911a1c2295ac37918ad4ace1bc8c76a56320c4273526ba4d6346a957c4a1255b150c2e352ab87b2118a0f3c1e71fc54aa637186ed16e1182642688950e6908861ee82210c113cde7988f390e623cda953c67522d94a961ee8462a54718b46cd52a18fd63f7a94fc37922214a7610b860aa537147428f8d12a5330f1c8a25297842e181294ac171084605b2949c06f02dd4a4628e851f0a1233e2947c51314614a361c0912f2517383439a528985561a5a943c51d0a3e2d4a25dc0b7097541e63779078a17f197c85f4def843237ba18bc15d062d3a460d78e909c6302dc7184d9581b6365292cc47f24b1494e058925290270ebc4094791816a1e420e4c1b303913a962418ea4a4e31b9c938526380fa498a757c0c91d5d49060699240a48f016492342898e5a0a22777c1cf1ddd45663129158a4b702cc0445245854610d20bdc0d702f539c60598e7084c30a5413048578056215a8ffc46724b539561b88e54a3b300cc922461d81c647fa157c2af0c3947061bd905aa1ab0d0c86a418580ae0612429c73d10a5438e03b87190e3601ec87149418cba250210fc36f043d45f639e91c095ef04148ec435386a645f2153c2a715ed4a160248224a507248c940c07700f23bb293fc48524fb0aac0554ff3890213cc76a485f9dce07f47f9885ea4f70d5480a48e989424122472c07500f249ec47486670cb6198c45e88e511c2266c773527b80f601e432f88e5213e217c3e9807500f209f433688bca4f3005401183dea4ef179432e8604a4eb18bc3148c70a4e718bc3148daea4e3143425b84eaa4df1c0437f83f6a4db18c431586351b6549ae33a86731a2949a651786291451499e31186310c5e3462932cd1322ae3432893c02b224d498e05e8e42a4c342dc08f525f8bde009a92ec3b31c35496e1d7842ea4b3193c8b94c4f83e2313a893c0af224e01721e5c03d080217ec1e5525788fa15ac2cd52558cbe17c421e8650a45b0dcc3a0922c8d2700648f982df02151a4634880a90d25145628785150a36350a3afc75f0e65494e0198e46a4a31ee411645bf8b7e1cba927c6c90dae0cb23dac7b504053ede7e18fb70c7e3e52926c55d02f904660da8118a49709343025249832e1cba416c6e7105a139a716c1a7016a38b2923c07903c61d32922c0b10111490e3328604a48300cc07d523f8f0e1e7a71dc033016238ea91ec72508c51e6e2df879a9c5b04f4716805ca477198c8e9483d8b1a20f43cb5239904a137291bc1df045548d612e8fdea46719d41bd916c905720ac3ef82f2a4631b9c384522f83c6218a87bc29321ed48b6333872ea457097c3e341e790fa1f5c82841e583ce07943a952298bc61812913c7d705e548962b5844f0335488e3718732a44310fc328521f8cda0264231521d8cca1ab290dc37920e538ee0448e3b01f548663318602a42f00c402f83cb0f621d8a90ac6fb06764722909c66b0e5d384e16b8e12a423373c176520f8f620f22906cf0d027e3bda905c36d03b548261a5810aa40f0dec82d92058726480e4008898a1d30dcc87452018fae0bba4b5c96b05fd415e0d681af20ad47fe27c815b025947f60ef829b045912ee24584bb103547ee01f80bd00e1204e233842f0792202440951f983de0fd28fbc48307e947d6069817ca3e7131c1e186d8829b053409651f185420a140f8826e824306cc09051ef886e16528f6c1ad01ae04dc6f351eb8a6e3fbc2e351e9898a1ac4357856f0ada05e42148361231e19028f3c179085215c28f1c08f08bd47860bc8360a3bb10a432051db8e82372625385ce904f04b400d80aa8d671c0436c436b8e8a0daa2fecdc9084d0bc61e382f109ba1acc35b85fd23420bba178c827105621143ef82f0a3b30ccc87d51d78c8242843994ecd8e323b3415886928513179471f82890ca1475621f8460a3a7178c30151d18e4a10e422f51cb8ce2176432043db87a60f6c01351b7869201bc0b9513186f60e524bcc0830102394a48fc6f7239124664bc884e843f01f4040866b043e0a3a1c7c38f1232465448f49198af624624ccd04509d10e3e8ca838e92eb020c03e801f002625ce70e845c92c326642bd897292bf0da417f438f871e22c44af91b712c5257e1c788b10af615dc4b0438f871e25d42bd895e92fb25f42bd8960871f0e3c2be91cb1203020c03f8570871f240426f9131014e02941c7859d2399473e37b8710a39b0e047d351cb8b0e16144be51c98e7e1c42480d1951201470629c9184a37b01bc0ba51a78106020471f807d003e004c32f91a6a3730e0487951b78af225f28dac6630e5d463603e807f231946ce32b86590cb61a628d8c66f0e6946be10d8604a35b14fc28251ab8a4e46a607a906ea32f19948cb51a788c2117c25083dea34321143ed519f80fa01fc0d0519586da01f403f9194a33b029c041807f116216742b84901920215ec47d519ba08644d28ccc87d0fae44d28cbc08300fa129c22f519583aa067a8c9c6f5209d44c61b6807d0036004c03f834f068644c28c8c25d06ca190c8c7c84d0fdd430637490c0a3031fac3f15047a08e224a860c31112671c243ae888492271b7c86048d58966117a458c08300fe0e1e262857282a322c400d812b021a01f403f918102a2))) (q (ReplayFast.packedGroup 6 0x2232a28c57b1a653b8e89b8ee311252b1e289851f158d246648c91449b9f07f416b8dce8e1f0b5c387544f84160864013544d85ae1bbc3cc53eb8e024faaa25c66508c55126263910ca88f36842bd8d4aa88b200c3b55443831a1172a20c219060950fe3178a3aa67315e46ac50298dd240a226ad33909aa135c9b9543d8a4e1434520543b9afe15e469d543986f619cc9a4538785de4e1c2745437923e368aa1ac77d10461632a19d4331b090bc607a82f0a86715e46a0521185ae4842a18cadb0af22b2a6e7c6f51b9e4c7aa17c1fd16cd50b604a81a2a85715ec6a3542985ae03d4177542785ae1bd43cc542582f2067248fc351123d14f629e8714a8470d2c38a542186aa1c526afc5810b0a357aa0fc5770af62b22a0ed1c120aa4c7a585c6ed0dde2c2a387c1fd0e1d28fe2c08585147d1826304941b8baa190a967c1fd259e09faa0ccd8b0af23522a0bccfb0af2338a9e9c57b27a550462bd9410a6d315ec9b454158aee29e29e3c57b278d504e2bd8b5ea82315dc69852eb892a4baaa07c505281b12042cd540b833a067c023810aa813028c2ce4fed9fda1c229c5d38b1a7d14ae2958ceaa80f0d2472a5405868a3952a01c21b0c0d500626386d8a7ff04241118304a7fb1c4480a86f90a994fee02581a0a7f30d5438853f787b6180a9fac67325c54fce19f8714a7e31bac6794ef182d63bc29f7c6730dde1cca9f6c4c527314ea62be93a8a7d70cf483b53e983d609ca9f3c5e30c0d4f963319228a7c7198c30553e1869e05da9efc66326354f762be9356a7b7087430553d1a7a24f0a9b0c51f0a46149c512470f8e1e0bb25f9c5790af62fca9aad35526c14f661eb8602a54b19a404a92a4a7af1bbc39a53d58bb219dc32153d38aee337a9e8c5210a4a342a9e7cc070a3a2f5a9e6c2d70dd20c3a9e5d3cb19354a1e9438b53170e14745b15287a79a4a1c2948b42a79b2d242918b58a79714a464253c997ba148c5e653c58af615e465a53c394be28bc28e8a3ca58b11f42ce48d580fa020c04f80a711a94a469e293530aee2d5a288d3c325224b1428853c78aee34da853d3c32522429c51e85151a594f0e9e493c727854f266918d430a2e33829e3c50d0a4633ba9e2d35316b14f0e685850b1ad51446696851119d54f0652b857914794efe0968322a77b17643388642a77716142c08b64a77318d45a653b7972e4ed631a8b4ea7672d2431a8b84a14f14b4289852914413f3e04f81db214d3dce9d98fcf0b663dca9d9c5ab0b523dc29d8c6e90dce2eda05fc19d034202fc0ed5301a60211829d7c21d0c0d4eb607d90b103894eae371906ea75319cc91153a7848a1c429d2c6ff04764e8e2f18620a743198c4d453238dfe4c8a9cfc375273b481439a539b8bd2178c8fc53998c424e5e24183f2a5b719a496d5395a5c64e4e1bd9204a59f4b3c3e753918ce619043578734872f06e41cb538f8a8230ca9c6c54918654e269c4938b8af615dc69a5389a6b634fa9c3c7d7105d4e169c2862f0c6a343a9c2cdb50c66346a9c1c1fd1c254bfe2c092fea7032ff41bd8cbca6ff1bfc2f786d8a6fb161c2c08d6aa6f70b5c83753798b0e358a9bbc5e9041a18129bac6fd0db14dce8d09144a6e30dec9b785af0b460e54901905aa6df0dec7f192f710f6169c9b6cfe920b5428633b9315214245b298ec66326394dae5ed857717b94da6564857715954d9e32090a124454d960fe936386f6384a976d2ed19314d8669c85771a854d7e69885771a754d7698a90a126ad4d6e2bc857b1b054d6602883dea6af19dc3758732a0530b5c4399028a6ab15ec2bc8d86a6a715e42bd8b7285e314941785351896e1d4a9a7c5850e654d3616b86f30ea54d2e28f8b80a123182c30283dd212146868d082f2a693481497153478dfe0ca29a2c5410df2412a9a1c57b198d4d062bd8daaa67f175416b86ef263e1f6c3ea88450ea613448a2484990921f5c17982ed09b6264a99ec1fd20db41b47f1533b8af632fa99cc70910fa21243eb914509b60bca99bc73b26494cd638081270a094cce25385cca66306e41cd532f894e171a996c4a70d594cae2918fe2a6530b3c3e2532789461ab2992c6fb067e1c42991c23b1251418e2a19062a64307f498fc2d705d94c7639d86aca63707e491453198a1a147c6b1531783fa0bca98ac5d90cee1902989c2490e214c468d886aca61f0b5c98745f58cee2cea1e1c3c30be94c3e0fc82eca61b05e4471488991122262985c6e30dd636ca836c2d720d94c2623984b2a60f2a7c17782d71751489e9138708a60b18bc3198b50a607044c8605301a38a11cc23152ff8b0a356a97ec62f0c62347297dc7ed1dc71b8c77152f9866e0c8a97bc37b22594bd6010802304ea02a48e252f382f23bb2978c0230032042a977c02121054bb62bb8c9aa5d7129405552e98db61cf439752e7898e009a89fd13f0e114b963a085c6a5c71bbc1bd8734a5c303bc0bc81a0912f225c39952dfa0a6388a683c51f0a46341a96ec51f0a46342296dc3d723a54b661bd8b14a5af032c25952d588fe1a5a969c6eb0cea1cca968cd530cea3532967d04305e54b36597837b160d4b2e33986771a2d4b2633986771b494b1e33986771a9d34862c085851a414b16289852919b9489e913887ca587132436c52c18b0e359295ed2bd1b554afe87a839aa57b) (q (ReplayFast.packedGroup 6 0x7e4139838901161cbc12686a508aa126435181a10346166c0bc80e90372401c36c85070dc22e1c384887d110a2004a899542970f47345c394f0aa27549ca9283948f1353e4897952c8d4b09341c4808b08be560c0478125099203f413981350372062407686cb281e141c352838903f2090c31087892b0a544c9a185792a6156163718709110a20041cd94f920da17d2ac1c0fd049e4f42ac0d57d206155fe33183dd27b555f633185e50c0a548cabdc439057655e60419577859e02aaabac6ff04764e62915c24f048648aaa79c8ed119e24c44a3950f13652e1e94f8b8696371d7c7a694f32a3a0e0458d55738646090c30295718daa1b1c193556f86ae01c412a548fa91e05c2ab6d0c30ec55276371949caad715f42e553cf86f227922cac59501554f269e493ceaad317a41078604aacf02840ed55658346067c06e8870aac7013c08551a38932468a9bec2e7210534869be8d211b0d55861bc9524a8033c948938f0684471c04a00421184460842aa8c3710346067c0809550aabf097486d555d84ba09eaaadc58f2ab2062c2e554a9a95214342918c86aab3163c47155578afa1cdaaaac53b0b1e172aaa9c6830ca54b0e37e92c2aaa301fc013554f8bca198c91486832a46194caa6c2a72a81552e2bd8aeca9af1c9c0d151cda9ae2f148e68c2caa930de4a7852efa5de09b2a9ac0832a69551e1bc836095532a942bd8aa8aa8b0e1c7568570aa871fac3eb8b1b225e44d45824b1b963641b45ce53ed8d924fb2aa0d4a5102952fe0c194be8d671314359553f853e0a94329553d853e09b2a9dc25d06bd54e60288602a4b700dc92d553781c604aa892c19f224a068aa9ac3b5004d541ea838c350a46310aa83c51f2a0d534e068811aa38f534c6264fb7a38e022a5c3cb7d170e3edc5cc5533825a0ca2a98cb7d15c63194a878d96a7934f2429495148eaf1d5c17654e38e6e416ca7145658fd621cc2b28360a93b1bb4a4e421186e20842962d2c50ae554be24083f4aa5b309c3168c1aaa27544c56a49598dde2562a95cc230b023082a94d0830339549e1bc8394aa4b0dec5d28577174d548e2f286631282195c0f594fcaa432bdc16f8876aa3f10ec22d487790ee0c8aa8ecbb90b022eeaa8dc0a907e954667d295179f7e1cc47e04881a63e22044ac5515978e2f3428f8bd6aa2732946268d5516c6543e12e94c6842308447b0950ea9bb1bfc7af86d8a78753749e1551185421882a87c101060154361bc8b9ea6874d0c65254f38dc61c243af887b0afa3fa476494f2aa171fd4321550987663d82a83c529185d5416194950381ce1b62a80c70125853ede2c08fb6a9ff181436a82fea9fb195c343826ca963181436a85e70bd20c147d3c101004d3e5655d851f15693d8617082e3004d3d7e1728f608a3b2b14576851d15a93d2e7af8f951e963e9c1ad817aa6d34da457653d1824a05b27f6d4b10a553d861738026944b289450f852d19c12896293851f14493d363718fec8f133d847cb8f8f1f521e247a6475f8dc61d7a718c1491c614f0e6168381178934862c28d60949b3484526452ba7a24f0c2958d42a9f7060c2b954f9978219dc5df45f58bea2cf2a7bc70109920b9c36c54f38e6a53cc39954f5a1060682a79d2e306f22e9c2c08ba4a9e331bc2bb8c64a9df1c0483b54ed8132117aa75c127064553a60828306a9cf1b5c192436386f24a2c1b154e586f20dec5d153cfa79e2f9a9e5c51f1741331e9e58c95194a147466353cba796148c28f8c8aa9c71bac60954dba5c6536c39a54e186f20d7a526cd230b0e34ba51fca3f149a161c52054df983a0e045da54dd86f6536e1bc8bb0a9b30de41af8e0d0e71535e65e8581198d53563f28892a9a715e463254d18df6532aa67c0df01c21b62a39c6e328e5533605181daa9970b9c19254c9839602aaa63d13506f24b7aa62c1db03354a5e2f28661252d530e06e819ea9830de495354bf899a15baa5ecb0507022c6aa5dcb630af62e1aa5cc217051d528ea51850d2946149c50851bd839e049c19e91bc9d67073c75954b78a3628eaa51cc970a36283a285d4a30a1614942878cf89d67128475954b58af233faa59c9d30a5e2d0aa58d4b10a46149c4de54b1956a14bc4df54afa95e148c2938a2aa95f339c2978a38a95b148c2978a30a957006ca4054a9990a145c64b54a788921cbaa52c6fd0c41528e6968a3d0a3233aa285ca2f0a16292aa50d1010339527e312862f172552763758d76a9372bec0fe8b94a93311640d0549787660fdaa4acb9b0c622d4aa49c5d50c8152463138dbea91f09440b7503f8b0e40faa46c1131e914c4637188912621422e0dc908a95c315e4570548b8af22dea26ac6e709a9522637f8620a90f513c17f548586f60e4a25cc4b9096e329a81fc4bd207d520e2a290c8a30f14dc8c354818026042c8cf547f960207f45cd547d86f651d2a3dc543219151e637d9062a8ef12840378545084d51d6339939ca8e71bb43778bf0a8e3480c39a546f86f62224971546d9c922062a35c6f728d1125e24b85cea8d31cf42a1904aa8cf1cf42a19186a1cb1cf42a390e48eef12843bb54658952125c05554638a5a28d2a30c5131a49517e22781a0a8bb1bf436c925f8bda497aa2dc1cd069e46f2a2cc06f04a9515e2bc8a4ca8ab1bb408991c128a72bc4274488d8dc6) (ReplayFast.packedGroup 6 0xc02ab7c57d240d55a610d85e305fe1cb4302517fa2fe1cdaab0c71b1351554e36b86cb0a09553e2c6817d218620e2aa4c7190cbe2692aa2cc6707022ffaaa1c23b0dfe54c62f58620aa4b0da4a92552d86d2086ca924443888615b2a95c545215941a61979068aa4b0cbc740551d80a254d2440c6ef1101546e65f90df8af63272823c6ef208e416a065c07f0196437a27fc4ff09f645e28c1c0552305546601680d3016a05f4ab6805eaa2f06d427294d2aa27104c445550181a606940be41f584e209b40fa8650a9ff16ac0d58790a23f00b488f54f389b20f22a78c64f251153a62f28652a91f523c3fc54e39f160c2c7d254c58dce41c2a57c6ed208e44da8f0c2db23c1523e3f5945f85b20d8288bc4b709cd070e05a81c3222e017aa00c179225d4ffe3f5835ea7b304dc1ca53d18bca19749ec53af8daa1b1c194539b85b21d4a25dc02f09754da616d8377061d4afe8bc8274a0bf04dc82f51d58cb6554a8e6c0991d79471e1b894e8a35f0dc49ff50a38e8a428a110c66d0441453632f91d49ddf1cf4777507f8cd655a20a6c0db029941ae37d873d06823cda2edc13b0bb5415e0d29056a0bf069ca695007880600c402f4fed8086417a7dad2bf153d0b1616282b501553e46020807093570dbc4d54f578c064ddc1ed4f4b86de1cba79bc5470e253c9606591289caf0a9421a4d07a29a1ab25c3c5e3235d2c6e03781270a7e05ca48ec2e705ca178c1f283db275e3d7a477cd0719ce14a469f48879e6a3c3409c8f488f8b160482d47898096013c0cd40f98dba198c07c8371043653fc302834306921b3436a90cf27fe3f3ca5840f9858603e21acc379273903e633180f9094e465c3a082cf02af450c6fb86ac824301f4041846081f3198c07c923b0c06179c772815681f303e4166957f0cc64ddc1ea81210bc617fc36386d306b215541fb951b0f1204a4a9785048f130904167956e824303e4090866326ee55fc16683d506b213340c18573086e0aec00d95768e071bfc11d850382520ca2090c6630c0a07e407c82cd0f121f1433193770f1209cc38186052afe0b3407c83d506b2033c2aa86dd02421834281957506ae0e247ae8f931f4a395c3cf911d21ee23ba281c4c90dfa140c09480e506ae221a281c4c9281d04861ea812107ed072619382450659048633193770f121c0cabf82cd01f20f541ac85550dba132409080db025203940e483890116140c36c412189be198c30280cf00361b740908f5f20fe5402090c66326ee09cc1ab83891eba3e4c7a48fa51cae1e7c86e8121061623be1218f8a91b73d7ca8047038cc618140fc80f9059a1e2438187c5a50e331c2958fed295e543ca8347038cc64ddcabf82cd01f20f541ac80eb01d2038c3e285550b321c0caba835707124e5ca8c47038cc6181436e870311b60aec1c548db8cc60934ab9470386ae1c0c443cec50db11f1607580e30aaa503c38086fd06ae0e247d2952f23ee545a3c4c6630c0a553c772952286b3009cab1807f00fa027ca6240f9aafe198c9bb80f90c061b4c36686d50bce1f143c4802703de01fc041835912011f1607c957d0cc6180c2f3923b0cc640c40abce8b08b503e6abf866326ee0f5407c86d30daa055c3c49535004e01fc2b9478981fa52fc0c180ed0ae6049421b859c82af03e41ea957f02ae006c9cd415781f217fc1ea86632122055c36386d30a0e1444092940e8957048c19441578cc603e42ff83d5212203f42f186d50da6055c0768663212204941fb41c9889e07240d041578cc603e42ff83d52122178c36386d52afa0b340bc80e302ae0cf41948327046e0e2a0abc15726864da4aa484ab0725055e371870910fa22143f5880102ad05ee1bb839282af055cab0839282af055c3c4875e82af5474897952a81f3198c9bb957d04e60b34302815700fe01f4041845f2a8a07e4a7980f901de05ec9438cc72a0e41ac1798379253e1f547f4835d8aba41ca0bdc17b0dc6489a0bdd35311b503e603e807f03f2066c0dc87c5014e166c052838b010601fc07c833d02f63e947c98fbf1f6a3d741ad8567123905ee19e80a50716152c47794ea81f3029c2cd80a50716020c03e807f02a247340cd854b02d61fcc09a84df1e9607e458d86e320c219bc398887b1e6e3d5c7a28f071f223c943ec940102f60d74057802b110e097407c830e8f8b4a1c663950705b20de43ab46a5997215dc66044ab8ff21fdc3f58fe9238e538c86d825d2579055eabf866326ee0f5401386052afa09cc0ab8727095613340c18573088e10dc8a195788957033c0e484ab0a9614442cc86a5049a3e4c7df8fb51eba11b40d8856702fa1e8c16e84330c7e4e5c7e046a581fa038c0c5948e8957072407e84ab032e093c12693d08957117c24cc49909561f120e4c447238a11fc8474157aafe198c9bb83d5004e03f40ab84cd0306517c2b94157aafe198c9bb83d5004e1814abe8273059a1a942a58511200e055caba83f682af166407e80cf07122e1c0d0819d08aa07240ab81551e1a3e947c98fbf1f6a3d747dc8055016e11b474841c9871204d412681731f4a3e4c7a48f35048e07247c54b8781fa2e1a8e6c24d049e05ca803c0fd089e06845c3c24f049a038c0b946a5aafe198c9bb83d5004e1814abe82cd0dba0494ac086a5067a3d7c54890d68d4b009c09284c901fa))))) (q (q (q (ReplayFast.packedGroup 6 0x117c09084a107ae24242bd89970c5e264244ec8fd113a029404f866d233a0764169495180fe020c2b8807d003e004c57e8972920324048cb897c9203058448089870c6a18a44a892db130525863348b86928f01f403f819a921305844b7862f12d1227644e890892173f8c8268fde921301f403f8947033522c68cb8962913b22744588961116222740b0862f0c6a242c48489009217242cb198950921719a4b1f490182c2261c317897e916322c404f91972c86076a458c09f1162076c8cb889d02c2242c04f88b106e2076c36f80a7014a020c03e801f0cd2117c1c58fb7201522c64808665116222740b0890b921618bc4b0c987128715e44b74901871e549436f80831201242e4bf89098af225a2480d22b074922c6a96838e913b020c03e801b120246742dd889d1d32520244ec161233a075448085bd00fe020c2b986d30d8215f4458871b03720dc4397896111fa020c040889d0cde196433489431ff22424339890a928724fc31789429ff356b48e04fcb90fe3f9a47ed19723392276911889310fe3f2c44e8fe711f93f2e3af946f29452586052919d03aa0e2c03f80830ae61b5c364801b116204b41988326928f01f400f801b00260074aa8810a8ac7199499341618ac62584009801f003a006c4a391f9014e0fec21585630e7e1be40b08fa0928f158c053801f0dee251c1f9891f02c23e8438889470ac6027c009891f0dee029c00f83f302c2076c03e807f0336006c9044fa18e4e3f3a0b0c54120961c543938161233d251e48f8563128e3e8403e8549013e076c00f8013003a55427d0c6f72845251e37b89470a9250820b0c07d00fe05840cf49478ac6027c03e801b002601fc0ed96408ac7029c00f8563062a0fcca3583fa8ac7465c2b146958cc225e22b1d195014a0e2c34a8fa1128e158c4984f638cda3fe22b1c9b3136a029c052808300fa020403f86970ce60de47e590f31ec6233c2b1898b0ae20dcc0cf866d0b76117a7d0c65f12f11a5605380a5003e01fc1fd89ad2ab2262c7d09197136a188c4d1962513661a543389195121e0294041807f128e0e341bd8fcb0ac63d8a7d0d1972c9201fc053801f07f655644c589ad014a26d431189a32c4a26cc34a86711f42233c15f94b89f43176447689310106020416c825d2322158c7d05649814a027c16f9649066226ac8cb82d2ac9326b4a9689a30c460b344da550baaba0974a8587caa97319ac10b92292971591e12e95b0ac8b380432a564386da52aab20c10b0335235633488d52c7f0f5c09054b9a97226b4052809f05a626d433582170c56182c1eb895aa973029404f807d01024c9499b87250e4e52e4169563d8daa181ab1dc6690c0958e63349228ac6f1d0c4895635814a0e2ab19c579129920e6b188838a367029c0528083010246cab18ce49085d58be041807d2c5b128422f562b814e029434b89850d35424633490909d173b94745845e85d3009401182e8ac53084c8e356278cce26a2162c4370b2215b215ac66d056a0b14a32843708bd589604080831c7d51c61bc94712a4d588e391853b0b9d588629f90caac3f1894535561d8dba1b7cb0dd49f171218a45c6561981a206d408d5617a37e1882b0ac47d090a1942afbd5f703a65842b09c1d50b95584639191eba3d602aab07c76d23b158360d59252a69b174c9a6560b8366534a803c0b7200d58260e78dc8ac0f352c94d8da0ac03148cb0056059a064a6c67156038fd644ba0abc7230e52055ab00c5291a7557fe36e88c2abfb149c516862f144d57ee671862f19d157e636e86db2bd147ae2c991eaabef1c8cafacfef0b9d57ce3148a64abe334f42968a36abdf278c0fe8a66abdb147c2938a5aabd7147c2938a5cabd3352c6ab95e78c4635429f0c1cd27c12c6e19e8b1aabcb1b74af286290c5e3512af2c6dd2bc735243128d4eabc31c8c39490c8abbf395c35650c9895a434c86455dd8a4e290aaedca6d01ea2e52792c68b1e49075e39184af03ae173aaecc6ff0659575e16c95d584ba0d92ae9c6610bd6194aae8c4f310290f061e085692389573ea678026ab9b085c335860491b7236c0134e57890a395a668c48508fa3b3a556caad19a2097461355cb8e361cbaa29c6ed28a61cdaae4c4b70dda44dc2c2850928a54eb606881a72759571e1c082db06bd47562f591d4ab8b19a430555c386623a02ae0c4a708b556fe3418eceab7b1cac0ce55bb9aee29b42878d50845f0a6411754e78d92539aadccc2707022efaadbc0af00c156d61558274ab6711d41fc55b19fbe0ddc63f55af8fca20c418886b709d556b69019130a56b4ad465842b185621a5a906d20d029204f47a455ab81ae046aad4c0d702f9569e1b6819eab4b45e413655a387221dfaad0c41324b9567e015805eab3b1ba43738bc8ab370b6c1b05251852649423bac80d0ee94fce37d93f2ab330dcc33092e8ab2f1cf42e74e0581723812acac0e30259564e020810aab23030c0ed558f9b36351428f8db2ab1b11ec1dd83faab17184c8fe87c1107e18daa74c65d29d1562602b8059062549469239250ab0f036c097520181ea4802ac2c12702e9560e25b90290bf241b2ac0c3ef1ebe53baabec467091955e639291d28a7b1be429e4e858696086cabc82ff0e5a1c9c7428604aaf31b2c36a87110e4a1812771c5131dc555de7b0802701fe) (q (ReplayFast.packedGroup 6 0xade077918a822b2f7437e86ff0dee1b2408a85d71a5e0adc6218adb20c221f43f59670856f1b2437f86fd17ba045415b85d71a5e1bdc286906110f63fa4186905b0ebe0e0496d80f918da19cc190430d8d921bfc37e8bdd022a175c69786f70afa0c341c092db01f230d431a8c6c861b175c364856f02f215b415b850d20c221ec3ec86cb0dfe1bf45ee81151a5e1b1c7a6866f1ab2360c11393cd061a2c8c08994071401360e96d95409ab31434830960310f934be69d8c672a8a4c64830888d10fa15f43f594010add175e08a943b0dfa1bdc2eb8adba5b614422ebd06110f63fa415b8bdd0dc2596c2eb858720e60e042bc8c428baf2b6c62d887b1fd221f43f583810e6a571c337825704ba53a46c14321a17e31aa15bcbdd0dfa0adc65481151ac60c846b3965b15ae591c6284321822a1bf46b1927703f22f7415b8ca904364d8c5b342b78dfa31445ee838105b6045437e8d631a461bdc37086cb210e596c5b38ad7056e1f5c3f591351c4607e412e92771acd0ade3f1887d06221c2408685070a22516ca1e411597ba1bf437081150fc61fe443e88910e1218bc7f282b718a243b41668ca8856f1b8438486cb0a1a3f9c519940716b20b5c08b83811885045e18884e520b504565ee86fd0dc21fac81f8d2f056e0b6c1c08d590a1a12dc83090c1111a3d34439887b022e04542c385d50bae1f64187829b04c7571c8978263064205f26accbdd056e0e0416d86fd1a5e1fac36485791ab24ce409a912f02f215bc6f3857d208d379e43080d71bcd4ce637e8bdd07020b6ca1e8a41218222347a68111021e11c4aa7912e856f1bf45ee8d2f056e4ce42bc8c5aa6732f7437e86cb18a2143425b966318d61754814940716450ade37e8bdd207e34bc42c933918a22a6c25b919d0dfa50f4830887b208a2f7437086c91402598c0898c6b09d215f42b68429086e524c15b867318d94ce637e93390dfa50f48308bdd28ae161c62d5457896e21ec82286e109d2044ca2b4d2f8fae348cb378d2f149a12f462186e10d960b6c1c0966d22fe28cc2fc9135280e2d62b37cd230fd61b2462183812cda28ccb378b5928be05e4962d2c50add59be3659406acdb0e0416d81130a36430281fc7eb0fae2f7437e93212cda2d6481f96631a7e59ac621503f9a461b2c697903f0a3659ba81fc6e10d96418443d9045207e59bea038a32acdb2f743eb93210fd61bf4b368b670a1a4d4c5ee86c92ce22c8ab36d66d0a1a418443d9045096e21643f58bdd0dfa1bfc37b86e10d8e1b2c364966f2cc659c463594070a9e280408984e90afa52fc2b6812f08523d24a4983430e620e247a75671a25e0e040bc90a5111959be2bc8c5b2b8e0e0412b825d1e9a4d6c3379122acdb2f743f586fd0af23564b318d6718a259ae12e95c6acd34184b33c37b17d32214400839297bb1bfc37e8be917ba1434b338bff0c5e30141668bbb20c2221440090ed174d599e37f86f725b62f3407c86351809598e32f86fd0d92598c84a54a1a94205b2b32c5d52051598e668859cacc30b5c900887d1fcd597e21f8e60a9db19b4a76565d9a421ccaa85c6d50d8e0c92338c6710bb2542ab2dc66b042e48a2b2cc469036e203a80ec36d20393a6674c837b070227da0c2c30b030a42dc1175657808239f2b2ac4690166159c0be87a3219a0b743b8842f000a0222933c2a50d4e0b4a73ac0b91ce949961b49068a2b349948ac92671a3d594e348869908fe195ab28c4392c91593e289851f192d59361fe881480c300c42018060ac9711d40b080aaab6b0a946fb5171835645c2894c0cd2251193e32795b48c3f40ac3b3806284570c2c11546198c32187c36c45698b3e15a42b590b2ac93197c76756438ed2208442e477f827a069c000877eac8311ac14e90f0a2530a94894563f816a052402f563382b24422930c30b24c208bab16c01900e11e4e3c984b2abff1a9c25955b98bd6193c31055ad881e02dc234918287f7120c1fd553188ce0ebc218517789e645daa86c3af0795540e0729502a9730034007811b216e08b2005c11b001608b2a51c079052a43c2a41c02f00c302dc030548182b621ba1e0c47d078148be03c922ea6c315ac8184e4f8d02393c1164a25a152517a295c52b144a4d8429785291465508e293852d1a754ace9598ccea7e34f0c9e7c9630c4a3cfe79f8bbd0702309279fc37b06f22ea24b1d5b906f6258a27bc4f709e21b6277fcf6d1dfe050479f53cba79e0de44cb837b27954f3ea6f851f17760e0461150d79ebe435a915c4c5212948463808504823f04f408f5209a2f6017a8fcc04b2bfd42f637b90258d0654c274cd3cf13cd25be5878a8f03fa2ffa4a6c94d0e7625bc82587110b6a0d54279854c970f2abc1ca499786f20dec5d34991818e3e424c3c3772705260e25b945492ff17ec671497d86f654324b7c94d094e25ba4b9c65b2a7d25be37c8eac92d31bb49f8496386f22eaa4a8c0c5015525360b0865b0e760b3c8124943802e00941ef478d809e1e32458c6e9242122760e7948282c322744588160921307f4a8748b18af215dc458416182c222742bc890882c305844a1889c82c322740b08635010601f42bc88d50cd258b44a64901820a467a47ec33321792276052809f00fa01fc44e8901033e569c1b988fd05a522764808161010601f447e8951113a) (ReplayFast.packedGroup 6 0x449639091249b2b1c9caad4a21802a3652359c71b0d65142e510850aa65f147ca1e532785ca4dfa96cc73b264d20f641e94d2a4bb205492e845ea4fb194432b848324f946d68fa923f2481445605881c49eef06b4ad54e798b9e1c9422d43a3873a0e8c3974ddb8d8e1b5436693da973319a42508b9787ae116a5c8c741265d2e2ea938e792d052e0e0c8845e96db0ddca124b5f8dba46d25a7c35527192cf62168280962b12c44efcddb084d260e0bc857291cf0e0416d94ae912f0dccb13486786da3dda277c4ef28262e0a418c33b17b913be5c58b9909de0c545b644ef89de219c5c58b990e7a239c2be8831264a247c8258b15167a141c2a38b5f1306277a418cb4f112e20c45cb4867969e2e2c5cc8897172e1bdc418c62b172113be2778b8b17321cf444b8b9728d6150c9928b910b9e3bac58a86f3090e2cf496c867510cd13be5c58b9911ce15f40e781d513be2cf488a86e10df61be458a92d916da47040898893208e20c435b84eea22b239c2db8b8b222a2e62a12c2db2325480e376837921da480c39b53b78e8a3fec5ee52f98942116a5c5c89717162e5a94ec0ef28492b6e19b8bdc91cf2b6c44b88e70e7a4edc5cc4adb91ce1cf45cc889715b62e5a5bcc3d725392ca611d92f891cf225c5cb96a12d3a2de429c85432d462cf444b8b97169e5a7c3348b6d0dda2ca41bc88670cea239c5c88023274f1bdc2f19229274e4e62433c73510ce1a82473c66911ce19bc33a8b910dee474c2f1922907aa0f7431081e9004d5a8e44b8b972d3a150c5a7862b123e2e42b4ed69d2c262cf2b4ed6a313be225c5cb82c92d3a2e6482586fb0dee2c545c8867528dd5a76371969d227d5a9637b904aad47225c5cb948d2d432e645c5d3b715b72b6c31792db171552362a383550e2d2de62438b79276b073c2e64b7996be121c2e389df112e2e5c5bc8b6d0a7214dc9da8b9896f3121c2e681b9112e2e5c0ea8b3d291a2e642a18b4f16f219a4b4fc63117152de624385cd0db6137c2bc8b790e36492440a845ea91b5a7c7f352138dba484a956c51b2919225eb508897255a2e6244bc4a7112e1d049978507220606e45c8853916da151c4ef96a321462cf2b51c6f1266e2c5496c81132b5e1fec1ca56a1912e440c3a084a70cca239c35691430d1210d2956d2ad169e1c1407c863317155a7e44288012a4e2ca2956d2ad1732199425688970e82239cb4f86ad2286141c29b866f16da5a845bc85870ebd5a8638d85cd019202ac23f85710ada1b040c5872ead3f12b444b92e4a55b12b444b874125595a762938b5ea66739e4a9351038e824cca44bc4a70e8219943568897173215f433791030a0e1d7a881c6650e82239caef4897862a2db433286ed0e825a742da86ad0cde2d7c2be85790e662de444c871b25d20db4400910290671bb425b84e71066225ab4ec6650e82239c25395dfabbe173ab4dd69b1b7e19dc6e0569b8ce619d46de55ff88f257fa43bc877025516562ca844101555a662f585ef04e95a5e2f280f92d2b0f5c90c54ad8cae1944155869892271d144894a219442145ca564a219442146c2938cdc9443287c2868a20ad27013c1ef56918bc64dd2b47c0c903b55a360898312ad17089c81a52519ece3d0409e8f029d033e041ad8f82866b0cd474041e383c64942b44c7e1061d5a1e0829620a68b0b6c4394775806e0f243ba808888574d1421589f8a363174435791b10ca55a16b2f86d321655a061bc9061111a22142d39680ad0714b483056819002549a8f6d047112222643eb87eb10022a7ca9391ed2a8d59fe0fe9199a3324182b3ed19b10b559eea858620acf30de489b56778e9638e2b3acce30a4e289ab39cc4d0af631bab38cd572cdf15ec6d65663834e0712b1ec1451bd554660a19518ac071b5417382e507b64862af8c3d72b8957b602792f107bd551674b83f2a9df0084012909107bd5376084810124bd524602783b8a8b719cca0d4f7786723ddaa2bc46d0b561632858c1451c0a42c46f5511f81a6447a89dc46d227550ee11994eea81f09749de52e781c24b9a8c7c33d046e0e14a754ff1867a049c380823b20ee3fc419486d10d861b541f7940f29ba076403381748c87190c8c7835ea803180c35585e726014f6e74b83f6a6731d047ab4fb78dbe3d847db86d8a0ef1bf411d907729d6049c36b85051bf64a3e24082a3015549eea728bb6a4db195c227828ea2b34564936922f0c6618b46d8522fa4da48bc6dc52218cbe4882917c5f724da5242906c02504da09cc1559254a31717ccb2f50e782ca264284bc73b24f541a61a491c6a0ab406c303503f8cca433a7abc71921cd1c567ab937720360f6c9ed45498a921bec38a4f4ba63e41549714e518d0e39421b7c36f1ec20c12795d63d210d3bfe1b49525009a41a2199c2df0666041c1814ef786e60672779c6050e5a3a026f3c66d061914861b782132b85145628a85210a4e14b46914d6babda57c2290c5150a4235aa6c2c4a108c5148628a85211a59360e7a38f3302723c2a697cd5d0b0a360252fcd5f1b09292e6978a5f147a14245254d5986da068a443c8871ab23cac0a38ef69ab3050409d8ef29a5f34bca1e8a329a5f147c9474bdd8e8a0db484b4adb972218a45cb4293852648ba2ebd20d1dfd11be0bc835b0ae610a4850432188de0bb2186c6df1e95))) (q (ReplayFast.packedGroup 6 0x4bf2430c8612236344c68f8bd7187a33ac3778381249b5d6c3f8924caeb7226439a92a7119619bc68c96bd1a3949361c086ef225e571c0bc82570af6342caac968519f2347425b88cb0baa4d14448511b90c25c8488d95fb07024934afe8527020a0d2479883892eb65d8c31792dc9e63135c798524da23649348ac5763857e0dc455e8a27039a041483481a3033a07e40428179225e2cf43f757619fc65d7e442975d900243b2badc507276e2de41a2858f0a155d5e44888ca90c321848ac972122360d0cbab914f249b1bbc1c082db0c1a1c24860907910fa21ec3f587d92b360d7c18780d721ee1ee4861924caeb32f1c29389e8aeaf0da428393b70a5607340829756aea342640ce53b783aa46549db56f38a0e4f2447b81d5276f4edc5bc486190c25d448a7850706e257ecafe851f020a5d64b79862f1a055d461a4914f2bfb57f4afd53d38cde407a88dd71d179d2186b90911b09be5d548a79061111a3d3443e888508e21fac40093d3282e0b6c8609751225e21842bc80d72a9d5d660e79757833a42640b85751a90a3212a0bcbc7260715e45e5468f8d1a1a3c055511ba2365d5428597512e420b6c8a793030c5e505abaac97d2eaa2eca88dc349223614442a583892ea25d547d2511ba80e04141b881cf22360672716c02f1c595d564be838118355d4e346847b1d9d5d465eb8bb3173e2f2c5e485872c4d5d3e40a8ecea2f345e41394ee184ba3b82981cd1f19ee4c0c5164e1f8566387aba6d05101de4cc29c3c6f5270d4cc699890e8ae9734142bb8cfcae9304cc0b9573dae7a2d4ab8fc3732e3d5d1e12a9745818a01c2ba1d595017d5d06a9b80beae435c8461e42e985d25512b9fc6d72a895cf60fe8ac48f930b2c3e4573b8cca129caefd5df17215ce625a842913055cde21e9692a0a7414c99057358dbe0dc47ab5733923e3432b98c57b19155cbe2bd8d08ae5b15ec6814c358af630d2b95c36d12495ca699b8a88ae4f1f8c8c95507aa0e30f294dd29b1a055c961b69548a96b18bca5a57238baa346ab90cc370c5e30eab8fc66d01320a3ab8ecbd50c5e2f5ab8dc57d21455226a9f80c105a5110eb718443004d1dce105944f0be25b9a130c6610e5d021e01a827903c2021c3b982609f4f04247d3507b8e8241ea11ec23d29115c6606691beae2f036c0965503aa0604b2b8ac6cb0e215c4e1128254ae230d141b4970f8e8a07641d549138cbe244a0dbc0f520e1044608881b7218158de3329636ae1b04f409b8dc4a70f044c16b9386ae1707e493b5709843649dab83c16721d15c161b9866b25d1538ea718f48933312dc0898998ae0748843699094a7f7013c9fd55a58ca2195c15595a4ae0320544a056ff87ae44aaa10c1f92be12b5e3378f4a8bd3150437c942083d317a40f48604958f2b1c56b850d15955bf601190fb1bde570ab7dc1a30e5a118ab7ccd9d04ba319ab7bc7290e461ab2b6ac3f101554e16641863118794bf69c28db725fa37029ddc07f01552dce9dd96d516e55bd639185c6ade736b496e8d40ade358e41ef56ef9b0215e469e56ed99fe15e4674514fa29e33aab75d3191a495ba665985871979292e1c08c2a8447088c46d45158a2a292a64cc4bd19315b9e38d86d92dc71334b7156e5839e3bdab71c4cb004d5b863368d849fa719cc7e956df8bca5b76b5594aca43731d490d8cccad933f946d68d7d0a12355aab6d5012ada5b22b6dd2c91b514276153909d064952de28694b6adb31334076501fa03e529293fc08124fd5b5e2728f76adab161c5b34feb9fc63fac97156d3aa5e407ab68c5230a3e2aeaae7c0412b9d5b3e2628504ad9b2c043118afaad972bec580862315e95b2601680b502860172b63c0cd096543ee19890faad8b222495356c38d961b5431056c183f244d2b5fc26903ed5af621f9648a91f05e4a475689ad120e523f4c3770fd25252b5dc6830ac55ae623c84b2a91f523c1ca56b78e4e5ad62e385cf0afa5abab59c37705b65ac670882eead5f06e47fc56ad825203b2b55c68f1d9d431e0528f5f218d5aa603b856708da50d286bc209042a009a863c701218e435ab53c1b92ad55a8e1bd837916055a86636862918d15a7e6258629188d52561bb959aa4c306cc9305305a60a52529fbc6d505ce4fdab4ecc9f0cee328297dd2fb2bfd4cce9999060a3db0ddc16d91ed23815a0e0dc8fb4acaf163c5c8562981a238ea14ac299052a3e02b13c3791119584e0bc90a4abff0de4a2f55f98d961b0c36886d7257d42deacd835f1eee42dc87b55e581ca04caae0c4bd0b0e139aadfc381226d56de1c0905aa22b069488a4b8b83822e2a795c21b1e5554660d2951884570a64115411f834e047a9a7c6ed269d49360d8924ca6ff1b4c9bf50338cd240caa41c40f2905376e35f8ddaab570334aff4b798e8a584a2a4c66d16f10d061a08548a71f0d549c7559f82ca595a8bbc48122ed499e0669266ab330d24b14555b8cca5702a8bc7192b315416af295f8a9fb02bcacf54f1805656daa58c1552b21075e2a281d6a95f11fca78543d8276545a96cc66525b14abe39e92aea1cf109487346ab8cba1aaaa09c65b2b7d097e38c84830e3640c4158808a823b121412f82a502c2254408e51078e36441c04546938e021a4a9f6c3712961176e06885daa7b70b9ca82538d8cb653f29bfc4cb27d9) (q (ReplayFast.packedGroup 6 0x1b8c31a8923164a314c07a9201096e2fa481d922709ba0b541ba837d06fe00f4196810d09d2052c2c49182a8c70de45f451498c6a0ce40b09463066e2f7415182cb015645241f48a26a2930ce419b8bdd0546058416580ab202608ec31a81ed229256069bf82c4a8c718d419c9463191a4eb450a5463a8c6290c2868be906f2280aa31c63506724eb4678850d17d20de461b53ad867a073c11d86ff02c20f942a2806f02ee040c7af91f3952224a219cc3391b3e18a46cd93ad07d60ce469d83391b3e18a46cd901316fe358c37393ad263248c443e87d723e64f7652c81b718cd47ce11d833d00de0954b608c668ee7131c37286df0e1215e443d8d8b1fd21c6c3b991f31b6a4f742b6543583065b62809c6ff15ee0dc416f816121f65bf419895c30476404c6f74339867215ec6a4433986722bdc1b8862902c243ecb7e95c31bde5d6c19882df0dfe08ec809c3ef2a650ce619c8629202649d45c48a610dc606dc6a25013867218d4382901307d65c845a58a270dc606dc6715013a0260ce4a1a8a4316d2314c37181b71a4950d6a319434a76b1bfc77193b526e950d611d86ff066e16143af888d276b19bc1ba967a8673404c31486350e0a4ed4289958f039a0ce4ac081ed19e14ed6314975b039a0ce4ac0976283db08ec37f836d039a0ce40378255057e4ed436986cd0d7e17bc0f692850206068a9dac2b904764ed4a1a57638c6a5d8cb9e55818476058409395810206019c0b6576384761bfcbb281f904aa01bcbb18cf0aecb5d948cc8c52aecb08ec37f97639dc64dd41ba866f2d8624a2809d0130c525d6e2bd8d44ae7b15ec5ad55158af628d27f0cfe10725404e31a9515067a518cb9e86e320265bee6128b39142a06dc64e5013a0260de4ac1c57b1889545631a958328c65cf4b7d837520265452b9ec7052e4232345c58a26adf708ec19186ff29960fac096558384761bfc548892929d65b0c24195830a3e5182ac1c23b2d8619bc31a87052b065c84646965786f23d32ac1c23b2d8605841f2806f1ebe0954081821500920144152926729925bea809d0130382560a5f4cbe920c1518e28f9462a027404c83055839dc60fac521551587d65452ab5c66f1e9954567718caaa96b0b7c932931101b60ca2a1ac6ff0c420fa434b53d3a7b654ca9dac6ff0476188415c868d02c20b2c055433384320cca9d6cd030c6a367a9bac5850a261d7a988d44f2a494c36684929b8af633a28f6d2e726e94786263945c9e632d0c2bc8b469b930d3c9db4d0b826e4eb2670cc890af2321266fc1f91e95252e4a582b782220adc430cd0b0af633aa15bc11119be2d4c64a8c3d07122f5c1c08d13056e2184680871b19c23ad4916973d1c2533862538b530e8232545eb8357039e4ed48ed857d02ce5074874973c99bf1b7c15b811106e22184a5a8d00986b1d0433284a726212f362c796ce97231d042e54abba1762f724abc2270cde52924aacbc70af62f32088c11112970b3415b4111aa2a1ba4baa8389056e30d4088894b12aa331c64590790e123b8c2be858110fa321c64487eb23c2238a4aac95519c23b8cbb08cdd12ae16be2d78ff892af15f42d585810fd24c3466f4955aec2141c28f852b0a2225545a48abb112242bc4ab4abb8fae4c841618aba92ab5d84082895492af0b6c37487e311224da418886250e6a089c08693d31a0925561a48f309297338c646929b2ec1044661a82b707125d54a8a86e90e822554088894b190a2cbc0db8a0d039e255c2838dc8929704443a082db12962e440e797610a0e3adeab785ca97232d0c1ab8a1f1d6a3adc9168ab503fa4cf4440813f0ead252e3a082db0dd247b409a81cf2ec2141c28685cb0afa1cdc82386251122224c3f587e5216e4da233dc7d7264104463a085a105b65cd4ab5867b141a3214293966d1fc641e47a690c1022221f4238810f0af21facaa7959a8cf7168416d91ed129625246738a1f0baa19ec2838b91208e04fc7fc4b918afa2e4233dd66d05b61ba47f190791fd64ccc088887d08e219ec0df8565286955ae1b8956aa3db47b428385270a1615e4b2b8a22a3db41e4ac1933292ab1ba46718c8d12aa2d2c0db8a27039e1d042bc89570a0e14342e5857d23d9255eb59907892ab255c4aa87410b420dc4b9a8d0f2e3a289cab5c1cf020a06740bc912f0fda1fc443f889920c241cc283956aae3b149cb3690791fd64cccb04c1ab08e219ec0df95fd8af250d261ac2b72eaa54546178c3518361d04afe85070a4e58244fc55fda5ee2234ac1c1b92d6555561b98eaa836f149c0db5515856e2e7c3718bb32a2a560c58395fd039e1b8cafe8741178e505cb8e955517915c7628696272d6715f488155fd978e5d640db89e8aa2b5454b408bccab070dc436f9417296b1c6c81f524d84ba18228abc1130b0e411a88dc25d28b50ade15b8d1f187a2f5c1c086ef1a2633ac430924d1a0121862bc8cea856f57ecb908861056e446ca5a930522ae18bcac185072bfa143496e81cf19ee36542c78eb116f242b4649844b034603bcb59558387020b6c371870920de430443e887b01ea1fac3ec9583216e4f32a5ad4b5056d446eb8e82b790c25c846888bcf16960e043148d0d2292446c28395fd0a1a4a6c67881cf098a36542c78eb10dfa1724282844b021a0adc0d1511b9a223d3433786732d7a) (ReplayFast.packedGroup 6 0x47cc382851102963b1419e823b03da18cc95a883f1916135464352b5969213545a241ed948247cc19e823b03da4ad411751f384761bfc8f952b58e0a14440a592719d8a20fe19e823b0dfe12ac0b08375107e019c92f86210d160e2a762c23b0dfe058449496c309064ca2520c637029521462bd932f10a22904371923890a31b9c9da929b140120fe11d825503f23f82349c23b0dfe532c9df463785760b3c0b082d48053404c01486372e7a2dfa31bc0f5263215ec6b194c518cd00a601484e78af62962014c60d02961a741fe8637107e1da442890c5263208ec0b0833d00de09540fc81ed005208be5bf84d516d100a6037833d07ca0ff411d86ff0c1a0c247f08375045e24a478180291ebd07b665f84d51955052e382814b03da139c8ac92710c4a18bc6a785370c5e18940b091bd14d6149c3719239293e587416f833106e243ec74796fd1d8a37bc34985791d623642938c14b09ce189431792709fe315ec6d244e783da052c31984e71fe218bc1f58a2d19d21b8c38285272472404c98244e7829618bc31992b509ce342283bc33d20ed139e273814aa56b0fac0f651498af629721bfc5791b2107b6382837f02964eb4a4f833105be18bc3128d75256a29ac7f3887d104a146c8ac81ed02c20dc487d8e8f2dfa521c07781091a9e082c2bc84b71b221374b719148a75b052c317837f0c4a35d495a8a6b0a364ed46a752b5829618bc1bf86251a9e0dfc0a5862f0c4a31ec0a586250c5e0dfc6ba86e325362bdca4f529b896e143491885f910f947ce16f91f286ff07b40a5870525364ad40b0901306fe4c1295ad29b066e07b495a8507276d4ad694d81ed029618bc319870502c20dfcb9082bf2cfe2b0a94dc1ed029618bc319929b19ee4eb452492b50a4e34aa444c8890e694ad63178a4920262dbc3718d2b247303d4384922720de21f42fd86b724714a6e95a814b0c5e404c94d8b3f1656052c809862f1106278294dc14b0c5e52dc94d45f98fae0b6489a85f910e54a6e317929b1436328c9dac4b701ea1b9c918887d104a4ed294dc62f2536312cbaf9230a53748c443e88250fae21ec373862f096e4a6c9da80f514114ed6a0c9226a56b07b40a586330e0a4eb4afd90130a1a4c140f693ad246221f43eb887b029618cc38286e72bf612dcb90929ba26a17e49cd5223a44636920f6c14b0c4a18bc0f692719b4a18bc31292238af6353a62bc5771b2107b60a5862f0c6607b468484e78c5e18cc94d44d5896e161428986ff09cd07b60a581ed09aa18bc62b44e789ce1b54a85832906ea0434ae444e78dc61bfc310866f09ce2bc49114c5782c20cdc37f823b07ca52d43718c57276a2e146a08a5d036e31b262bcd2b16de29240db8c5689ab07b4809823b029618bc26a877399f62d8226ac14b0c5e0ce40a5862f24e2418443e88250dfe4ad433786210bd61dcc6b48d4114ba12dc07a84d5283317ec26e47738ee628ec5c58c4aa56b49c47a6875f06f231b42c28c56a4e349c46b4851b14b949c6296851314911dce3b98cfb8af62e123b9c57b1ad231b452e86e7036d13562bd8d6909aa36a20f6c14b0c5e07b438296c920c221ec7f487731a8234ac651967918951dce830887b208a0cf411d86ff152224a419196c3021a19bc93892b51e9907b637f823b067a12ac0b083e500de0954a2781ec8673328c2bd8cc48297052c19c870528864564a0c8db102c246f45328d490a4e1b943808cfb171a0b7c1b890fb06620404ae181090ee6521a8dec5372379510ea0c814b0672404c5c68d491fe229943718cfaa833052c19c87052886456429b94192c270cdc9db5419a88618a419c814b0e0a50645308cc90c5249d4a3195818a4e3512a21c7050672052c31a94192886289c3719013169657ec0db8c36a8870fac0a554198a76049c7f89159067a01bc97dc1cf02e93fc6380853b024e2f340b08ff0a4371b9c82295c0a3070cf40b084ab1d2e009a87ac51b0a1a28d281dc6ff05460a94b3d44ab85ce12aa3add135097b43d4876414b82961c148ac83390dc612f46b8833902c250643ad8a650a363f9c43e882520762e3416f837121f65bf4198948701de132c6a484b709ba45261e284a10876510c2b9475b839e0cf42a2806f02ea3524086850d20c221ec8229270897b05843148d6d097a0db43a281d5066e0eac1c282cb1fde02ac6a290a30b2215e46c444bd8c52332425e8a610a36518c93a44bd8c522bdc0e7833d0a8a01bc5c481771a8a03bc28694c524e9052e0a58d710dce0ce40b0823b20262e343ad836d066e1d140ea837f075631d41ba838505960b6405595811b1612f42c3917f0ba20fb4aba475b829635c43ad8a6520262e34373903b9a9233ee0db8c748eb7052c6b88339275a344428b923110f63fa467d875b1b1533ee7f4858724351d6e8098b8d04764dfc6668c752436584c97d414b847618d419c816102960db419b874503aa0eac9db8375070a0b2c28380ab06fe33c4ac08cfb0b0e22321bfc36d03aa0cdc3a2837f0755052e0a58c9d0672052c31a875b146a349462288838a36518a3adc33d19c615149db93ac82970ce43828161229204d40a58337276e2f742a8837f870a0b2c16ac3e90155052e293901302962ce465580f5298a30920a5d01304761bfc293946320c2221440088830eb621ec822887d104a)))) (q (q (ReplayFast.packedGroup 6 0x28ea1bfc37f1a9d05d638086dd02c21c642f2865d24ee1aac87a95cd26ee4cbca8e83b72b49049e093833d0e0200a436e816127ba087410688db237a01bc58d853f02ea4b9c8d683e707c63d7c863859b0d663b4c2ff842691b700a49ee820d043a049c0a593bf0dba0584938853b023a236c895507d8c5a2e4c6a78c7b0a46466246dd07d0766236a938c14b00524efca0c86290c6a49c46825419a44618b498653dd805219a40148605067a049cab886cd0dba0e8c54853bf8dba178c9d283ef04be0fc4a7b92b50cba0a9434b532f843a083401352b582c24a8e9149377043a009a90ec3d717321aac818521b90e2558c3034ffb87563fec2e552118bc61bfc36e862107d2484218ec31d2a05484637f82b12a065762128d1052d71052e014866304a2052c256907b02c21c5401187412286486c1fd84ad0e82198c29b84c921ea04a490885931a0d486e16782d4a19f0dc486751f38e0a03e2128c14b00521c14128513f9f4e43ea87ac6dd0e321794a7b4d6782c20f6c80d86029ac70fec3564ca9987e144c6214b678a3e14346288b672a1e359a64dd64f1952143464d425182c2580c33183d725b65a54af884a30d8e1c5422d8d63084e094412385032b19358e1eb866309461aac22d81610e2a358c762c54f206213cca5f4d63ad2a1b1caf8833d048612aa33fcf0d1e6a050c7b641bf82c2182c1ea909082971c1407c8028823b179cb694029829606fc33f8ec50dc6227401484ad23e60584345811d1ac65bea08ec2a50cca1d0408e50dfa1ea5774692508b9cae171a520d08b1a4e146c51b4029829606fc6b18028823b0cc416f83712dfa3a3c49d8243023a2902014c14b037e1a4c28386650e8200a433f8ec5113a189416191f3193e285c65693b516760cc416f8e8f2e6a24ec1279167155a1efa845c5270a1a2912762c5370d2519fe33f81bf005247cc416814b1ac7358c6bfc5070d25358e830887b1fd21b8c3a0868b094e19bc399908b227d20b6664862d191919fe0a581bf00521c14312863319ca1b8c33f8cf3105a2d3457b85510d2520b63198625253630e233fc633005218943718ce5037e058433f8b4d06620b7c1b896fd290e15e467e843b1d6119fe01481bf02961a4c31986250a0e14ec91c8a288c1f18cc95144438aee51420dfcec5243a47cc0b081bf0cfe32fc69d8d632632183c52c8fe710f63fa490d8d7f0dca319c9ee83792c4e2dfc39a857d06620b7c87d8e8f0cee52fc084820b08863672307d21d0cfe34ec0df8d63096e4c648f98cbf1d8a1b94633837915ee2dfc91882d91e9a21ec30787528cff48740df867f21be3114629851f0b0a12dc41650df86f25a0477196ea8cff487486f41bf9d8a18b490e814b0e0a06fca119605256a19f652c851f146906fe26f8ec50c5a48748f9814b265e319c4c6898f197e340c69d8379256a296499996271e9a06ec0df867f0cfa57f2997d21d265e437ca8a8b8b2b05437e8f990dea65f3b14316921d02964ad4b968ce2a56b0aec95a4ec5a43a00a476250af86ea42ba90ed21d0c4a47cc014932f18d233046b59462a65f48743128029265e15ec51b8b8b188d4cbe31291f300524c1290ed21d02960aec95a862500524cbc9df8d650a1a34f29dfc6250052144c28f8d26a65f00a4312932f20c2221440093bf21da31a29dfc6252d0215ec62353ad970215ec5ae53798af6349a997d1f30c4a00a4996ccc1260b15ec64f52b580de0cf40b0853f2b0a0f9ca64521d805218cc3128d05243a30e2938c57b19c948763198625005247cc64796810a3e33928f9c2cd02953b16bad8d9a9a474de46bf41f583ea195218dc31b0651322eab19593084d209e32d86830d5908fe37f8325064e08fc41344b1893a12c40554c5b82d605641944b59a8c234ea520c5cd0b8e0e2c8e1832286370b7c18d812d01b60c02519c08f0155220e7a3813d1e1521462bc857b18b51a4e0b08692907f149c29189d08d271d04b9d42c985920e52345c7410cca4cb2344cc850c663272276ca150c66283226ac9f90c66280a014c14b005208be1f8822e893f2c743198b24805329040a582cd005252a424f402994821c1424f850b02960b340148a410e0e141c11d86ff1d8a0dd490287410e6a1cdc337857d0c42171c2f68e1a893f052c16680290e821354344849f243913560a582cd005229040b084d50cde1a2c80196b30ebd135611d86ff21125b0c31086bf2a8908be0b0932883db2d0c3198b5a805307b4117802920262d62117c1ed005208bc8098b5483db07b40148c9703da00a464d822f8476144c830887b208a3fa43718ee3269e16141ba822e83db07b4382851503da4184442880109aa0dd41c944d5805213546918a31171630fa26ad06110f641147f486e309aa310c4418a3289ab08ec9a78585045f19bcb6195d9021a13b20f6c02903da29041178633190908be0148c9c83db052c38286370a2249c2014c14b059a07b4014933b0c665cc20f6c1ed09aa08bc1988692845f00a411d86ff045e0b7c2fcca91064908be95a8633045d13560f686e310a215ec9ee4029907e00a426a83310af62cda014c83f005207b499786e320c221f42fc8c1f036e28422fcc4b7276a17e44fb483f805207b426a833110a21a4e9979061110a20042bd90ed164513560f68a910d2507b60a582cd1482) (q (ReplayFast.packedGroup 6 0x18a4106859b0666149c2bd8b81005246b43a28d8e879b00a437280290296049c1068333252a2e4c5b7862d16a20f5c5c984ef0cee1dcc6c08fcb10b50cce1999211104a18d4314802906661aac10683d7079923f6355865d0bca1c6436e86ff04764f6c1d992b4904b00a419986ab24ee086c0a5820d104a2e4c31683d714a10cce106814b0052166c47e8b1b0c522d741998a3696372d841998a3a91fb166c014820d11fa18a458d86e513b92c6e0148333005208342cd88fd0c5218d41e6857b14d22e021e6ca29169a0cce19983cc91fb166c014814b041a3bcc31688fd13c2086c58d48fd8052052c106859b1de618b452888fd07ae00a21e6c33d02c2086c1e648fd805223f4106814b024e166c0148ef30c5a29449738cfa91fb058410d833311fa03fc82a4a5182c22d445288a2c9de705845c98a6b14a30cc410d8333079b23f477980ff20350836014820d0c5218d41e68a5124ee1aac0fc8fb10dc6236c7884fb180524524528c3cd026a083431a8629024e052c014859b0dc62904384887b1fd229446a68d270ce6232c9ba83751a7a5a7c314946315b6327a322c25d2bae479c3224d81a2562e642e891dc94a304d452086e301ea06dc91381f92be230e21e6ca51041a18d4314812700520f343558d811e230f5c6724d818bca360435543cd94a20834314859b0c6a33946a68673024e052c348802907ae18a451b863519ca01bc19e8d27005217dc7d893751e2200c469e80630a8a1d8c2fe87b1075a0f3294ac5e3056220ca528c20d14a2484401486ab0bca57341eb92770bca18d4314857919fa597c91082ab22c9484601491498bca1aac0938d8187664b6caba4a6987ae51da528c20d0b3600a48a48d8107ae18a4014816128ee29a4339857914a219a45cc912b0e2a10a42e894bf0afa4d9a6c0c20d0b36452401483d7024e08342cd91490c5200a40b086690e2a431c2bd84950af21674a5f8d80a30715ec6b251498c5218d40148161145215e467e866922924ddc1ee83d520fb3d7c83e8026a29300a40b095c52256087436a8579203633f483ec1231b2303f4a1a42b1a74a1bfc11d84830562097c0b0891d12524842419c55b2ae90836093814b00521b8c106927703f220cc46d8d2b0a36466462548db81ea149c913483380520834355814b104a20cc6a7862d07ae33a2419c029041a1974093814b02c220cc46d85070a1a148c67b8a490e2a0cf4037812325f5236e10688db0c5a00a435583d7005249dc0fc814b233230ea46dc833041a209401486ab24ee07e432e814b0dc60bac0b08a6b067a489c07781cf11b64a54091871491b7052c83e8d16906700a410686ab104a236c316814b07ae5cba412c0290d5649dc10e865d26ee179438c812702961b740b086ff04764e9433783b31ebe5b9c8c18a55149228ec2c3850d10650836412814b0b3608340938d53258e34ac9ba851b1a823d341ba8adb19460de462548258b360834093814b0dc600a407a85271b2220948a49421244d209629380f50dc635d47f384b7244e209443e4d91841a15ec0a5859b0dc606dcb50420d8296166c0938029041a36446a7862d25ce33a26c8c14b0052364431693150a1a4b9c67b53578e5a1c5298acd9100524524973d58d17314526316814b1a36052c96580290dba19a42bc8cff0e3629746498f4d06f230ea6c8c14b1aea1434014866902961b742bc8d910e362974669946318f529763a28ff4841b166c0a5812714ba35046a992c7041929760a59149024e166c46d8a5d067a00a40b0866907ae4ddc9fb87152256048c3638329046e4bac863d58d08b52976316814b1a1233dc68d867726e9236e0a592228b37052c0148161274a4414ada455b876644aa106d3751a55049e093802902964efc1068a5d0c5218d486341278e0a00a40a593bf024e08342ad8a5d0c6a236c293859b235949c61ba8bdca35b18d43148029169a54b4647946318713b4e10d95c294bb00a40a5820d0ab64efc52e862d0b361b945a84a5d97261b9619882df04363a3a2adc02902964efc2ad86290c6a083452e8ed30a0e149c3728ce49da729742ad86350c520834014814b277e3b4c863c59b19c93b4e01480f50dc641849d5922710fa1adc412c1f9104a3b4a52ec02902964efc2ad8635041a049c38288dba4d2166e29b86e486d719ac1b5455b841a00a4093814b277e058452e862d0ab6141c2cd852719d21b9638081610cd2487438a81291799166e51d8a2d0af22954334858f297e1c522adc14b00524efc093820d14ba1b94316855b03f2166c384922710fa03d43eb91352d3d166e2cd94631411156e106802902ea049c0a593bf14ba18b458d855b0a4e57c4674455b8dca1c2443e887b10b23fa48638d53262a4d5c214855b11b5431e384887d104a03d483786b71da713741e295c4963757c45164a5d9a9e29ac07a86e30a4e41c463d48db9d6234da2cdca2d143614dcb09420d8052052c9df859b043608343b9862927590836014859b041a07e4938814b02ea049c9df870102c2236c3148d6b0dc619a49fb8715025207241ba8a5b244e3d3407a86731a99296e51b857b14b5236e0a58029024e0edc2cd820d03f249c49df81610cd24fdc38a812924461b942ff922701de03d46a09435278d17fe52e857b1475166e93895f100510edeaf58d410a5a) (ReplayFast.packedGroup 6 0xa45f286e903da58e40fc931f0fbe2214300852f20d9180686c8d408a5f141c29793b7069e28ea2adc55b03da086c579455b924200a43008d3b16361c1c2ad84ef165e2c1ca3e8b508ab72c6c28681ed0c0234ec01485e30af2135c7f0902f05ae0bbc3eb87f90ab65d541c9455b8bc60584a548c890cd2156c2c78ef2a05f141cbac94171792163c758912b088e42b27f0c705279223bc6638f952c8e541a58dc6011a7600a458d8b2f2cd22c1a58dc1ed0c0234ec58d8029176619a491481f92eaa3f8269dc6011a7600a40f689210c0218d42f18161162e2cfc995887b0af23fa45bd86690ab648a499794bf1f9715f48e04d3b8a4618d44908d3b03d93bce91494bf265d363e6d48cc5180a2bac2d78c6c9a7734ec58dcb1b20d934ee0148bc3186b518c5d74bcb82f20214ad34b918af6301258dc1f92c71180630085230a0e07b42f1870516362e445e592871b9220fa5e5d30f2c712e4629185070faa443c5c887452092075436e8669225611548928a5c97231c144778f952cd6541a58dc0290e0a5d641a796f28c032bcc49081ed0bc61b7458d8b91225618042bc8b470e3629742bd93b2972307e436e802920da44ac300857917961c6c52e89549637248431a802915e607e40f686dd172215e45bd871b0af62c6c5c24b918dba41b42bc8bfb0e3615ec6028b1b8cd22972579d63903d924868f981ec893f1f54887966b185d07b60f680290e0a127c4a586330c6a24846068af3057e59a46664af380521c1424f894b0c6607b44908af2893f07b4382849f0a0e1a4c2884aaf86f61822490c6330a2e148c692449f8586127a276c4b72cc9127e0148705093e044226ac66f0d15127e55781ed059a127c01487050aa2248479f84d509da3b8c446857d2ec244b40dc8b9118cd13b6276966d184924860148bdf0af61a4c5ff449f83da2abc24f82cd00521c141a48b1b0a96248258dc6df280e0dc4561c6d1207d127e557802903da1c14166849f0aa20d5c490c3891e7e3e922d7c25d1215127e01486e3059a1c2443d87d910fa1fac5578d811e7e2c6c7a68ee3235a12dc33785af093e13ba2d7d3cd2052089c2e886210d1604520f6c1ed0b5e00a43828aaf129618d429182c31a9116be014870512962abc2d781ed005218d44908c0d04263f8c43d87d9005230343718c7505b60e047a6830f0cde089cb61902f2ec2333253ec6e905ae46aa2d7c5af15861b8c2d781ed00521c1455782c3129618d453e4a9d836e2ea2481c4d3205116be01487051de6240a2d1c5a30b5d240e0f680290e0a2abc15f890320c222144008921129618d4a428ccc92430b0c0f6490380522f3c5ef8635181a00a47e541ed83da2b0c0f684df155e2bcc16684d595e600a479f8903235a2a748a490c10b421354b3587eb1869135661284d5124624847f592f72c122232481cbbd13de24144818bdf18162ea4b138b8b266658247a64af380521c14088863525fa30345798c751fc64134b3541ed80521c1408886350c6607b429485070a4634ea0f6c0290e0a07b408886350c660d246c7838920aa35242bd8d9f0a764eda82ac2cd0711363e0148705022218d43198d8f1e7e41546668c0d2ec231d282acd8f069246a482a4a9d95565d8454e51a9a35246b60148705022218cc62297610d1146a60148705022218cc860853b1f494526665976118e5430699d976126de319a82ac0290e0a04443198bdf1f9715ec5288bfe9b1f00a438281110c6a18cc1669711170335242bd8d9e95872abc80f9674955f00a446fc7050c66252a0f6c0290e0a252c5c084df0c1a00a4319901f20c22b0c43d8fe9155e07b44ed84ef1622238446f8b391fd64bdc8e0936f2c112abe01484df1f961b8c16b906f20c221ec3ec887d0fae00a479f8f4d111a43046c78aaf01ea4bdc344501f8a5e148c51a4ac3805218cc31a86e3059a29f65c68c0d1a922b0c532449f94fa59ac24f4fcba0c221f43eb89ef17be03d49834b8180521c145c08ef39de6252a7d8c70502213c4616b81fd26423d2ca0e88810faa19bc2be810d0fb25a2c80f4ef38a0e18cc31a85230a5234ee6a486931a752e0601487051296137c58dc633026a1834014906110fa21ec3eb87eb0fb22e041668f3f1e9a22346c08d8f1636127a6c7d06d279a0b5c98391fd21821ef40da902b29a536065d4946317792e0631a863300521c1497e8c0d15e659ac63a4b1baec22ce2561c2d72351294629d8692946f31ec3168c3a91fb179c2ad406d80da277a412c62d0c522b0a372d37d0659166e9348a2c879b028c1694333a83e50c2073c0e7064d0126024804d03450c762f183b327310ac66b58629076d06fe33481be841b2cacb2b8b3e8297052c31493b882972d443168b92824f05e4aeb4029829600a4093820d066604d4158927704360f345b08b550c52146c18e8b5c879b00a415886ab0666083429383cd0b360f5c8d6459b8666149c1588135024e0c721e6c3330a4e00a415886ab24ee086c09a814b041a049c18e8b930c5a0f5c5a8431d805249dc10e86ab0bca1c6436e816104764e9447e866f07663d347af8375063a5762158c20d024e052c01483cd0c5218d42cd86e516ba0ac45a1459b879a0ccc014820d0a4e166c19882df043655a4af891ac8b3708341e686290b360ccc29388251676518c5934825879a))) (q (ReplayFast.packedGroup 6 0xe6427683d3134e363e1f58d7e934f0e6408884ed07a6269c1f58c10934f0444276853713320f4c1f583990a4e3f8c43e8859135e16846698d8f0c4a36ec4d3971d18f5363e6da8db10cee3faa4ccc343276d13b61e983990052326c6c7899913ea29bc5328a4909da27824cccd8f0732326c1e98f6913323d147f18a7d10f62dbc3ec8b6d16552666088839907a6363c7b484a119361b8c851857d14fa1c245b7899910f53da664d8029162e30349da8bee9e8b3d1459f4d8f8732326c01486e307a6363c4fa8a6f14ca29242ea84b71fc621f49a28a089b1f0e640148d8f17de3da45e18fe7110a2004014839921da2eba7b4c3431575363e1cc8111193612847f1887b1fd2363c371888510023da4a428cb09ed33f8c43d9045096e044c27549af935e3b9c4ce4d8f86862f7485790a287a7363c1cc8f69076e044401483d32be207e47b889f520da27827b8c399005215ec6028a7d1709363e1cc8f69076e04440148be51d8a2d84a10906c87a70e64088802902c20f4c1ed91af08fe19ac2bd8d8e9ed3044496d811102c23da47b887250e2a48747f0c1832ab13dc60888f690dba12841eb912b0cd240cc8c386cd24913da697381109e8b598465843db8daa0b8417183db28050f4e86a90871e5604241e94f0782262562779c0dd02153b160888e65843657c2669cccd0c4a334a6d2cd710c4a35d26bfd61f14c935ae569966b18950f4e1e98f609a7f15146974d3ba5b60442697c74520b1345e08883eb21bd34166a384e3a8fa3272270c37b09c613942708e6489c745fc271904699531d140ec8776993752dc6958527149131c66cf86251b4930460148c0d0c4a3042601d49f17192e5e5ef850d17d52d9e6a4850d1ae12d665c2851f16c11b9e37386e917dd2d2616b8bae95e727bc1bd8a1495df3d140a08f06958f00a45f2862f17bd18de7f2862f0c6d0e661618398955b18944b14a7fa26a4c7c5d44a5b8ace55b251bca7f1e991c1e092929289cf139c6224637a6322d62273cbdf1a8e2b3491a8c9c88ff058438343998732198c31b811109ce12b43a0907b1a0e11fc5cc470784364fb22d1cd2f0b024b02273c3990c6e04440b084a32d2a4a9480d8663094657c41eb84e70b46093c21345a38946198c5cb87051d89139e81c853f218d0e661cc8d7f07320b3431b8a7f2ad61a2a1ccc5a3005218dc08885f5059a0e2453f8a3709ce128c8308885100221f43f5839907261c1a1ccd061110a200444686370c4a2b1c52d81b907324c1252dc78514b62ab2563cc6928c6330252dc5ad14b52ab63c28f6907322ab252dcf9b1ee207045564a378052156c51b8625177e5a045d544e794b618942738a34946f00a451b45f59ad6189433e45a3822205842d183490b5e199425183d108b6547c81845a38052044444e82cd0bea168c088893382c20f9c99445f58c6e29fc01486e320c23d34442880107265a742fa94f90af624cc3098cc094ff00a49e74a37980218945ff4a01a6962d724b7cc010a3e2f8233ed4230cf9242633186dd203923be08282e32e91168e64d8ac711de168c4848ca92c8e34fa484c50d263250bc5b348ef958e20b44778bdf19522424584495583fa531a477c57b12de2d9a2d7c60f0432082c2d7482d980615ec5f14825812a4aaa31bc637022118b61a496868c1f0dc4747830702123d822d7c3711f4e3d8418041ed87ca3e9a0a5cc510a362802088c1ed02960444382915904360584334859bab8a0f749f6414b805234ec0f682c30c5a18cc014870501f23024166882d0a0e14a4349860e824f1b9c3748bec822307b4088814b024e29fc15f859b0c52346c64992cb2729166e0f68a7f0dd2345c68a947d191d052e08881ed005218cc31a862d024e36c46088d4f0dba19acae685230d9a488c52e966919a5049e1618111822223bc093850703da1c146bf8a7f146e3f84293859b1b92052c31488251a36591c649414b9a2a2afcb238c8e824f23bc01481ed024e13bc0a58a75160e2c742d782cd165d049e477811103da2bbc7f081ed14fe1ba451b812712aa4dec26986292052176468d412783da29fc37481d506da2bcc3148825024e346a579cd15024e2afa577c8ef1de528de51b8629187129fe0148bd10c522f524aacd15157e30e42d78c8e91df04440f686350c5a23bc28385230d26353a477c8ef0c5a07b401484ef029629fc5938b130b5e0b3459d48ef8c5a18d408881ed11de1ba44aa8a3715f236ec2d78cd303aa0db4093495591de1c1416680f9105b18b431981ed15de36bc63885af105923be31686350c6607b40148705181203e4608411183da00a43828af302223e549e4950711de591c66382cd1fc24b7428f86291a0904465798111168615ec5a4411195e625540148705022207b40f3906d03f23bcc33486050ba240a42698fe199ca18a46744ef3805234ee38280f902212556014895495e707b4579862d0c6a07b48f9922296372f842bd8c0095e718b43198d450af6183a499c9332799049e838870901de21f40ce87eb024d248610d90688e0f2aac665966b1849156e5de8bff13de2e2c5d4452fa7fe224224fc6e30e6907b60f6965b03da2584297855b156a2d0c0148bc715e607e498f849f19cd14be0f689610ab6248431a802917ca2d842978ca315e618060fc93628a5f24842ad863516c2) (q (ReplayFast.packedGroup 6 0x325a088c3491ec2138207fcc7b0c4a31d2079d4d5119503c608880f301e229a418140f1822203fc31480f301e200a40b0830306260a645f08b1313e203d4293857917ee57c433481f90e2a489c7f081268627044473280f2860703fc31480f100522c6c14ccd3b01e703c407f86290c5e04440148c0b181203cc14c854507d62fac5cb923110f63fa425f40f381fe00a4078862f073227bc0798b11158e1b8c54e42b197fe15ec5ef40f38052044407f862f01e218a460480f302c2133c6c04299805203fc31780f107322ffc2bd8ac681e727bc2938bde81e30ac407f86290c5e0e64088870501e203cc477958e81e703c428382b10dd203fc31780f31a8e0a646e484e285330ac407f862f01e618a46a28d1701e103ce078850706060ac437480ff0c5218bc1cc81110a1a03cc1898dc907d635bca3e8caa81e7437c1f584e881e30c0c15886e901fe18a4317811100520a64078806f01e62d6c6a281e70e1203bc1f5887d110a1fac40081af2a364cc427341af86da0d3c0e694a081e71ba42bc857b16fe26344c78d9d20da079c384803909a603cc43e90290fd6177c2ee87510e9243343d7820318ce5be4aeb8e23035e05f2078c29906060ac437480ff0c5218bc1cc811109d21c2443d80f10af62dfc53e8a5885330ac437480ff0c5e044414c854506263724384887b1fd2411468281110a8a1ba4317851f09420fac8568d6f0afa445a28fc1110a8a12fe25093a921590c4e088854505621ba407f86290c5e49cc6e4947d19910a6618182b10dd203fc314862f07320444384887b09d2147c078c96716b628d44b28d4705ae41b40f3803901e20a641f58d2485331f6408991930626077c14c822d0f721d342ee84bf0ea5147e07f862f0562044428f8a63094219cc7f5875f2e36285228fc0ff056218bc0888a7d09de12843398feb0ebe5c6c59c44e9ac36351453e8a6086070ac41cc8111060613a4477851e89d30c0c088851f0a0e13a415880ff0c5e345a28fc30301fe0ac4317811102c2133c8a48111005218bc0b084cf0dd21c2443d8fe91e7e232a267c34307ca16ba181c2b101fe18a43178d45060615ec6cd430381fe0ac493983990c5218bc181852714c20d24348867309ae041479c430381fe0ac4314862f022212842678d6d060629842a284e98692073c08290ca899f49cc0888537133219cc51b43038dd21c2443d90450fb218a43178113096e13a42be90a319922db493a42b182224b6c08882b100de03fc31483031d8a058428f83d72be219a48958507140207e438a85d10daa179c45885fd099e049469e8d9108850ac67628111073203fc31483030562147eaf881f920da4eb2181c11125b60c0a276c2db2ba90c0e0888a69022205845cc86690e2a0c0c7f0903086073b1436e866902220f5c89586cd14ba57c40fc86e901fe18a4520906d09de51f459d40ff873200a407f830307b730142bd8be487a718dc1f58c710a3e578a07fc11107320c0c07f83db11de0e6427683d302220c0c07f83db0dd21c24316887b03720fac2a4857b25ee328a1e9c3d3039a04441cc830301fe0f6c31688ef87d618da316c11107320c0c07f84ed07b61ba4384887d10f60fac3eb85490af62d846a4937b264203bc8748ad28a9336a46cf8d41170a35a42ea82d726a113b607f830307a60e640888161069216bc1f283db98e215ecaf140ff82220f4c181839902c203fc2838fe507ae19a489587150da61b5407e8125252636440768189280103fe07f81110dd20c0c1cc870910fa57c42a487eb03f20f6c8368cfa89c355dc010948686070e640888029060626546088be509c20fac5f744e180520e6418184e1132a303458b86e325362eba270c30302220f4c2a28399005203fc608806f069239541f588ee860704441e9854507320c0c27081cf132a13b425083eb2a56586c669850105ae4a4c07782ef0faa3fa47e544e186060f4c08881cf0c590c0e4ca83d3060600a41cc86e3022213b4250952b0afa240c6a98ca31a562d846a485d505ae13844d349038732240c5b3850d1af22dbc65885d505ae0dec267917e92070e64384887b208a445c6bc8d7116de175448149a7839e1b8c2a2937b267a03bc569929322025b924cac3d314d20442276c11119520f4a1edcd6b1aa50c0e08883d30a8a00a408281cf06e2067488091b681ff04441e9816104360f6c1a4830305fe03fc9ab43d3873204441e984ed076e26545638d490c4a353c4d38b6103ce41b499e80ef03f22b4c1b980992e3e43a415f829f05820684a6693ba934f0fac1db870514763f8c43d87d90a9e34ac4d78343134d26be01481610b5e4ab4011812e932b13b41cc80291b1e0e642768029172213b41cc85ff07a613b46018399076e3f8c43e8859135e36d42bd8da9132a3314b8e8c6c9b6b04440b0834307c616ba601c4ed073200a46018d8f972217fc53e8cfa980713b401483990bfe2e441cc84ed0e0a153c1db802902c2300c7f1887b0fb20e642bd8d69198a2db46364c03868616bc011812f0af64ab46b444ed87a60e6408884ed1a9218946a783eb073213b469583d314762b1cb368c4a934f328c5b68c4a89db0f4c1cc811109da269c6c7490385ae240c83749a7934e0e6401486e307a6149c6018b1724723032601c9a702220e6427683d314fa0fac60149a78222) (ReplayFast.packedGroup 6 0x2a41e64abb8a9a155437c906492bf3d84906895e94670fd48fb8ee5015207d24b1c9630c4e3cfa4b5c65b271a19424afc6d51af23d82270c6731b6d0c061808af706020d1403784e11e89183e33a8da289c30c041a2853f09c20d12273c60f14bd0da62f88d78868709b46c7430186860c041b4926515750da61a1830105960d141b4820b09ce2f748ca8fa7070a257a273c34315760c021b4c30106d20d0cae18aba863715ec51e430186860c6c932834506d20c04273838f04323d841f087c886370b34080834512d6485427383431bde0c6c2a7851502c200a49888eff070a28ca570c59915c13bfe1a1831b0202485417c821304163dc477f859a9ee308dca904eff84da3bfa519c3d125d656341f08a3308b93bfe7ca86c71f6d088e8d982229bdf0d144b5810102c20f8c98841ef8be236040f786989af310f47304d6f8af6369a691cd8d0af2352a570cd211f7d25ae273834505720e3c6f782cb12bf0f84055460f8c1e168c31192fe8c1f168c3118d2289d345446ab44e7859a0d141a1895f09ce1b7c1b483070da21b2c36a82e12a4a0e3cae783e5239213a4307854f0a2a03c42cd460f868a0d0c4af84e70dbe0da418386d10d961b541709525071e0f8cae744e9868a0d0c4af84e70dbe0da418386d10d961b541709525071e573c1f282b9057e09b47db44e7868a0d0ca92838f0572183c1f28f7089c72b84569434da2b601c40208306868b0d0c2718345049e54921a2c2cd09c60d141c785af09ce0d344908fd889cf0e3c2d780191af2138e1a2834309c6139c5ee83851add139e2718af709ce48544b544e7ac6e138ca9684e3068a1c0416f8eff0dbe0ee427384e89f6f197c6c744e989c60d14a9284e9242a4562271c34309c62f7415183451adf46546b5c2cb0156164ca3290a289c70d141a184e30da250147db896b8aaa1f42271c38f0686138c1088369043625aa5ffc8c31e2d138e166838f09c60da41a18301021204041a286df0b5e47847db915889c70e3c2718d6a95cb2ffc6338d9d23722b92271c2f905c61b2c1a1834506d20ae416591c909c6073405591ef2a5135ae16683431d1e1b2c1b4838f238e4724271c94b0a5615546b784e31ad53f661f791589f972bd43188b009f834e1463b4fb78df24722273c07d0106027c05384e69f2b090c192430b9e8e3e8c1858f889ee3257c12a82e10481138e27195088fa314ac3e84f179ad61044202840b1e2d3cae38c85eb10c34b0c8f08026868b0d144308105021235e6165807090c30d0c1a28369049e0c1a1a3c17123f50d166bc921510c235e439f8345068e2aec2a64d7990c2152c3a283450aa121866bc82cd10c20d0c9db8f2b07aa23541084f2b86d221841a184e3118526665fe857917cd218679589990e8a14447b88d6b059a21827b8c9990e8a0b343928f6890c32184809915890c33ec44304f69902a11d42308f57811e12ca7a2c10527c13ce65f38f1f8af6301a4ccc999068a142c1668f1f1ad6252c8ac832f06353c7e1668d6e9ad735ac20084091e3d0d160e6810506893c6663a8a65181a59b46b84ef3902a45a44a0431b84760c6a762ca730c62299a73ac81508b93996965926a9b93197cad24db5810610f40884da99f1605047a04d9b8cbe49542f882ab0cad36463a18f569b1f594c32942ab855609b26c0c6530caa020c3a54d6b9fb2103c78c4345868a0da46b583aa84f33dd479182791f010d361a28369185247240b286cb069935e61a38c2892d719a41ea896a85070a0c9f44d6f88ea5b1a18dc36905be1bfc19282df0dfe0c6a6b5c30113e205b26b4c2452731357e6be85871b31297e6af8a5e9aa743ac57c4d4f97a2188c5e74d4184ba2b5269ec4850b39297e6b4858714bd34eeb8a83008b375a6c2cd4d299b5215ec6a94d178dee0d2c3884d058e36484a67dd71f053e4afa662c1f904fd2ba62569038951f2a2c2bd8a8e95a32ba42bd8ad099870e049534c99810201f41474c7b878a5b82635d3c525d931269af9411257529de53b857b14f52c8e58f857b164512e604f80a505a5049e25c8126962b028c58a4c3f8ad643ba602c57b1661300e12b95c697e73bcc0cf4beba43e54d4a764bbb977615ec5da4b97989215ec635459b8d223f0210fc21f0cd6166a5c5c2a104812e1605c8d0a96ff198c8044b678dbe433a565c37b232504762f1811c953b0a8481d4a7d8e36370a52cc3712df9290637695c0932f00744cb491391fa42422f7c719122508f62f7823c9473129ca2549f1863e57920dec7210e3e06f414741178dda045a4d7c6f52b5d269e0d8954e8bb700b42ed4997802e53ba4cac1ab28ad263e0a3911e931b06ac73a496583625952481c5372bed22c652095ba8a3b22c428e42118422183a477d5872e8122c67ca96d10a522b2a3a6ccc30af6328228dc51b0a1a149c4fe451b93f6146c61f47498d925cfa13ac275051d18deb8f8275856609d2316c4a70cca465caef4053812a014a2fed4df06f6265c5c58ba08bbf1b7ca489441077115261e883d91f6d06be03781ae8a3f15e46c544e985be1bfc198823b06521b7c0949449289d139e259845c89c70864027830689c301bc08281ae899f0ccc267935b04ba2142267d38b04ba12fe620857718850e665f9936a86270e04a1243039a52044c51c429980ca119c71b41279932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdba263c201042604141a4834b06021b7c17b8109098e03c41c482b702c24f0c3ce94dd10f213dc23a91ed046a07dc94494a4898f0bdc10986df0e3217ac330869505ea3e9c74b83bb0c36194217ac5eb046a5afa100c3710bae04141a4834b06021b7c17a80f1098e08041c482b727861e7476288af0d463f62100c4c706020bd4078810506920d2c36f8389056e4f0c78b8ec510f2080427c86fd09e24bf434b8fc08d4717042df84570345131e18082f501e204141a4834b0dbe0bdc084810107120adc15793c30f3a3b1445788791fb213c4a2e42f586e204141a4834b06021b7c15b84c7233e0e24351820b04320bd47958879110e4f0a351c371060a467c029895e898f041438c85d70dbe0bdc45c84c71c360ef41dd86a2898f0bdc2f5871906021b7c37e86d9098e233c11a91a71f4d233e93394a49173041417b830106960adc2f5871906921b7c27b48b3999e0dec60746978f3a45e47e5825d0d2d22be2928d4b0c62355a443c6350c663c6243cc5510a163f62351c6172c9113de78b84f70aa113862708db88d2f3d0c09c8f048c330dc44af804b29e917b67e6840f1e25175e082834b06021d1c36f82b706e2370c0788ef487db45a4ad986ac87c32054aad434d9dca28cc012896a820b0dc408241078be6041a183d53f05a50bfea9a845e85f31a6401342af81e2029405383e084a317acb5591650cad08e663b825d15e905469848460820f1d2c0f780811b01041618082510dbe041499c80f10712041c81f86c520ca4f0c127879c820f094436f810515860bfa082c10504a20c041c4810701e21a440a888531f6d054612882af0b5e0074009807d2aa2054449b809f020e0c040788389020a0d3417c8e851dfe25d411c85c115dd0be69e183891f290abe180810701e20944157885327860e240828f94855f0944157873d1a760944157873d22fa0414ad9903b076643f422e81930b990abe08281070d220c0407883891f6d041e1288719020e197c974410784a2041c8d385ae847322e44598623115d041e128816d020e3a3c10d810522b1041e12882392b32041a11cc1050daa46cc2d78019055e094408286d5236616bc170801902da08e2157c21312bd08e65c597471bde0d320b6c3d10cbe10f497c41058d46041443c89ab1d1e55a472a8a2106020e2412886970dbe05b41de83e5220e142c2a886170c32538c467416d8bda041474786df077a3d12082c3010712094434b88790dae0b8c11c89212b32041449b81cf0b5e0674880816d02e201bc15b902f241a40ec1d980f12786420c2b685b525fa3f047e5825d1f3210047cd42398d460b8c43c812f04a21a5c1808239060e086c1f282b70aa23b1412788868473006400f82e310f204bc17086d504a21a5c18082f907660f941f69403056e1544ba38ec5055e08e48018d9b0bad258e64d862f21bd1a5e39e8d1687c31a5c1f048cf871203c49e18c171fa6306243cc3ef0d4705842d74207840e407431795e68c9b02a41c64637994632943148c9e84a30c041288d2087c302041c489b3119e24c44da93c321e509461f0863704a24b6431b83d104a20f8431b925501e219942518acc8c6f0f8416183e104a249541d9802504e60c04078838916fe193415b93c3288e1a8c31b83ef12c6189c6b746378a22152c7e286371f39193643c90650c9a2aea566d51f26a9258e6aa86771aa11a8e7e38f9f0c6f0f1c57243e184a20c0492a86a311fa0f841e88eff1a810f8612892550d460c044b186370c1e23f41c483e3159a10ec265856d07c21672566c4e70b323f5231bc301071223f401292550c6e4834566802524aa18dc906830107123cf47328f3b078e3e6431386311aa636ea79ec30107123ea24b1c25124aa1a8c307830104a2495407893c30d4623f44b197550a7a40ec1de83e11a8e16742b64d4789ce16647e14d4187123ea4307cf3b0af65b6c964860e95cb35546a08c4c959b2e04572857b188a351c8798acc9e774b1c9684637842618da351c3e504a20fbc4b0830124aa03c435182b71deb59c431894468d47345c81d83b30e4a3da422d464d8d963952103cd450cea3522100cf3d1dea100c79d40038402000c103425186020e2481d808b120216bc1d9903904a2199449d86a308b5094618080f1077a0ecc1c4869107ca0fbc128845b0e4a345c9e1864c9a4316bc480c9011f9d19363268d20a077020c1dd85aea073197c09091cd1af316bc69ec5f10d3348346bc464d9a7a15b2324c0a101461a620f7c6910e96193432480a503dd25ae2f8896aa0670a941694fd1a7e23e926e4d27b0702539460f4db5ac0a5804b034d9b84965b0a690c54b0a2216646908fd082231a0c83d41079b9236d48d381070222082c6cd502f9b9236d42f5810704160aaa814cc771b72333ca608db2a03b578c6ab5013a9be0de41bd8ba09b9308648b74b8b97160952083c719060e0bfc08386d70d961b546e4500981e25a6c66a92e318250aae32f8e61055619426e4c6df1b6a3722186c5c306192886510812e9f2b1a447ca4aef95de3e927f5c65f08c53f9e3118a729fc318bc6bf4f719b8603c2762cf711d891c4e39e87129fb33f142048f129b871c646e14fb7a7863e56b4d8fa89ee318d43198a649ec343fc2e64f458e321b641dd861b22ce196277fc9632ea937be0508240879b) (q (ReplayFast.packedGroup 6 0x1cf43884443846608dc1a14239847236da219d2a10fc50f0e29b85c8870f49dc078437f8dfe08ec81243499bf60c92194d3791ac90c1635983c31d610866121821885f30c1417c4223859e394210cc21904161c6416f83010dbe1c041118329064a17c40949635289d0c6e16f8e8e85f31d2c17c4305ac6a46cc096957085fb1a3c89142fb8052000a17bc48529590bd61b88301120235e2171cc0d0c523022170d49503da3f7a15bc2572d09087e1988002843715ec633421398da15ec62541c1984615ec60e410588865bba06cd3c72865000e00180d90436490c36a8663235e11fa06cc3010426000c06c8105069607049e14213820a03641808389000619945b381ef84a61e720e0c0f10e32196c5b340d983de04141a580d901e2000c0e08dab18de301cb2382c315d9070600182c3042607bc18081050696036407893c3043e07041ca87f90fee1fac42c8fe9226e0adc60b8c0f152a2fc42ea825d2abe191c0bc857708520e1c5fe42b783820e543fb8fe9226e1fec3f287f90fd61bbc16d87e91ff2571c9b487c525c60c440bc90570afa043c0be879f223a43dc33b92bd11c635ea10fc10506960d2406c80f10635084e082834b01b203c42bd8c4c83df0c04082834b01b203c49a140d981b20b0c001411581ae269a06cc0030cb61c64082834b06020d2449d8fa1022a0364295851509460aec0b6935481b30c04082834b0692045400183892786196c38c893b1f4203649aa84a305760ff431d869d0aae10fc0f78fcd1f92119c2198803102e123405b82531e2507be251865b087e117c2a7808f0b2905b621f91e30b290366082800306020d2c08a80d906920adc0b6862718fa29b466a8c131b4e070437785771ff251c40fb8d9282db4f0c6d98a67181e333c6d08c770de6070416d94710c265a2208ac30102da3cfc5568301020a0d2474c800323aa504c15395b9022a15ec2fe416d820a000c1a480d90bea05b40828003060203643718709110a200431283930dc61c2443e87eb19822efc61385772b8e566c65c81ed84ae05e4b42416d820a0c0437183490ab619f4384887b1fd259a465f888d1e9a1f142be866f2e0632da06cc3010692196c38c893b1f42024ea0984392651000e082834906960c04001809301e203646e08a7319b63064641816d2d3606ee9718899100205ea0b6cc8318321bbc2f1965b160259ac3f687f10fca22645b6936929b6255c6be40d98602000c10d81050696024c06c821f01e24f0c0dd816d240a4a9a0ddc0f119b22f140f686730dde4a2a0b6c0f118264e4c80440d992c2000a049d7090005014e8f7843f2959000e18081050696014c04980f12d364f0c0018dc11b7e36e466d8c191906176485086eb22da182444887eb268a525425a855f08de3662001c0530602024c078810506965a6c1c493c30d220d240b682131efe09dc17581ef0006188c078969b05c6095cb8f400381e24f0cb4d90291b6e36cc9858c7714ce303c00188910bb24284a3887af0fd64d140dd959b04b6157c06c817c83df0d2c18080fe82db03c49e1969b02da03fc17081ef15f636f412e82e3982636f43778aae83df188c63e40ff99aa188c6674093820a0d2c029809306020d2407f93c303de1bac1708a731b7230646ab8c8309d2174c2bd82db1b5a241c6be9193096e223a170d2a7113220043118c7721da333a0f7ccd51826354463e857b0af256c49038da71b26095c2be84a1297e40dcb81965f23160f640f740ff820a0d2c029830106920b849e780ff0c4a18a46a48f190af6241c6cf40ff85ea35fc80e8c1119a60b8c07f42f58c5e29846648d450a4e2fa2170d3f105c21894314851f20390b86170837f0c5e2fa4ac08a6085c7149cbb042e18c6e15e465c42af814219240fa41f78afa19bcb8140538126014c0b082c105660b52029c105049a014a0f6c0f119b22f14559966b1859014e0828249060204141a58053055e024c1708371060a53743c281f703d90b8618096c3220a40ca0b6c0f109c222cc6079349199d014e0498301020a05b41b8919f00a6084c18283890dae1b2c3309753042617acb8f80990a920924adc8ebc80a7014c126810480a7024c0b685eb00a50806575857b15a5014e1b8830505c60b8434c919f0402009c0348052846b17ac89182a70c4105b608282fb05ee0bf42f5809306960c0436f865f1b8625e43a384a102da3e9c11a81f704d60bd416984c78cbe023c820845f087e4bba049c1050696024c8ac424181520902049c10504a6024a1b7c5cd1fe6173a049c6df06e2024c109836f060a1b5c36886cb19f6024c1b8836f233e0c3633097531c3d024e1b7809306e2175c082834906960c0436f84f701e24f0c1c482b70f3a0c342f68305098e177a2f6c6df0bae0dc4049836f09ee0c04082834b01e24f0c1c4879d061a0adc8cf834905c617b42a89509009650b4a7a85c322d63ac22f6c6190a1617b230cc2e30d960dc41f783df27f6012ca9b8bcd29e913de049836f06e217ac34c820128820f7a263c6fd043215445ff436f81260424461430d88aa114c80581a284030b8c17086d506e2467c155843f0c31024e1b885d7020a0d241a583010dbe080410984c7060a0adc36b86d10d9633ec1b883050da21b7c3308093201643a2049c371060a1b448cf8f170aa20c341f781a30126) (ReplayFast.packedGroup 6 0x420c0cf42f98cbe52220b7c0fd2ea205ba0f3c33103ce02641b9800305be16843d780f10cbe1c6438291a705f20d5c7618f630cfa402c8e88e1e8cfb02641b990e9033e55947b680dd2b2654dc7bd8f0d1c5a3d2217cc1e701320dcc16f80f10bee073c08190e9033e03743a582f90927128446f42f986e6197c90f82f917d50cc60f3809906e6000c16f80f10bee469c24990e9033e037419895630cf90cc604c837304ee197c38c81350a8a1f143e883310b7e37fc8938ddc89271704231c85729d90cc632f845f08c65cdc0d141e78bfe1ebc16f80f10cbe1284198843f08be1fa40f341eb844a07ac6ef433185be1ebc382800306620d5c078865f03ce17ac37387070c5e0b7c2508fb90c1a0ff42d085c91eda15f405c8493103e20d43d780f10c760e243af8fa508d60a7434046e78f5e03c40f385eb05be197c373870783a60c1a373c2df0a6e079c07884a10cbe1c1c39386e68e0f079c3d780f106621c1c001865f07b21fa45f981a28fd317aca4447078f5e03c416f81e70bd6197ca448d848dcf1734668859e83cf000c0f346998cbe117c3288e61011e49fa2ffc5f711bd138eb6e9464866317dc46f82df039e000c07884a10eee54ac39391a70206175c31786e30e1221f43eb84e3066207f43f445d78cbe10fc2c8845f011e02acb6e86d30e96060c85943d381fa1c1a17bc2f70ca10b7e2fb86331f6218bc1e985d7013217dc07886331f620b7c21f914d082653b216fc699107e17dc3198fb107d61c143d780030c5e175c1ab83730a9e1b9c4778f490ee6084c2ff81b705bd1a662eb809904ee17dc38287af01e21c643198fb1026a01bc41e843f229a53b420f8698907b17dc38287af01e21c6400186331f6201bc09a85d7013209dc3178161107e0fac373870910fa1f5c3b9888710f21f1434cc6991079221e0fc87e890f3516442b94ed092a5c6242bc4391c3d20fe312862f0bee315c638443d887a009a2ebc5f70c663ec431783d30bee1ebc078865f0006175c2f5883f087e4884a44926708bd20fe00185f70c663ec42eb83eb0c5e297c1cc9079042520f63a38f628fd3186c17647d182ca05a487447c582d65c1a3d7c003035d0ede04c87451bce075489241e78bee175a0d7c2bf059a079c31985f71f621284851857d035e0db4078865f0e8a07548c389630d2a40f42eb888d0ebe0dd43378bdd049218820f3c2bf059a06bc31783b7035e18bc3b9862f0bee079c5c88ac683cf18bc99e81e715a603d44e341af8c6617dc0d78ca91f6106be16686250c6618bc2fb8fb1035e3f941f58ff12bc506be1a7862f0bee18cc7d881cd035e03bc1ed81e70ee51e7632f80a9087207d432f843908f2116a0d7d621035d0eae85d83aa8de30fcc70d86e58902428a029c65f00a5031e06380708d8b0374ab146b3a2524b54a7646a3802e09d234ccded10ae381a34bc6650e8640f2063c0c720e91a5636292b88207040ca16431b887e197c047831b1ab11a1e32f843f24421a3ca56467da29a420a338c0db2815191e54d857b15310ad604c9195056918de54f929d28bd0be610482f88bf3317c2bb8c68851b0b8491087f10cde17e20fbd2e303ee4702048d197094e1d0432f843f01220a3422f40918cda10fc53e86bf24421a1c72891a30121025e04b83d9229913a63a084e928261a0c2f582432a81186e16c8b488c331d8c03145fd9fd21f6408b45f991324b8a2f6c66f2ba5177e12b94e08baf1894317961b18224cf457c42e380520b8a2d7c83f2965156e2a28ae88a431974290455585b642da11fc2e7047d152638c95a48a5b06c4b54452181525b7a28fc2e527ed144ea0a8a7a822b11c408a44e9895a209a21dc36d2b950f8e1b98d04869742643724335967a1f6a198d48b16c10c163a295ca8223196c0884301895a5ada17dc1b510790be6134926c85eb406cb7342df9a56044c5f2414b829614b428989fc848f091c5f886f11825091e37986f51aed087e21f828881ff1aac0784003843e000c07f82df06021bf4198823b0bf1087e0018af701fe000c37f82df043e08eca99801b14b104264478b6c81ff03fc1a581090df245f4001830106e224042d782df0dbe4c9438e8e9684171c9c992410981fe0d2c742830106e2000c290933721f60cd4084820b08fe240417a85af264a1a44392843b0c1e351a10cc54d27e504861ef81208203519422f40ff86021b7c1b880ff00060cc416f8af721f6570c38081090416040410c8901227e0f8c2aa82470fa23a5a10cc66506e2570c16f83310602129c3a082430d5a1f9c192410186e2000c76982fb2bd204042bd8dad1b42188c6d3410185f604041b880032b8607e42908ed32bd2082c16f80ff0dbe0c14274410180060cc410c80ff86e20bec18080030a420cc457b90fb1da6570c084810103f2082c17c80ff0cca147c48085af26aa10eeb71843b0ae615b40c68ead08bd147e33290fb02020dc4ae18af705be0cc45b382430d8a54ca07fd69b01fe336c6418b011b723704a4e8379249903fe07f969b0a92147c2ad86231b7a52741bc86088ab7152428f96cb0c4609746de454998ee36cc57a86711b6d13a627485791b26319457186711b2d0c6e8a6845f094a5a4a10cc2190635147e63e8c770c46320a1a4c82f09d5091e123834900e113de24089de89c3027c038447f8df6))) (q (ReplayFast.packedGroup 6 0x38607080690a9a070c61990a715c23b0c37f85f30e4217e20e1c54d038508668fd959302be530a0e1d3f3214e22cc57040e18052038499b90a70aa62b8411d88b282435644a6b40e1847608648ac4069809a01a40148337059a097c070406980520cdc034804d0dba0b9c90a81210aa24eda090d2150aa6429c1669215066e2094570859b0bca144a034c23b009a01a401480e1910e485419b85150a9e0b349e8859a80d3013401492150a16154411d823704660cdc07c859b0bca197415f8342809b01340908adb070a3fbc37287c8809b485419b804d0a2a153c034959301c2037401492c515c101a619b8121242a153c28a8f35009a01a41498337242a14542a781c31d861bfc1f2823b02063d7c31b96e685270b3490a8029066e14542a784630b35070e2cc82931f7d0136090921507fa0cdc15686ff0476040c15f8255009a070a156c121242a0ff419b839106120afc38385150a9e3c340e182ad07425c5c7b6877f1e910ab61b683232b2a053433841c38a2a153c78683911e6a00b415683a11eda19fc47781c2855b3e2c18483231f4a56547ae82ad1f26372ca9e4707859a0afc90a8337048614542a78f7b0052511cb6681fd0bad17feaf789c885cf1b242ff4293947e2dcc07a8a4c82430cdc149874505ce04841ce88791ff50b9e0ea829282430cdc090921511bd0a4e90a83370aa6429c1b688cf059a456430686ff0476040c1d0829323f61c1c9a382e72b26068a149c3371eda23bc7c58f0d016a0afca9e87c91f26119414948ef834e06947a495951eb9233e46788df859a4562467c33702411dfe3bf917482a30b040a845038e02140a073c0e70db122e623e85cc85bf0b9c16f48b3a1fa56341fb83bd0ad922beac695b3292e116a44ac73d2649223e15c8d6a910f4b6c9734879a42a1542297c52f0e69097e36e825e90af1c6432e8a5c907f12c43e8483d8ce61764a07919110b621340bc8799112a12d496990a52cb9097e37f891d0476178c9d2825f27a51c0e33193772afe23f401343ef8cc64ddc93b90f52a465474355421d843a0fbc7af8703265d20d633193772afe23f483e48338bc620ca412d3a509061f2240fc5e524411fa66ed94970c051c7637d87110e4a474c914871d0bc61b6c11d93db07664cba1eac3d507ba3d7a390c7212a061b4c2d147d18cb6394435647c5a68235523afc3732ac105b632f816c8e0f5c5c0d146e7847630cc19194d123bd1a963ed87d5085a443c1408bcb28bd1a165728d5728b63552252c23b00061294438959304a9140e17385028cfb4f6c01346378da64ebc2d1d5952589118e9aa843f057e168c16683d908c6014c36484c502065b8a029c65f00a618dc28943d987b202548a645a39a7a19241ef82cd0b45192669e836d0cbe10fc00b80950556453422f86d30d2e072c57e909480a7197c0298637a166060c08345f58e3608ec2fa9595258a1bec36d85ff8da61b5c9e945f98bea56540019743094a0534a0545f5847617ce9a383230fce5b0a252c2e701b612922ebcb9b0c462e522d1d14d0f3a3d5c81b453fa7320094942846080931bfc36a925f18b60122230c81524ba118228ec6492065124e2f584928a274254910965f281249fa288c25502b60c8a27fc65f212a10fc17b446387d6118a264c57b13b1129611d9346809b013411244938dfe08ec347862088c71bfc2f581030555109e172943a87a312941ef42df89925ab2130c71904c1088e11d853b29d658d483b412184761bfc59494cb0259007e009801f0241040e01082e5046654ca049c0930586040a049c1030126128c2ff4093820603c40498741232e1a4c34582bb0a0e19bc34290170afa1d7a0f5c74b2441024e04987050bee07ac28a852b07d617d20f5c5f70c663ec43d787050bee03c408182bb0006024c1ab81eb0a9e088c8ea9413059e10e48c4422387123f420f5c7af01e2197c38285f702c20fac0b681eb27e22fa20f5c6250f5e1a920e5c3df2d2650b2049c10301e2197c0e580930a0e000c08187af01e2197c38281610c66189415d81eb0a3a144494393c9198e05b4788974a83d703c4081816103d6088c84741eb80de024c283842707a203c432f882502060aec31281610dc6000c0f583eb07a605b4500802705be19bc3d793cb0bf21cd444883318fae1fac31b42df8f5e03c44b781030cbe1c64b7b8d8104ae13fc9e583890bf23dccad88cc083d7141c0f54093820603c432f80930397072c0b082bb05bd0be632f81972af6117a16fd4c908720b7a049c5f711be040c078865f00de0aec04982f907d60584312816d02090be60b081eb81e2197c0f583e9265107ae15d8b152b1a0b7a049c7af020603c42fb80930e4e423cb5d866f146d024e08180f10a7e1b8c384887d0fd61f3415d800302c2189404981671de2068c0bc808503d617ac8ea86832442095c13e86471dda144a0f5c08f02c2197c863844f05bd024e29f806f0126197c41285f703d610fc2cc85a32dde3dbc2d88fba83d7000c0f5825517163f742f98e3885bf39440fa410382060b7c07885f70926469c23141e781320dcc87486c5033d040e2ff810303ce17dc4b183eb0c5e1c142fb8fe10a4e4072081c5f705be124c081416f8162391a081c5f711be079c28382df0f5e03c40e785cf0e4e040c49b90ad0bae01bc0b7874b05f2) (q (ReplayFast.packedGroup 6 0x6c38c839d0aa5076600d8385057e076404182cd046e197c0fa4237814e020c0408e9e83b3006c3e4823703b20afc1c287450cbe00740fa4237803607643a2838528ca173c2e6853b08fa15a200dc745066e0b2c15f823700365c3c0ec872d057205843e4801d03ea438445c401da25212142e6401b866e000c38c8069003a006c041812d2ae20aaa11bd1a7046e10e43e442378e020cdc8be8745057e0b2c16682370dae1b0c36a82e50a92197415c953d0cb247ac3479158846f0cdc15f82cd0e020b2c1928237054e02ac71f823b22fa0f9c8ac42518cba1aacb2d88fd265e03f40d1844f04a11c1e39e8f36821b043468f80291f6203c493b81f90dba197438c8bd5261a2974649800326c62d421a9d2df153d0436674972f0e7a0d4c0868d11187622545ea86ef05b61c1c024872119261dfc1648a2d1dde33a42be84b70af245fc67f85d10baa0a3468d42c98226464c82387e50afa1fec164477f821a344461d889517aa1c84649870700920b6c37783530a8e28b4674919322ae12dc3f18cff0fd621cc17097228e431cf444a836d03aa1c4e1a883aa8e0f1b6c39e85392dda12ae38d8eb10b1e3654a5385c686a70d4c5ea838118750f8e18a804886a72254986410d8e0e28b4086906b261904361f18707145a04342f48048821b2f5461d83810e0e28b43898c3b06a6324c1c48bd507020b6c3838a2d09563e942fe87d50fee4144a9380ef037205c408688e7208e34242be8eee86a72f5461d83810e0e28b4255873f06a6012480a87138dde141c2a38ce91a1212dc2c291372562224a383c3e3187612ac16c930d112a45f45ea80490702464c3f1920119d112ae19f870709560122383c70717aa000c5a88355145a044c1a88c9312b222043ae81f9113249dc73292e28e0f58e4255800316a22f540fc931f0faa1f6416b804906aa247c5168acb19251a662f186f71ad112ae18a930c87c7000c5a840498d3212ac64382cd009103ce1c08642809301242558c8719e633dc33a870701e62adcb928cf50bb230c416c825d0c860e0490a8bc881e71c1c0248cf319ee19d42558c8701e633c41f197052a2e3b343488c3110623b641c08bc887c712ac64387070e7e03cc67883e319da15dc677470799ee33e4024862919e512ae618804912d20de425587352eba2262255c0f319e20124679866f0cea19dc67b8cf50bca53a412b94c703f2490a079cc3101e612ac372c1fd0eb512ae0248cf30c4633dc1618ab681e7321c0248cf30c460b3467b404981e6012448f8c86809303cc02484ab17910126024866f27291a660018b4481e703cc34c8cf719e218bc67c4699858603cc67880490cde2adc0018b4503fa1a645e48f4b190e1ebc48f8cf88d3300a467c84ab867e11fc677857b19b903ce41980f319f2247c6438bc90bc658ec0018601168903ce5e480490cde56740019639168a07e498f87d51fd21cd41c08c308093012407981c319ed03ce0798cf9095618bc67844ab809253a42f584ab2a9a2502255c0490cc25d3c02441c3902a504a079c0492e0233c437b85eb00062d1448f8621190e205411d8ecf179219849b28ab6809301240788cf8809333d40018b450c1a253c48f8c870dca33c42ea869919ee19cc02481f903fe070c5e482d70dde0dec9fa80f30c12224487b87d710b221cc3dc905129260ec406a924683871bdc99293f3067e08ec844873d03860954310815b275d012648f8c870dee000c5a2894f1e962f2499293f3067e08ec84487270e7a3df40e186210956012234cc6e519e2247c0018b4505862adc0fe86988dcb247c64386f719ea000c5a285e32cb64e943108ab71792089c16b837b206a03cc3f18cf70fae4c7c0fc81fd27ca33c234ccab7190e33d4a878c3081e71bbc079830e89c32c1c0fe8a888027004c270467f992a0de461e411981a20462322cb0f0af62c2231bd2012e4d138e0d1819f01ba564a097c4f9025d127622f845b012a0f7a17ac02901250b467848f0f0ace3be2123c49d0fa1083e15f890f17ce083c60c86650e863fdc2bc857b17fa301c110c2c505a1083e10780911331083e17a8a9481232f9c78f843f041e3064a098c130cbe1c6448387410122556c5f8824712762a541e28b1917ce2ec425b9697181e17e42e9939b108d083e34e8f39087e197c4878719041e2f1452e82210d7e1644271869888c71ad42ef91b0872f0f5c07c420f87224f0c5d8800316320e5c2be820f1e710e5e231800316320b64a6c873904ae224444c87eb100257fc0bc968505ea2a5404c8373072e067a17acc171e722f9c33982770af22ff40018b1905ea083e10782211789148671f852122c9022e1c4808a8bf307f472c42f5952a0bd4448871b176221643f582d904ba5384a0d8bc5181e166e1b685538e8a408217ac57d0b1e51cc39942e985d20fca110c71b06da1d140ea90a32206128460c8bd7204218c4607420f9762118c1c8820f1122154ca6d8c17120e51ca107c2d9297e243c3f588592bfe53840bc82570ade15c4b4286c10d921b4c36b8429182e524c3228c0f152a0884b8f820f05e9154e5e28bb12786536c39c94730afa47a2231c66f0ce619d460b96bd18250f961d0946d23fd0e86233885c855b1204a97902d27450a3e133828e8527533496b425f87f20fdc051962c84671bec38941c38052) (ReplayFast.packedGroup 6 0x14c15f82008437086c62242018402014c19983b90c8e0b8454787af10ea03c42f8c81f0cde221a170c20100520ee2100c2e100a61b6c1b6873f117208042f888b106661c6c3ca862310e917c648f805285c30afc029428d8342095c979405380a60b8414645ef80062c8a265c00316b50b86170934300060dcca5d82f32ce50d9654f87d5221e0b641b9971f04ae0d947da817903723aaa24cc003297512561bb838488df5b8ca7d802685c300a4078866105c231ac10b8099087e546c22f862f0c660ce4251894a85c300a4170821701263122170c0f10052085c04982b126e207dc63388910fd60b82146c05307720ccc3238aa908de15f41468029151d11de96d80f8851b03c484a86d3051911be02983b90dc60ccc3238aa906f21cdc44887eb00522a3c17080f08773552c56a420b85b20de437586770bb245b432188910fd621ccaff84b508dd038637686e315b1014e24c885100a62aa407088b104162a3c1dc864704020b843f8889929810ee6029849910a203844588ad1077221d446a83dd03061334a5f85730afa10a49ae43b980a62b4432380e1155212641058a8f000629dc24a8200841722c4100800314ee191c1bc94c12d8a22440dc820b06610386001805310a21c6c24c86db0e0a0ee419f932504764fcc10e85f3233a1c9c220937f264e13e4070815902a6056ca16971288830cfc1a0853d0be90ee602988510c8e000c53b82d9093208045548a8f06ee0ee443a8477088210fc56884958ce622ca23bc0531552191c547837702f24172220c85100a62aa424c85710afa5abc2b984cd0996000c53b864705b20ddc1dc84410f120f7c23b8b4f021511de37b819d0e4e105482544418ae2000c53b86f708821f5482880ef0336067404787271dbe412c20c9010888315c42be864706ee4db21dcc6f70e361b6c33488d524520f742f191d303f2060c26694bf299e1d5c2b981b92449072e0c184cd2165014e428849900a5025e1c0837b0381014e8ce8053012e05462f794ec812f467424a8e1e80a70264336919d00a61b6c04b81cb1d5a054404c866d042e0dcc38d84470ada1b2436b91410d460ee20e5c217243e53b493c83b5086e435cb8f82c12311025e8ce91ef1c3d014e330929700a65d4c02985eb233a0b04343405380a6467416080970da610fcb81868708f253b204bc56d0882387a029c66106e6026421f914d29da0bdc23b86d300a6025c96b85f1039521461998c6b097e0de41c288e68c13175430486b10c851ace15286b289331b6c39d84991172225c38d88df097f214425f48df912e1c6c46f88e780064a4246fc8970e3631ac467c379070922e619986652b9522ce19992e3110e22444498ad10fd621642ea9493292a5ce4a2648b195ce15ec5674499893219bc458837315524cdc5478377266e4d24547449991620dcc1b88a7706662aa439d849910ea4c749928a8f06ee384c1c981f90ff2571492187eb088e1b4c4c1949491630dcc3234499a5b21cb42fb801f0932423a447c6ef07024932443c6ef07021cd444887eb2b8e07b48974879a63e219e0fc838687bb23f49978912843b19a446a92db2452087441941e98cd21bec36d871b23a64b6c2f183dd07aa1b64b7381e926fd215e1998c4918d64a449b283988cd71bdc37e8550846310e4118894086573d7c19545ef886e387a04ed4ed013a15b210bd29701320dcc335821720fe09d2218c30518f90e161c280ef1c222a7a1c2c09906e643a40d081b9291d0cd6a5f8702860b17bc107c20f19aa0de41c9875b0ff21fac711945f02f2095c0fc971f15f609746de968522a90bce1bc809921da1fe43eb87eb153e4b84a2f420f9aa2083c2bc857b1b260ad46d3420f8bde10c40ea836d15f60bac18287d5221e0bcc107819d02f20cd2179c43115f636f41798c7c860b0c146d983852642304a3bfc6dd10ad0e161c2874508610e161c28431910e369a1c2c77f10ce0e144d694650862428a3bfc5ef1aa21dfc3a28d6e8eff35446b7887918fa2a7c3ee88290fbe0b646a8836d22a6364c38d877f1aee527445884b70d7213741e290211b6617541e38dbd216a3462443c57b1aa121e607792652bb6354242ec337059a211e3488f968f431c6c8104777850654922f7c00317290c161b686dd0cd20c148aa42f385b20974aeb835f02f20dd4179420f81de1ddc2f7801b041d1dde1b687450e32408468c82cd245d17be3a28d510bde2e540ea84a10eee461c8518a6d1aee22c42be84b7270d0cd65ca81d50e8a0db40d190e9010a2bec19a8719204236cca4d82810f9e410c89a8c7c866b2bec6de8c7d04ba3ffcaeb42f397ba07541b6819d04a603bc0cf80850e8a0afc57d87a11b6607f419a82f28f43408463e87a1228e0d6c3df4831816a37c23bfd195111d1c869e180931e7d1a3e4bc868e8e03000c2774659875e44eca22808881db1b4c36a80ec8baf188c4f0459da6d22c722ccc5d7171d15a66028b36886312048c687c8884f18ec21843ef82c21f221e1c4810b390e7624087c886871a7c24642378aae16620bad29727a258940018719046e05d40344237846e58944128ef2846f19742f29625066e0fbc8c78427104a0d0a0fac3e70f9107660698567134d006e19b80030e32006c1c281d902c201a48be82cd21361f242c983f103ea45647f783c283eb)))) (q (q (ReplayFast.packedGroup 6 0x4142f7804d020a070400b82d7024619a40ba82ed03f248a40b6868682eb005c02680bf020a07045cb87d51fd24fd2091c0170402013408281c126ca086a082c20104ee02fc00b812306ee56c408284ce8247005c16d8201017e01340d78097041d040e0018174817f005c08180e7020646740e580bf040209dc10d8703037d040e05f84bf1892239c00b86ef009a31ac1bb810304ae53a4083c66f2739040e0268c6b2e16531a05fc04d002e0c2410082770bee02fc0018856817f005c05f80e7887e197c1c088870cde5c0c32a857d04ae416c70695c6817f005c0268201038207dc00188910cf62c8a00bc017071e08040838017017e0f6c13b8399039a0de43ad810503fa06fc15840bf81ce005c0018645020e08040e680bf2a1e20b2073c0170006191408180e7040207e40fe93e50561040e0818107802e01345dd4103802e000c3228399039a082c05f882c81cf005c58d40bf802e000c3228399233a08040e681cb0e060ac404981fd1e72531c12b81ea802f01341008277017e000c073919d002e0ce41098773020e488c1058d290cbe34f421f81cb0205041e00187730402084c0268339020e34a4a8781f903fa58e45c0410780061dcc10082770426013419c865f1a7a072c2f592a32cbe2e0412b8954802f039c8ce820104ee048c32f8d3d087e072c08385eb25460aac00b821d011e117c1e8914c843b5af432f868e820f039c09181cb087e080413b8d3d0cbe4674081c1bf020e1bec19f82af043a0f641a0853d0206009a10ec43f040209dc69e865f093a404425984792e05041e0e5865f009a1d1c0f4810707b245620f4c43f0cbe488427f82f7295a1b042b884791706370a091c20104ee039c001804d024607040d7817504ba0b641358375043a0adc0f4802926850ade026932c843b0134100827701ce048c0e0800302ea0b640d7867304ba1c6c30686eb0bb2503c314869105c2216c36d86fb067e1e647cb84b522f1048e073919d040209dc026810506ea0de40789673067e07a43438623043619a41ee95730306133409180db05be168a0f4c33f0df64674001823b03d24c942208c330dce542c3928511271e14fa082c20100060e4c3fc87fd0fee21643ac8fe9254e087408284ef04ba232c358826a843b2e5c339939111961a8439c84290dda15f42d28ec918a104161c987f90fd608043ad8e2303f207f412e81f12c721e22073c003009a080413b8c6b01b24a440739389099e12fc1bc82d904d5039e06c802926aa0cfc37d86db009a31ac38c8161056e31242f2821d0d560f7408283d501ce19d4375939e856f01341008003252231ac0fe875b097d06be026874c817f06bc99b80be83d7072c21f965f2cee1b4c1ec894d212902fe100804d005259cc9a181eb000602fca5d944703fa4444a8782b6817f4674332804d01f223f49bb957f106a5a5c23b8703094657c4b4a851f08de060c36384371a0e1c9c05f80db1522072215bd4c702f20adc3e242e1809a59cc9a18305041652ea0f5c04d2ce60de49a141afa66e0b820bac04d0ad105b6379837b0cea4e72026c04d005206bc8ce816d040209dc0ba8725063634f40e592a3035e05b418d96bd0cde01343d781eb05610c6e078804c82eb01343d7816d035e1c6c1b69021056207ac33796bd01e105b60d78175009a46740b64175809a0c6c0148174871f000c322431b835e080413b804d01e206fe21f81cb0a4206fa107c25d04d505d602687af05620e3c0f581af040209dc0ba41eb835e080410d8381009a127c443889103e21facb3541758cde183c0e585f503d505b633287431fee05b4078404d809a126490a8175035e1c6cb959725009a000c27787730c8a0b6c1078175040209741af87ef109a01349de891f2759083e1c081758bde01360d7871b06da013436e8175063659ca0bac1af0e36013448483b92ce2083c3e285f102ea0242107c20104ba18ec02683b9035e467416c871b121209dc339826b06ea0e0479c8337043a083c42e86eb04e6313c906883d002e0caa1dcc1af0e361b741b6831b8e7e1e52026c04d288e0d440d7820104ee086cb9281f104ba1c6cb958b810ce61e147cb891f0d2109ae339835f0c861fc43578899119507c6a158d9c809b06bc38d836d07722694166804d2ce608040fe967d0f8a59cc1008277223659bc342404d835e080413b83b905d634f40e5831b0bea05843a580272cbe09ac2ca804d0d82144a026c1af06da1c6c4d2820104ee34f418d81cb0bea1d2cb2f802704d61654910866f03e207ccb398513110e1b24048804d074624a22fac3d90c910c6e0e8831a82db1a5c4b98513234605b21dcc5f50cbe199435186471a52188c1dc47899b4615ec6a646a38426188c48f8687988e15ec634464785b208040fe83212ab917d610081fd0cbe59cc3e285f3aaba466c3e743b9877215eca1b43b9923e35320e6cba10af62e9a0d7c1af0cbe199433480d9189203c49aa891f0c4604120d7c003039a09449aa83b9020a58e40d743b984a24d54166862901b10cce31d80f084a30db412841cd86da07349aa82518e7e0d4434a91c8839b000c0e681af989200a40d741cd8e0a07e4001929106da058407880292d2e1aac1cc80d907ae41b431a86290a565d2c0e6825085c300a49aa409d887e19b491086550da6099c04e90b28403) (q (ReplayFast.packedGroup 6 0x73205ec135017e3d9c78181391e82051c7c584f9026201847c291c3017a010c03e800107d2491411f40bdab2a3d5420188151c9601247c384811f1a159c2c283e480c3010c05f8f67026a3a4c74a83b303263cbc09c81471e823e2c27c84151fe604c4aca82e7272e20549378f8d1eaa15d47c78f870ace00a4207869f1a024194086404380c23d040218f85017e3d9c05e8f8b1b5204ec7818f2f019f105c0af40bd80863e1403080bd1e82015c79180b3017e3d9c09a8e931d2a040c78181391e5e458c7c180e52d1e061c0ca85b70b863d543978f8d01ae033a072c0bf1ece0ea40308f411d2604d40218f85017a040c78181391e5e458c7c180571e4602cc74a81871fea3d5406b8ff31f1a033e23489651d223e1c7c0864b053e0a1c13840bd817e3d9c84d832280c302fc7b38061029a3cbc79181352b2a3d5409680cf00863e1405e8415082e03947c540bd911620547c689651f0d01860218f85026a0004030812b2172005479784f91f16051c8858f0280c302fc7b3813502c200a403092451d5e45f42c9848709f2120c1f38f8b1f1e4b94205869f1a3d01860b080431f0a01847978503017e3d9c09a8877076602f41958f8b008a03960a38f0280c3010c7c2813500061e32021c4011e46010c781806101ca1d8a021cf2302ea010c0208f751e5e17ec01b81af0f6620241e58123079d05d609a800100e23c8c01b80b3049e3dd42fd81751f1e1a7c0e6881b1012210c1e786390a4e10747c54175817e3d9c0b08135000201c4791824f1eea05d42fd8003006e121c7498e951cae06bc3d98809079654341e783ad001e3e1c101820504f203d420e92591e5e3a9464541af8ede496a0bbc46b08d23e3c72b8f8c82eb02fc7b385fb006e496c3b787b31012061c1e583cf1e5e048e00780f5040903963b6925a817f000405f8f0301ca3d0409f81371f16567c79740e5817e3c0c09a800101ca3cbc0a28f8b23be005473e411f853e042e142826c8207108c022824f2e8d039605f8f03026a036c0019592817f06e409a805b0286052492881af1e5d02b632c8f86806b000c085400182ea00047c681031ece03347c485ad08d2048c056848b10321db4044803500563dd41278f02817b03948f2409f89f23e2a000c0011f0a03347c480c51e0607447388174800300047f98f8a8003047c78180010766027a000c0cd1f1205dc0818f67017e00040f38e050f4e1db408f8f03017a070479141e78352069c7c189f11e81027e05e8f23017e1b2c36b809f1d263a5401a80331eea3cbc06f8fec82ef040c7b38001017e1b543658e931d2a04d409f95031e81047e0818f67019a3e2402d81d102ee3d040d38ff3023e3e2a0bbc05b0206000405f80e5025a079c7f9817683cf02fc00080e513e23e0c09681031ece054c7c581a9019a38c47c441d18206000405f86d50d963a4c74a81352a064942081c0a10146027c21a4001819a3e2426f81031f0a07440f38f03200e1d843b390d10f5613cc2808f8b1e8200047bb8f831eaa582c0d98f2f03d607c60c38f6683d716cc3c841e783a2040c7c280cd1f1202b405e80c31e463d9c27985011f163d042d981e70ee21eacb3141e7819a496c7c441d183a2030c7b384f30a023e2c09f8f4083a33c0c27985011b51047e2d981f11e06048c8ae41038416040c05f850703a23c0c08f81491b52051c7b3831f0ef63cba0e8c0bf013e01141d98f5f2119047e08180bf1e06047c7a0831f2119047e0e88f6702460004815876722b900060e88f67034e137c09180cd1f1202b408f8855061200041c4839103d5074605081d10715040e05180a1013e079c7c182010205082e2798f8a840306a40608f23024603347c4802b09e63e2c2d9963f03e31d9c3d5879083d716cc0a491bb2c7d02fe0ba809f0146028405f81e7886a3d9a05fc0c51e0600ac05f8f8b024658fc3b1876d038302b404440bf817e05d60608f22817f028c0ba8ff309e6048c0668f89015a03240628f03017e07347c781c12b1a3e1cabe869d2019073623583428383033404281751d263a5430b81cd08b902fe7b3881b10321d943b681c1017d07367f583c082eb03347c48f8d02ea16b40648f6682eb05d47c641c19ece00ac02d8123038253f20bac0cd1f1211a40918175103620643b2876d018203240628f231ece3c0c8ec802b29fa3cbc0e0d63f026a49440d7ce351f1505d609180cd1f1202b42454123819a3e242078103818a3c0a06cc1532e2d02fe8ec8f2e812f111c7c3404d876e075404c8ca903ce5b8200bc017024601341009647012d01360268102812f013408280bf01e24e2469484ef0f8a1c6c332873b1275013604b8123017e005c026820101b206bca8d90532cd5036604b8123002e02fc10080d9130e07c206cc123002e591c10040978246041405f804d040219a404b80d9067234a4a87820b03f248a491140978246080405f8017009a05d463581af233a025cb3587f11132416c2be833482eb080405f80170246591c9c4919d0e0655bca5f4123820a084c091821b002e013405f80f12ce623f425f86652ac20dc45918b970382467438193772afe52fc237857d08524d74a0e93df0d0d048e00b8201017e12fc08282130cca013407896732ac20dc45918b9703824c840fe87d50fae3fa43fc91c1267e44c42d38c42820b) (ReplayFast.packedGroup 6 0xac7978f850076168400980cf1f1a11a40d580431e0610749298f2323f6056c6858f40819f027c7c285a11f12004c24080cf1e82053c78180fd1f0e57442a18545147a00a427a414f883a056c72540fda00e45ec1d040cf9f123d9c05c802b1e5e3e1401d8d0a813f00ac7978f851f123e2c04f8f4101a2033c7b381a72161033e0e7809f1e823e147c5802b1e5e13640098001146222a427287171f1a28f42de80f10d561f44a1f8a34813f3e1404f8f8b00563cbc26c8013039e04c411980291479027e7c28f891f160ffc0158f2f09b200ec2e484810b9e1c9c0ce859f0aae15ac4098f86812f10147c5404f806258fa023c01307fa105c78180b703cd010e2d080358026590c803402b802600d47c280431f1200ac79181931ece06347aa81a5002e168405c81c50f521d948038f030f5a20843d390c30f4a06647498e95207e011c7c585c91cf20ffc245846b1f1e498ca578f831f021f0c1ad863b02fe155c8184047802600d47c280431f1200ac79181931ece06347aa81a5002e168405c81c50f521d948038f030002567a021c0351f0a00ac79181931ece06347aa81a50332005c2d080131d263a540218f03006202d40e287a90eca017c203879b1f15010e0158f23031a3d540cc8047002e00048738f8b083601c40a78f4101ae16847498e950896115c7c385b91f1a159c272846d134d00d60158f2308aa00ac7918193008e01f400b8001076600d47818175082e173c2e480710e4a54bc07e8037a546230a01ac02b1e46064c7b3818d1eaa069400b85a100263e2405c81c50f521d948ae840f1f1100ae00b8085006a3e1401b8f0300863d9c0278f5500fe03740158f8903a20ff41b7840d0e4a0ecc7c596930422558c29d925c8057013c7aa818f00863d9c01b8f03006a3e1400b8e931d2a00ac7c584530b7d00ae01580af1d263a5422980890b721dc47c687ab29fd013e0218f67006e3c0c01580af002e16840098e452229010e01b8f03005600d47c280170026061c7aa80431e82053426f9559009e0804030cf891e06103404f404f839e02bc02a85a1002616ec2238f8d1f0e14b42b38291115611d48014043802606b402185bb0b823e347c596d70f1e430cad48567012d010e7818f890056004c2078200806f00d47c28037019e3d9a01bc037002e00d47c28175010a06e42e78727033e105c0274037802e00d47c2803702ea3e2c2d08013084201840af8f411ece598c3d490dd0766013c0b18042806f02cc0588f891ece073c4374035802e00d405980af01623e247818f670942057a01ac017000207c47c580351e82567c01b85a100263c0c7388f890b82080a01ac1f11f1600dc00b85a10026036c0a9914b1f1a00d47818e711f1217047b381ab1c8d07c60f88f41041600d4781420b806e004c103c407040107c601b80170b42004c0f884df09ca3e3410381870405081e24080371eaa06b406b80890ed6096c750817c83e300dc89980170b42004c81587ab1eee598c0f88f5484073d9c7229662840353f4057886c83d70a4405541e7889e0a647c341d18172004c0158e6c83833b447bb403581b601040a78034835f05947c8417582ca040a027c04f118601fc06e83b30cd206349518e8a82c7137c27283f309023e32072c5a91f1a12042cb40bf9eee3d02056c0ad2be6299a056c6251fcd021e1d783c880c3053c43740439eee3d52009c001026a02fc7b380131e0602b47c58da9028e3cbc3bd80870086076c833852a8087000c74a80bf1ece010c7c480ad00263c0c6d48f8b028e3cbc09a80db032a3a4c0c385bb1f1a17147aa80611e4600ac05795631f0a1964a538f86810f010c7c484a1017e3d9c0098f03015a36a47c581471e5e1dec06d80611e4602bc0218f89026a000475781871f0654847aa847523123e0404388711ee902b605f8f6700863e242e080611e46004c781802b015e04d47498e9501ca061c0ca8f5502c63e1435480ad07fa44e2056c0611e46004c781802b015e010c7c48001202212cc7c684730159058e00185c1083e57b40b18abb0cd2269414940e5817e3d9c0098f031e5e04e47a080431f12018409a8001083258cc1b680e501c60682009c06100863e2405f8f67026a0004009842521ce409c095c01501cb170455d8293202212cc1b684730342420c764854c802702fc7b380431f1203947c58135000205d4797813b1e8206bc0098071002a0064095900108ea2a7480141af8086106c7c4417580863e24072813509422642072c0431f1204d40728f2f08362642072c0431f1204d407780bf1ece3e2c09d8f410002482ca588061034254dc833841b0a5501860218f89026a01846fc8f0280c3010c7c48457017e3d9c0c98f2f1d263a5409c81471e823e2c1d296328087010c03e80bf1ece04d47498e9500c247ec20b841d1f0a3e2c0c98f2f027613647a08189032e0394a58871702ea04c417380291a5a06bc24085bd0e5e167c2288572835f3e342b785871a7105d638b848700020fac1f3850111c602ac2e38741243a081c091c2a51f1d039602180bf1ece04d403091fb083a3e2c03e81d5185207d428a4061808602fc7b3806103263cba05ec2952b59018678180611f0a100c05b80bf1ece04d409c81471e823e2c27c91c32b2a008c7aa80bd1cf656341fd8f8d1f0e3e3c2b391ff28da))) (q (ReplayFast.packedGroup 6 0x3c8c0068009006e02243c7876d031d00560308f67017e3e340d5844b1f12005405fc0611ece00240158f2f2ba213cc05f83fd083a3d5478195190aae420200ac0611ece02e40098f8d002a16b40e240bf89e630fa00ac0151f0a002400987a90f4a1d9406590071e06107440a406180c23c8c22580be819f155c8e240bf8002004c04180091f1202fc067847b2b1a03a47a080151f0a3c0c803876501d73e2478180b700aa00049228f83036605dc8c494a31f0103a60ac8131153a02aa067c0611e460024000803f02d239f205fc0151f0a002400980cb0ec2401c7818169017d032e00490d109e602247c640bf80c23c8c004841d23f50186030800909e63e3405f80b301963e2205fc06100563cbc00a8f85007604940044061ac9a00040158009002a0214797800d00c23c0c7c2803b03e101868138169084a04aa01bc009085220540658200802b00242278f2300c202fa004c0151e4603a40048f55006e3e340d8802b1e5e034c00a8f231f16004c26c8deb0f061e2c12d883702fa112c7c483ff0b52161c2984037802a3c8c2278f8508a23a4c74a80371ece49242de8016806f00ac7978f8b00123d5406980131bd61e1c0d290b102ea3e22004c0371f123e2c00a8f23089e3e140158f2f09b200ec0048f4103123d9c2d98b84801300240678f8c801300dc7c480151e463e2c0c48f67001203a62278f84801302e42d48013035607143d487870f4a020c214802b1e5e0004b1e8007001207040f5898c806f00542258f22802b3e2c0158f2f002600547b38211001a3e3401b8f55088e3e1426c80cf2c523d02067c56b213100de00a8f67001a05d43c380ce802b10a400a81a71f1a3c0c7c580371eaa00342dd9256806f02bc0158f2f131e082c01b8f84802b3e2c0158f2f00263a4c1dd821b1f0a1364006841b1ffa081c10984df1e8200547aa92411bea3dda00ad083077611ec8168ee5102a020c010801501d603a42828f2b26c1086e223800c842705547c5802b1e5e004c0008e931d2a3b94038915b008a3dd400193e718663e1429584d9143e274c51a83ff03fa3e2422489bf06e6402a108c02b1e5e00cc7c58013016206ac2d58e46840f00ac7978f8b1d2a3a4c00084471f0a136422483bb08f640b47728815010a004c26282071f1a5b3c10884b30b42084cb068f668427365480541a79e0602bc0d342119f1a00ac7978f8b1f0a136451c8985247614ac6da9335012633ac6a184070b563c0c0aa8f66840f155c0158f2f002614042b58f411eaa06b48da40cb8afa106440a80890f1e1db410380cb031e3d9a065c41908f6032c2e0844b25ae3c8c0578f0302d20af48844207877611ec20c902d1dca20548b9818f1ece170481292d68403106420d81a79f163e1c0158f2f1e0600b400981a71f1210342d484690245070623d8f86834f3e2c781802b1e5e00b4009844b088e3c8c1038f84820702bc713400d801a00ac79780330026040c01b81a704023c0a0d3c00d0206011420b8ee5089a230c12792288207040c006801300563cbc0198f891f16069c7818045010a0ecc20b8e1c834f103410041039f1202cc0158f2f0066004c0818e271e05040e0068f8900563cbc00987f302063d9c0ad8f41034e16c4929400d9f1200ac797803300263e14738925b1e061dbc3c3800d07fe3e2c10884db01f500367c48f85002639c4781802b1e5e02140068f8b083a070473a421180563cbc06880d31e8218747aa400da4b61dbc3c380b309b237ac0068774841700ac797803303e3004c10041c1816600ac7978033024b13cc7c6808910ca1e3a05fc415102902260158f2f0026137c27c96191e81018620a84df00563cbc00980372ba213e47c68f41036a534c3c7902b0eda1d9ca7e8f030fe607c201bc3fd006e57447c5844708163e2201bc3fd102a137c77283b5010600ac797801300023e3401b8f550382111c226844f008a3e247918071006602cc04483df0ede4a8c86e8125017d00de1fe881509be3b9423d83b50106111c226844f1f123c8c059846904063d0403080e3008a00da101c07500563cbc009800101a206d488c8291277507c68ec8f6683833c0c1fe881509be00ac797802d00263d54223844f1f12018479180b31e82070404441d180563cbc01980131e8203440d3819909be07443c380fb24a616842848f8b084a152c5fc95b303cf1cec8e741d180563cbc3b791d8833300ac797905f2c1e1e3a067c02b1e5e034c0098f8b1bd6033a0c7c02b1e5e112c0bfd1d91e4505d600090e108e600ac797879f0ef246241518e80819f111c7c2409f8ace47d200ec0450b423e241ef85f7003a027c244881b1086093c1c38638813f05840008f890d3e027a00ec04507be19a47c4801d021a1a7c7c7824f2de249dc348401d82c21d0435686930fe6007201acf89000200d41d980cf008a105c03883df102a4e5c4a082ad0cd21a2c7348f8f26ee40640788f8d08de1a7c6af40cf806a0ecc2d08f8900563cbc0098f03005a02dc06783f308ca103c9048042824738dc02f40cf9f123c0c05b802b1e5e00b42d0801300020ff402f876902c22084021846508d6027e09180aa8087058400084910d3e56d47c74035813e3e142d08f89008616dc2e18f8d08d200d4781841d02d215448e7825e80873e140158f2f09b63e247b380b9013e) (q (ReplayFast.packedGroup 6 0x203420283c8806f00ac7978f8b1f0a136420d8013080a287a019c0371f19009e0158f2f002600b405b8122801b06247914007804e00347918033000e3e242d6857d037200fc02b80551e823c0c8fd815b1f1617242058952807f001c0138f890b5a02e40048f8708da06ac03d80131be2009c0068f2300fa001c7c485ad017200247c3846d0356004c00082911bee3e3c023869d007e123a023c291004e003479180471f0a00047498e95053a0a5c7c18f81050a11641d182d2808f009c0038f890b5a00247c3846d0356004c20080b9091600fe40e87ab038900ce00380271f1216b405c80091f0e11b40158f2f00260ff40198f8500760ebc07e848b1e06206c20e880929e63e2a019c027001a3c8c0038f890b5a011a013c04f0832013c03f8007035600247c3802b1e5e004c05f80271e4602c48ec92530ede1dac2bf90dd22e2417c02a8f411e0611d4044814e804f021c027807f00123e1c0138f85075e00ac797803b000e11b40d5807b00023a4c74a8475012e13e40448f410f1e40ac02b80d11c921df43a880b51e0600cc01f82bb0f2502fe043804f00123e1c0138f85075e00ac797800708da02fc79180091f0e11b40008e931d2a025c04496310f1d02fe1d791d9288a10ba04bc47508ae06442df872f09661cec2a5408780123e1c0138f85075e001c0158f2f1eaa159ca8087a305ba44ea027c07f00123e1c0138f85000e11b40d5807b00563cbc7c5804f1e06021c7aa80970aae02fc84c80ca817f00247c3807b004e3e14003846d035601fc027841b1e05025e0048f8700f6009c7c2800708da06ac03f8f8b009e3c0c20d8f8b00563cbc0048f87000e009c7c280871eaa01ec23681ab00fe013c78183af0196025c41c8994812f15f40048e931d2a137c88084751c360fe41de910d0ada4df2043c0d30ace58f491f950080ff0a44000964a806b13642038a1e806707740048f87049e3dd40f08f81050a109c1374027804e3d0401a81990255009e0138f0300663d5403f808700aa00247c3800708da06ac03d8013000216ac23a81eb1061021e7c584f92b4100ce781802b1e5e00247c38a5b000d009e0048f87000e11b40158f2f10de056c7c585ab006a009c0ec8f54804f011401983fd1d263a5403f80e308ea0eccad0902d004e13f47f68996806700cc7c580971eaa01fc04380bf29023c0a05fc0091f0e001c0158f2f0026000402a802d016a017c3b09171052242aa043c02b1e5e004c7a080bf1e0600b405a805f0ec24344043409780663e2c00380091f0e00ac79785672a325404781879f10de43740ad8f41010f417c01ac4df2b4100ce00381ab002616ac01981c5016204aa019c7a70eda1154015817f1e5d001e0dc80091f0e00ac7978f8d006a3e2c00384671f12025c0198f03005a58fc3b090d1010e3e14209888b07663d040b1905e810f06e47c6803500123e1c00384671f12025c7c5802b1e5e00cc781802d2c7e1d8c3d884d9010d00ce0dc8f8d006a00247c3800708ce3e2404b8f8b00563cbc20d80331f0a136406585011c82386c619802319d600a409940cb80563cbc7c584d90372004c7a0817101a247ec71d8f22812f3e2c01583fd08223c0c01984051f0900ce065886e800f00d47c58f8d0372001c2088f0300663e2400680e91e4500ce01a8f8b000e104478183fd1f1a06e4015803302ea3e12019c0351f161014003c0331f1e04947c181a9006a3e2c7c680091f0e01ec0158f2f0002001c781802d016a063c0e8400780663e3c0928f831f1a00040bb8007012e063e93f8294800f00d47c58f8d037200ac7978007034e0034791818f1f0a13640d841a780ae3d047c5802b1e5e544c20d8f8509b225220bbc0b901623e24791807d2251025e0198f8f024a3e0c01a8f8b035200247c3807b101e1e948788809002637c470285a11f1256ac21081a71f0900ce0928f83035200d47c58f8d037200247c3807b00563cbc14e80971f0a06cc7918033016200340e0817703a301540e841c180563cbc0d98f230162025c7c281251f060a740d480351f163e340048f8700f60ff40e08f0300aa43c42ed888b1e8107061fe81b31e46003401580971f0a00d47c681b902eb0004022817500e106ce04b8f85006a3e2c7c681b9038207c478180e9036507c620681b2838304947c1829d035200d47c580091f0e01ec0158f2f03823c0c02a802d016a0746849963e8383025c7c280351f1a06e4015818e836711547c4418f882e222c1a34097806a3e2c0158f2f09b2063c0038097036300247c383af00563cbc01d80130792202c18c80fa812f00d404b418f806a3e2c20280091f0e01ec01a8f8b024a3e0c0d4829d009e3c0c0158f2f09b20f140c780b901623e2479184570836093c7ba860b12fd069e0048f87075e00ac79784d900760f220c7c0091f0e01ec0d4829d075e00ac79784d9007643c440483c8809f015420380b52126013a092c02b1f1a04940dc8947088905de781886f02eb544c0b8412b88aa3c8a092cf8d001a3c8c000807d251d03a67c5802b07fa0ffc8fd8f850197222c0b84035806a3e3205fc45503a23c8a030ce49046e47fa01bc16100021a7c8118f8e806b000400a84f3006a13cc1e1401589e612042da8419096643fc0f3854a8013002400a8f23001a106401b95d11f1900de0308f67002a) (ReplayFast.packedGroup 6 0xc54024873d179e412c0018547169618dc51341738052344a0b8c895002d058e00d894a82b31bdc39d931321790556337800c808f1974ba98046829f1bdc18e860682670cfc38e412b8702083a092c1fd0be5048e88d81fd2cf904760bc8a2482370de466d40fd805200ac07d80fd086104664e48a8301ea2b5207ec0f5015903ee01495e881e720ac26e40ed83f207f4af88d8c81cb000c02140b38a86005a02ac315002d010e02189e100aa010c4f080b3002e03b44e880e50c62276a072c0b3002e03b44e880e513ba010c31589e081db51ac25089dd01da276c33483d7218d03b602185d681d751a400b40b381661b6c4e980170af214e439e84ab13ad02ce02189e100ab02cc4f1404381d6005c021805513c503ae4ed80e98076005a072c9d3099223f433492290e7a1a648e740e38372565a021c70513c6010c4e780cb80521eba021c9e3072203c4317862513c2010c4ee40b38c6a18a431789d113ba4b6c4ed40b180062d4a057d5390c0900ee05891db2206129c05786630e8200ec18a931d22861214023869a8077129c058874101f20e5c23b9187007502c63a080b101660934127818116be065c1cb8a38817f091418e40b3894e198c0578741263a02ccb1590d28167198c05985430e820c5492591cf07d902ce05887410d8e093438840b18166490c36687410cc626049d083150b8202fc2a38131263a4f940578195031603b40588702817f225405940bd8dd64e72059c39727c502c605280a70d3502be05786dd0e82129c17c8dc2815f1794b4a9103129a5a5a04fd16729d1025e55083791565024636e96908113129c00b40878e82005a03fc003162d01f60488bfc80c747ec271405d96c20174a4540618dba0daa02ec01701e2018c21f806100ba207c337820c80c70174334871b0dba2972030c05d16c2148c5ac8b990219017e1ba8ada80bb0bd45c6405580aa4cdc4e5405784ba182202ac31513aa1bd4345866f001a0b344e7404fa8d6005a023c5e31daa180a022c5a1002d010e2f5837f0086490c04989da8087273c1bf89cb06f6475412b84e913b23b8c4ea83eb13a214a448589cc8077198c90c83bf1ac500de4838016806b0dcc04c828d2e3d00ce0128019044900aeb0d8598804f176433b8008803b1bb49ce401596da460491a40138cce1d7a006c37b2739002612e82db01e5001e05082a52c2d0006009801d1e0600341fe802b1e5e00b40038f8508263e2405b805f0ed220840048f8708ce00047c5848b091a16a40194007801a0ff40158f2f003a3c0c01680130c3200ac79780011f16136400e8f0300123e1c1d7800d005a0ff49074001801a0ff40158f2f003a3c0c01680071ece00247c3807b0026000420c84151f123e1405b900701fa05841d792170ec21da42fd880310423dd4a9891ff039a18ec2ab8f8f05060e0c2418c611f1a3e0c2c180bc801b007478180151f0a102401a8f8d004e00ac797801d1e0600b4009800d0c3e0222006c013005600547978f851f16136400e80091f0e00d47c683af1e0600b40038f670792201440688030ed244eca7e800d1ea900d601380151f0a0074781802b1e5e004c28084f302e600d47c54027800e3d9c0138f89007600dc7c685bb1d5900ee00a8f85003a1024781403780563cbc00e8f03005a004c031804900123e1c23680151f0a0ebc3b088030b0e10ba013c0091f0e00547c2801d1e06004c80380fd0ec21d8c2d0880300c247fc2c08f8c802b007478183b3002a137cad083f31f1211942408f8d006e3e2c20685a9004d00de1d9801509be0fcc2408f8d2b423e249cb801d1e06001c7b380091f0e004c7498e95006e0564aca813105ce3d542ba8567081e288a01bc4df2b423e242408f8d1e8206d400e8f03016e3e3c0548055000e3d9c0048f8700f600ac7978013006e1d843b290d12c8204647c1830922c100de00e8f03016e00ac797802d0026017200ac01d1e0600247c3802b1e5e000401b8f8908ea568401d8f4108aa3c8c057804308223e2c00a8f8d08da06d404482030f1e3d54861809e808700ac79780d102c20074781801329fa1d84868811b2c1606d47c184451f1900ee0b0888b007644a47c18f8d0e623e3a01dc47502c2001c9228f66806f00ac797801d1e0600b40048f870026119c05b840f00be01243b48821006e3d0444584f900863e342d48f8a806f004c00e8f03081e00ac797802d016e017c3b090d10eca121c0b080071ece534c0da8f8d090203aa00ec0371f12011c7c5840b0076105c1d980091f0e00dc7c48467003a00ec20b80471f160ecc0038f670002011403881551e82058c02480370012013c7c684fb281a230c2b986690ea9013e01d8417008e3e2c1d980071ece0004022807102aa3d040b180091f0e00dc7c4846700563cbc00985a9287a0bec3cb856710423d5424580b3001900ee0238f8b006e3e240048f8700563cbc0098f8500760ebc1ff84d90792204c402880b0aae200c40395310c7603c429a85330b42137c0724047806e001c7b38009083a05a43f9803fa3f6117201bc0071ece106c01b85c102d22aec5fc40378836001c7b38e931d2a00dcad09005008a21bc37e81551186114c08e862126ee058443095531e4a2bf201bc02b1e5e3e2c7c284d900123e1c1d7803b000e3d9c009803702aa3d0406880fb0f16))))) (q (q (q (ReplayFast.packedGroup 6 0x4a02120c935114e257448b92810fda1f945b6932511f108fe03a807901ea4b3c11989228037005c3a2801b1dd6150c2a38345047e0db40ea80630482231c45e889b01ea08cc460424180f601e4a8b82410e36438c3df87c7048b4bd484242418db63d8a11fceeb0a860d142a3824511b209dc3a2836d03aa018c12092e90cbe40844b6823f12cd091613b8eeb0a860d142a386db048a239452e836d03aa018c12042459dd6151c2a1834504ee1d14122836d03aa018c12092e90cbe408445a823f1159091613b807500f203d496780f504663bac2a183450a8e0db40ea80630482166c491424180f2438c70c87be8037006c00b89710af20ad44c4401b919a006c4d8807500f2000c47582410f9609f2120c077221e575c497423f80ea01e442f401b919a005c03a80790efe2684001801b11d61c3c48642378af225c2118d281046108ce85492808463000c47540a78102020c05280a72c8908960ba8b52843b020c21e421b9c2a385c3974213902a386c22e421187ee0fe401282408417188c313810c840f000c0e841c3840e18bc0e18c10840f081c17181131ad9081e312862905c6070e0898da481f702b4001802b01ea03ec80e95e9012618a46a240ad815a29ac53081778c5e10c204fc37304c1004e0bb8a090026280c04f8a0713f6039436d80170af21cf44ff8669087627dca1c889513c905de00980e91405004e072801302ee2822009c09f140e27ec072873b00262814313842b13fa27ec25b80e5266e279400180430baa373c16189b88027000c02180e5266e279416b873b0baa247c4fb81c313fa10ac1e389190af207f44ff80131371070e16b84b70dea509c6e787530ff626e43ea974c813f027c50180e5040e282410581c300a6005c106c4ad10a651ac2a1825309ee4b920e1c3fd0c4e070c502420b81ca1cec215862702b22812103c09f140603940bbc6310c46014c0278a04813f039404f933702ed027e001804313ca027c1038a08813f49dc0fc82cd013e2b5c4fb420793f64a5c34e8579037e27fa072ca0b040e039450480290c5e27945018387000607e4021851b20d9052e001835681cb282c07880e5140618943198a0500a6044400b40e5840e00ec505838703f2052c01489e520da0392103ca0b01e2005c4fd89070af227fa101d04310f1060619d8180820b18c4029c105021a014c074810680a7081c1018a0d00a628ac082810d0cb61c641b689a8840f0bd451742038006080c4fc875b0085080e082810d0006010c0fe82c3137904161018a2f020a18bc083410580a628ac32e86dd040628bc38c8a1f020a15e4511890714ba27e428594631419080e101873f040e4c944f442078406247c51483450086014c5158623020e49dc0fc931f0faa3fa466189f884072834001804304060dec1038107270626f40298a2b0cc20dec377816d001a0e4c514866f0ff217ac32987eb180627e2103c0531456180493b42038406000c02189f9137a28343ad81fd02e9080e1b980531456198438c92e9002d053e2e8963a8247178c0a740538006010c0918a0d00a617dc0ba820328720432101c20300a617dc001804302ea048c50693950cee28a412693e48407014c2fb8003008605d40918a0d040650e408681e720ca28a4363867719be490a091c203123e0afc90a8a29040e26f2029c203020e048c029891f058e28a4311810c80a7041c2ea80030086080c45288a3141a014c0fc81ff03f6082c08680d513d20cfc10686ed0dd60124514917d264a08ec12a84a523f60482106ca0d041a0de44fc420d941a082ca3a810c81ab19cc9fa82d70dde22443eb885910e6414432083b101aa134c6f0420b8586048a029c12300a60b0c0864053941a000c021812304ee080c3398f4b13d20cfc23f80528247041c0018043137a07f40918a0d2a1e27e2091c0030086041c105810d024627e2105c203123e28a499b820793d2009c4fc4203866628ba100c38127ad07c68d085f883671b040d941ef8cba08c20f5c661051d077696d883283b306b4ad441d180ba2e6a0e6c68d2ca1071625484c6838349842aa41b38d9e1d220d8c65b0699069ea9387e116d906663e694e9032b095c13d419186f2118a0c7c86726c505d60b9810702e205d20bbd3250e4a4ddc19f886b0df61b742f29625252e49dc35580af0e3a110c29083b50cf905d600b802901d233ac0868c3d05b21b743348217158a15e4680871b14ba325433f820f21da34743fc85e52cbe1fac2ef4173820e05cc074810c82e7041c47b817507ba085c5e3817315122f4c339869d173e0b6412e820f2eaa247c1a886910f0a3e5a0bacbd701e223dc1ee81cb282d05ce0e59302820f30dc0bb8175191a0de40b99337179e0e243778017031e129c083908e831f199439d8695135207bc832417582e60b1c0ba81779a2600a44a54175957a05d45e781772e4a343a0bbc0272e6505d699b817382e632340ba8bcf02ee4854689417782ea00a45e74175802e05cc646836d186e05dc0ba857d06123ec46898345169607547778b790662289c29c87e302ff50940244177870230da0bac0451a0605cc64683091f62344c0ba837506a22f720bac0451a0605cc64681d506da0d145a5905b11220cc461b417382ea05cc0b88175802e30dc4a58bcf05b60de40868ce302ea1bdc0b68d0c82eb) (q (ReplayFast.packedGroup 6 0x58c3bf8ce082c75894b7190be8163141c38c8b2f0b5e154c69784470511020e0588c3d05b20bac0418163192a04341bc8385158a083c876875b1a3a1fdc0fc81fd044a197c7f48107198606fa0b1c01703da1dfc0b141ed868a2d4c61e80831a3a07b411082bf1589088616c810d00bf017c10741ed9a3a0d145a98c3d03aa020c086836d17ae1bbc1c083312ead020e8a780b1002e020c56280e9020e07f461e8221192a543ca63929f03da3472110c74112b619947fb822081070b1c64a8c3d0006233c5a940818102020c73040118f6a0042141d62f003d01f603e8c1684e331dc0fe8b2c847f0cdc5ee8016837f48a4218417382e62c1a034c1bf04e229140348cad00062dac194889517da08fc13fc7d704f31fe4a424271802e52340df406984f235b403482711ac909e66939183037e3bac2a180490c620b346ba4069837e000c77585471a4e0d4439f897b0af20db40ea8d5d0e3601a41d54271837e1cfc2bb8d5d06da1e820dfc1bf086108fea148d26837f349c0148bed0af2357407880e718a9013e0b8804e8223013c088817119490446014804f8222328c0df8c9f009e18ac64241bf837e32940888ca3009e18d464241bf8222328c0278c85037e18c464e41bf837e005c39e8315008e5a920dfc0032cb62a9411f8ca0809f06fc652804f002e51a4120c6c72dfd08fe0888ca3176a2cc416b8c1d2026083a0dfc1bf009f013c65280931939013e11f804f193d08fe0888ca30c463272088c017058600ec64e8aa500062cc411f8ca50222327c99b8bb5062a523416b93210de6325c50787d502261f648098310847f32740888625193d044611f8ca5002e090408880f0848308fc652801700761a2211fc01703ce1bdc0ac800319422cc499b8bb505ae418c642803b193a0b0c2538aa50482094c0fe823e844708ec99195952bb106a619e822282df0e6c1c98281035205ba06ac3811639006e00d80d484df006cb2c401180360042136c01b0e9d09ae00d886284c3336c9e18c2d156643cc66c4259a39e1c9491442458a72005a120c24d20c908fe48c840908023c0201ac03518f24cc211bc32104f5071672e93cc837f0f5c07f415d88aa111c0f794ac81cb523400b40cb85ae1bd4089807ba4020d22011c15d083213e403d8023062e1b6c2a8407b883213e49cb40798d6e514a03ac6ef2519018600b8061143a01d4538800300860afc4e4807b00f2299a03dc061143a0db43a286dd0cd2572c9e04079824a004a03ac061143a0db432f8075117628f400b85790e8a295c7fb903d087e0b14b2f96dd056a0714055407580c20b3450e406180c24f02039c0ef006901860728003008601844e4807314e603a42ff929f298e543c0bc82572d0a29c2039c9c906f2000c02182d9041e29c43ad81f924ee17fa030c37900060e14021401b803600a403a806100e601de3fc90ec80eb01e400d80750cba196c491862f125501d600b80731122018447891c10afa4b8c337801b00ea248c3178633125641ec48a407580f2006c4a080ff00e621f400d8fe30e0a245c223932b0a4e245400b952b01c901ce001807303f201d2039c01b00521fac3eb806100ee01ca03ac07500f501ce0659495250201ca065c8d3263e23c203dc7eb0036000c17a823680f303c400d4075870e006a039c00311a1018600d81bf048a1ebc065800300c2238446888d300361c140e8807500f208fc3f787f1085a226466180732cb658e466288bc80c3000c0658245003606fc3d78061003601dc03c824100e603c4314899d125601ec93b4241803641841208237124624144ce87ed0fe20b6c1c086350fca226408b8fb107d625da120c01b00ee01d403c965b2c7207e495b88f11182080c3e7827e81970b340df4061837e21f4030824100061fac11b80cb00350906120800310fa1fac940801b0e0a03a40e8424181d224aa030c1bf048a21f400d87af0fd601844828923047f01dc03c836680c3090411f8061002d090600d87af10fa1fac03b824104b2241446484ed1245096642c8079277a01cc33492db068a4c6c3eb87cd04b209ac45f425980ea01e413f424190fa096400187eb0481096603b825910fa1fac1308003117a4a04460426ba63e22f2130c261000609aa130c01b0f5e21f43f5928104da246c43e87cd00f201d413f81f90fd64a0400d87af12461a742f2963904c109b62bc865f12ce1b7452e801684d7006c3d7887d0f9a01d403c88e1198a179434e963911b215e446e8261802e1d140f442458052006a120c4ef2502249a11fc719047d08de94188e0837f006c014824105d623d400d8237127a080c3f681be846f024c00d423198f243b20dfc8d72502244204ec547212d01ee0fc92b6803701ec3e5910f003606fc4a2807700f2436c497407b837e01ec466807500f209f203dc1bf0036251403d8075125e08c43f7884d046e26241bc8099042e268477389b1087e02743f38f28846f08dc0dfc1bf002d090600188d6837f1b6c39e81bf2a2e3d8c11fc07b00ea01e438d90e3013237f41228e02837f006c00181be8467150c39e90c8837f08cca4681bf062a1cf412041bf837e08ce46b88bd11a601dc03a807904fa1f2c88790da837f01ec03a807904c203d42bc82331236230411f803b125609f43e587f5037e427c493426180ea01e444d889f1ffe) (ReplayFast.packedGroup 6 0x399a083c017020e020c0b086dd0db6456429b810d02a605d428e815682eb0b04159961082af1b7c36e86db0056456435f86bb0d861ca4b658157054654fc15083252d3609347468ed703fa4aca0abc723201e57d20a9c1070106058435f86db0e52052c1f38903201a54fcb4d8eca821b1b6c083843101061b74375915902c21afc39491bd03ae0f9c8909189201a387c329969b27864e74130410782c203c435f87292a7e020c36e86db22b2240c00b40fd8cee44f206acdaf0ce636c205fd0e10ca102262418df281070224167816102ad018e313801a80ab1cac3948c990971014e1618661014e1afca9f805300c6020c02a82c1047602fa02ac6c30d7e1984a9f86bb0e561b7c19680db28160b0402a4083814e1afca9f86dd0d761b0c39186db03a6400cba980bf01060cb205fc6dd0d761b0c39186db04920c9c041d71723d64562031c0530586198405386bf2a7e1b7439587230db61b7c87481d320065d4c6c782850342015412480fd0435015635d86c3065a0d2c2ca959480a70b0c33080a70d7e54fc361872b039e014c0d182852646363a029c6bb0d861c8c19e8327064a054c24b97190b9d01263908eb48037000c04180170e7a006c36d80551dd6151c29c8053009229741b681d50876018c0c081310f76044ca0b40b18dda0e048274055817e306c02a80b100a50156041817500a902c605f8c2f016203d405f8083002e1cf40bf9325173d02fe02a80830dee02c400b873d01aa0de418a904b0092151c0299325017e041c0d6810d03da2f1c9c181be83db1bb405882d9003603d425b9201153e0d4c3f188910faa095c8c988cb0ea646c45e941bf8162005c0418bc7156a07b4a8b8ce6835b005c041854700a602c43ad81fd05862a240fb8ab481ab020c02a86f7002e035404180170e7a4c9402980b105b25d545d9801701060c5402486371909015602a8c8f035a0de461c41ad80aa323c67280b1002e020c0d68bd120d6014c07a8c39144a0d4c0bc825700aa30e42bc8cfd070a5a1455f825d1a2906b602a8c8f016206b402a8ce5037e014c0fbc0f502fd06fe00b80d5010506b602a8ce50162020c37d8bd102fe03d40ff805282ff0b5c13f82ee817f020c37b80170e7a1c4418a801b245202fc8e940b1802e020c1f18b43016212dc0fb8b070dde01545a6801b259a2cbc58e817f00a62db43f1875d0fd64d1444c8fdf08c64b8c31e84ee82ff020c0bac6f7002e03561aa8706816307dc5838055169a020c37b80170e7a006c36d90e501aa2c7402982db22ae10ec5a3403581de00d202ac0b100aa000c11040b184a201540ba80e9021a330c44c880102f602c20bac05502fe041c1058003058629d202ac17f010605d412881ad01d2041c072805300aa174c1c082d70dd650948ab81130fc61d7482387d70fd64d1444c858b263e388c260916d03f60a5c33b8262835b05d4128838105ae0c240bf86eb0c1a043433a8cc300ea224444987d70fd621643f2931f153e388cac4830f062200e406981e1045206b400b81bf0aae0764131879f0bb2472c13683b1268906fe0df8ab884a305fc54b82c30416085c08341bf86e6006c04186db0e7a027c9748691057e5d5476c417582fe05d408682c3037d08961b98330837f5ca4041417f844a06fc086817f02eb188c0ba4225800605fc110cb0703ef05c404141bf82fe020c0019337160e06fc16c8b9e837f020c99b800301ca014c166827701d2041c2708b070ba61bac0fb82ec82ff05fc0df81070416174c001830904ee1bac04180e500a60b34597932105ae07de3ed87d50ea621142fc84d103ed05fe0df81070006020c1bd80e500a60884971889111261f5c3f29321002e0c540bf8b1c8443000c0df810706f61bac30983930ff21fec3eb87e5264216720dfc6eb01d2043433a800d01d20434110875d1132330c0df8c1a8443020c05881bf03fe014c110805580aa0122110c2d706125d548c941ff81ca020a0dfc08300360942058c0830006006c1288b2e8037020c00d810d0e3e1cb4492401b8006089400d81bf00362c1c058801b28722cba0dfc65f09dd006e0df80b10e4a006c11081ff17650886058801b0cca043432f8c910ce617543368aa305ae1bbc99087db0faa21347f487530c824fbc25a855f085215f42b68c8880371c7c041872d00362494086401b8cda0884462865f15821754339822515120b5c00d42258e4a07fa110c72503fa4d8c3ad8b9f03ff4c9404141f781062ad400b804f178e07f418a8881022601220f6c11303d9006e9fa837b1e9607b4448889903fe07ec3eb8801170e006a0f6d3f529aa25620b9c37b059102c639682cd021a020c48f80b10cd2041caa486231a2902c60b980b1037f19a408340b1816217dc0df81f71a9d06fe33681bf0d3a07dc10581ec83ef247c04141ed85b604ac55f41bf8106247c1668669020e082c61c4173859a0432058d2150107020c05880f082c7205493e85eb1bb502c605881070106058c04940b18162058e0148082816303a405880830006058c1c381f902e622644be8e1303ee3cc20b9c39110021f7c98f92cd0725058e2fb81728163000c058887d10f61f5c7f480170bee05cc086865d0efe2cbc98f81f92452323cbaa92a681631794041865d015e17dc00181730dd21c2407f838726ee005c05882031126))) (q (ReplayFast.packedGroup 6 0xc5be804d2e3e0afc0fc8cbd0eb63192026c6310036007c4488c65009a40c4059404d84d2013432780b3a9da104c8e6404d80062df41f595431ac22ff4adf95b7092a361c02696e8815b000c5be4035806a0d92055c37b0faa1f5c7f487f923825a9c1ca40a5878e006a04dcbf501d22fea044c6fb28d1020e527927714a501be0598eea80ab0e0416d87ed0fe221fc3f2889920c2045c1f58d5a80a7000c59c403d80062c42019c37905b25ac4a3184d717bd00be606870503a2333479f86e3273a071411380f10e0a3cfc66681d118ea30340188db10bd6518c33794a5005e35c43ea85172b1629fa018c0bd0726184c3fd87e5279900be0e88d71181a186c2fe40258c5618d421840238d6a480200fc62302ed001e36e87290dbe007c003803100aa4e5c01284610046095414580328047001c36d801f005e009400d80310906457c6f184051bda154439480530d4e118406680551baa4e5c1d691690c1a1af41268167069e008c6e88dc52066371c01e828501a2078c6ec4025803e00c40038483102a0a94394806f004a1a9c23082851c0101be1298ebf000e007c01882530906457c0a9801a80ab00bc12582491bb900c60188007003e1b7439186db0e520fb48ac40318d7e1aec31087290d7e007c00388150ca200bc12582431be6374423080f1005e007c00388151bca1b7436d91f923e2378c6ec85fb0c7e36da017c007003e1ca440a846123f24734003801f0e52205423091f908b6386c36e86df0066001c00f95b32b42006c0178409003e001c36d801b082200c42a585c10b6a01bc09a8e6f1dba129c0d595a300a901be003801b003e1b6c28585510063102476d402f806200bc74340258496001c00f86bf0d761ca470d881508ea56cc0128621054a1a9ca9e8e0080cb100400d4053881210046f4400782c201bc029800704a6019400f86db0e521b7c0448dcd010656546e3813f2e1a37b406e818d0136153a041c00704a6092404480531b9a01bc032801f0d7e1aec39587230db61b7cade819f25e2020c0608dc7027e37b42a784190b9a39ec8118620811301bc029800700ca093412483fd003e1cac36f80891cb6397c05580831c4a050473b80a52816067c01080ad016e106473940ad805e077c36d8ea90ec243141158e6b073e052c1848dd7023e398a052c01f0db6153c36f8729014902ae3958e0f033a04e4aca8e24811301bc029800700ca007c395813d028602240ce95951c1502260378053000e01940a4813d016a093412483fd003e1b6c39486df010638f4714854f005e3aa42d087670f560224052c0dd031a026eab18d84811338ac05a86bb0d861cac36d86df2816067c7108021034a071c1c8814b06120cb46eb82a3021638ba041c72b0dbe565433840658db6018412486dd0d7e1aec394802901e2374c16682cb015a1a3c31040078db601bc029801f00ca022404180c50496000405284310136001a052c01f00de014c032808901061b7435f87230e5200a407881312a7e38cc4a8810d0385022603786dd0e461b6c03080ad01e20aec167883e80cb014c36d806f1cce0ff400f80891bba020c05a806100ca00a43b381310f5638cc0229662811302941f489508107399c39587230e52377404181432e2e086a029c0c900a60224078800707d20324029806f0db60224078800708ca02a41fe843101360004121824b1d06377405582cd0962076c75f85a1097502ae00f86dd0e561c8c36d872901f6541410d8193030e05346ff8e4d1c6653c43b0825b0af2076204dc61309063b2a003c6bf0d761f2499480ab237e001c08340898d7e1ca4a9f86db00de014c064801f0dba1cac39180ab021a5d4c0ba80bf01f63b1c75f821b0326061c0a68dff1c9a38cc06b896508723aea029c0c900de1afc39186db0e520e9c0a5968f011254fc02990028113022405283e92005022636d81a3086201bc12485a1074e052c1848253049a0ff40ab81bf035a026c6ea8613011237cc994900c835b39fc30981ad1d19026e05b94830ec21da48628821013506fe74d86131dd206b615291a482af170424d84ad2252387c0ab409b8916119404d846b2652403491b8ea2834701bc36d83a70052052a029c10d2ea60b4c6c782a900a506066418673190102fe05180a90d7e1ca489480be82eb1afc3949614821b028c123406f803e01bc0868017014602a424d854505aa13dcb7a410d821a1afc394801703ae1514af081751c3e0c1c0784175802e1514af081d7021a387c35f86bb0d861b6c39482d31d3a40cc18391bf000e5a6c49493c31dad04363e482b9021a3fbc69f410d869e0b3400f83e90dba1b04ac684810ada139c7634083821a38ca00fc01f01060fc41f7415388023ae200fc083045e007a024c4d5002d007e04183eb0092020c25c80a505a603148078055003e006c0a98dd32c46005a0a9cebf081e3772052c6bf0d76054a02ac4b90d7e1aec06691292a220b4a024c01f00920acc1c640498092020c126805507e2387a024c01f0dba1b6c024401f81061afc35d801f014a054e0548006803f020c361872b0dbe007c064823b27d652acb6a401f81060fac00f80170e46173c27985cc803f1b74394801f0cf1041e35f86bb0d861b6c39482a32a7e0a9419293c32d363b5a041c0830dba1b6c083816103ea4562086cddd027a) (q (ReplayFast.packedGroup 6 0x1e003809e821b001c174410b800e370a083c00714b903ee0038a7c81db001c91640eb800e1522065c007207d02de00393388163001c7b140ad800e53da04ec007299d026e00385b880df001c36c40558dea5a32029ca9f0fb610b40fe955c809f0e1c01ec093009a006c01e800301e2013c08885231e7e22347a6857d0cde15e4b818008809f013c5888b5b2cce4caa027cf3f009e141c291801717be31140e78e0906621c9c75b404f9e7e2fa201ec04d0036407c023803d009a006c80f804700a6006c80f9668808f41844428801008e2bcc1c98a14808f1b8c8308885100221ec3ec887d0fae011c0888bdf12b244c409b9050809b001c1b680ad002d011e830887d0fae06dca148ba88063001c0264009802e011c00d80b7006201bc0748cbb001218ac65c400980121cf401880b70136284c02a8bb92d4a000c18a8507166a013c09380cb194d01be05b803101d632ec00480b7006202c404e806e8163015401880b71772000c59a82d70012284c0768ca7009e48043f180b1184103b605b803100120c5403740eb806202dc65b8047016502de00b800900aa0db40ea873f0e25011e00480470df203aa023c017243a002400b85431dd651ac023820d006232e43118cba80df32d42bd804e808f00c4004806f196d00c6001809b006203ec05b8b7500aa2c3408380ed2cb6011c53c84ef2c8e2c82076c03101f62d945ab84b701da006c021851900aa2c3408986f5016e2dd40748b7b16ee13ac5789232820f002401880b716ea03a45bd80170e7a03b400d96a50c562dda07dc009062a00c45ab803126a503b601880b716ea57c40048017049a214a05bc003006202dc02a8b0c81cb0b6c09540b7800602dc004803116f6188c5bb801728d602ca06bc67309dd02de00b86ef02aa1a2a055d06b002d00c6018809b81ca0022041c62b003500c6041803100aa02ac34e80e9013607dc69840ab8012005c39e803100aa02aca35801b01da035c04d8315016d03b60558017010600c41bd80ed1c2250a2076c0090e7a34c469b96a528720c540238d34815701540558d371a6605b45ed40ab80620154055809b17ee1bac33a8359174902ae0fb8082806300c4041800903fa005c39e80fb020e042c178801b0a8602ac9f980ec821734dc3118d32820f002439e803103fa020ca35801b05e24d8c9928bda81f700c40fe8083001203eca35815900360bc4620950f1a6903ee004803103fa020c07d854300360bc43138d3281f7020c01881fd00121cf405580fb05e2006ca3c84ad28f623fc845868a81f7002499b8bda815702ac99040ed8bee204206bc05517e9033616b837b0ead00c600b80cd00622a3404181f715910336018800700121cf404f83911ec640c404540b787fa002433488fd274e18ac5fb4083816a270404180b703fa543c00940b78106015452789ed01d250e452a4083816a270400986e500aa020c30089ec816b0dcc179801280ab005c018c895001302dc05a800901ae03c40769697196e2fd41bd80551b12000c0188b7480ab002407680b501ae03c40668277016e5a5c5fa8c5d05b632dc1bd865b23aa1a0c76785eb04ae0a9c1af80552a81033607680cd18ba085c08340cd820e03b408580fb042e0332085c0ed016a085c65b410781da002407880b72d2e2b7207dc0d701da03ec10b8bf481f703ec083800906f200c2083c0ed15be085c6c440fb85b2002407880b723aa095c11894e081db002404980d780520022066c00316e901ce3f587d7226a2a7c0fc80728193000c062c33309dd02de00480f1001200a406280b71b16024c00440c5801202dc00180b5005218bc3148cb717ea2dd46c486e905ae0dec2f58393038a00343fd87f7044e19bc43f87e51fd2529438481171ab502de05a8009016e030465d40b7801202dc062802917f5031600480c18c6a02fe9e8801a816f002400180b716f6080c3f6889325c619bca7482572b8e318a05bc37b00121ba410b80030c52063c53c8b7707260034b1c87f90cde07e40cc40b5802e001c004836d015b1d147b8404d86da3642012c6ef070256dc058912f0e6a04541884009804a366400480e91b19002663280b517fa002465e804d15c61254056404d801232f405a8bfd004a36640018b7d03fa3d2c26a804c8013001c63280b517fa00946cc836d0e8636446cb85d5058e2b8cb3580090fda19bc425856300360d145be81fd253234e205ac0251b3202d405b82c715c502de00380b5004a36641b68d911b2e1d0c332872f18ca09740928b7d0eee0cbc75340b598ca32f405a8ae300061b945be40b598ca0de41c280ac809b2df465e8d8717fa4e0416b941d0b4e1d5a012c04d1b1a085c33480b7017e0f5c6cb8ae318ca006c4c58025245207e40018b7d016a0b64412812b17f902fe05b8d97009a363410b8ae30cd202fc2f385e3260210c40428c65281e09744cd40bf809a44ac6c640b7809a363493b8007009a3634334871918ca005c52e81f9000602d605b8b7c809b319402680b38c62006a026c04d0fd61f5c0598ae300062df416c96c12e3e0afc12b94e1197902ce02687d700062df416c80ed05d90136448801f0c62000c00d8b7d009a2b8c0768c65016a365c32f80b3016f1d6c65e40b5acfa446a059c0070e3229746c380b307d63582059d34f2b7e19bcaa18bfc809b) (ReplayFast.packedGroup 6 0xde438d803302720694087803b019600141b886e509dd0696019813907261fdc7f492a7033a000c277875b027a07f40bc80052ab207720d1c701006604e446780c8806f15e40954005800a00da0c0c005030101f6002807c833f00141384061800a018208dc005023504660028118812f001404b419d800a10c20cdc00528fd06660029384831f00149e1418d800a23b20bec00518b105de0028b7082eb00146164167800a336a0acc0051681055e0028b2c82ab001458c4153800a2d8a09cc00519b104ae0028d54821f00146e040ff800a305a07ec005178903c60028be681df001456a40e7800a2c0206bc00515d903560028ab281a7001457f40c9800a3202062c005154103060028c82817f00145d840b7800a3132057c005126102b6002892c8143001454a405d800a3062027c00515b101360028a82808f00146ab4033857e00140198375047e04e2019c005006607543e24033800a000c2778aff006600dc0fe8c810d4a44d2019c0051902000c277801703aa00ec6e08033182e04e4377836d05b20cc43f1882f11220c3c953905b0402089c218857d0cde178c8518b790a0e1064aa094a50de20ef46bd8a41001500ce0028017007637040ea836d1902000c27789b3047e0dd41988891254e2094218403181ae0742017c56f001100a6a5f8008801b03f406a4005802e0014078877f000a03c4017803b001a00a401880331786011c5f7850d1869011e1c381f90dc6236c014803b13ea073c32e85e5015e14ec023801b0a4630d2023d37707a6359a019c38703f200cc83640318062001201ec1dd015a0f72019c523017d00c606080f0805f001401781110efe03c2017c0f1006200a4002800d005e07e48369199174100c6002803b006202fc014863517c900c6283800d04060dec3fd8893072a4b8c8e081b90cde15f44a085c9088e03fa017d5f1009d001600682f5005e00c464e8029007a2f7c07882d706f6005cb3390610a0e00cc6a483930c52481c00287fa80670c0405b40318052005c17a802f188a00345ef83810062418443e836d03aa0cc2018c03d002e1d1428388e8805f00a400682f5009a00bc0238527002627bc0698a14805f00a4026800d05ea00bc5d48033177900be00b8029007a227401482f5009a03c4001802f0af2002407780e71849003600180c5000600c402e80c1002e0bd40018b25001a028459c400d81921d14006403185ea005c01d800301e200c459c8b250076028600182f501a600a458840818bd60204050826705f903ee91580088177032c00b408d86d2435a007c0ed002d00361b6810a801715b400440058dd221fc83087e52086034c1bd937101e218ec81a8311036a139400683950ff21fdc3ff87cd1fd2127c238800b0a4e04ec0a0810f20a2001400781e50ab2130c41d858c800b11c414d826b045a1ee43de87c121f21db43c08823108209942c686810ab218bc34f879901761784002808d040a09ea005c471053613940da800a801b1ba4006887f20c21ba41bd87e5062204fc27281b5206a4dc4078863b053611c4a4287f7001703ec2c6883b21ba447400540fb88e20a6c27281b50ab21e640f28e4f0c5e52e411685e10f81034e06986e902561f9443f906102a64dc407d855d240d04ae1bd87ed112604acacd90730aba00220a9c37b025600240a987ed11260d74acd41538256002416d86e90fca4da430886130f32158403a412b81ce03c207dc2db06f64da418890ed05b61fe43fb87eb1fd217f401281c081df03c437481610c6a006c0e583d90e96055491040d3846244ba03bc71f0e3209d43db819e806f00dc691405f9cba464a01bc003171e017c6678c7725660e1457a805f199e01dc8f78003171e268c1bc82d9006e36dc10793291b7100de01b80779ae631dc376805f199e000c5c7837905b201dc39b889111321fac4008361072a06e4077407780062e3c16c805f199e0de43768557133e15f42c580770fae1fac17782ed29c20d84069803903c205e40be856f0ae21e7c25a826d10e6177421f8db680ef017c03b8cce80bf511c15f8af506da0e4438d805f0e8a303c0018b8f05ae032c07d8db91b6e04ac63b414bacbe002202fcccf057e333c3a2836d00be041c34a871904720cdc3688719213a3a9a02fc71f199e0db402f80cb1b71017e0018af50e8a0db45c7810b1b6e31dc16c805e827b08c4aff40ef98ee1f5c54f80ef02f23bdc0cd808515ea1f3413e82572d0a08e209ccc1707023202099cfaf1f56159c7ac4127ad26558c2f2809c824b3bec2b38f14822f0dccab2405180a249e433682fe820b270c08289c6822b07f40f84093822e32c408a8cab012624e4092801b0c4e01a499b8159176e32bc60f801705861a2c553866f111d04963328233002d045e00b8093291a2844049873d022e006c0018b33022a32ac08882f103fa15e4553811f80121c6c0584117822a32ac049801728d6188c034411580062ccc08a809301d232c465786730cd24ddc49c8217154e307c139825d05b2083c6e4833f0266211a08ac09301d2179432e87190222005c2bc92e90e7a002410f922903d1024e049801b1966045465580f90c6a32c208accb3012618cc00d40939966024c17a8caa812732cc0498a1114d2005a049c029012632ac0018b33276203c493b81f911b6044204fd46b00d1)))) (q (q (ReplayFast.packedGroup 6 0x9bc40b81d2807b178c057857902a200f2030c18102ea067431180bd000a0dd4334819d015e020c28f87152be20f5cb7f86c70392005c09484a1218d011e023819d0c4600142f296ff0105011e023808f015e124a023cd3d00c2197c057821b000a005c0cc84a1008e117a030c65f033a188c00285e503de52b4023c5790369002e01d8217000a007c10b80050132055c05b80af003a009c0378047002e002c012819903fe5b8403083c501ea4dca005c209042a08ec04c866d06e61c6404081cd20065554874811701ba0e2c19e8beb043a539c04d85790015011e01380b702ae085c002806f10921fe405781752e3e0aa4023406f842e001404c866d015e02dc0ba803b004e07e4b8f82b304ae0aa402387f910b2516c00b8579004a01760da8100808f0accb8f969901320e6c0dc955500ee011c18695f8808f08ec37f82232bb213f4037403b803a081c00e8167008e030408d80c10076009416c865f00ba5384aa3825702f215e40da8e530141017606083850076009432f82d905d61fb482191350af207e40cd80cb02be001201dc2d905d60e14073950f2a7609740fc819b0fde0014426866927aa080a013c03b003a02fc0c78027008e0444078805d287256c40b69395004a095c2f6819c80bb03bc9b180e527060212013c18f003a02fc01d80d300e601d403e805d01ce1bbc2bc80cb004a543c01381090345032e17580570cbe06d415780a102f2041c888819b000902860da865f03aa06dc36982f680fb007401d80d3017e063c03980cb0142083c2bc807c8197034c0c780cb00eb059c07e80d50dde083c012865f0af2015c0da819d0cea188c03a800502f2179417b81d480e7063c00e80bf0076034c06b816701fa1bbc03988911986232c0ce80250af2015a06bc18f017e0e1401d40bf803a02dc0608175017e032e2bc943902da4e54012819d0cde075a042c00503f205b4012865d040500ee01d800302ad00ee001803a80af197c0da85eb2c92195c33782570a5d00ee00e815902a605542bc81d90375007600b8057000600740a9803b01de233c05b403b803a000c0a9803b000a015c0fe875b016d007602b8003003a0634007804d02ae15e4065808503664ca2042c4a70cca00ec00291030372065c0c5952708be07543fc8429004a2164770401d807600143a08057003a035c3ed87d7108a1fe48768085094e03140fe85f9228a0094413819c81af015c06b83790076001416c8a9f226a03d40fe80612eba15e40a880ed1132073c07b86af2aae440a07bc4d314a2038435c40d780ae00ec002801d010a03140fe80d705da213c4c940d78fa6200401d80050b4207f498b80f501ee05ba02bc00302b205d416c8111003a005c01d8741000a15e40a880ed094e03540fe913512321f6c0128845104e17e40ce401d803a015c06a80d70221015e00e800302b204441e280f902ea015c3ed884d0af2005c33284a32ab600ec1028429000a3b840124057841644d200ec003003a02dc0a988cf01de02dc07486e5000900761e2801d01f203fc00184a3001e01340ab83790cca15e400b82050d160094337805681f3029407c8004803b007406bc017010b03b42bc8150803b007406b80e9000a005c05283c503ee12b403080f5262e1f6c2168281010a512a06bc75b01890076001857b078a07e4ae28005014a07f406b80970d1607cc337801d009d082e0fc81fd2b8a00120fbc3c50076156c0fb40cb8af2005c0a880ca83e7031444e853723b60464b4140fb8bca1c640da80fb1c7e0aac17b81f30415086e0ee90f5254508360da94ac826710cc5b6401b8266006c168420b834a0242102c1b508b507460fc81fd2c7200120afc6eb040505067a38fb9028204fc785815f1ed505de78e85671e41041e2f28179036a39844a082570cde49fc347836301f65272018c15303a200c40ac83790af207641ac80bd0dda06740bb80b280630134015865f0062041c00b4203a452067208ac0f5022908060da81b683d307a47d941ff839e1284aaa8eb307d630fca7641fb88fa0bda0fbc0a5000907d615c919528ca428c8ca839c80f301e482341f1834a002a0f6cf47026e3daa0f4cfbb0ace3d6a0f2c9af1125078e0018b3a83c3154439e81db8aa219ac3884031809a1c64015c031005507660e8866f006219d40ce81d7836a59220eac1b50011074e1fe848a8037100c00d41cb881e006a0e3c40900350716292801a8387101400d41c18822006a0dfc519003500262b88008836f15cc00441b5887e00220d9c591001106b62c780088357133400441a5898a00220a8c71b001101de1b98076819311d4744400f82a20744007871b019105de1f5817682a3054400b4183847a007a0a8c183003603240c684a102a1060e10b86310009032606480088057055c01281d101ca055409c815902a6005c2bc80090e36060c3a2836d204200aa0d1c00503f258e40ce418383a2063409c8159104a0cdc002927100ad04e61ac83790d62083a095c7991126232a087c41d21fd0426829923481ff03a400240d385b20b5c05f40c98af2054a01bc6f5021100ce0c18008804b00dc09580d301fe032400b857b05b600cc09c837b00120e4c90387f90ff61fdc2be87eb0fca3fa4897802502f20184aac85710ade3acc21b81b281a7068c0698037001200cc09c80170192) (q (ReplayFast.packedGroup 6 0x36605080b7015202ac0f040d7814202dc05480ab013e076ca4b40d58afa02b604f85ca814302b400b4089812e028404f8016800f001c0f1400581120012069c0071495022e003808a81a34e9c00240cf800e3a62065c0072025031ea8b8004818b51a400240c3a8ce0012060d46b000902fe96c8004817b4ba400240b9a55e001205bd17d000902be4c28004815b1c5c00240ab8a860012054c5470009029e29c80048143412c002409f8e7a001204ec70b0009026e37d8004812f1bdc0024095800e332a049c0071781024600388a0811f001c049408d800e0442042c007127d02060038ccc80fb001c65f4077800e285203ac007143501ce0038a1880e3001c59d406f800e2cfa036c007167101ae0038cd680cf001c50b4065800e2efa030c007150d017600389e680b7001c5824059800e2ef2027c007178501360038aaa8097001c4dd4047800e2ac2020c70d000900f60038b9c8077001c6154039800a0c5404f4035800e0f32018c00506f6038cb62402d800a0924126812280330d540024011800a1cf4b5a400f800e5a8ca5e400d862a0012005c65f041900060028047000a002c0008019006215041278f0b038e3eb4a4b83b3001e4d62005c2430003001400681e7266e00ec0028007000200c400c801102b6003499b81e70a8e15048b4810f07f23ef47dd864d0c260c2c0054011806a0952006c041044e09540028007006200640ad8f4702ca3ccc0688f79007205a47b5806700d600f47d9804103be0164006860d04b206144618fa31f5a3a742fd83af04ee0042006c005000e058400c806b006215048b48ddb292e00b47de86071f5a0b4c006866102c50106000824b006900f600280190062150440a403b800a00640188541042100d60028f0b003200c42a080ab038e08447d686f704b2230c9fc804b0e4a1182018c00518663ee4018949703863eb2018c0050bd20062016c005003202a42f483f8801b00340528f3a80330014003802d0032000c0188f0b23f6097c8be91850e4e08640904031803207047dc402d800a30cc00cc02d000a3eb401d81c71e1647ec8898019247a084c37c8710805b00ec01a8f330fe63c2c01687f31e1600c48bb81031e4e113c0c4804e8077001400b873d1ec200148be81e0806b0014760800325e200d437b87110e4a1cf42a684f100763eb40e38f0b247a0254063403baac657b406f8090806b000c87f8ee5006a0fdc05181af1e16071c0f88fad0d8a07a201ad2f107e900c60188041102a00ec7b58031007a00d46c18141009a16dc0c3804f83d20022026c041006200f401a8d83028204d42a64041800e001401a803d1b06000c01d8f6b22fa064c09a94cd25e2061c37c803102823c2c76093fd038e13cc27887251f5a00bc22f8127019d00f6002803d22fa005a01ec03b1ed600d47858135029a04c479981471f720014018813508fe153201dc0351e1605240a188831f723ccc27c80d88063001409a885302c200c40039567299a10d2018c0050a7a000c01a8f0b026a3dac0a1888300623cccaca932501b61c9ca054035800a011c01a803b03da3ccc02081352e8900ee002803b048a001401e804790a6005a01ec005026a00ec2a6847f026100ee00180351ed604d47dc813f028a3d1c79980db2b2500d600381352b22001423f8005018604d401a873d22fa214c0988f9100e23d1c799801902763ee40ed83f6806b001c09a95908063016c09a81490286220c7dc8f3301b604ba015c0050a8651ac05184af00d9009e0b88004804b132c074800316c1008619f8004803f007c0108025038e05dc77e40259fae159c7b2402183960194092401f803e072c0328f1a803f3c840e38fda803b26dc0fe89ee801f001437b91cf063a55e2005c0690b0a3002002c005000f07d400b4005803a002c00180250cbe001c007815902a600c4002857903b203ec9548358801f001c012865f0016007416c801f001e03bc06a80970af206d407d8e3f1282013c12b866f0dda4a2ca70400f803e00940058021226a1f6c3eb842d0ff2003c2bc81b5032a38fa010c0252e16007e002802103fa002c16c803b003e001c0778579002e025c012800b007a038402b4021800e001400580250cbe00ec01391350c461f543eb819d221e1fe437f85eb0476003c2bc81b51cc20aac075825700420b940d28e2306ea493c991812c801f002c8768110800f009400e865f014e1c64001800b0076009c0078217000e00143a3802b03f244d431187d5033a443c37f85eb039a0204801955521d205e404e8eed04ae0232015c09906e6197c01a81eb022215e402e40258006002c00e803b004e0094015800f06e619b410b809905b2001400b82830d66011c0fc818304e9011e48c8c7b016500ae0128003001600ec00e804704ba00ac16c804d03a208da026c025033a503c311885b000a410c89a81f92be2020a023c0250006002c01d80ef01aa013416c8047033a176437594c111221f5c43984d3153d011e01d800b01de000c026857905b2025c0138047007a005a023c1dd009e001425b86ed0baa04aa01ec097000601340058027035206940d68119023a00ba005c003016e02b40ba801d0076009c0ab800b018a011c0c08061007a00140cf88490af61fe4434889103320e6c1c986a106fa02e403783eb02f901be37687330b12) (ReplayFast.packedGroup 6 0x1e000800501ea032a000c001004e003a000c0050016000400381b9008a005c06286e10022005400f866f1111007e09d8135061204c426b800916ba00bc85d8f50802b0234287808e8023002c18490bb0002005c0558135000e002c1848045026206e47a78113003e2dbcb628038800f005c0618001801600040898017001a0044003809f061201e406a857d0b0e00840a8803f0b99000600b800d16de020c03480b300022da2008c1c5037e2d52003c00b002e0034004801103720054017800700d2069c5934015801206e4041946f000d00465c98b6f005e044c0f2916c8017005c002800d0016009c58b805b16164e74337802f0ce6006c27780970469002e0318027161100160058005004e000c00b809f0022017c5844011802e0034001802700160044277800f161600545b08b551196224c3f28313163d005600b80630009004600b80c7000b001400580031656002c00280031502009c03f8011008a2dba008c2db00de2d842bc84b70266005401b825709de17440a540058006008c002800b005201b400b80c50022026c0b68b108053188c00b8011818a02ac060809b00e22c4c2508010804700140018027001602cc0368b110dde0deca1c939d09de05b400b866f1712003432f974e803f000c013805b0226023a002c003000a005c12080c4800b002c00280270046005c006809f003e00a4277401f8cba007c3f44029961619cca1c835916050096355865d0bca007c0ae4023802e002c002809f001a020c0518070800b005c00685f7001604d401180ab000a000c012807f006a01ba011c00d001604d40018b6116de01bc59581c5096e0de40138b172176044c2bc945505b600dc098857d0ba23cb4014921a8017009c00580170092013c006808f0dda023428784b7004615e40a880410e5a00f454f87d50fba4e6c41485d109ba0f1430180590c46029406080648083018404f810b2042024c02c80530079008e031808c8017005c013804d00a201140248ba30a1e0124022805500a215e4035809f174612dc0118bad0216002c0da8041175207f405280f280471bb4479867300f62ea41ee81ab005200cc0db857d08521ccc8eb8023112101ee31180b301822eaa035c06b0092009c0268a848017197c06280c101721b1c0fd8ea1001501ae04f805f00a1015602880450092009c5f7805500c7027c02fc579023d015637684b715262ebc30d8379153e48041a987d511220974887939b182a197c0c840518092009c5d0804d897a2a7a024c2d702fe0234022808f02261bd425b850f00f5011e2be802907b901061449276807f000c23a810c807749dc523402f8cde00ec05f803b004e00bc33b8675182a00fc9e88c0c807f00bc01386750cee3054020802f004e19d45f2802f004e19d403f8a930cee305400c89f50076183408a8017078a03142bc86c70f3a002a01dc027005e19d401d803f00c6303201fc03f005e009c33a803b00fe19dc60a866f29d249dc12b81f9298e2eba020c0c7002d00ee0748027005e19dc01d8063181500fe0178675004e00fc02780e900c6016201fc02f0cea19bc01380bf009d00be001803f005e19d4337806f017e00fc017867500de19dc277803b8cb6021c306866f00761ab201fc045005e000c00c8043007e0dec33a860d00922dbc00b8113037e027c03c89af0afa1fec1ca81b9015a03242e6403f805e000c33a866f0032011405f801701562d8401ac30900862dbc089837b0a1e04c485d8f4e805f184c16b802f06f600d2017c02f00c600bc2e982d70dd600fc18787e310e6023425b8046807f00bc01f85d305ae19d437580d3011a24cc04784b710e61f8c02a82c30032012a01fc02f05ae4c843ed87d5108a1f649a685f90c2640d4268808c807711d477283f5077e1942017c03b005e19bc33a80810cee025432d8085007e0104023c08f008b003400b40418c1a137c050403f8102196c83d804500f900ee01786750cee03a4035866f29d2095c01f87d5221e571c01d403fae164c7a017c6770cea1834017801904fe03a498f81f924ee29bca148f3a805f0dec16b802f006b397481a402f807e1bac30a8019006a004c0179206806b1bac01a861506f609dc16b86770cea00b48e0802f00be0102017c57d06f60b5c897817b02f21fe44398565096a00ba020c60d18ea31cc6298933036100fe1bd8c7e806b19dc33a8035007e0204161804c807f03a40359297008d00d61bd82d71cba184c81a402d85ae224444988990fae1f9440082ef27b22562000c02d0001008604e80008013022404b8017018a16dc2e08021008200fc01a8008807f00040208017004202240b585c1012e031401f4041802e02240538097018a205201ac18908b9008600080170112170404b80c50152010401089430162026402881bc804300840c58097002e02a40629279210a02ec04480a7006a3b52010c001012e005c05480c500420224001816b2bda029c05b808b032e118205bc72d2931022e05e81a1089e022a054c5e32dfe00040448041002e029c051c669003f23f4068401980320002004c01f001102861fc80a302c5006e5f080f51625000600b80d701b202dc05080010156027c0648f60800302842e080010b6e02a405b80ab01b6062440a801b0011036e05085c1016e02ac73a40a9814202ac05480b704be))) (q (ReplayFast.packedGroup 4 0x85c002400b800228ec00b800d149212dc37680030086001c002802713ea0b5c9b1827903f2053c4394007800a085c000809100ea0234002804b0af2004c013805d07ba03940d58033040201ca002c017000a000400380770c46019c06080b2800f000c0008043016a00040018043000a00340038013004e00743ad400785ae0dec3778007001e4e0c903816d1486002c2c38a6100ae004a007c1050182128405580311389002ea1c8a62800b00040018043000a009c4fa400580ea0014003c49500250016532807526ca271a000c003004e000400280f5011a001c0058be5001e3c1c0228d2a801f001400080f51cba0232005c0070002001407a808d0016005c00781b9026e004472e8958802300340468bd90dda2e8400888cb0ce604e44488225151500460068bd9013e02345f180c71516480c3ad857d03fa006c2e6400f800a000407a808d000e002c00b800d013e04d41ca96c50ff61fdc3f28fe9001e002400a857d0b9a0044059801b019a256478381f9060649dc692401b97c600945ef4011811a232c9fa8010802b1cdc82d80118dda2f62007c0f5011a006c78380688017005c0038001000a03d4046809f001a0304055802b00160b5c016923302e601a2005c08d026a23ec00d802f2d8a04c40dc8137028a02b47a78e431ea5) (q (ReplayFast.packedGroup 2 0x2bc00b800d22063fcc1f04005801a19944574003802e000404380ab0c59000600c80070002000c021800503f21d6c00940058006009c0008005000e005c006800b001e004402192770026033c16c8015287204f490188b70aba011a00ac9b7041e27ca008c0430022009c4f54011a6c650e40fc803a801f) (ReplayFast.packedGroup 0 0x6000400b80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40118 : (runProg 6 (evenMask 217) (s40118,get4 s40118 0) p40118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h88 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40118 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u20 20),(R Z4819 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u52 Z1830 52),Z5489,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2605,Z6068,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5205,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5582 u93 93),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2848,Z6356,Z2848,Z2848⟩⟩,⟨⟨(R u78 Z472 78),Z4344,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5310,Z1337,Z1337⟩,⟨(R u99 Z2233 99),Z5685,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3060 121),Z6801,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,Z4631,Z625,Z625⟩,⟨(R u63 Z1566 63),Z5398,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z5818,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3397,(R Z7568 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4840,Z909,Z909⟩,⟨Z1857,(R Z5513 u93 93),Z1857,Z1857⟩,⟨(R Z2661 u116 116),Z6170,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5233 u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u102 Z2067 102),(R Z5613 u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6440,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z519,(R Z4397 u93 93),Z519,Z519⟩,⟨Z1384,(R Z5332 u93 93),Z1384,Z1384⟩,⟨Z2255,(R Z5753 u106 106),Z2255,Z2255⟩,⟨(R u126 Z3199 126),Z6875,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4687,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u88 Z1640 88),(R (R Z5421 u93 93) u106 106),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2454,Z5841,Z2454,Z2454⟩,⟨Z3446,Z7677,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u67 67),Z4869,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1911,(R (R Z5543 u93 93) u106 106),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6224,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4199 u93 93),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5254,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨(R u57 Z2099 57),Z5633,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R Z6552 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z555,Z4451,Z555,Z555⟩,⟨Z1430,Z5350,Z1430,Z1430⟩,⟨Z2278,(R Z5771 u106 106),Z2278,Z2278⟩,⟨(R u126 Z3304 126),(R Z7217 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z777,Z4776,Z777,Z777⟩,⟨(R u65 Z1703 65),Z5439,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,Z5869,Z2498,Z2498⟩,⟨Z3506,(R Z7765 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,Z4889,Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5562 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z2807 126),Z6300,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5289,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,(R Z5665 u106 106),Z2190,Z2190⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z584,(R Z4560 u106 106),Z584,Z584⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5379 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5794,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3351,(R Z7361 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),Z4796,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1792 99),(R Z5468 u106 106),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2530,Z5996,Z2530,Z2530⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z4823 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1834 52),Z5494,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2611,Z6100,Z2611,Z2611⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3868,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1107,Z5210,Z1107,Z1107⟩,⟨(R Z2051 u38 38),Z5590,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2857,Z6380,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z483 78),Z4356,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1341,(R Z5317 u106 106),Z1341,Z1341⟩,⟨Z2243,Z5690,Z2243,Z2243⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4643,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5403,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u63 Z2418 63),Z5823,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3417,(R Z7592 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z935,Z4844,Z935,Z935⟩,⟨Z1871,(R Z5517 u93 93),Z1871,Z1871⟩,⟨(R u52 Z2671 52),Z6178,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4012 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2071 102),Z5618,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u88 Z2920 88),Z6460,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z535,(R Z4408 u93 93),Z535,Z535⟩,⟨Z1391,(R Z5336 u93 93),Z1391,Z1391⟩,⟨Z2259,(R Z5757 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3204 126),Z7003,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4699,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u88 Z1652 88),(R Z5425 u93 93),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2459,Z5847,Z2459,Z2459⟩,⟨Z3471,(R Z7740 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4873,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1953 102),(R (R Z5547 u93 93) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2746,Z6244,Z2746,Z2746⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4231,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1224 88),(R Z5269 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u121 Z2125 121),Z5638,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z6560 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z564,(R Z4473 u106 106),Z564,Z564⟩,⟨(R u84 Z1434 84),Z5356,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2288,(R Z5776 u106 106),Z2288,Z2288⟩,⟨Z3317,(R Z7253 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z783,Z4782,Z783,Z783⟩,⟨(R Z1734 u38 38),Z5445,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2502 u110 110),Z5964,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3524,Z7783,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3827,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1056,Z4894,Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R Z5567 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6312 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u93 93),Z5294,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2212,(R Z5669 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z6686,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z590,(R Z4568 u106 106),Z590,Z590⟩,⟨(R u126 Z1539 126),Z5384,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,Z5799,Z2332,Z2332⟩,⟨Z3359,Z7425,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1797 99),Z5474,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 Z2542 121),Z6010,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z4829,Z899,Z899⟩,⟨(R u52 Z1838 52),Z5500,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2617 52),Z6112,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨Z2055,Z5594,Z2055,Z2055⟩,⟨(R Z2872 u127 127),Z6404,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z499,(R Z4371 u93 93),Z499,Z499⟩,⟨(R Z1364 u28 28),Z5321,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,Z5695,Z2247,Z2247⟩,⟨(R Z3119 u116 116),(R Z6847 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z686 78),Z4652,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1606,Z5408,Z1606,Z1606⟩,⟨Z2429,Z5829,Z2429,Z2429⟩,⟨Z3425,(R Z7643 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z4859 u106 106),Z943,Z943⟩,⟨(R Z1894 u38 38),(R Z5523 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 Z2678 52),Z6188,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4031,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5244,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2075,Z5622,Z2075,Z2075⟩,⟨(R u57 Z2941 57),Z6484,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4416 u93 93),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u84 Z1422 84),(R Z5342 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2264,(R Z5762 u106 106),Z2264,Z2264⟩,⟨(R u63 Z3231 63),(R Z7128 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4715,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R Z5429 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u46 Z2469 46),Z5854,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3489,(R Z7747 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z4878,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1960 102),(R Z5552 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2766,Z6260,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z389 1),Z4255,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1228 88),(R Z5273 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u46 Z2141 46),Z5643,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2960 121),Z6584,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z575,Z4484,Z575,Z575⟩,⟨(R u84 Z1438 84),Z5360,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2292 u106 106),(R Z5781 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3323,Z7264,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z798 78),Z4787,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1739 102),Z5449,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3531,Z7791,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3833,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1073 u93 93),Z4899,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5572 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6328,Z2826,Z2826⟩⟩,⟨⟨Z443,(R Z4315 u93 93),Z443,Z443⟩,⟨(R (R Z1312 u28 28) u58 58),Z5299,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2217 99),Z5674,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u57 Z3032 57),Z6708,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z595,(R Z4583 u106 106),Z595,Z595⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5388,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2345 u110 110),Z5804,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3376,Z7456,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4808,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1808 99),Z5479,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2550 121),Z6020,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4834,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1849 99),Z5506,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u99 Z2655 99),Z6136,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3886,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1146 7),(R (R Z5225 u93 93) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2059 102),(R Z5609 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2876 u127 127),Z6428,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z514,(R (R Z4384 u93 93) u106 106),Z514,Z514⟩,⟨Z1372,Z5325,Z1372,Z1372⟩,⟨Z2251,Z5700,Z2251,Z2251⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6859,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4668,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5413,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5835,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R Z4864 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1900 102),(R Z5527 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6212,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5250,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u57 Z2089 57),Z5627,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6538 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,Z4436,Z548,Z548⟩,⟨Z1426,Z5346,Z1426,Z1426⟩,⟨Z2274,(R Z5766 u106 106),Z2274,Z2274⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7136 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,(R Z4770 u93 93),Z758,Z758⟩,⟨(R u65 Z1695 65),Z5435,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,Z5860,Z2488,Z2488⟩,⟨Z3500,(R Z7759 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z4883,Z1025,Z1025⟩,⟨(R u102 Z1969 102),(R Z5557 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2771,Z6292,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z405 1),(R Z4275 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),Z5283,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5648,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z6600,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z579,Z4495,Z579,Z579⟩,⟨Z1458,(R Z5375 u106 106),Z1458,Z1458⟩,⟨(R u46 Z2296 46),Z5789,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3335,(R Z7354 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z803,Z4792,Z803,Z803⟩,⟨(R u102 Z1751 102),(R Z5464 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z2518 57),Z5982,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5200,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5577 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2839 63),Z6336,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4331 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨(R u99 Z2224 99),Z5678,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u121 Z3047 121),(R Z6769 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨(R u63 Z1557 63),Z5393,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5811,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3384,(R Z7526 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z864,(R Z4814 u93 93),Z864,Z864⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5484,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u52 Z2564 52),Z6040,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4820 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,Z5490,Z1831,Z1831⟩,⟨(R Z2607 u116 116),Z6080,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1103 88),Z5206,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5584 u93 93),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2852,(R Z6362 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z477 78),Z4345,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1338,(R Z5313 u93 93),Z1338,Z1338⟩,⟨(R u99 Z2235 99),Z5687,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3069 u127 127),(R Z6808 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z632 78),Z4632,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1574,Z5399,Z1574,Z1574⟩,⟨Z2405,Z5819,Z2405,Z2405⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z4841,Z910,Z910⟩,⟨Z1859,(R Z5514 u93 93),Z1859,Z1859⟩,⟨(R u52 Z2667 52),Z6172,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4001,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5235,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u102 Z2068 102),(R Z5614 u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2912,Z6446,Z2912,Z2912⟩⟩,⟨⟨Z522,(R Z4399 u93 93),Z522,Z522⟩,⟨Z1388,(R Z5333 u93 93),Z1388,Z1388⟩,⟨Z2256,(R Z5754 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3200 126),(R Z6961 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4688,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u88 Z1641 88),(R Z5422 u93 93),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u46 Z2455 46),Z5843,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3449,(R Z7736 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4870,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1914,(R (R Z5544 u93 93) u106 106),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6232,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4200 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5255,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2105,Z5634,Z2105,Z2105⟩,⟨(R u121 Z2953 121),(R Z6554 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z557,Z4460,Z557,Z557⟩,⟨(R u84 Z1431 84),(R Z5353 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2285,(R Z5772 u106 106),Z2285,Z2285⟩,⟨(R u126 Z3305 126),Z7229,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4778,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),Z5440,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2499,Z5956,Z2499,Z2499⟩,⟨Z3517,(R Z7767 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3824,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,Z4890,Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5563 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z2809 126),Z6302,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5290,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R Z5666 u106 106),Z2193,Z2193⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6664,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z585,(R Z4564 u106 106),Z585,Z585⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5380 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5796,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3352,Z7369,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4797,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1793 99),(R Z5469 u106 106),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u121 Z2535 121),Z5998,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z4824 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1835 52),Z5495,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2612 u116 116),Z6102,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1114 88),(R Z5212 u106 106),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2052 u38 38),Z5591,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2858,Z6392,Z2858,Z2858⟩⟩,⟨⟨(R Z490 u106 106),Z4360,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨Z2244,Z5691,Z2244,Z2244⟩,⟨Z3107,(R Z6843 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u78 Z681 78),Z4644,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5404,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u63 Z2420 63),Z5825,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3420,(R Z7593 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4845,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,(R Z5518 u93 93),Z1885,Z1885⟩,⟨(R u52 Z2672 52),Z6182,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4020,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1171 71),Z5241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2072 102),Z5619,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u88 Z2924 88),Z6472,(R u88 Z2924 88),(R u88 Z2924 88)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4411 u93 93),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1392,(R Z5337 u93 93),Z1392,Z1392⟩,⟨Z2260,(R Z5758 u106 106),Z2260,Z2260⟩,⟨(R u126 Z3206 126),(R Z7043 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,(R Z5426 u93 93),Z1655,Z1655⟩,⟨Z2461,Z5848,Z2461,Z2461⟩,⟨Z3472,(R Z7742 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4874,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1954 102),(R (R Z5548 u93 93) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2755,Z6248,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z369 71),Z4235,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5270 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u121 Z2126 121),Z5639,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6566 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4475 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1435 84),Z5357,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2289 u106 106),(R Z5777 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3318,(R Z7254 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z795 78),Z4784,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1735 u38 38),Z5446,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2503 u110 110),Z5968,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3527,Z7786,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3829,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1062,Z4895,Z1062,Z1062⟩,⟨(R u7 Z1987 7),(R Z5568 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6314,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4307,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨(R Z2213 u35 35),(R Z5670 u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6688,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z591,(R Z4571 u106 106),Z591,Z591⟩,⟨(R u126 Z1541 126),Z5385,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z5800,Z2336,Z2336⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4804,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1799 99),Z5475,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2544 121),Z6012,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z4830,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1845 99),Z5501,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 Z2620 52),Z6124,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1141 7),Z5219,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u38 38),Z5595,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2873 u127 127),(R Z6410 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z503,(R Z4372 u93 93),Z503,Z503⟩,⟨(R Z1365 u28 28),Z5322,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,Z5696,Z2248,Z2248⟩,⟨Z3120,Z6852,Z3120,Z3120⟩⟩,⟨⟨(R u78 Z689 78),Z4655,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5409,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2432,Z5830,Z2432,Z2432⟩,⟨Z3427,(R Z7648 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z4861 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1895 u38 38),(R Z5524 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u52 Z2680 52),(R Z6194 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4032,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5245,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨Z2081,Z5623,Z2081,Z2081⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4424,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1423,Z5343,Z1423,Z1423⟩,⟨Z2266,(R Z5763 u106 106),Z2266,Z2266⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7132 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4716,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5431,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2472,Z5855,Z2472,Z2472⟩,⟨Z3491,(R Z7754 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3795,Z87,Z87⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4879,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u102 Z1962 102),(R Z5553 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2767,Z6272,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z392 1),(R Z4259 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1232 88),(R Z5274 u106 106),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u46 Z2143 46),Z5644,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2961 121),Z6588,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z576,Z4485,Z576,Z576⟩,⟨Z1439,Z5361,Z1439,Z1439⟩,⟨Z2293,(R Z5783 u106 106),Z2293,Z2293⟩,⟨Z3325,Z7289,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z799 78),(R Z4789 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1741,Z5450,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z5976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7793,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨(R Z1074 u93 93),Z4901,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2007 71),(R Z5573 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2827 63),Z6330,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z450,(R Z4316 u93 93),Z450,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5300,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2220 99),Z5675,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3033 57),(R Z6738 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z596,(R Z4584 u106 106),Z596,Z596⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5390,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2346 u110 110),Z5805,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),Z4809,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5481,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2551 121),Z6026,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z4835,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1851 99),(R Z5509 u93 93),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2656 99),Z6148,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z316 7),Z3983,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5228 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R Z5610 u106 106),Z2061,Z2061⟩,⟨(R Z2877 u127 127),Z6430,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z515,(R Z4391 u93 93),Z515,Z515⟩,⟨Z1373,(R Z5327 u93 93),Z1373,Z1373⟩,⟨Z2252,Z5702,Z2252,Z2252⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6860,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4675,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5415,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5838,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3441,Z7655,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3753,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z4865 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1902 102),(R Z5529 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2719,Z6216,Z2719,Z2719⟩⟩,⟨⟨(R Z360 u24 24),Z4044,(R Z360 u24 24),(R Z360 u24 24)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5251,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u57 Z2091 57),Z5629,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2949 121),(R Z6546 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z550,Z4444,Z550,Z550⟩,⟨Z1427,Z5347,Z1427,Z1427⟩,⟨Z2275,(R Z5768 u106 106),Z2275,Z2275⟩,⟨(R u126 Z3301 126),Z7137,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z764,Z4771,Z764,Z764⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5436,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2489,Z5863,Z2489,Z2489⟩,⟨Z3501,(R Z7760 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨Z1027,Z4884,Z1027,Z1027⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5559 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z2800 126),Z6294,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5285,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2154 46),Z5650,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z581,Z4508,Z581,Z581⟩,⟨Z1461,(R Z5376 u106 106),Z1461,Z1461⟩,⟨(R u46 Z2297 46),Z5790,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3337,(R Z7357 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z809 u79 79),Z4793,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1754,(R Z5465 u106 106),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z5984,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7809,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5201,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5578 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 Z2840 63),Z6340,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4332 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,Z5305,Z1326,Z1326⟩,⟨(R u99 Z2226 99),Z5681,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 Z3048 121),Z6771,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4604,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u63 Z1560 63),Z5394,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5812,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3385,(R Z7527 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z873,(R (R Z4816 u93 93) u106 106),Z873,Z873⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5485,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u52 Z2576 52),Z6044,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z4821 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u52 Z1832 52),Z5491,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2608 u116 116),Z6084,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u88 Z1105 88),(R Z5208 u93 93),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u71 Z2023 71),(R Z5588 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2854,Z6368,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z478 78),Z4347,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,Z5314,Z1339,Z1339⟩,⟨Z2238,Z5688,Z2238,Z2238⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4636,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1584,Z5400,Z1584,Z1584⟩,⟨(R u63 Z2407 63),Z5820,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3413,(R Z7589 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z4842,Z915,Z915⟩,⟨Z1862,(R Z5515 u93 93),Z1862,Z1862⟩,⟨(R u52 Z2668 52),Z6174,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4003,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5237 u106 106),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u102 Z2069 102),(R Z5615 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u88 Z2913 88),Z6448,(R u88 Z2913 88),(R u88 Z2913 88)⟩⟩,⟨⟨Z523,(R Z4403 u93 93),Z523,Z523⟩,⟨Z1389,(R Z5334 u93 93),Z1389,Z1389⟩,⟨Z2257,(R Z5755 u106 106),Z2257,Z2257⟩,⟨(R u126 Z3201 126),(R Z6992 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u88 Z1646 88),(R Z5423 u93 93),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u46 Z2456 46),Z5844,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3469,(R Z7737 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z4871,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,(R (R Z5545 u93 93) u106 106),Z1923,Z1923⟩,⟨(R (R Z2743 u54 54) u61 61),Z6236,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4205,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 Z1222 88),Z5256,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u121 Z2121 121),Z5635,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),(R Z6556 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z559,Z4463,Z559,Z559⟩,⟨Z1432,Z5354,Z1432,Z1432⟩,⟨Z2286,(R Z5774 u106 106),Z2286,Z2286⟩,⟨(R u126 Z3306 126),(R Z7248 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z780 u14 14),Z4779,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2500,Z5958,Z2500,Z2500⟩,⟨Z3519,Z7772,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3825,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z4891,Z1049,Z1049⟩,⟨Z1977,(R Z5564 u93 93),Z1977,Z1977⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6304,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4299,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z5667 u106 106),Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z587,(R Z4565 u106 106),Z587,Z587⟩,⟨(R (R Z1472 u30 30) u61 61),Z5382,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2308,Z5797,Z2308,Z2308⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),(R Z4799 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 Z1794 99),(R Z5470 u106 106),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2538 121),Z6006,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),Z4826,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,Z5496,Z1836,Z1836⟩,⟨Z2613,Z6104,Z2613,Z2613⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3880,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u88 Z1116 88),Z5214,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R Z2053 u38 38),Z5592,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2863,Z6398,Z2863,Z2863⟩⟩,⟨⟨Z493,Z4363,Z493,Z493⟩,⟨(R Z1362 u28 28),Z5319,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2245,Z5693,Z2245,Z2245⟩,⟨Z3116,(R Z6844 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u78 Z683 78),Z4649,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5405,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2423,Z5826,Z2423,Z2423⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4846,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1888,(R Z5519 u93 93),Z1888,Z1888⟩,⟨(R u52 Z2674 52),Z6184,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z334,Z4027,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5242,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2073,Z5620,Z2073,Z2073⟩,⟨(R Z2925 u116 116),Z6476,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4413 u93 93),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1393,(R Z5338 u93 93),Z1393,Z1393⟩,⟨Z2261,(R Z5759 u106 106),Z2261,Z2261⟩,⟨(R u126 Z3208 126),Z7044,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5427 u93 93),Z1659,Z1659⟩,⟨Z2463,Z5850,Z2463,Z2463⟩,⟨Z3475,(R Z7743 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4876,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u102 Z1956 102),(R (R Z5549 u93 93) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2758,(R Z6254 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4247,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5271 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u121 Z2128 121),Z5640,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R Z6568 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z573,(R Z4476 u106 106),Z573,Z573⟩,⟨Z1436,Z5358,Z1436,Z1436⟩,⟨(R Z2290 u106 106),(R Z5779 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3319,(R Z7256 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z796 78),(R Z4785 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1736,Z5447,Z1736,Z1736⟩,⟨(R Z2504 u110 110),Z5970,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3528,Z7787,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3830,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1070 u93 93),Z4896,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5569 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6316,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u35 35),Z5672,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6692,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z593,(R Z4575 u106 106),Z593,Z593⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5386,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2342 u110 110),Z5802,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3373,(R Z7449 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4805,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1803 99),Z5476,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u121 Z2547 121),Z6014,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z4832,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1846 99),Z5503,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2626,(R Z6130 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3884,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2057 102),Z5596,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2874,(R Z6412 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z509,(R Z4375 u93 93),Z509,Z509⟩,⟨(R Z1366 u28 28),Z5323,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2249,Z5698,Z2249,Z2249⟩,⟨(R Z3121 u116 116),Z6857,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z690 78),Z4661,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5410,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z5832,Z2438,Z2438⟩,⟨Z3428,(R Z7649 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R Z4862 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R Z5525 u93 93),Z1897,Z1897⟩,⟨(R u52 Z2683 52),(R Z6196 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4035,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 Z1210 88),(R Z5248 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2083,Z5625,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,(R Z4431 u106 106),Z546,Z546⟩,⟨Z1424,Z5344,Z1424,Z1424⟩,⟨Z2268,(R Z5764 u106 106),Z2268,Z2268⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7133 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4724,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5433 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z5857,Z2485,Z2485⟩,⟨Z3495,(R Z7755 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4880,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1963 102),(R Z5554 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2769,Z6276,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z396 1),(R Z4260 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5275 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2147 46),Z5645,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2962 121),Z6592,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4489,Z577,Z577⟩,⟨(R u84 Z1440 84),(R Z5373 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2294 u106 106),(R Z5784 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z800 78),Z4790,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1744 102),Z5451,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7795,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u93 93),Z5196,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5574 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u63 Z2830 63),Z6332,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z456,Z4319,Z456,Z456⟩,⟨Z1316,Z5301,Z1316,Z1316⟩,⟨Z2222,Z5676,Z2222,Z2222⟩,⟨(R u57 Z3034 57),Z6739,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z597,Z4596,Z597,Z597⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨Z2347,Z5808,Z2347,Z2347⟩,⟨Z3380,(R Z7491 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),Z4810,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5482,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2556,Z6028,Z2556,Z2556⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z4836,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1853 99),(R (R Z5511 u93 93) u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u99 Z2658 99),Z6152,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z317 7),Z3992,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2062,(R Z5611 u106 106),Z2062,Z2062⟩,⟨Z2878,Z6432,Z2878,Z2878⟩⟩,⟨⟨Z517,(R Z4392 u93 93),Z517,Z517⟩,⟨Z1377,(R Z5328 u93 93),Z1377,Z1377⟩,⟨Z2253,Z5703,Z2253,Z2253⟩,⟨(R u126 Z3195 126),Z6869,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4683,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u88 Z1634 88),(R Z5418 u93 93),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5839,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3443,Z7656,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z4866 u106 106),Z958,Z958⟩,⟨(R u102 Z1903 102),(R Z5530 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2732,Z6218,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z361 71),Z4191,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 Z1217 88),Z5252,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u57 Z2095 57),Z5630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2950 121),(R Z6548 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z551,Z4447,Z551,Z551⟩,⟨(R u84 Z1428 84),Z5348,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2276,(R Z5769 u106 106),Z2276,Z2276⟩,⟨(R u126 Z3302 126),Z7140,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z765,Z4772,Z765,Z765⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5437,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2490,Z5864,Z2490,Z2490⟩,⟨Z3503,(R Z7762 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,Z4886,Z1032,Z1032⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5560 u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z2803 126),Z6296,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4283,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5286,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2160 u58 58),(R Z5663 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z582,(R Z4555 u106 106),Z582,Z582⟩,⟨Z1464,(R Z5377 u106 106),Z1464,Z1464⟩,⟨(R u46 Z2299 46),Z5791,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3339,(R Z7358 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z811,Z4794,Z811,Z811⟩,⟨(R u102 Z1757 102),(R Z5466 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2524 57),(R Z5990 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5202,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2842 63),Z6348,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u78 Z467 78),Z4336,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1328,Z5307,Z1328,Z1328⟩,⟨(R u99 Z2230 99),Z5682,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u121 Z3058 121),Z6774,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4624,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u63 Z1562 63),Z5395,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2401,Z5814,Z2401,Z2401⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z882,(R Z4817 u93 93),Z882,Z882⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),Z6056,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z890 u20 20),(R Z4822 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1833,Z5492,Z1833,Z1833⟩,⟨(R Z2610 u116 116),Z6086,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 Z1106 88),Z5209,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2030,Z5589,Z2030,Z2030⟩,⟨Z2855,Z6370,Z2855,Z2855⟩⟩,⟨⟨Z480,Z4351,Z480,Z480⟩,⟨Z1340,Z5315,Z1340,Z1340⟩,⟨Z2242,Z5689,Z2242,Z2242⟩,⟨(R u52 Z3079 52),(R Z6839 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u78 Z679 78),Z4640,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5401,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u63 Z2413 63),Z5821,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3712,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z917,Z4843,Z917,Z917⟩,⟨(R Z1870 u116 116),(R Z5516 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2669 52),Z6176,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4011 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5238,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2070 102),Z5617,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u88 Z2914 88),(R Z6456 u28 28),(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z529,(R Z4407 u93 93),Z529,Z529⟩,⟨Z1390,(R Z5335 u93 93),Z1390,Z1390⟩,⟨Z2258,(R Z5756 u106 106),Z2258,Z2258⟩,⟨(R u126 Z3203 126),(R Z6996 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4697,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u88 Z1649 88),(R Z5424 u93 93),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u46 Z2458 46),Z5845,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3470,(R Z7738 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z4872,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1951 102),(R (R Z5546 u93 93) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4215 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u88 Z1223 88),(R Z5268 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u121 Z2123 121),Z5636,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z6558 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z561,Z4464,Z561,Z561⟩,⟨Z1433,Z5355,Z1433,Z1433⟩,⟨Z2287,(R Z5775 u106 106),Z2287,Z2287⟩,⟨(R Z3315 u127 127),(R Z7252 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z782 u14 14),Z4781,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1726,(R Z5444 u106 106),Z1726,Z1726⟩,⟨(R Z2501 u110 110),Z5962,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3522,Z7775,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3826,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1053,Z4892,Z1053,Z1053⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),(R Z6310 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z5293,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u35 35),(R Z5668 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3021 57),Z6680,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z588,(R Z4567 u106 106),Z588,Z588⟩,⟨(R Z1473 u61 61),Z5383,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2310,Z5798,Z2310,Z2310⟩,⟨Z3355,(R Z7413 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z827 1),Z4800,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1796 99),(R Z5471 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u121 Z2541 121),Z6008,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R Z4828 u106 106),Z897,Z897⟩,⟨(R u52 Z1837 52),Z5497,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2614 52),Z6110,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3881,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨(R Z2054 u38 38),Z5593,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2864,Z6400,Z2864,Z2864⟩⟩,⟨⟨Z496,Z4364,Z496,Z496⟩,⟨(R Z1363 u28 28),Z5320,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,Z5694,Z2246,Z2246⟩,⟨(R Z3118 u116 116),(R Z6845 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u78 Z684 78),Z4651,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5406,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2428,Z5828,Z2428,Z2428⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4847,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z5522 u93 93) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 Z2677 52),Z6186,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4028,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5243,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,Z5621,Z2074,Z2074⟩,⟨(R u57 Z2939 57),Z6480,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4415 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1421,Z5340,Z1421,Z1421⟩,⟨Z2262,(R Z5761 u106 106),Z2262,Z2262⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7097 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4711,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5428 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 Z2467 46),Z5853,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3488,(R Z7745 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4877,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u102 Z1957 102),(R Z5551 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2761,(R Z6256 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5272 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u46 Z2137 46),Z5641,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z574,Z4480,Z574,Z574⟩,⟨(R u84 Z1437 84),Z5359,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2291 u106 106),(R Z5780 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z797 78),Z4786,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1738 u38 38),Z5448,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2506 u110 110),Z5972,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3530,Z7788,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3832,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1072,Z4898,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6318,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4313 u93 93),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2215 u35 35),Z5673,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6700,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z594,(R Z4580 u106 106),Z594,Z594⟩,⟨(R u126 Z1544 126),Z5387,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u110 110),Z5803,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,(R Z7450 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),Z4807,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1805 99),Z5478,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2548 121),Z6016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z4833,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1848 99),Z5504,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2651 99),(R Z6132 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),(R Z5223 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2058 102),(R Z5608 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2875 u127 127),Z6416,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z512,(R (R Z4383 u93 93) u106 106),Z512,Z512⟩,⟨Z1370,Z5324,Z1370,Z1370⟩,⟨Z2250,Z5699,Z2250,Z2250⟩,⟨(R Z3123 u116 116),Z6858,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u78 Z692 78),Z4664,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5412,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R Z2449 u79 79),Z5833,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3430,(R Z7651 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z4863 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),(R Z5526 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6200,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 Z1212 88),Z5249,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u57 Z2086 57),Z5626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z6536 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,(R Z4432 u106 106),Z547,Z547⟩,⟨(R u84 Z1425 84),Z5345,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2273,(R Z5765 u106 106),Z2273,Z2273⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7134 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4769,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z5858,Z2487,Z2487⟩,⟨Z3498,(R Z7756 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨(R u102 Z1966 102),(R Z5556 u93 93),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2770,Z6284,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z398 1),Z4263,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5278,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2149 46),Z5647,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2963 121),Z6598,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z578,Z4491,Z578,Z578⟩,⟨Z1443,(R Z5374 u106 106),Z1443,Z1443⟩,⟨Z2295,(R Z5786 u106 106),Z2295,Z2295⟩,⟨Z3333,(R Z7353 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z802,Z4791,Z802,Z802⟩,⟨(R u102 Z1750 102),Z5452,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2516 57),Z5980,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,Z7803,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5198 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5575 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2836 63),Z6334,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z460,Z4324,Z460,Z460⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨(R u99 Z2223 99),Z5677,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u121 Z3046 121),(R Z6754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z598,Z4599,Z598,Z598⟩,⟨Z1554,Z5392,Z1554,Z1554⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5809,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3382,(R Z7522 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z859,(R Z4813 u93 93),Z859,Z859⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5483,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2560,Z6032,Z2560,Z2560⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z4839 u106 106),Z908,Z908⟩,⟨Z1855,(R Z5512 u93 93),Z1855,Z1855⟩,⟨(R u99 Z2659 99),Z6168,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3995 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5231 u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2064,(R Z5612 u106 106),Z2064,Z2064⟩,⟨(R u52 Z2884 52),Z6436,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z518,(R Z4396 u93 93),Z518,Z518⟩,⟨Z1379,(R (R Z5330 u93 93) u106 106),Z1379,Z1379⟩,⟨Z2254,Z5705,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6874,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4685,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u88 Z1637 88),(R Z5419 u93 93),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5840,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3445,Z7659,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z4868,Z961,Z961⟩,⟨(R u102 Z1905 102),(R (R Z5542 u93 93) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2735,Z6220,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5253,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R u57 Z2097 57),Z5632,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),(R Z6550 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z553,Z4448,Z553,Z553⟩,⟨(R u84 Z1429 84),Z5349,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2277,(R Z5770 u106 106),Z2277,Z2277⟩,⟨(R u126 Z3303 126),(R Z7192 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z775,(R Z4774 u106 106),Z775,Z775⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5438,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2497,Z5866,Z2497,Z2497⟩,⟨Z3505,(R Z7763 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z163,Z3809,Z163,Z163⟩,⟨Z1038,Z4887,Z1038,Z1038⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5561 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6298,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4289,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5287,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z5664 u106 106),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6656,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z583,(R Z4556 u106 106),Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5378 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z5793,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3341,(R Z7359 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4795,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5467 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2525 57),(R Z5992 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5203,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5581 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2843 63),Z6350,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z469,Z4340,Z469,Z469⟩,⟨Z1336,Z5308,Z1336,Z1336⟩,⟨(R u99 Z2232 99),Z5684,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3059 121),(R Z6783 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4628,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u63 Z1563 63),Z5397,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2402,Z5817,Z2402,Z2402⟩,⟨Z3388,Z7538,Z3388,Z3388⟩⟩,⟨⟨Z884,(R Z4818 u93 93),Z884,Z884⟩,⟨Z1829,Z5488,Z1829,Z1829⟩,⟨Z2596,(R Z6062 u28 28),Z2596,Z2596⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40118 ok40118)
