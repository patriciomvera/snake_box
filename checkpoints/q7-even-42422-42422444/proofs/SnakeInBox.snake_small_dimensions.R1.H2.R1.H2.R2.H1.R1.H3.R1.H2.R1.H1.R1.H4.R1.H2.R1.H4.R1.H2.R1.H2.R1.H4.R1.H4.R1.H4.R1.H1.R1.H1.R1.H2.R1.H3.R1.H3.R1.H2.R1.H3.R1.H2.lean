import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35888 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391869) (lf 7231979452087373643814) (lf 548869)) (node (lf 12013838499) (lf 116553870163996) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260804) (lf 9150548943038434689100) (lf 114362968260804) (lf 114362968260804)) (node (lf 893035) (lf 7674737322161552801800) (lf 893035) (lf 893035))) (node (node (lf 1269899) (lf 117656804573242) (lf 1071965575314260038) (lf 1269899)) (node (lf 7449468971) (lf 1080992560946429980) (lf 7449468971) (lf 7449468971)) (node (lf 14295908548) (lf 8634058128869695373398) (lf 14295908548) (lf 14295908548)) (node (lf 991349) (lf 7305766414088694906892) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1035951066443415563) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 9150620988537844842550) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 738667312957390860) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 1044949472692011028) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1080947480969347096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276964839618) (lf 954875276826345536) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 125909316706469) (lf 8781325793804024987656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7231862355198526914592) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 819738698689216523) (lf 127555698245674) (lf 1204363)) (node (lf 6912663591) (lf 128649974513692) (lf 6912663591) (lf 6912663591)) (node (lf 14027448519) (lf 9150611993433217990732) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 117653516058635) (lf 8781587032269226901566) (lf 1187979)) (node (lf 4362477615) (lf 1116992771199549494) (lf 4362477615) (lf 4362477615)) (node (lf 135804653068439) (lf 1035945570495938646) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 6125012668180596998164) (lf 16712130743) (lf 16712130743))) (node (node (lf 954846693886673028) (lf 1117024658312331376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 131948912050234) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195735) (lf 101166881923120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 6494001593950499291158) (lf 3293467) (lf 3293467))) (node (node (lf 10478164982626875818004) (lf 9150539907251877609496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035941177349128326) (lf 1080980466318344256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 1044923083607244808) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473755) (lf 7674701306558673305632) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 83571944439832) (lf 7231979457584931782704) (lf 13221568645)) (node (lf 162730942447624) (lf 1008922871206674460) (lf 162730942447624) (lf 162730942447624)) (node (lf 123709085573325) (lf 963886876946251860) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 7231817308207136849932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 8265060179407863906358) (lf 1466515) (lf 1466515)) (node (lf 712729) (lf 9150639022727563657306) (lf 712729) (lf 712729)) (node (lf 1007675) (lf 6272631656766815633428) (lf 1007675) (lf 1007675))) (node (node (lf 7896026202252887867526) (lf 83571339657240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015575691422) (lf 1080980466318344250) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321697) (lf 6272523563778688778248) (lf 6510321697) (lf 6510321697)) (node (lf 3424553) (lf 7305766419586253045782) (lf 3424553) (lf 3424553))) (node (node (lf 10805829783) (lf 8486511163792654336024) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 119855223881792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076843046387410583718) (lf 8781397851398063046664) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408231) (lf 7231916400593078714404) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 126450682527755) (lf 1044949474571059248) (lf 1630343)) (node (lf 7315218445) (lf 1053962166686400540) (lf 7315218445) (lf 7315218445)) (node (lf 14430150867) (lf 8855464092651374805076) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 7453232280287582666764) (lf 958515) (lf 958515))) (node (node (lf 14026940553) (lf 1053959969877868630) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 8634040096878999814198) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 9150639028225121796196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 7305703368091958116372) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462613) (lf 963853888912834584) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161633475) (lf 1053965465221333050) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7453151213295266594824) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919787536) (lf 1080947481909264408) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478159274122) (lf 128651317035072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261609034) (lf 936849886690279432) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 7674728331454972461094) (lf 548875)) (node (lf 15235080355) (lf 125351036928028) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 8634058123372137234508) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1044949471886704648) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167620109) (lf 128652189450298) (lf 127557308973136) (lf 5167620109)) (node (lf 11879702699) (lf 131949851967516) (lf 11879702699) (lf 11879702699)) (node (lf 14295793812) (lf 8486511197877514797142) (lf 14295793812) (lf 14295793812)) (node (lf 8523817079) (lf 1044943974596919308) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 1035953265466703883) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1053942376819408950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 855760902866583564) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))) (node (node (lf 981871590588432522) (lf 8043699234030272217112) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 1026932871938015296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1044961022799544484) (lf 7305604282303086018568) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244363) (lf 828753601639006240) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 954846692946640920) (lf 7674701312056231444522) (lf 1597587)) (node (lf 127005875364007) (lf 954875276826345500) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 8855491109851092566092) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 8191020978444014092300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 125351036977163) (lf 1044949475913236548) (lf 1695889)) (node (lf 7583834161) (lf 963870381587300406) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 9150666042126304673878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028512710705334) (lf 7231817312605183361044) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517438318590189256710) (lf 819738698689249304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 981896874993221690) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 127555160940592) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473693) (lf 6494019608349008805910) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 8412679151501408124952) (lf 1302559) (lf 1302559)) (node (lf 5436399685) (lf 1008923970718318656) (lf 5436399685) (lf 5436399685)) (node (lf 135805324288167) (lf 828752500516749320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211615) (lf 7305793446681575456800) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074183301) (lf 100064886702108) (lf 8191210149419573297200) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1080980466318344220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 8634058127770183745620) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792527724592) (lf 6272613637970259607564) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731785) (lf 1008922871206674439) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 7896161326730020814902) (lf 12416606373) (lf 12416606373)) (node (lf 6510256153) (lf 1117012562812010586) (lf 6510256153) (lf 6510256153)) (node (lf 893021) (lf 6272640663966070390804) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 7822239225953552613400) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 1026938369496236090) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313184) (lf 7305541231908302716936) (lf 15101313184) (lf 15101313184)) (node (lf 3260715) (lf 7674728322658879438870) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1008889887871205400) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 1080987063388209216) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 8781415865796572561416) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359083) (lf 855785095276511268) (lf 3359083) (lf 3359083)))) (node (node (node (lf 204809) (lf 136348770959388) (lf 909831590682116158) (lf 204809)) (node (lf 1351139265060618276) (lf 1026943867054456860) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14698602707) (lf 8855473099850629562452) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 117656804900950) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 9150666050922397696102) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251))) (node (node (lf 88520954912905) (lf 1035911484024504344) (lf 88520954912905) (lf 88520954912905)) (node (lf 5704884293) (lf 1053967664244621370) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 8781316786604770230280) (lf 15504007331) (lf 15504007331)) (node (lf 3506491) (lf 7231916395095520575514) (lf 3506491) (lf 3506491))) (node (node (lf 1008894837821472912) (lf 918834384642424860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 8043735291414593568844) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 7231979435594699227144) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424627) (lf 7305703377987562766374) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1044946175365038118) (lf 1106053)) (node (lf 1351717) (lf 8456192028) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112159850864778) (lf 136348770959418) (lf 7305793463174249873470) (lf 112159850864778)) (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 5839052823) (lf 8486529212276024311894) (lf 5839052823) (lf 5839052823)) (node (lf 8523800679) (lf 5903633724897170210836) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046451145187332) (lf 1080990361923141643) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 112155286831162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 720660610626617370) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 6493974572352735019030) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 918817895323631640) (lf 18143888236565) (lf 18143888236565)) (node (lf 5839118407) (lf 1117004865827602496) (lf 5839118407) (lf 5839118407)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7305703374689027883040) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 1008889888743620632) (lf 1044946175633473578) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1026932871938015260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1117004866230616140) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 6051207673089068548108) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302663) (lf 131948912050187) (lf 8191291226307494019142) (lf 1302663)) (node (lf 131953275027600) (lf 1035927976698970166) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510272597) (lf 1008926171754922074) (lf 6510272597) (lf 6510272597)) (node (lf 16712122600) (lf 6272613642368306118676) (lf 16712122600) (lf 16712122600))) (node (node (lf 100615582834835) (lf 954846689523630104) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705591) (lf 1080976068271767610) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 999903578733396030) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211553) (lf 8191147084731138834454) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 9150548914451132366872) (lf 6375612447) (lf 6375612447)) (node (lf 5436399625) (lf 1080981565829988416) (lf 5436399625) (lf 5436399625)) (node (lf 127008828350631) (lf 7674584199774221926408) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 4295196679) (lf 7674728336952530599984) (lf 1105927)) (node (lf 128654538793098) (lf 1008923970718318620) (lf 128654538793098) (lf 128654538793098)) (node (lf 1008921229322190992) (lf 8412724220483030745172) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132506789224625) (lf 7305631306099873546252) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 1515685) (lf 8486457137089800208438) (lf 1515685) (lf 1515685)) (node (lf 991329) (lf 9150621011627589025888) (lf 991329) (lf 991329)) (node (lf 14093884496544902529086) (lf 7231871355800711905300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 8486322012608304431128) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 117656200593466) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 6051252716781923729434) (lf 3440941) (lf 3440941))) (node (node (lf 14966841503) (lf 1026904286380720152) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 1053967664244621376) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664621465828) (lf 7305703361494888349704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506539) (lf 1071957877390688292) (lf 3506539) (lf 3506539)))) (node (node (node (lf 83572078723204) (lf 981884780365135883) (lf 891820490707484740) (lf 83572078723204)) (node (lf 1351139265060569100) (lf 1117015860944044060) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 14698569875) (lf 9150639019429028773972) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 7231916387398939181068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1026940571136852058) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 8412724203990356328502) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 1117021358905032810) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178765) (lf 8191210134026410508308) (lf 3178765) (lf 3178765))) (node (node (lf 6789122479188201341064) (lf 83571339903000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115943859833552900) (lf 1117019159478976570) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930162274341) (lf 6493929528659879837704) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 127555698114586) (lf 3375425) (lf 3375425))) (node (node (lf 123156108083344) (lf 1008906378532012060) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114947140) (lf 8634031101774372962380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857656139978) (lf 1044939576281907208) (lf 130857656139978) (lf 130857656139978)) (node (lf 3408249) (lf 855785095410728998) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 7010555475006696325162) (lf 1597573)) (node (lf 15369281699) (lf 119852807749660) (lf 15369281699) (lf 15369281699)) (node (lf 6375989319) (lf 1008918475173527628) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 6272559594774731063308) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647185) (lf 116557292929088) (lf 8191246185913173721150) (lf 647185)) (node (lf 16040452263) (lf 1026920777309962294) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 1026938371241181270) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 7010438369321756573716) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 1080992562758418538) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 123151745286202) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 792723702625468452) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 1044923084546768918) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 8412670144302153367576) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 1008922871206674496) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012120989734) (lf 7231844327605877866504) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391829) (lf 936849888300892192) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 1080947482513244184) (lf 909828291610361904) (lf 4630683653)) (node (lf 3288653833) (lf 1117004865827602460) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192781) (lf 8486466160781729382484) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913600174) (lf 6125012663782550487052) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695903) (lf 981896878281670732) (lf 1071984267951456326) (lf 1695903)) (node (lf 3691405347) (lf 100064014368822) (lf 3691405347) (lf 3691405347)) (node (lf 794711) (lf 8634112174264247173210) (lf 794711) (lf 794711)) (node (lf 16712007864) (lf 7231844334202947633172) (lf 16712007864) (lf 16712007864))) (node (node (lf 118209782145171) (lf 1026904284635299864) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 981901273039798330) (lf 12819284142) (lf 12819284142)) (node (lf 53332690051105) (lf 5534653800828964536328) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260711) (lf 936849887629803542) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 8855419023669752184856) (lf 4228112407) (lf 4228112407)) (node (lf 565257) (lf 1026940568519524416) (lf 565257) (lf 565257)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7305676355290286866468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 117656804573212) (lf 7674737344151785357360) (lf 581639)) (node (lf 3288686605) (lf 1117010363385823260) (lf 3288686605) (lf 3288686605)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 1044925282898968588) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 981902375571374166) (lf 11879456909) (lf 11879456909)) (node (lf 101167016476820) (lf 8043744286519220420662) (lf 101167016476820) (lf 101167016476820)) (node (lf 1794139) (lf 1117015861346893920) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 6494019607249497178132) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 819738703521300504) (lf 1677893641) (lf 1677893641)) (node (lf 15235326147) (lf 1117012562409111610) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 828743704423596040) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 8855491081263790243864) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 1117019159478976576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880548) (lf 855785093397463048) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375473) (lf 1044939578160955428) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 1080963973643681803) (lf 1071964475802632260) (lf 221195)) (node (lf 4228259887) (lf 1117018059967332380) (lf 4228259887) (lf 4228259887)) (node (lf 6241820741) (lf 1117009264277127252) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 936849886958714892) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 119855828156506) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 855758703843328008) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383))) (node (node (lf 828750302635278472) (lf 981868287690801176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377247941) (lf 128651317035066) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076771388835266596) (lf 7305586267904576503816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 1044939577489866778) (lf 3506497) (lf 3506497))) (node (node (lf 3422871587) (lf 1116992771199516700) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082885) (lf 8043744298613848326220) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539321) (lf 936849888703545382) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 7674701309857208188966) (lf 155655)) (node (lf 15235063971) (lf 117653516009500) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260748) (lf 963882478899740748) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194661) (lf 8191246156226359771144) (lf 7584194661) (lf 7584194661))) (node (node (lf 1400971) (lf 125351036928011) (lf 936859785516154954) (lf 1400971)) (node (lf 4228243495) (lf 1117021358502264860) (lf 4228243495) (lf 4228243495)) (node (lf 14295908500) (lf 9150566962934502342742) (lf 14295908500) (lf 14295908500)) (node (lf 958565) (lf 8191210129628363997196) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1035927978309894198) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321741) (lf 747674512212148236) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 5903651740395191353366) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 1116976278525181976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954875284410613892) (lf 963882476215304256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108474179749) (lf 5903651732698609958920) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 7305649331493499338784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 819738704393715736) (lf 7231979454286396899370) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 131948912050204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1026932873683042380) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 7305577262904345001996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187975) (lf 119852807749643) (lf 7674737355146901635140) (lf 1187975)) (node (lf 532529) (lf 100064014319670) (lf 532529) (lf 532529)) (node (lf 135804116066455) (lf 8855491115348650704982) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6272586620770541846548) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 131949851967499) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 136347495432250) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195727) (lf 855780694075883568) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235))) (node (node (lf 10478164982626875817996) (lf 954846692342661144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035945575395639430) (lf 1117009263874179136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777095) (lf 6125057697579801018376) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490139) (lf 8191210140623480274976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 83571339624459) (lf 7305766433879904206896) (lf 10000375941)) (node (lf 162730942431240) (lf 1026937269984591900) (lf 162730942431240) (lf 162730942431240)) (node (lf 132505178595533) (lf 8265123246295321624660) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662171728) (lf 7305604284502109274124) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2214731789) (lf 112158642372619) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 8120885273) (lf 1053962168028708954) (lf 8120885273) (lf 8120885273)) (node (lf 1007725) (lf 6493992585651732906004) (lf 1007725) (lf 1007725))) (node (node (lf 7896026205551489900678) (lf 819738698957897752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356162593) (lf 1117009263874179130) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510223393) (lf 6493884492663606050824) (lf 6510223393) (lf 6510223393)) (node (lf 3457321) (lf 7674701301061115166742) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 8634085116382599184408) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 1026943867054456896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 6494019600652427411464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424615) (lf 7305703376888051138596) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 136347495137287) (lf 1071984266475061296) (lf 1122313)) (node (lf 3288637453) (lf 1080983764853276700) (lf 3288637453) (lf 3288637453)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1080981567373705302) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 9150548930943806783542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 9150666049822886068324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 7453277320681902964756) (lf 3260675) (lf 3260675))) (node (node (lf 88520954929289) (lf 981868287690752024) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235375299) (lf 1080987063388209210) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7674512142180183867400) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7305676349792728727578) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954585) (lf 1116976278928293912) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 1117024657037197376) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 999900281473581064) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539313) (lf 7010528451209908797478) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 7674737338654227218470) (lf 286739)) (node (lf 12013887651) (lf 128649974464540) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 8855419052257054507084) (lf 5436465227) (lf 5436465227)) (node (lf 893029) (lf 8781587002582412951560) (lf 893029) (lf 893029))) (node (node (lf 81000833945388945089052676) (lf 131948912001035) (lf 1071971072872398928) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 136347898544156) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 8634085150467459645526) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8781541968785162420236) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 1117018059967332363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 9150666024534118629430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 855760903269236748) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 8191048005539336503318) (lf 3277077) (lf 3277077))) (node (node (lf 119857371897994) (lf 8265060162915189489688) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026937276964839556) (lf 1035940071326974016) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909249589412) (lf 7674539163777948139528) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293515) (lf 7305658338692754096160) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597603) (lf 954846693215076376) (lf 8191210146121038413866) (lf 1597603)) (node (lf 819750800901554310) (lf 963882476215304220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 9150639015030982262860) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 1044916486805815308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 126450682822667) (lf 8781587035567761784900) (lf 1302667)) (node (lf 11879694480) (lf 981884780365217846) (lf 11879694480) (lf 11879694480)) (node (lf 1108003719927611542) (lf 1117010363788755030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546404981246148614) (lf 83566776254488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244527) (lf 1008918473160097850) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708973774) (lf 104465953628222) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 8781415873493153955862) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 8486466127796380549144) (lf 2214846491) (lf 2214846491)) (node (lf 581701) (lf 1026938369496236096) (lf 581701) (lf 581701)) (node (lf 128108608413863) (lf 7010501413119470108680) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 7674728328156437577760) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 3892543495) (lf 1044939578966261808) (lf 13221666949)) (node (lf 129204361715875) (lf 1117009263874179100) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178579089) (lf 8855419056655101018196) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 828750301761896460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 3288473609) (lf 3288473609)) (node (lf 12416606357) (lf 8043735279319965663286) (lf 12416606357) (lf 12416606357)) (node (lf 991317) (lf 8486529217773582450784) (lf 991317) (lf 991317)) (node (lf 1711434936395595868) (lf 6494001592850987663380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 7896026202248525037592) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1035945568885194810) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 8781280757807751200776) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 8486529178191163850776) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 1117015860944044096) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 828759097586614280) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391851) (lf 891813892295540772) (lf 3391851) (lf 3391851)))) (node (node (node (lf 684626317392527492) (lf 9329164316) (lf 936853188446388286) (lf 684626317392527492)) (node (lf 11068532859376584917004) (lf 1035951066443415580) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 14430134467) (lf 9150621005030519259220) (lf 14430134467) (lf 14430134467)) (node (lf 1007715) (lf 1044928581433901068) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 117656200593419) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 8855419040162426601526) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1117019159881777254) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 127555698065428) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349909) (lf 1053925882802421784) (lf 101715631349909) (lf 101715631349909)) (node (lf 6778626117) (lf 1080989262411497530) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 5903633718300100444168) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 7305703371390492999706) (lf 3522875) (lf 3522875))) (node (node (lf 123156108132504) (lf 954863182198259740) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 7305766411889671651336) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539315) (lf 7453277330577507614758) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1044957170481479718) (lf 1138821)) (node (lf 6778298403) (lf 112155286831132) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 8486511192379956658252) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 5903624713299868942348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112159649513604) (lf 8456192011) (lf 7674728344649111994430) (lf 112159649513604)) (node (lf 12819226795) (lf 963870381587251254) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 8634103164865969160278) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 6051207677487115059220) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 1117019159478976523) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 116553870213178) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 891797396467007514) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 828750302432985110) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 7896161310237346398232) (lf 18143888236557) (lf 18143888236557)) (node (lf 6912860231) (lf 112158642372672) (lf 6912860231) (lf 6912860231)) (node (lf 13208400242012121219142) (lf 6493974564656153624584) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 1026904284635267083) (lf 855785096081817648) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1035940071326973980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 8043744303011894837332) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 6272568601973985820684) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 136347495432203) (lf 1044949476047454278) (lf 1433735)) (node (lf 16107577488) (lf 1053942375476887606) (lf 16107577488) (lf 16107577488)) (node (lf 712789) (lf 8634103167064992415834) (lf 712789) (lf 712789)) (node (lf 136905708339384) (lf 6493974571253223391252) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118207768879251) (lf 963853888912588824) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672815) (lf 1117004865827602490) (lf 69823216672815) (lf 69823216672815)) (node (lf 1004422578034032798) (lf 127556100464702) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244321) (lf 8781442895090918227990) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 963853891597418520) (lf 2080595991) (lf 2080595991)) (node (lf 581641) (lf 1117010363385823296) (lf 581641) (lf 581641)) (node (lf 135805726941383) (lf 1044925282630533128) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 1044926384021225508) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 4295196683) (lf 8191237171017337569328) (lf 73735)) (node (lf 128654337392778) (lf 1026938369496236060) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080978823360118928) (lf 8486511196778003169364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124957392) (lf 6493992581253686394892) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5436219409) (lf 116557293273172) (lf 5436219409) (lf 5436219409)) (node (lf 1515669) (lf 8855392018564662329398) (lf 1515669) (lf 1515669)) (node (lf 794649) (lf 1035951068054077536) (lf 794649) (lf 794649)) (node (lf 14093884496544902398014) (lf 7305658332095684329492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910025) (lf 8633895965198249279512) (lf 1677910025) (lf 1677910025)) (node (lf 13356277955) (lf 1008926169741606970) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6051198663690790535176) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 6125039693076896153626) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 8634112137980363456536) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 1080989262411497536) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957033582820) (lf 7674638242969750470664) (lf 131957033582820) (lf 131957033582820)) (node (lf 3285391) (lf 7231979450987862016036) (lf 3285391) (lf 3285391)))) (node (node (node (lf 83572548509830) (lf 1008906378532012043) (lf 936856486981271620) (lf 83572548509830)) (node (lf 1433647) (lf 123153758814236) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1053958869493825620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 7305703363693911605260) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1035947767908483083) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 1117024657439916144) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195149) (lf 1044939577087213588) (lf 3195149) (lf 3195149))) (node (node (lf 720660063086346376) (lf 918817891968090136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289283) (lf 126452293746746) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 828744803935240200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408193) (lf 7231979445490303877146) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 1026920777309929500) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 8855392030659290234956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857656139946) (lf 8781505937789120135176) (lf 130857656139946) (lf 130857656139946)) (node (lf 3424633) (lf 882806693175001126) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 9328361479) (lf 7305703380186586021930) (lf 1204359)) (node (lf 15369281669) (lf 123151745286172) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 8486529206778466173004) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 6493920523659648335884) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 116553870213131) (lf 1044943977952362558) (lf 385055)) (node (lf 16040583343) (lf 1035927976698921014) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 8634112172065223917654) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 7305586274501646270484) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 1117021359777448042) (lf 117108257235077) (lf 117108257235077)) (node (lf 136351858475160) (lf 125351036977210) (lf 136351858475160) (lf 136351858475160)) (node (lf 105784551419033653416149022) (lf 855774097408770084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 6125057705276382412822) (lf 3195163) (lf 3195163))) (node (node (lf 51129505521685) (lf 8486457120597125791768) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023044291) (lf 1026937269984591936) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 7305631303900850290696) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 999900283084193824) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 1080947480969019403) (lf 936849889374634032) (lf 9463472261)) (node (lf 3288637449) (lf 112158642372636) (lf 3288637449) (lf 3288637449)) (node (lf 7584096337) (lf 8634040113371674230868) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317645164718) (lf 6272586616372495335436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 1026932874555457612) (lf 8781587038866296668234) (lf 1695919)) (node (lf 3691405331) (lf 7822338321638029361206) (lf 3691405331) (lf 3691405331)) (node (lf 8120967255) (lf 9150621008329054142554) (lf 8120967255) (lf 8120967255)) (node (lf 1040507) (lf 7305631310497920057364) (lf 1040507) (lf 1040507))) (node (node (lf 118209782210711) (lf 1035911484024258584) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819284126) (lf 1008922871206674490) (lf 12819284126) (lf 12819284126)) (node (lf 6510338129) (lf 5682227753418909384712) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 999900282413105174) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 9150566928849641881624) (lf 6375596055) (lf 6375596055)) (node (lf 663561) (lf 1035947767908483136) (lf 663561) (lf 663561)) (node (lf 9076870068535266394310) (lf 7674593206973476683784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 1044928583044513828) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122439) (lf 117657073008668) (lf 8191246178216592326704) (lf 1122439)) (node (lf 7315267627) (lf 117656200593436) (lf 7315267627) (lf 7315267627)) (node (lf 5839167571) (lf 1008922873220038740) (lf 5839167571) (lf 5839167571)) (node (lf 132506722107568) (lf 828753600296828940) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14026940557) (lf 1008923973335646294) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 9150621013826612281444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 828759098391920660) (lf 3195139) (lf 3195139))) (node (node (lf 2214797321) (lf 83567179153432) (lf 2214797321) (lf 2214797321)) (node (lf 13624729795) (lf 119855223881786) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 7010429355525432049672) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293657) (lf 9150638986443679940632) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634004080183119200394) (lf 126452293746752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227)) (node (lf 3408241) (lf 8781505953182282924068) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 100064014286859) (lf 936857586492899398) (lf 352267)) (node (lf 7449485359) (lf 125352782102556) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 8265123247394833252438) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 127555697999884) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 119855223881739) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 666609718516678668) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 8191246162823429537812) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635262088) (lf 1026904284635594776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289221) (lf 1117024657037197370) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382180388) (lf 7674521149379438624776) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 7674737332057157451802) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 100064014286876) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 8412679180088710447180) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194667) (lf 8191237149027105013768) (lf 7584194667) (lf 7584194667)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 8191210143922015158310) (lf 155659)) (node (lf 11476983971) (lf 119852807700508) (lf 11476983971) (lf 11476983971)) (node (lf 112713499443340) (lf 8412697194487219961932) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194637) (lf 1044943974328483848) (lf 7584194637) (lf 7584194637))) (node (node (lf 1663115) (lf 126450682773515) (lf 127556906319946) (lf 1663115)) (node (lf 7449468967) (lf 128651317035036) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 981902374967394390) (lf 117112082825364) (lf 117112082825364)) (node (lf 958549) (lf 7305793435686459179020) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 8855491097756464660534) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 792710508083281932) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 6051225692985136201750) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 83571339952152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878448541828) (lf 981896874993221696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603460) (lf 828747002958528520) (lf 127558718603460) (lf 127558718603460)) (node (lf 3342663) (lf 1044925284241145888) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 83572212318232) (lf 7305766430581369323562) (lf 1597579)) (node (lf 100617059360931) (lf 136347495432220) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040730831) (lf 9150621000632472748108) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 7453151215494289850380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 119856096297024) (lf 1044943978355015748) (lf 1302673)) (node (lf 925745) (lf 918834384642506806) (lf 925745) (lf 925745)) (node (lf 1108007568553951430) (lf 9150639020528540401750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 828747003763834900) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 136347898544139) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104749883086422042) (lf 8456241210) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195679) (lf 936845487368699952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))) (node (node (lf 10478164980977407000588) (lf 8043744270026546003992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035945575865442438) (lf 116556688949312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407277777063) (lf 6272631650169745866760) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539291) (lf 1044939577892519968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 100059182235655) (lf 7453340386469849055280) (lf 11074117765)) (node (lf 1400875) (lf 1035944469373550620) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 8412697198885266473044) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171696) (lf 6051252709085342334988) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288473613) (lf 112159515197516) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 9150666044325327929434) (lf 794709) (lf 794709)) (node (lf 958573) (lf 7010501419716539875348) (lf 958573) (lf 958573))) (node (node (lf 7896026205551422750854) (lf 819738699360550936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028272) (lf 116556688949306) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 828739306377019400) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522857) (lf 8191210135125922136086) (lf 3522857) (lf 3522857))) (node (node (lf 14966595743) (lf 8855446045267516456984) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385855918090) (lf 1035951066443415616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 828755799051681800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7453277329477995986980) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1677860873) (lf 136348502523932) (lf 882809992917844030) (lf 1677860873)) (node (lf 7315169293) (lf 1117012562409111580) (lf 7315169293) (lf 7315169293)) (node (lf 14295916739) (lf 1026937271729553492) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 7010528436916257636364) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1117010364392734806) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 963870384271835190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1117018060370149476) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 1008889885857628184) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 1117015860944044090) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 8191020976244990836744) (lf 15772475619) (lf 15772475619)) (node (lf 3440955) (lf 828759098794573850) (lf 3440955) (lf 3440955))) (node (node (lf 123705863905425) (lf 100059450884124) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921925) (lf 131949851967552) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261412394) (lf 127555697967112) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359091) (lf 828759099599880230) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 8191246172719034187814) (lf 548883)) (node (lf 15235113123) (lf 131948912001052) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 9150566957436944203852) (lf 5436465223) (lf 5436465223)) (node (lf 893005) (lf 1071984263790706696) (lf 893005) (lf 893005))) (node (node (lf 79174300680324) (lf 136348502523962) (lf 127558248497246) (lf 79174300680324)) (node (lf 12819243183) (lf 100059853570102) (lf 12819243183) (lf 12819243183)) (node (lf 6376054855) (lf 9150593984532266614870) (lf 6376054855) (lf 6376054855)) (node (lf 8121147479) (lf 1044946173620207628) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 125352782102539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076626847213796245654) (lf 1080963974583681078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105180088500219139439820828) (lf 999876090942701580) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162391) (lf 6051252714582900473878) (lf 3162391) (lf 3162391))) (node (node (lf 119857170497674) (lf 8412634115505134338072) (lf 119857170497674) (lf 119857170497674)) (node (lf 1630279) (lf 1053954470104891456) (lf 1630279) (lf 1630279)) (node (lf 127558718357668) (lf 8781343808202534502408) (lf 127558718357668) (lf 127558718357668)) (node (lf 3342667) (lf 1044926383752790048) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 963853892201398296) (lf 8781541985277836836906) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 981896874993221660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 1053954471447314508) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 128649974513675) (lf 7674755370644922777670) (lf 1433739)) (node (lf 16107577518) (lf 1008906378532094006) (lf 16107577518) (lf 16107577518)) (node (lf 1108007568553853078) (lf 8486511200076538052698) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 206716307161204) (lf 6051252713483388846100) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517546408279848181766) (lf 83567178907672) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 1026932871938015290) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973726) (lf 114361558278224) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522845) (lf 7231916392896497319958) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 8634040080386325397528) (lf 2214846487) (lf 2214846487)) (node (lf 4765294601) (lf 1035945568885194816) (lf 4765294601) (lf 4765294601)) (node (lf 131407143526599) (lf 7231862342004387381256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3892543499) (lf 8781505959779352690736) (lf 13221798021)) (node (lf 95668988559498) (lf 116556688949276) (lf 95668988559498) (lf 95668988559498)) (node (lf 132506252353681) (lf 9150566961834990714964) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 7010483400919983849484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957257) (lf 1008922871206674443) (lf 5435957257) (lf 5435957257)) (node (lf 1466533) (lf 8265096208204882935862) (lf 1466533) (lf 1466533)) (node (lf 696345) (lf 9150612004428334268512) (lf 696345) (lf 696345)) (node (lf 69826438225983) (lf 828753600833699860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910037) (lf 8043600154838469885976) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1053959967663112250) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 5534689829625983565832) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375405) (lf 8191291199919214952470) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 8855464059666025971736) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 123153758814272) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803301) (lf 7010555456314998652936) (lf 136905372803301) (lf 136905372803301)) (node (lf 3441003) (lf 936849888569327652) (lf 3441003) (lf 3441003)))) (node (node (node (lf 684626317392527492) (lf 100059853537291) (lf 999903583229689918) (lf 684626317392527492)) (node (lf 1351139265060618252) (lf 1053965465221333020) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14430134419) (lf 1035944470984310868) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 828759097855049740) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 117657073336406) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 9150666053121420951658) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7231979442191768993812) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 1080947480969297944) (lf 101715094446217) (lf 101715094446217)) (node (lf 6778691653) (lf 1117018059967332410) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 6051207670890045292552) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 855785094605422618) (lf 3309887) (lf 3309887))) (node (node (lf 123156108132496) (lf 963870381587218460) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132458639373) (lf 8412670172889455689804) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411765419) (lf 7674701293364533772296) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 7674638259462424887334) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1071984265803972646) (lf 1204357)) (node (lf 303109) (lf 116553870213148) (lf 303109) (lf 303109)) (node (lf 6375989323) (lf 8634085144969901506636) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 6051198665889813790732) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253969) (lf 112155286831115) (lf 1044942878440718398) (lf 253969)) (node (lf 16040452267) (lf 981884780365168694) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 8855464093750886432854) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 6493929535256949604372) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 1117019160754192486) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 117653516058682) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 792721503199559712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521691) (lf 8043735262827291246616) (lf 51129505521691) (lf 51129505521691)) (node (lf 6912925767) (lf 963886874261880896) (lf 6912925767) (lf 6912925767)) (node (lf 13208400242012121219110) (lf 828750301493461000) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539277) (lf 882806692772347936) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 882806693846089776) (lf 2483134469)) (node (lf 3288653861) (lf 1053954470104891420) (lf 3288653861) (lf 3288653861)) (node (lf 6510223437) (lf 8265105231896812109908) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796814) (lf 6493929530858903093260) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695879) (lf 136348770959424) (lf 8781587036667273412678) (lf 1695879)) (node (lf 1466419) (lf 1080963973643763766) (lf 1466419) (lf 1466419)) (node (lf 8120885333) (lf 9150612001129799385178) (lf 8120885333) (lf 8120885333)) (node (lf 16712122552) (lf 828750302298767380) (lf 16712122552) (lf 16712122552))) (node (node (lf 100615985504407) (lf 981868287690506264) (lf 100615985504407) (lf 100615985504407)) (node (lf 96111964126363120197550110) (lf 112158642372666) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1071961172771455038) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 855785094336987158) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 8265123213309972791320) (lf 4228112411) (lf 4228112411)) (node (lf 663621) (lf 117656200593472) (lf 663621) (lf 663621)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 828755800930730020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 9328656412) (lf 1044942877501194288) (lf 188423)) (node (lf 1053937981793255562) (lf 1035945568885194780) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670224) (lf 8634085149367948017748) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124957360) (lf 7010501415318493364236) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9731940489) (lf 116556688949259) (lf 9731940489) (lf 9731940489)) (node (lf 12416491669) (lf 9150539923744552026166) (lf 12416491669) (lf 12416491669)) (node (lf 8120967193) (lf 9150639026026098540640) (lf 8120967193) (lf 8120967193)) (node (lf 14093884496544365527102) (lf 7674593213570546450452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619751945) (lf 8855256894083166552088) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 1026940568519524410) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 6124985639985762959368) (lf 7181475939) (lf 7181475939)) (node (lf 3506477) (lf 6272613645666841002010) (lf 3506477) (lf 3506477))) (node (node (lf 35736342732825) (lf 8855473066865280729112) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314800843) (lf 1117018059967332416) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 8191147077034557440008) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 7674701308757696561188) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 1026920777309929483) (lf 999906881764573252) (lf 1138699)) (node (lf 3288719403) (lf 1053967664244621340) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 1044931879968833548) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1117012563415990362) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 9150593966940080570422) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 630578722877046792) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278484) (lf 954846689523925016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125907840311491) (lf 1080992560946430010) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426148) (lf 7010438362724686807048) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440961) (lf 7305766421785276301338) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 1035927976698888220) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939107644646129676) (lf 9150539935839179931724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857655943338) (lf 7305793433487435923464) (lf 130857655943338) (lf 130857655943338)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 83571943637016) (lf 1044931881982099498) (lf 1335431)) (node (lf 125355399856260) (lf 125351036977180) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 8634103159368411021388) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 828743704692031500) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 116557561364544) (lf 8781541996272953114686) (lf 647215)) (node (lf 8781505959783715651750) (lf 1053942375476838454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068487) (lf 8855473100950141190230) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 1044917586854330388) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 128651317035019) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 126450682822714) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 127554355683364) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315))) (node (node (lf 51129505521677) (lf 8634031073187070640152) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 1035944469373550656) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 7674566185375712411656) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 127555698163744) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 1116976279532273688) (lf 127555698294832) (lf 10000343173)) (node (lf 162730942447652) (lf 963886874261880860) (lf 162730942447652) (lf 162730942447652)) (node (lf 7583965201) (lf 8855401042256591503444) (lf 7583965201) (lf 7583965201)) (node (lf 1076488969238724782) (lf 828747003226963980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 1035940071326973963) (lf 1071984268219891786) (lf 7600842271574581133446)) (node (lf 1499315) (lf 7896125297933001785398) (lf 1499315) (lf 1499315)) (node (lf 6510272537) (lf 1035947769519194202) (lf 6510272537) (lf 6510272537)) (node (lf 1007723) (lf 7453205263087864905748) (lf 1007723) (lf 1007723))) (node (node (lf 6715326495144419672198) (lf 1080947480969052184) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819218590) (lf 1026937269984591930) (lf 12819218590) (lf 12819218590)) (node (lf 6510338081) (lf 5903588682303826657288) (lf 6510338081) (lf 6510338081)) (node (lf 3375401) (lf 127555698081814) (lf 3375401) (lf 3375401))) (node (node (lf 6375858207) (lf 981868290106933272) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1080983764853276736) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 8191102041038283653128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 828759099465662500) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 119856096296988) (lf 1044943977012838448) (lf 1237127)) (node (lf 2885984269) (lf 1008926169741606940) (lf 2885984269) (lf 2885984269)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 7010510422517748121612) (lf 974965) (lf 974965))) (node (node (lf 10805715081) (lf 1035945571099918422) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 8412679167994082541622) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1035953267077333092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 7010555462912068419604) (lf 3219847) (lf 3219847))) (node (node (lf 88520954929301) (lf 918817891968040984) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161600707) (lf 1026943867054456890) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7231790284410349322248) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567))) (node (node (lf 87045020344130017658339344) (lf 1053925884144992280) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8634058124478226456714) (lf 1080992560946430016) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084331) (lf 891813890416492552) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441009) (lf 7674737337554715590692) (lf 3441009) (lf 3441009)))) (node (node (node (lf 614411) (lf 4295442443) (lf 999907981276201030) (lf 614411)) (node (lf 3154468903) (lf 1117019159478976540) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 8412697199984778100822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 1071957875780075532) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 119856096591962) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150611981338590085174) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 666609718919331852) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 1044943975133790228) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1035911484024553496) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 131949851967546) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425541) (lf 8191029983444245594120) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 4295442460) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 1044942874816839688) (lf 7315742821) (lf 7315742821)) (node (lf 3219847) (lf 127555698212902) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286731) (lf 3473789) (lf 1044939578295173158) (lf 286731)) (node (lf 12013854883) (lf 123151745237020) (lf 12013854883) (lf 12013854883)) (node (lf 114362968211596) (lf 8486484170782192386124) (lf 114362968211596) (lf 114362968211596)) (node (lf 925805) (lf 8781541966586139164680) (lf 925805) (lf 925805))) (node (node (lf 1155085) (lf 128649974464523) (lf 999913478834339920) (lf 1155085)) (node (lf 7449600047) (lf 1117024657037197340) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 8412724221582542372950) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023543) (lf 7674737324360576057356) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 123153758814219) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150639002936354357302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 792710508485935116) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157))) (node (node (lf 86871821664394) (lf 7896125281440327368728) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276495052932) (lf 1008918473160097856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127558718603428) (lf 7231817306008113594376) (lf 127558718603428) (lf 127558718603428)) (node (lf 3195211) (lf 6494001599448057430048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 83567178874891) (lf 7453340383171314171946) (lf 1335443)) (node (lf 127005875298467) (lf 8456241180) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 1035940072937799756) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 7674512144379207122956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 123151745286155) (lf 8781541999571487998020) (lf 1433745)) (node (lf 7583834161) (lf 954863182198341686) (lf 7583834161) (lf 7583834161)) (node (lf 999917328870719638) (lf 1053959969005453398) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 7010456383720266088468) (lf 16577650871) (lf 16577650871))) (node (node (lf 84022336846697872777953286) (lf 136348771008632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 954875276826345530) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 936845487771353136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 8191102048734865047574) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875768844) (lf 8265105198911463276568) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486466157489704943750) (lf 981902372551442496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 6493992579054663139336) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178845) (lf 8781505950983259668512) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221601413) (lf 100059182235659) (lf 7674701315354766327856) (lf 13221601413)) (node (lf 7181131819) (lf 1053958868151468060) (lf 7181131819) (lf 7181131819)) (node (lf 132506252353741) (lf 8486484175180238897236) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 6125039685380314759180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 963886877550231636) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 918834387998048310) (lf 1515699) (lf 1515699)) (node (lf 8120967253) (lf 1080983765792981082) (lf 8120967253) (lf 8120967253)) (node (lf 958557) (lf 7674584206371291693076) (lf 958557) (lf 958557))) (node (node (lf 1253401) (lf 7527091320773662916632) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 1008923970718318650) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313232) (lf 7231754255613330292744) (lf 15101313232) (lf 15101313232)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 1053965465221333056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 1044928581165465608) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539303) (lf 1044931881579446308) (lf 3539303) (lf 3539303)))) (node (node (node (lf 139273) (lf 136347495137291) (lf 891817192172601406) (lf 139273)) (node (lf 1351106279309082636) (lf 119855223881756) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 14295916691) (lf 8634112170965712289876) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1117010364661170262) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 8265123229802647207990) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825607806998102042) (lf 9150639029324633423974) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3350935) (lf 8781442893991406600212) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 1026904284635545624) (lf 101715094462601) (lf 101715094462601)) (node (lf 6778560579) (lf 123153758814266) (lf 6778560579) (lf 6778560579)) (node (lf 15504007363) (lf 1044916486537379848) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7010555466210603302938) (lf 3473723) (lf 3473723))) (node (node (lf 88521290481808) (lf 100059853537308) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388921869) (lf 136347898544192) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 1071957875511640072) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391859) (lf 7231916401692590342182) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 1044943976341749798) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 136347495383068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 981896877409255500) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 136347495383051) (lf 130857454469230) (lf 918813498284261508)) (node (lf 16040468655) (lf 918834384642457654) (lf 16040468655) (lf 16040468655)) (node (lf 6376054807) (lf 1008923972731666518) (lf 6376054807) (lf 6376054807)) (node (lf 8121147447) (lf 5682272796012252938260) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 1053968763756265483) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 1116992771602710582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1071933684980760588) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 6125039690877872898070) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 9150503878454858579992) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6912794691) (lf 1080976068271767616) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7010555469509138186272) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 1008889888475185176) (lf 7674755355251759988778) (lf 1089541)) (node (lf 1035927981061849222) (lf 1008918473160097820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9150666036628746534988) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 5682272791614206427148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 128652189450304) (lf 1044946177512521798) (lf 1695883)) (node (lf 131953275027600) (lf 1026920777310011446) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 6125039689778361270292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546408279781031942) (lf 918817891967795224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 1053954470104891450) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 114361558327376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 7305703369191469744150) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 8855401009271242670104) (lf 4228128799) (lf 4228128799)) (node (lf 663623) (lf 1053959967663112256) (lf 663623) (lf 663623)) (node (lf 131407143526567) (lf 7305649318299359805448) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7231862348606289805445) (lf 9328607260) (lf 7305793455477668479024) (lf 7231862348606289805445)) (node (lf 1053937981793255562) (lf 981902372551442460) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670284) (lf 981901275455766612) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507191877809) (lf 7231844329804901122060) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 1035944469373550603) (lf 3288604689) (lf 3288604689)) (node (lf 1466517) (lf 8412670160794827784246) (lf 1466517) (lf 1466517)) (node (lf 8120868889) (lf 1026943868799320160) (lf 8120868889) (lf 8120868889)) (node (lf 14093884496544902529118) (lf 7010510426915794632724) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768329) (lf 8412535036313332006936) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 1117010363385823290) (lf 5033730115) (lf 5033730115)) (node (lf 15101198496) (lf 5682263782215928414216) (lf 15101198496) (lf 15101198496)) (node (lf 3391789) (lf 1044957169407737878) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 9150611964845915668504) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1035953265466703936) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117024664621465828) (lf 7231916385199915925512) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457387) (lf 127555698196516) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 963870384875814966) (lf 127556101013566) (lf 79174032212100)) (node (lf 1351139264657915916) (lf 1080987063388209180) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14698569923) (lf 8855491114249139077204) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 7010555458514021908492) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 1008926172627337306) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 981884782781349942) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 1080992561886003306) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7305766418486741418004) (lf 3383707) (lf 3383707))) (node (node (lf 101715631349897) (lf 1116976278525132824) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042086981) (lf 125352782102586) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 6124994647185017716744) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935))) (node (node (lf 1008894837821472912) (lf 981884780365135900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551661581) (lf 8486457149184428113996) (lf 59928551661581) (lf 59928551661581)) (node (lf 129207851638955) (lf 8191210127429340741640) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 1044931881713664038) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 828759099868315690) (lf 1335429)) (node (lf 827429) (lf 117653516058652) (lf 827429) (lf 827429)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 6124985642184786214924) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385041) (lf 112159514787904) (lf 7674737351848366751806) (lf 385041)) (node (lf 12819226791) (lf 1008906378532044854) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 828744804740546580) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 126452293746699) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 119852807749690) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701855) (lf 909815093511405600) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 8191075027137100775446) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 8265096191712208519192) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 981901273039798336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 7010483398720960593928) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 891813892027105312) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 1035911484024225803) (lf 891813893100847152) (lf 2483200005)) (node (lf 2617548809) (lf 1080976068271767580) (lf 2617548809) (lf 2617548809)) (node (lf 7583965261) (lf 8412679184486756958292) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 6051225687487578062860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433759) (lf 8456241163) (lf 1044957172628963398) (lf 1433759)) (node (lf 3959873587) (lf 1116992771199598646) (lf 3959873587) (lf 3959873587)) (node (lf 5839167513) (lf 1026940570264436826) (lf 5839167513) (lf 5839167513)) (node (lf 136905708339384) (lf 7010483405318030360596) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118209782161559) (lf 1008889885857382424) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015575691422) (lf 963886874261880890) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338141) (lf 5460866824533992112136) (lf 6510338141) (lf 6510338141)) (node (lf 3227943) (lf 891813891356016662) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 8412697165899917639704) (lf 6375596059) (lf 6375596059)) (node (lf 5436383241) (lf 1008926169741606976) (lf 5436383241) (lf 5436383241)) (node (lf 131407143297191) (lf 7231871349203642138632) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 7010528450110397169700) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 112159514787868) (lf 8781532981377116962864) (lf 319495)) (node (lf 3288686629) (lf 1053959967663112220) (lf 3288686629) (lf 3288686629)) (node (lf 1080987069898653840) (lf 8855446078252865290324) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367650955440) (lf 7305649320498383061004) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715085) (lf 116557561708628) (lf 10805715085) (lf 10805715085)) (node (lf 1351829) (lf 954863185017077814) (lf 1351829) (lf 1351829)) (node (lf 991257) (lf 9150666047623862812768) (lf 991257) (lf 991257)) (node (lf 3162371) (lf 1044926382947483668) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 9150404799263056248856) (lf 2214797333) (lf 2214797333)) (node (lf 14161584323) (lf 1080983764853276730) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 6493920521460625080328) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 828750302701420570) (lf 3522861) (lf 3522861))) (node (node (lf 53328528777241) (lf 1035911485635477528) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 125352782102592) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355549880550) (lf 1044931879700398088) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342703) (lf 8191210142822503530532) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 1035927976698888203) (lf 127556503666756) (lf 106507)) (node (lf 3288719399) (lf 1080989262411497500) (lf 3288719399) (lf 3288719399)) (node (lf 51132995625029) (lf 1080980467258097748) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 855785093665898508) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1008906380545622070) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 101164197519368) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 963853888912883736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377182403) (lf 1117021358502264890) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604253569890156580) (lf 7231799291609604079624) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473729) (lf 8191210137324945391642) (lf 3473729) (lf 3473729))) (node (node (lf 2886000675) (lf 1080963973643681820) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114897932) (lf 954875279644983372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 129207784521898) (lf 7453367386077380771848) (lf 129207784521898) (lf 129207784521898)) (node (lf 3473785) (lf 909828290939273254) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597575) (lf 83572212072472) (lf 936849888971980842) (lf 1597575)) (node (lf 1368103) (lf 126450682822684) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 8855464088253328293964) (lf 14027448523) (lf 14027448523)) (node (lf 69826438291503) (lf 7010429357724455305228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 117656804573248) (lf 8191291221909447508030) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1080963973643714614) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 6051225691885624573972) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 1117024657037197323) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 128649974513722) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658223678075989245982) (lf 101166881873968) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 6493992586751244533782) (lf 3277083) (lf 3277083))) (node (node (lf 10477894764999764770828) (lf 8855392002071987912728) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 963883583311200390) (lf 1053958868151468096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608643239) (lf 8191075019440519381000) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 7231979448788838760480) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 1116976279800709144) (lf 1071957878195994672) (lf 11074084997)) (node (lf 162730271342600) (lf 981901273039798300) (lf 162730271342600) (lf 162730271342600)) (node (lf 101553901350691461298487312) (lf 9150548947436481200212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 7010456379322219577356) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1053954472319729740) (lf 1071984269562069086) (lf 1187857)) (node (lf 1466531) (lf 8043699250522946633782) (lf 1466531) (lf 1466531)) (node (lf 991319) (lf 8855491117547673960538) (lf 991319) (lf 991319)) (node (lf 1007707) (lf 1044923084412551188) (lf 1007707) (lf 1007707))) (node (node (lf 7895918115861830975622) (lf 1116976278524887064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015575691422) (lf 1053958868151468090) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 6051162634893771505672) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 7231979443291280621590) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 8412724187497681911832) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 1117012562409111616) (lf 58829979623499) (lf 58829979623499)) (node (lf 8781695141208057757862) (lf 1044926382142177288) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 7010555471708161441828) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 125353654517788) (lf 8781541988576371720240) (lf 1368199)) (node (lf 7315218469) (lf 1026940568519524380) (lf 7315218469) (lf 7315218469)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 7305658327697637818380) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 1035945568885194763) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 8486466144289054965814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357961290) (lf 8855491123045232099428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 7231916391796985692180) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 954846689523875864) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235342531) (lf 1035951066443415610) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 7305577260705321746440) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 6493992588950267789338) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 9150666008041444212760) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058123378647646346) (lf 1117021358502264896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 909828288926007304) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 1071984265669754916) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155211) (lf 9328656442) (lf 127556637884486) (lf 1155211)) (node (lf 4228243499) (lf 126452293746716) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 8486484176279750525014) (lf 117112149942421) (lf 117112149942421)) (node (lf 135255098540210) (lf 7231979437793722482700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1026920779055136822) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 720652914045222924) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 8781541973183208931348) (lf 3260687) (lf 3260687))) (node (node (lf 50031738724379) (lf 1053925882802470936) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182341) (lf 136347898544186) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425509) (lf 1044917586049024008) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260741) (lf 6493992592248802672672) (lf 3260741) (lf 3260741))) (node (node (lf 11476967587) (lf 112155286781980) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 8634040108973627719756) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 8781532959386884407304) (lf 7315742797) (lf 7315742797)) (node (lf 3375485) (lf 1071957877524906022) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p35888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae022922980fe035c04643a780c20e9a913c1c50a65489623484f6a4470394229476d8f5a1db23c6c76f0f19451e01f91468e331fec38c522181da0524093521f80520e2290ec0810396485290dc1c1017948660fe821c8e8f1d1c12450ed810643b287ec04121f91bfe5908be506622ad204fc6ff013d47ae02b91eaa42f039c21080bca42b039c909c423017927964f2832f13f91c2e3e9870aa4230d0c0ee520f80f646fa906c7e324171df43bd8348a413017c2d583a4a40f476c0f047878ffa1e1a902c083051202f21eec08507b9147e366851ea347027c8d18128a4070bfc1a043e1810a0f82900c05f051602f28fec1b500f247f28ffc4230a6547f607882dd237d47ee05482b08e071c0c04f46f98df2027a3f3c8030fce19c28fcc313061547de31f82b0a3eb0cb454a51f38ca20aba8f5c0f1036601ec18e82dd030247ac388871ca32b003c04f91950db51d2e3d6874a84ab020c12a51f1851e18f23c2c76f0f0947be32682b08df71bec04f5197863a027c8cb8180a3db0a3c329519f83fa467a8f5c0f1024d47a627c845f0a2213828c2c05f2309479e146833ca3cb475411e91e38e861fda8eac68123a947861518348a2cb45943a051df865a0d128eec8110ec7200c3b151db8e221cca8dbc07f01b246da3cbc7f30ee91b9e3738796a3b30a2c11551d78d5a1b2c3f8880310011d0e3f0874280d70294058806aa30b0a2c8c251d58d121ab28e9c8110f3b200c3ce51d185520d128bdc68f0d591d863b0880f22f51fce3fa87f28e031c0404f479990061e628e7c3450ddf1bbc3b051cd888e1962369c6930a2a1b4a8e5c1c90681472615b8331064145de06b918a901b203c4069176a38f109405e51b181aa46c28e2c0dd03cd1d1e04f91950e8d470e01f9144a38307dc2c882228e6f1fb439b51bf80aa027c8d1812ea37b203c3b0406d807a01b2379c7fd0de546ee36990ef8d9643bc40651b9a1ae1eca8c6c671231a1eca8dbc045011946d63fe8746a36706ac0c9809f01161be43fd86f0a36301fc01d808c8dcf027c37387028dfb1bf404f47818fda1e028d7c4290a6546b61a88493072d46ae07891a0a35300fc889406b807a01aa8d3c085083e02f28d2d1a3013d46868d0809e8e231fb438851a38e221fb437e51a18dfe44f4093518b80fe462a386c7fb0e191b6602a86d8a33f0a5c02f82ed04551c7e3e9871ea33b06cc093519b852e0c328ccc05b00d51c6e3fe871a84ab07fc12a51978e3646563fe86fa8dc31cbc0ef418b8102062a36ec0a505551b66078809f0df21bec37e86d90dba1b84397871b0e22077c0c1851102511ce6079813c8e271c4c3e98738a327077408591918e621c1e3fe8706a31b203c3f2512d8106463239dc08522591b96372873aa31f20443e5c8030f9546361498250831f020407d818ea317010c0465189814a461e0538340a30b07f4115518380be0a5c0fe822c8fbf1914375c6eb0fbd46060209104a2ff02040c750d98d12436219dc42d0a8d0ce619d80b706711d7e05c833c8ddb1bb43af517d840e082433f517b8ee20d1a8bcc137061906860bf81a0a2ef1a248b346e98fe61ba43ba8344a2eb074419e80bb0a6145ce35083150d6945c63bc8346a2df080401646ef8dde1dc28b6c1ff008a08728b5c6950da545a63b88759901e1d628b3c6bb0da545963748774a2c711a48b0c11d0905457e09282e28fd31fa433847698f461ec43b4479b901e1e6a8aec5cb0d61456e07182aaa2b31ba43ae82e2a2af0a4c12651558522093a8a9c379080145461e9840088af1aec3678643101a203c3ec444f889e02a422b514f8d2a0cbc170514d802a00a41c1514b83fe09328a4c49f092e04128a3c05b01be01aa8a2c05b00e144361ad910ca2870214213835b07c145061d78e0482d301841d086a3073d01b602d80dd02d201b289fc783227b1f4c389513b874244e62ce85a70cfd44de05780b5005944d630191338d0615ec898c6cb0f6e1fd440242018402080c33f44a78d46129c0308427074144be0308427073d44b621483e0a2571a7c295512980c21ac434e869f074d449e329865b051e449621880bca24703e423951218ce619e425441e981ba07040b181e8a23f037402d816f00d507c605180b103d907ae0f880a503d544762a2911b8846115288cc5d3222f1a7435a511580b6037c037511380b601ba888c0e30561443e147863aa21b021421383d8895b12b433a84a6a21712a425386a3221143ee042835521f54426210852d80c20d4c1d0452b8a5a02e4295510788421152882c05b01c201ba881c1c50a8a4406211852ea1ff016c21083a0a1fb016c070806ca1f70fe420f83d8a1f310841cf50f78d960d1440088030ee543d610d8219005943ce26f90f18d961e6c877c80f0ffd43b614a8250a1d7081412650e98d021ab42ba90e78fe21ed640187b4a1cb09a4871c6cb0ea61f8440350e18cfa19d40e381c90615437e35f84fd077e139286ec4f909c1436e34086890d76171430790d98d5a1b443f790d7901e203286ac67521a70c5c35a418982060622868c6790cea17042dd82990455433e23284670059433630382a70c91432e36082b706520c7a864c205052208ca5d4c4bf09a22ea256dc4bf09a22b6a863cbb309722f2a862c2a70c0e09a2861c2210479430621b843b182d) (ReplayFast.packedGroup 6 0x18042f35315834a2182989c29306794c4621c930f8c0a0fca986c5630ac200b2973c50525cd4c2e23184f0a6131e843a993078c0e01dc03d82a504d94c160d181d30a914b8627d92e0a6071e5c1a35301888e151a97fc43303a6152a97ec2a704d94bee27f8860a5f3142c43052f78f2a1d5c13752f586ca1002979c7cf0fc94bc68de8724a5df157c2c352ed864a2212975c7910f414b8e03e807b25c54ba610b826ea5cf01e403b81d903454b96211844d01794b8e2aa85e6a5c3117427251cb8526472a96fc07f01ae02f296ec353073d4b6e023808ea5b30f741f08355080d3c2e78581b325b13c2e7858f0703763dda785c1b9036a06f4785524b81ca492a96cc1b7036a3d123fec05509261ff489f812e8de31c3437852d78aca17c296ac3b30772413a969c28d253d00ee01d808ea5a3006c8bf52cf838e03ec0c344eb89d60622966c101030d4b2e06f92c98082444a963c16102794b160dc82dd024d4b0e234852109e14b0607a92bf837e061a95ec353093e49c295dc1870316040c278526381c6498a95cc0df00e54ade07382b0a46f193c22a45b38ada48da2d6c5ad0b6619fa95ac0e303cd4ace05b81e6a563193c15852af81c6079c05b82aaa55b0d7c1ae867ea32f01ec13f91968e8f01ec13f831d0e8d4aae86e8382a55310841d052a788c21202952c16f00e54a8e05b86dca543059c039529f81ce47ca94ec42d074d4a6e2a281eea4c707049315299839e04f294bd16906894a56008808c8dc31c3437052938abe1612948c03d22254a3e14791eea437017490d528d851a456a945c0bb08a14a2618e81b503014a1e14681d124294a160e89124a50715942fb52818c5202f293fc28d055549f60798144a47f073402e923ea4f704fc014839ea4f3077c04586f30e6149de86e83868607141c36542fb86060bec33f51258536449293ac55f0bed49ce38486f4a4e310b41cf526fa4ba042a8b5c7090e2245aa038c03d00e149b601e9144a4d7065c08552698a86077a933c129227a003a932c42108a1498e0b281e6a4c300ac1c2525f840208728edc53d091e077c8ed8128a4bb1c34382525b892604ba92cc6f90dc1495e14d863aa4ab11ec086525382d6079a928c50b2281493e217852ca49b00fc8cc524b8a8a07b2924c6030f1d48868988578a42f160c1c351fd8f36137a8e4c6f50e12042a8e0c353070946ee06d83ff011d46ce2c191ad86a60e1a8b5c10d096604a28a0c6cb22771dec1a350dd86b20d5c33f50d98386079a863c03d23310c3e187813e9753053c8ce480f81b60232187c6a706110c1e1838677061d202e06b81e68db306dc36c48098d7646ea403c0c323652016030913a894f129c254451f883a147a401c28323f91ffe02c91c08ffb10548d647fb8d7643623facba9218d1fb60d6922080df018403747e980c2485a3f0c6c123911f5e35d916a8fab0eec8a045e58d7a17922f3c6bd0bcd178e35e85e28bc31af42f044e78d7e139a271c6bf09c5137e35f84de8aef1a0c2bb45798d0615e20c0c0790301060e03c8182830b01e40c243c380fa0f0a1cbc059072d088e02b8222825f0154097412980aa04a2095c055025504b602a812c824f015409343c180fa0f021e2c07d0789022e03b808a88fb1a1423e424980f609221e3c07d078d1ab634086ac8d9f1aec367431f8d820c7a272c6bf09c9138635f84e08fa71afc86e43258d820c92191c6c106450c8636083208da31aec36846d58d761b522bdc6830af515ce34185728aeb1a0c2ba47c38fea1fa23dbc7f50f851d763fa875c8e831fd43a047b18fea1eda3c7c8030ffd1df6401878e8e9f200c3a7472790061c9a36fc7ed0dbd1c263f687088df31fec37c46d78ff61b5a3bdc77d0ef51dae3be876a8eaf1df43ab47458efa1d12396c77d0e591e8e3d887a28f271ec43c9472b8f621caa3e7c7e10f9d1f163f087c48f231f843c847b98fc21ee2371c80f0dc51f2640787c88f7f203c3df476f8ede1f5a3d7c76f0f5d1eb63d687d48f571f4c3d547358fa61cd236dc7fd0db51b2e40586ca9003202436547ff90021b2a3f5c7ff0d951f9640386ca8f4f201436546718fd619c2371c7e50ce114363d3850c801f1b8c00746df8dbe003a36dc6db001d1b5e36b800e866b0c740da827f066946760788055233948e60d59238a48f035401d9198a413108490451d980be47628f4c6bf23d11b4e35d86d2a48b1a7c35a5155810645528abc08322ad452e041914aa487013488950f980c243e2883c0e1220d4476072911c87b302141ec409380fe024a115c05f04550f6e04283da87bf02141ef423380be08ca117c05f045d08b602f822c8463017c118424d81060932127c083049d09460418250a1d7020c87542538106094a1d0c061074104f602e813c828701740a1414580ba0512039c05b00e5023e03f808e812301fc048414180ba050209fc05d027d06260408188830f02040c3418d810206321d1c06107450e9603083a4873f01841cf515d8d3a4572897c35b225d445601f9114a48303848d450c980be432291fc29b238d48f60ad81dea47701740e0816502791ce60e0805d02ba1ce291cc07901de06440c052378ad600b23a9c7e10ea548d60e081e6811b01fc046523380ba07040b1813ca463059c8a2522f8d3e1ac2038c05b02da01c2916c1472289)) (q (ReplayFast.packedGroup 6 0x362a9f7c1b9025d4fb621585e906c60f6a9f5d2cf09514fa69f484fb09fe29229f4cc4b0a12298a3d0c7cf0f414f9e09f8310a7cb017c116802301794f8e3f887b50ae54f8630683f0a7bf11849eec6a70cfd4f6e35085d30d614f662aa8572a7af118c2a284f325824d1a9eac1c326b14f4e2f0918f0d9d22162af9275110a17c29e8c3d308094f3e3c987baa697161c2c2804d26954f36306808927971f943c883f6a7931a9c25248618c06184c2aa88610bc14f1e27c851309bd487e00a921ea78b182c10b82a304e14f0e1978346a783011c0495283810a020c94153bf9b6a3fcc1d68ff4a77b3f847fb85df1ffd4eee3d887dca77308847fe53b7a04239ec12c903ca76b021403f8402a767021404186730bed398e1318e62a763085c2bd53af886e190a9d6c69d0d654eae32584549177183445d4eb78c1e1b42752c6270ca9392675a8ea50326387245cc50b09fe22e2717ce491d6e0c7471753a98c461eb438053a79d5a064c70a53a58d020cc43fd4e2f80fe02047178eb6a747097412b8e6ea3af395412c8fbe9d63021403f844708053a8e34091d69c93020c7518e490326065c7584e499d4601fc0418e190322392245dc0850106180430588baa5e70efc26f4f03810a02047814e8f9d1e383c0c98e90a2bf1a6c8af4f0388c613da717d2f305ba3a3c78181991c5d4e862e686b0a73f166c33f52f380fe02047a98ea1033238e27aac7e50dd6190a3b3c7cf0ecd1f7e3ef87e48f731f943dc85729d4701fc04180811c763d540cc8ea2a1df4bcc2f148bfa1de1b4245dc8bf24ea22ea48cc6010c0e24629c9d3931ed93ade03f80811c7f38fc726d3951d6e065c72651598ec61d6a7acd159102538fe71f8f58a73b1bb43fc539b8a2613829ccc085010248929cbc6eb0fc93a9e3da878f0cd615d271fcea7033238fa9cac1910326387a9c9ce7703263e4a9c8c291040a08b29c7c42d10094e3635d86010c361e3c408937ca717082c106867ea71301ec13a8700a70f07f41165385882e0d442c88396a70703c48d1538191e60f8228ec53b0a394dfe2ed824ea6fb1a44368537b81c64de60e180bca6ef1944156537581c64dce0e280bca6e310bc1d2536f8842114a9b6c28922954dae0e19350901b20343f750e7a1ce1ab29b4c46b093a0d7c33f535b80ba4d6a9b3c5550af14d960269276a6c70a9c87b53618c8a4d7e37587f6a6bb054c70751d3a3a613829adc06109590b9e07280d71c4d0b7e16f866905cd495601c9254a6b3020c14980bca6af17cc8a15355852e08aa9a9c0ed01e238429a8c28d066d468e02a91a2a62b013401652f98ace4ba6352867ea34b02a40538638a1ab02ec0548913845a005c8894911885a0e92273c42709cd0ace0d691a502590abe14582ae855b0acc05382ac921f154c2ba49098f7e1eca480c6a10b9a1aca479c46909e5237e30986d0919f118c2404885852a452a273c35b0741067e0cf84e7110a244c47986750d3e120446f84b3119d23ce4428913117b0b4c35a48618ae60e2e3d887cc833f139c1c5819f119e221448984b321a920de34f8876833f041c1bc8909023a218441b819f0c1622ae03b807b25d1067e03c80770eaa1cac0cf81d511550e2e45e92f906ca01dc03e88bd09ce0e2c1fa87950e5a041c03c93148717221448986050bfe1824488890f12120b5c9824381870200641c544e789ce233c47984c512014d3e3f286eb0c914d3606d808ea6970d541c153498d624c263398586a60b1734977491785a2161a479c4e7119e2214489807900fa245c97088f3260a182c303860d0c02242448888bd121e111c2e6855f07a6153c2c3922b08054c16442891309ce233c03e8079122e4b844799305117a4c2425988dea6570b6433d858aa6131a7c2348521258612941e783cb07414c16995807900fa01dc1b483f50f2a1cb425988df10c21484982491789ce233c342932b0f4a1cb43d189172612244248bc9170d7601e403b880110c218340d188bd03a64c8286ac8df099a1a7c41b887786321ad2273d34711e6245c241846109ce237c3d18519102e245c34988851226130441b90d510ee22ac1979166a68f118c241534587a64b0a971c5fd25c5139e48b807900fa1164231846111e6237c28c84e6a64b17ec992534388c6121a9a0c32d06454cfe231933d86f2121a99dc6a706154ce62308484a66f143c36753358fca1f3c2f353338cf2161c2c2804d06ae0e0a442c885099612fc46788df26631184241532f86f2122297dc2bd05b1221644292fb119e4cae2848860a5f7245c34486ad110a218428588bd25f623cc23186c900fa01dc03d87f10e9e1f2c137821126560f4c48792e30bce24242a8932d86f2162a995c88510c2141448092fb11e613c427b8525265303d40c352fba5f62216083807900ee221498a5321888e153a976c6a7026e0c2a442c725237a01e403d888511e601f43cd84e50cde4bb2442c885020e245c34086bb10021cac99053258c261792442c88508c611a446784b511bd22162688901020e221427992c1020e01e403b854b10c206943948753260e2444223860d1179221648b86890a1e4c944089167110a0cb445553278abe17c2992c72726414c8e1e984f0a64301e403b9314a63f1cac400531d8d4e04dc254531b814a061a98cc5630059138e28984e2a62f) (q (ReplayFast.packedGroup 6 0x201e4038e228b8707ec2e1805b00c2357c02f8ed3016a028c22a865104723b820fdc3b303f5201e0c9881c83f7016c6b291ef11fe07bc34f86b1075e0eac0fd8d63100e357247fc05b1ace1e2c02d8d6523de353c6a988ff28a5354e02e805b28aa05ca47fc05b00be3554030805d275635a42c888ff0d46171433c84aa9a9f016c1d783ab1ac6359c6ae81fb100e20bc26b8902900f016c028801f00221484998945521f6485c1c18d511ac2354c1f183ff1b0601f42098d37100e353a8f7c05b1aca5124798805b00ba3534a2a94571aa107ee02d805f1aaa02cc051828504ee35a48f78d5683f307ec0fc86e2a8af0544248882ca8ab1514a29c3af1ac5512602d8d6500ba35343c594491aa20ebc2488d630a8a236aa24c05b00ba074c0b954178f061e0489e86fd000a04a23c5c53503de02d4058806100ba134426284b911a22394256852f268e0b4c3c5941700b60b5c6d454218aaa17f42ba54178f1602d4051805f00b6505c22a94212892193ca1454518aba161aa24d44d2891201e01a8806a89f19e433984aaa89b02cc05182aaa893505c05a80a30caa1152a14d4291b7d508605a80a30f16505c22a865100be016c16994211b69505e02d927305a63782793c5d90bae3b9e2ae858a9dc713b48bf4ed180f2201a765c5530ae51e2ea2482d30f153b263518f268f170ecc3c585c380c23bf22dfc5c30ce616fa3c5d273016a028c030878b1df211540308ef90ca23b8402f82391da51e2e93983ad0f163bdc7648ecb282e3b1a765c05f046e3b52764c05f1daa160c11b8ec68f1702d4051845108aa4eac3c5805f1da2194411c8ede8f170f8c328863f07f20ffc3c5805f1d96385c02f80b3003a093412c8ec88f171e2c11c8ee68f171e2c11c8ee28f171644142841b016600741a8878b0bb6177c12782391db15126a24806124e602c41d9907b249641f2a25c3b320fd512626981ef00ba016c0bc944789a220f2a22d077075a41faa21d07b28830eb48395217803e004490b5419a83e5062a1fc009072d50f6030805f1fea506c328907ea4e749cc03083af00b637746be805b00c2377483f805f1fea08dc7e5943b8b06505aa18c58304394a5605192949ebb13c48bf4eb583323ad2728c1871c87390c7ae81971ca1390e0cc81911c854e0e34486cea5a30f4c2f8527387760ebc0f7806100b6134426284d30a8612e447288d1107a366c0b59330a16f0d441e0505b83664e0a6c1c0b125a134f669d8d511a6e064c6a74d3b9a7634f40cb8d829a7706640c88d3a9d6b022c939810c9c0735f46ee4dbd8c164ec26cfc05d00b63ad2471c8e30b9650f26bec3b1076e41c20f8c1f102f107be0f783bb1af907be6be806100ba016c6cf831903de0ebc6bc4d9f80b650ec6f141ef9afa02c4051805b03de36f441785431b3d36f605880a303de016c0a88d9f9b3e36f47014fb185520d2278dc4911e353d3644f82a911c53cee030805f00b636e478bcfb104763fa2787c69f1e4d3c36030805f00b60ebc1dd8db89afb3cec18c8d7c9c073c5c7988f271c0535f66be8f0d1e1d3c5e4178f311e4e3c5a787c82f1e9a3c5a786c0b1014607bc79d805f00ba416c0a9815902b63a4478782d5046e3c3282dc0b300be017402d905b02a2055c6b78d7b1a9a0b546b682351afe4a7c6b8505b8166017c02e805b1b2236746b5814d1aa20b546c782351b424a7c6c9500d9aa605346b64f4f9ae205346ab4f4d9b7a3c9c798cf310982134c46d4f31905e12e44164f2780c2017423084aa9e2f13144144e03899a134c4654dbd816a02c434f85309afb36f402e8e031e9a35f402e805f1e4e02cc11c8f4f253e3cc2701c0611b7a12448588d7d00be018480680b3047242dc94f905a9afb018402e805b1afa12447014dbd80ba01842568f3b016602c446d8dbd1e2e227ca1f882d062e0cfca18886ea87f02c4051805b028e076c0f78d9e9e2f017403084ad11d2236c79d80b30162227ca1f8f17105a0c5c19f886f065e3d1278bc0b1014601740a381db03de3c5aa1fc05d00c212b4a1f8f3a9b7b017403084ad11d202cc058805f00b636f47938153105a0c5c44f833f10de0cbc802543f82a60c644164f3ba876017403084ad00be41f479d8ffb09221ad434e86a1287b2374110886ea87702d405892450a6150dea1b805d00b650e60a88d729d6b3ad4a1c8d5900ba016c0a48d72a873017475a943780b63652a1ac01b0022048275aceb5029e055474b4eb59d6a052c789543384461c4c097543180ba016c6be82dd1bdd42fe05880a303dd404e80990b70b2242faa17c32f0fae50b61a2942b8ef62062a14c2351bad509e0a781551d394ac605980a3256150960348d94a847018402e805b1e6e37740a78f96a84308d46e5541980be016c6da94191fc9507e11c82371f7950762ae85c0a837018402d8ddd047240daa0cc23b1f5d505e008801d04394eae05a80a32755505600b822aa827016c88980730026078c05e541194a612ec534540f80824512a06c019003e0094015940ba19e1212a04d1370741501e21783a0a80b16ac9c35203852e480aa01c0a9014e18f2a00c35507b14ffe077819703054ff613d80c50df94fee8be822a8f170f0c31087ad0f154fe626e8184a7ef06cc078812ea7eb0d8c33f53f382ba04fa9f8c27d0445362e26c817f0316) (ReplayFast.packedGroup 6 0x18402e882d095a143c2a281f08133053424883ab01da041c030805d00b605cc41684ad0a1e07c429080b51b3206b4094870f0e2e1c4437987850e66026405140b59ca2360c05a41f1905e07bca2340b580b634ec40e40a3905a0eac08380b50166017c02d9253267236dc41484cb107a028c41a85911ac237fa051c0b50146016c2c785cb072e114c000835107c635e46fb83fb1a8d026602e8061095a0eac058805f00b6007c0088099072620d476486a3105212ac26284cb0cf2077c41e85c10322172427583871b0d014633a867d0621007600e816b020e367c0a39070803b353c02d8d4903e205ac02d805d1cbe35cc0768d491ca235140198de307c60fe46ef841306a200743878f090366506c6c2401d80be016c6da80b300a200743c386db07864dfc6e24f099cbe016c0b5805d1ae6352407684910251378e72f8d4902d6041c05a80a300ba016c00f801108a20e0c9988f090a8a05dc6f1848d10593c2602d805d1cbe35cc6a4816b020e05c4a2b8d949cbf35241d8806100be004400e8e5f28863fe4844823728623f3272fcd49075a02cc051806100be397ca228ff3047247cc81a4e5f9cbe3a6ca1d94189cbf017c7fe8239289a40f26c4c1bb092604a26a4cd4902d601740308e5f1e6e052c6c4805b020e21040bb90bf0a8a4d6c852907c9d130fe487d93470705394600891ba9b1301846c48e51289a3e42728cd891a92018402f82391f153626728854f1b12397e6a482d1289a3a226c4ce511a9205ac0aa810700c2017402d907b02e236244174e518162018402e801b1ca206b40d581871e11394694a80b50146394422883e31a9205ac0aa803100c2017c02e8f3b1e4a397c0768199239235e279dc0b50146394422a8d49287a08e411b806105a251347e14e89a8aa018479d4e5181460044935808d1a9205ac06480310e621bcc03080b501463944744808b07c6114ca1e944d05a2515479dcf3b24e708dc7e14e8980c202cc02f8e5f047239cc94f8e889ca302c4030801b1ca149ae29a8d4902d6055406480b100c2006c0ef92951ca14296247882c9a9305aca1a8d489b1314fc9394d79833235e236dc07b03ee1b6a6bcc0c30115352602d806100ba35e40a6805b00c202c400d90a51b12016c030805d1af203b4094870f0e0e00440518d4901da00cc93548d180c201749a388c7095a143c29081ef1197232c26888d0a86b05ac02d806100ba35e4058801b029a12cca1a8deb1b12016c030805d1af203b402f8db9258a1c3c38380a3002250dc6a4c08d1a9150de0198197021950d605980b10679508e384871ca83702c400d8186a14b016c030805d1af202c400d81b31b13061c6c450718162028c0f34f4d833249e2786c67509053ad601980c31d693bf62c28efb8cf2121a770c3791aa93a6e3288e9a9da701dc13b80c50e053586325863a9abf111c79344af8d4612ba6aac55d0b09354e70b88ff8472386a373c2391dc910fe373843e91bb091c86548078c32164a0fdc1f11bba0ee483841f187660eac6ed416b83f6354c0f88d4f100e237447f850f26b6016c1d7848d0a8e3cc446d816b1ac123fe030805b0a1e4d6c02e8e011af214ec247854711b5237603083b311fe0eec11c905883e323741d981f091bb2374030805f1aaa0b4c7694d559aa623740308d5505a63b826aac23903e123760f88d5300c2017c1d9941b1fe907c66a981fb0a1e4d6c030805b1aaa372c6ee848d075637946ed81f11e9a017c02d8db500c2377400f8011088e192c1c288dd1bcd07c602e805b03e23cc26aac2d31aa607ec287935b00c2017c02e805b1aae357c6ac8d4d1aaa124c1d58d671aba3bec7a6805b00be35540308d5f003e0044223864b070a35a446ec5c711b93bee05a80a308aa3cc446d863f09a2239418b88e29aa702cc02d8d53100e3bec94f8d669df7354c1d988070166018494f8efc900f018477d83b3100d3bee030805b28a6357a6a9c1fb1aa60b4c6a74d618a7a36726a9c0b300c2354c169929f289523762c888dc9aa70b4c28780b50166028c02d8de50ca2115488885489a9f0184a1b884187660eec83d483980b60ecc1d78e088f170ee485241fb9df60ecc0fd8efb00c21e2c47f83bb1ac241ea3c5c78b03f63bec6a98545016a02cc030805d00b60ee46a7944b20e205e4a11943528b2111c1bc88391e1a20b425f883d0d6a1a7431d8835108218648405459816a028ca1e8452a8ab0a7c11c8f3aa89309148654d5380c2354a77dc1fb1df60b4ca1b480d901a4752a1bc06100b64eae6ee83af1bc13bee0fd878b1df6018402f805d00b615146a78ddd1b6a35cc6ca8179286e515c9228841107a1a248ea84cb0fde20a486b8ec90d9e164441a525380c2016c8f7ce05075637f2859c3ab1ba13c3e0a881ad03c13c367648f0f0b9d3bee02d8de30162028c92985489d3702cc05182b09acb17b41274d61846e0b547ee4d5385a641f26a7c2d303f51e2e3c581ef1206353c26588ca9a9f1e2c0f7890303f6135c08e882e91ff018402f8f0d2015170e1dd90b283f707ec030805b1abe170c403c3bb1df1170e02d806103f6357c77d805d1d3600442e1854502e6054c1dc8ef511fe20b42598829268e360c8dd80611d56201c75d48ff80b601846af805d1d36054c2a281731d76007c00893310a420e0c6c183ff1d56)))) (q (q (ReplayFast.packedGroup 6 0x140c2828a30970f532c5c3850b1435532e281850514255326608850b14d13066a648c190a1629caa64c5030a0a28eaa63c463009a012424354c5865e43daa61c2a321ed463e30d948d231e4df2a60cc4f09fa2fda621cc4309f213fc5204c439886141451f46e98dd21ab2a5fc60f053e1962873c5fd21ce4f62a5ec60b0f1d116e22d8c82a977142427d850114b952e627d8507181d52de3d88774a96b01341c354b38c361a4436754b1842e43a2a57c4c715e1476600b91d8a95b14044f854ab8f7e1fbaa54c5530d1643a2a53c5570c364e8a98cc58d0b0e0df498c51eda3da196aa52d42d289947c68f8865aa9471a9418654a18ef647829d0c69f27414f2623493c8a93f111c2a5549d8b961acaa4dc4470ca552660ea91e0a79f0fd49e78578a92f1a2c3565483a9060f6aa4ac04501254fd61b093f4a9271f943e7948ca9231734329548f896a131c6435483817602a4a41548d8aae186c2f0548b81120fd2a44c6530caa521e145948581ce0aaa60ec60b0c1a3072a41c2ab28e1520604488010f260fd2a3fc3830b1528be517947f1452140c520547f8a0a142c5f54a2f8a0e14042848a2ea8fb292c2858bf4a8f72e042858a14a8f307648a05477865e4502a3ac5ff0bfa3082a39c55d0b8e161aa38c41f08561962a37c41f07b551b635185baa8d70d6c21383daa27744ec40c546995960cbc6275467896a2942645c4b51915519635e85550bfa518e8988574a8c30a6c32c4dc59b8a12b2a2fc41f08a9517605483e0937f07640ea89bea8b71a4c28c8808a8b30f8420f8406a497492c50e54578f9a1ec49ec5455a5821522a29cf270b191da63b48324a89b1a5419786d0a88f1a8c25254378d7a155c34587e7286d43c687892e0a88b0f84a21c36306aa161299ad335102550f633c86730949063e0e3818ea877039422a52738d7649ca31cc42b0c7150de3f886aca7fb17242ae93fc834f07640d34d558b923552a1ac7cb28371f6c32154198d2218643675413846a1652633cc6718dd4ff634e85ba98cf18646334c698c26186c63453c788ba4f1a9fcc46d0cfd4fce28c8c88a7e333542898cc0a7c71e5c3564d4f9a9e05e29e6c61118d94e8e1ca8592a6ff1f0c3e685e6a6f70cb45b65367873e17129adc7cf102a1b4299ac7f323a94b1e30c937ca52b06fc05e52738f1e1fc48ea42b380aa0aca935c6030d95494e34490e8a497075c4bd51978d06465a91ec2950ca9485e0ec8be2a40712ec4c951f3837e07b28edc3310fc2475e8ee86d0a39317ec2fe8c60a32f1af42fe85552669455628593cca27f06c48ed5125836a465a3a3c1b50e8d43ae06180b2900f1a4440350bf81ba504a852d3a323ad41f603b93fca0e3032491e451d881e14723fec1bb0ff93e2e07181ec91b701fc46d4f4d81de50da769c0571da51b6e02b86da8f170ecc3c54f3b836e4fe26c1c28d26f5138e27c84e28a3f06f428f47ff85021ffa3fdc6810ff5081e1038d82907b072c41e4f3783963b8a6bcc0331af13cc60e093f29e4b17f49b34f17839a480a157c0df055d3c2619787d69d93071492547ed80aa1fb274dc293229513ae0e584ea9cbf0a448754e518fe61ab26fbc5c90d61378e0fe822a9bbf438c1364dc5a7921ce26cfc74f04d9364610b860b121d362e14582309b0f085c305823f121e36163da873e9b070ba41174d7b83fa08ba6b0c67d0619353e0a1927d02f5352606d80909a8f07dc9f84a2d89f628b26a2d085211e177c8104a2d8a12141c5164d3b9262132c49f49958d2e1a343498cea9207265427f893091eb1a9c35283a28fab1a942ae85ba8b87170c3ea8e088b870ecc2e148e98d4e127c18648e58c0615ec471d3bb0c89236e02d80d522492366389812c8077035401d48d383fe0872468c06913c5232e23184f2918f072c99441a189fe068244fc569005922661a990f8911b168ca034881840a4552437c583009a0872432cf17047249ca42cc0dd00e520f621484ed0a5d20e618c86b2906b15ac1e885f08c6f03cc17592c68c6b18d405d8636905f186436888130eba1edc170866d0b2920b6145822c9053011c046481d896e12f42618c58872701048cc41f180e645140548019073d07be304857280bb1a2c2a993e30d5900466a480110766017402d805f1ade0ebc1d58d7b1aee35fc74d8d71287608d46b6416b846a35ba05ac1290e1e1c1c08740b380663d32058c2351b21028e0d680cf2345026616d91ca803f44fc1cb401d88e619fa008c01107663522008cd4902d6041c2488011016a236c268801d03de3cc2008cd4907560ebc02d80991bf2017c6dd883902d60534248801d020e02cc05180b10a9e00444168317113e238c31f82a92222374a008c05f00b636ec059801f00224cc490b83871b62173488882351ba502c602d80b100c2017447284ad0a42219447a8d8b1119028e6a483ab075e016c04c8df900be36ec41c816b029a1244083805d0996234405193311052485c46981731b6247540e988990ff21dec11a8348814702c402d88d910b2362c440409982d605346a48491003a041c02f805d0132074c05181f10a8a4d6c44f831911ca132c46384830cea19f41c98347064e0c44437832f11d10e4e3ba87f323aa23a20f8c0b511b613440f7c31911c902d6030805d095a4cc428781ef1196131426589028147) (ReplayFast.packedGroup 6 0x10b41d0563796fe0ca45875635895a542ab19c0bb067958c61968346ac5f0edc121562d8abe4c9c2fb81ff2c1158ae15e93dcac530f3c200562787ae4c9a187c30f060d58966e99051075a4162b11d2a9280e195a22dd58d08b63132afec6a52c0a19faaf1d5e32bf95886b03867eac3f0ca45bc561d8c1a09c2b0dc6852c1d44960779124a83f094cb0493269b53507c6d44fa389a23e8ab0cc2a304cd585e5d1832d16855856186961381fe19fab08c0a7014a0cf2b07c32d27195836678824716fd582e35393f8ac1317dc315824cac0f0afc160802cac0b0b0cb0251bb808e46eaafbc1cf02f150de3409436a83f57dca0f5605858a00b2b01c42308a158068258df10472401aaffc299045957f65918331156d547628a8c82aa1b5474a8684d318b157ee559861b156157e65bb861b16e157de11d82351b6957d66f2903d04723ff2af9c6a708da0b1433f55f18da257c436755eb8a1e4cd2a8cd5eb09965462af8d44d065a2a5c2898a948dab1b549be8cbb0a2633428bcc6a722f157be33e830895270cb41978a92a217442c56a5515aa2a57b65d184c5179554562659514abd731e42628cd8abd30cb418f5569865225c24d3d569136a14644d3553f898a54faaf3c9bd0a2226caa0fcfe5283e372aaf2cb1306622a9aaf1c32f065a2a82af0cad7168a432c5d255df977e144c5e555dd8eba204aaedcb170a322c52aecc0f701f219faacac6892b29575e0e1833cabab0c5c184514f8442453aae9cb0d06522df2ae8c2a9285d573e07e84aa8e8f07dc3a355cd865a4b1aae5c22119a1572627e945a9a4b34949a7530f886e4c3aae3c68b19414e0e3028ea2a66b4cd49c155c5899a26f2adad5b5099a12cc4d955b5988213044d154c1a98213342598976a9832e542608974a97352e4a6055b18c26115aad7c4bf176956b6ada95b0a5b356bc26695ac8793100c96c83c90e75570ea6b8488ab830cbc3fd55bf8996135c4ce49938996135c4c955bd899612fc61d55bb897e2e52adcc36d226156de22e84fb2a8556d626684b3135956ce35185bcab6330ec260899cab5f30fc26089a0ab5b12cc4d855ab89564a6425255a98d121a3c58655a78d22327aad2c3530745568e2aa85e09b5336a47d782391f7956861df8c00ab3f1a942de559d8d761af4639559b865e0d129d1c6112745506e3da941aab2f1a541979596aa87550c3f55599aaca09c2acbc613054e53e2acac6930d2a2b8aac9d42b0da144ee197913b289956460548532ab1f0db46de558d88ba117c61f558b8892110405e5589897630daac3c6a30cfe227e2b3889eab0b12d46475583a9ca00b2ac0c4c3139155fe3479576aafb0dcc243557b809a0e14abcc02b043955de2aa85fd296155d6026925eaadf1d3c3b955678c1655ba374c2a70dd15496a9287b2a8af515cab35573899e12d44d352eb8f7a1d1486143f1a5d60fc28fed1fd0f6552961978613294955c604f87ab0a35474e349845f0a32474c8b3556f8d064d8aab6c36d17ed52763508315293955ae1b2840499bf180466f55698a2614544d2535ba6b6559e2aa85e2a2631af489893d8aacb1d5c3de4ddf854e377aaaad5550c9148369068648aac70a9c8669555068955869dd8648aabf155c34c86112abb08842ca47a18f421782aadc02b08e530763008c1caab34ab41d354658d0651929fdc29927f5555e0548530aaab1bac3bb555381721142aa8c2a32185553e23590f4aa9b03fc0a0535fa6be1922a50c1db29421b2a1eec42907b9552e1528644aa9311ac33f55478c2653da97ac3bd25e9551615387deaa871e6c2705541896613344d3553f8972134c4c955258f365492a9ec613289954ee1538644aa731efc3ec5537854650baa9ac1fd0b8154ce3c788110d9d54c635d86bd19e154be21483daaa5b07fca80552b8aba1622a94c50f09bd549e306860117e1549622e90deaa47005c0158382aa43126433f52e98aba4ba2661c6bd19854e6e22e939aaa3f18043068c14aa3b1334a86551ba2861292a8cc4d118b5545e1528268905f1a54417510b898a2bd239cc739221554562688b98aa270a8c1a2551189962b32a86c9c7098a2682a85d50d098a1344a85550daa22132ca865511986a12fc62c550f873e16faa86c4b31919542e25c8c3eaa131a24347868b1605541e2ab86110bc53e8e26b84bf134d14ee29d909f0a863e8a29dc53d0a763e82a82c563041d47ee05d91faaa0710ec8665459a8b21012a80c289049d04360869191a322077aa7fc35507b530b6300860d185930a63008c28a35701548d54cbf8c0e180465f54ed8c0253b2a7ec6010c1a30aa35bc5c90d6d53ee33a86b0a9f350b436854f7a6c24752a7ac5c10b7a10bc1cf54f38a321b3a661c6bb0d7e330aa78c78f0ee60d22a77c3630b0953b63038cec9853181c3068c28a9d714142818a3499bf181c3058cdea9d3182c53a54e795da2efc1978cc8a9cb1a942b4867ea9c714642898c8ca9c3538465784ff14e1538627c850514c9536e33c867529b5537e1978808a9bb286427c8a1aa9b7089c2e254d986ca121aa6bc36521cd53562318481268e0d54a69c04b070953465e585051449533e2ae85c70b095336344868b184d532e351867ea2e31cac8b845418a8228e42818a708a83142c2828c168a6f0cbc2a08537068e50ac3eb54c9a992)) (q (ReplayFast.packedGroup 6 0x5d661bc8480ac17582c01656bb88625aeaab0d5610af55d5e198868f28524e748ea5755886210a496b56d788d25922a14c2212dad3ece7d994291b653ece7d98239046e3f1a7d9cfb304763fbab96cfb3047236ca8c8c4632e153c1e3068d78822311d40cc8535006604440e981070a6a4644061803303320434998854f268e1524b9684230a66073c0e88f06821b03b40d6810c8223030c0d7811103bd46460cc80c31e9a06ac8c85753808a4d328fec4fb08ba15541b781ef077e47f2ba8d3312e9f012c240574586620adc18f52f388be4bcab3cc6130bc53d5e2b296789c7b5d147ab8e3cae9b03d407c84f2ae9718643488456ae93111c20057478c4e4b5aba2c1991c7938e60cc81911c7157be33a95eea6ab2f6c58e833115610bfe0fe82ff26a95d0e24895a2a17b06bc0688702a15f0a5412750118d320884b674f5f88420e927add0cb0652473a75dd42b27853abe2a380e50a913aae34285090f1d393e80890af0b2242f2720ce41032e06447274e419c8206647ad4ea19d42388a725ce4b1c2d3aa675481931d713a8675d81931d55392e75081931d5d38f672581911c793d5e0cb8f568167030c7618f5f035602caa1cc15b28715d060ad81511ae15cfe0ad81511ad90bd6118822d05ea45f2797cd7107663cbab9ec02507095cee0788128ae734e2c12641118e661c24088573788525002b9ad331039e120c233813e840b08142d2822cae67146c075973189b245fab97c35907095cb62a484eb09055cae2cf867eae530b740965727814a02e4229572581fe0512a7fc41f29fd5c8e1de84f0a40f00549035721856e0c82b8fc1cb030d5a8e0e781429d2b3a54b518d56ae3b263c60081251589481e0148384824f06b49038126ae3746042a7571981c201cab8bca6b1276076c50f5101839e4402934c0d124d15c562ae85c90b0d5c4e1028291045501ae079806b02795c46b76823101fe02dc09e570f884e0d6c1d3542da58e0aa4a1656ffadfe2f344c281d7144d5bfeb7f8a7303aa2722b7fc1db03b225022c4d6ff09ee13cc2c483552a5d5c3620e8624ae170f4c27b570982c25c1e0798140ae0b0a641185703862a5a4e35086b2ac7f0c4c15e96932c7d5c06345861b0d9d5bfe33c84f309ee0d8ca9756fd88520f623d4c51b03061c6c3d456fba8e218a42f856f98c5217cab7bc327043e0c22b7ac7c510295bce1eb84f0a9ef1a042859272a86b184ca7b45e1a86a1782a8dc73b2a355bc60269656ac7f0c4cb1f56ef8b2241fa7acc6951eb21f5ab76d17d045d5bae2d5852caab3081c1d3955900560bd411756e98376123cb25521381c2016c0e89212adcf03742a756e581de06ac0c1420d84a2093410685f0a0e314f40d89070adc703ec79b525b8376496ab70cd790de21fb274ac155029e3a52b6fc55f0be55b76a159630adb70ef42f856d98bda0f6a8f4c17f23d15b5e15b82e0adab1d8c18f56d3829605246d056d19b6a16446ee56cf856e0ca417056cd9df6162aa7bc2a50c0e53dab65c5b72bfd568e0a496caa97717f4ad14c43a976310a9ecc5fd27b1236e0e888daacf71aecb3d567d8d7659f2798c0f31e61434e35090d2a2d705348b5517b8d0245ea8d0c05523411b6603c86d8a82f0154a0b4df78d3a37dab65c1ad2c955b2603c905aa97b1a0ca5e4ea78d063a9ab63c4fd0f4d5b163b78624a6bf4d7c35656c38866558ab60c7f92d7f1deca8956bd80960e0a981d3030d595aee1479374a3e347c432956b9ab7a148426584d118a95ade28987d6ad6b17cc72f85c4ad6701fc0428404ad6304e4a2756af827212acb1c84a8ad5b04e4186560bac0a582a178c2f10cfd5aae1948344a8db04dc98e867d267518b61ce862d28d95aa633a867702095a9e2b083770b095a9665584b318f15a56b4a8ba2ad4705540a48d709063134426b8830ad4319ec339830a91cf239c260883eab4f1a24ad345b58b6a19fab4fc50f0a91250e1968942ad3b575c0b8569b8d4a1702885d51122155a66231846722fd5a5e0df917eaa3b538ca8e8caeac6f58dc5f3564d9fe208dc6ec55c78ac65932aa4c6a72a9126564ca95c6ad2b12cc5d9569383fa45e2b48c2bd25f15a3e17b867ead1b18acb368658ad17091c13455bb899656eab44c52111e55a1e8898172ad0b0efc8c75683872a32aab40c60d0a0e530ab3fc257068959f636086bd16f159ee35f86c116b550361bb940c965f18343008b2eacf3189c2f956778cd2459a5c6c60d0c022e3283cc6a327f13ed612296409cc7405c7318fb4a0eb419483a86cd20f159d685290191cca098c7db5657810a595ab39c32d064159c605080ad055556ce2df95b3225d59be1448250a7bb11a49ee550fab66543ab2ec0bb2cb959b6144828f0be559ae2af94730c4e4db42f9566985120932b33c247063d59961108bbaaaa70294aa95663809a1612752c5c71d4959861518242acbf584493f565d81520aaab2dc1ff04a5568664195a1194959661b08472acaf0d54016565589a2132c59d56538a1e2032b28c3df0ac20d542c5564f87ce3b42b26c017005651fab25c0ed025159261b083d8ac8f0c3418481cd027d591633c858aaa231344a885643ac56553eb05954eab230294ac856418c1e17ca26dc7630fce136c19055a7932a569ab1fc13722f24cecb1ec297045958ee14d863cac73) (q (ReplayFast.packedGroup 6 0x387c0fb82dd04461c4c9fb461d9c5a029c208841b083a105c7138e231c523894bbc91432662148488d915d2a321874b5c8cd5098a31c2c08c5a51c555f2e07e9612ae53102c206840f1c4a388c714849d2e1d43febe590fea5a7122c70781ad227b460471080e1222646a446c8e151c4608d4a868e1b1c561e0c969913d2e52387a46cc03f1c2a08d470d97d11c1e387406f807302de384c0d681471c5607cc0208e21003222347168285076a389c96992a921f2387c2c7848b05ba2364111580fa5920ed4710580d8b5643541d0580b8142444ac04c05b01be02f2c03c1871c21601603d827f0df9600e17998018472385abffd2ad21f15ff61ad90f8aff708dc70e82f31c2d4c5686e9314aff338741798e0eafef073c09f57f5814e02a431d420584e609d413b827b1c32385c1028e2cafe702a488957e188325f8471457f18d9a1472bf7cd372fdb0374039816f1c395fae1798e1ca3b34764889576788525d9abf4d7132fcf0bb470e57e5846a08e470a8d372fc70ebc9208e26a9ff0fe4a7f57e1882610347128e27010a484abefc3f91c415f762769142afb708ec70a57d982ce5f5e1d98d36afab5f54709923b01f638440da97d2afab06bcbe9c3391c3d498e9318e12afa3037cbe6d7c500e55f2e00c9104af8b059c70e550d8b220d3420d8396a73f16849cf537baa1a392626584d709a2265a36ac6d10d121b5271ece3d1c914d569bd8bd496e74d545b9832916055f0e57f8bd706522dba54cca99155e0cc458d4a99865e0cb454c57b5a6aa0cbcbe2449d892e12748be5569928655a44c2494392862562789cd9502a63c4ab1bd5e32c6d5cde556833116313a460a9815902b63a4271ad73704ba095c71a57379c62096478f572d894619fab43d60526754ece09d912b8d4e12a2863c1ad092204b27e2c01907413e0e7e78ffd046e37927c0c1e30a91250e4a189449d7b0cb41978a96816702cc3584e9385160aaa747c2d11f652af611683108dbb038486340b3af961b7421180110ce61a7434f93b322565f24be1844d088e151497286b9039e072c29280b30bee5cdc1ec8019269a0b4cb438e8f1a824664749878b1acd02ce36e912b0ce65f2422682ab0dba19ccbe4912b088e3e0c350869d21924ecc00892e5039607440e785452f861a7cbe586550bda5f34bda80b304224bbc55e8e8f9d1e3ae626084cd14793a3e49884b312652af61c08d411c7e2af47498e8f1c96124416e894a9d270eac7204abd87022af40ab814d1e312af67478e4b02a2124416e8ebd1c263ae41f48abc81674ecc36e8011225619ccbe492e52f9a151422386b9039e1a74be197cb01660b4497783811f0205440ab8e9281674ecc36e8011225619ccbe492e503965f342a284471f065ed432a85ed0d421a7486486b9089a14d4be197cb05a24bbc1c0807301653e0e9a68017049902ce7c0972d01653e067c083ab1f0502ce7e28fc11ca60fa405957cf95ae2d141948ba496a32d44572832917695f3616986b8af971ac433a97bd0d715f26b3697c78c561952895c69f0cea108c89585312aa6072cb8546dd8022196c32991ed0c521ac434f93b326ea153c36e8530833b06749e257c5865a2a6abe1c911093a1ac2be0d34b07015efe00b802b070d5ef6169848297df14242858beeaf770cb4bb748ef88c2532a42bc4d911de13f442b57b98d0243da734c77b23bd38ee10888a586264bea44bc2a71eb521fe42a88af114a225c43f8889848e021403f8083010202247348e3b077e05fc44448ef8a0a13fc45c8eb111dd5ace1bc96b2a74f008400981209ea3091c44847a1823a4cc226fc3bf0bfe1e8426f4ead84ba096476145bb8cee19ec2dd4ea18c0e4d8a1fbc08907ed3a7e9d38e9e9c8b39147a881971d59391e28286c103b253c2721c1971c8d35067218ea09a7f3504bdc8d3f04ae350abdcc25904ba369abdbc07f010659d2bdac3190d715ece050801322255ec604280830bed370e0c981de9b4b021404084f49a8335046d282631b855ebe05680ab06795eb627392a908055dae2ae976a9df70de477d932caf571af42ff850b0f1d5ea6bd48a070a022802bd4c5050a122ceabd3c02908de5e9627b971f09e15e8e5118a27258e287abd0cb990a0a2852bcfca4b0a0229c2bcec5050a02290abcdd79b09fe13ec500579b940a142459c4b53af362d4c2828a04af3713fc27c8a06af33299c2828cb0a9bb537428284ff176d0f2e1e5852309e15e5e281850b140d5e56041808524e9564e19695932c611f7e34087deaf2714143c7579186de4f62bc7c6030c895e3630582712aca15e292bc42b24ad1f1e2879322825703b409546ed8dda1f1a8c6d18d0ae55e2e3798d78af1306c4875578787fe4b6abc2c6f301155e0e0dc964aaf03078c2948548a26317f489853038d1e4c0abbfcc63098a3332b5dc4cb09a23142af3d6bb0ca5269e4d395e713915df63528310aef71a5435d8331117d5de62b285f2aabb1a64aae5777ae0a362c32a5775862a2402bb9ce510ec95dc6194976f8d8243daae7d5cf2b555db621b934eaed75c4c2e25769842e5082bb3c36109d20f82bb2d5d900595d8e184830d039a58549ef813eaec3118c241975f89ee231c2784fdd8cfe17148be975e9b6336c41d98fdca4c3005c930575f852e0be4115575d8086024abadc4370c91) (ReplayFast.packedGroup 6 0x38a4713921501c2386c3a4c2391a6d147e20c8e230b5a501a0f0c01b0042003405f80cd017a1094713413381f638449c08e17003600840068e2d026602fc06680bd1c4e1084211841f1c4638a471284dd091a078228ec5db049e38620f0d3850f06147a099ce2d01f638440da93811c2e015c03c849d03c21cd404f86fd0f561e043a4848b02661474711950d1c42503cbeb451d891603ec70881b50052127c71486cd0a3a4aa4713474981f6384403c849d036a4e0470b80570e6a1c043d686e50052452471487490b220e8c71147498d9a4e0470b849d004e0034b8685db049e38646a382db0e92050a8a4c73500524a747118e1d22925f64b515149a702385c2c8805701f6384403c849d036a1c0437282db1a8e088c70c81f32fca38549b68e1a8e6b03f407d841d0836105c7148e231c4a4524b8741e19c5a4e0470b805701f600a400698150d461a940a1874903c2104420d8e2721f2388a0f0c5db0b1e38b470881b500f21274380809f0f5a1c7c39a86250d9a38a4baa8147036a03ac00d8021001a02f4299853109b214d40f281851c260cb40f0474981f638440da93811c2e015c03c849d01d600a4013824f1c3207dc18e8749049238742ef81671c4a34dcc08809f0e3e08e40c28e1b09b259741f058159c5a03ec70881b52702385c02b807901fe03f424e80eb00520054013867f0aca15741278e1903ee0c743a482490bbe3894c08809f0e3e061410e84d91c2a1cec10b8e290d9a2dbac08c0fd01f600a420e8411083638a47138e23229243e23a4c079093a03ac3a491b50e3e1bec0c2841b082e136471191431c494e06bf59380afab16c42dc867ea703009c115449da70209cc013822b27025f54716828709395f569c08273004e604411645b58b5e16d29c0ce170506387c13e8e19004e455a2f4c42b0bd24e02bd9c1bd2faa0bbc70f57338056005c1d080a90776444c69b54db8586536ca72568f9c360a6471585a5270e5f6a931c3b11c4544f670f81b91c1e06bc931505b858a03fcb4748d9891e054402b807d0362103c2a180cd001a09dc381905b23461ebcb998e108a37122c26c851a855f039c039800d00b65ecc8e38e2d22260abc70b913d11b2388a89ed7ed1c26051cbf78e2903625f44707849322790abe32882aea38f0a3c8e3580f846a490470a57fbafca386abfcd29f1c550e36307838d26ee16fabf7d181230e388c1d58e20a30f461c00c91052f8b0d4c7109729876a389a8c3d639230e556670b92d38b5638aa8c3c42d073e127c7078497091658e42c7805b001a556471392d3019a38ac2ce85a31c5a0a14b6480071c22387c46c8081222657f48c352d3aab2389c20892d2aab310b41cf849f0c464b4e0688e2c90df1b946a34623afda4b4c709400d8c4634dc0068e27014a603a311c00d0776389a068c88d1c55033606680d110dd0036715800d1c2e556469b92411c2a02dc11a8622aab3003470b8e2b016e08e431154319aca38929a9c0cf019621bebf78e12893b5f9c70f401f8b5608b2006c0a5016e007c707849d001a21bc115801712275f148cc486f803e5fe224ec01f1c1e029405b814710de34dc8cc80172fd608aa00fc49d003e34dc437800c893b029405b822b002e12740a3919910de34da24ec0b70456005c05291130019007e24e80a51c5616942d58e2d1c464d7420d80a52592388416d97ed1c2602dc1d48e27003e387cc0a80cf0c474a7c70d449d814a02dc48942b1883638b2006c1a9016e34dc715800d270e08b49c882311c2a556470c82db04765fec716807b0502386c7078e1d05da4a7c24e8e271c265ca406681bf26a64682006ce2b1a6e014c0d480a5016e163c2d285ab1c5a388c20d800d1c1e07340e381cf0382387c7088e291c260a1c366807901921c043d686230c7e0a94158400d9c56169471685ab1c46106c69b9817001a38a40e881c52861605e69b80a5016e08ac0fe8e1504760aac70d5431893a384a006ce23092638b42c781a905b604b438b8785072e019c004800d23420a1c14094311c3d556670a823b1c56605c70d47838f561e0a9aec14700e521be9ae815b0382384a158c2b11c3512767158d37016e127416d8de3046238542d5823b1c46386c1d8929f1c4d12767158d370192387c05c80b710de385411d8e1b1c3a605c7168287302a388c2d5822d2722556470c848b093a01ec714841d0565605e052928eb02b06a4143841b3026124c71481cb1c224d4c03c91a0b027505c159807b2fd3002470c83970b1e4e42437ce2b1a6e02dc0fe94051c460eb44378e20afbf0b6c11556b99c4e039c11d8e1aa86710bc1d35431afd238629fbc1fd2861484e02f82fd0cfe437407f90cf08e5007e14b80e12fda384c0d697b32302444c9098e21002e38a41a6822d0926163c00f812ca54b037495253898b1e4fdc71382911c3201ec1458e1b053238b402a82730176029c9c498050df21eb43c0872f2866188c312863f0bbe38ac71285ab1c460e5c1a697df08a550ce05d80b70d9a38a429885350a8a384c1a1815103c14fde1488e1900f60a2c70d82991c5a015413980bb016e034c20886410e061bec3b7871b0c42188c2ef86cd1c4a38a429984d909da38449a9800b863a0612003c1b900aa0b7400286fd237e1cdc0058222800b00140039432a23709cc145828d1c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x7860fc8e1b071a388c0f08e2d0b220f1c0058e0f0376124c24e80eb0f0200148df433f83f2386c1c68e2303c238b42c883c7001a0b6c19f43c7871a388c0058e0f01d60a241468e191c3e0b741e3925a83c307e470d800b1c1e06ec1c68e2309261274075800d051e078411191bf05b61c82111c02700f601f4a188e1883f30e34bf28e22829f0a546b2406580ca07e4716861d1c2e002c70781b300f20e34711849d01d6006c010800d051e078411180bd3012038c0738d371c26389c0a7840d23420b6c28e422383f238b41c68e23084a06161d78e2680cb386c0058e0f0c3a385c0c282dd1c3e0b6c0328746830b386c032861d1c2e0e3471181851c3e088cbf087488447386c9a9876c830b01949a9861d1c2e002c707838d1c4606142488802830b0e34711801b00420034204840d017a389c070874880cb4d4c0fc8e2d0c3a385c005817d2d52383c0d9838d1c4603ac00680bb05360a5470f8e1905ba0c74032876d030a106426c8e290a6611b425541f98c3a385c0058e0f071a388c0fc84951c364d4c22582231a6e0b7439a8e1e892b07e41c68e230c3a385c2c8800b1c1e0a2470c8491223507e61c68e230c3a385c2c8800b1c1e00340fc84950f021c8616e83371c3d12560058e0f0c3a385c11182dd1c3e07e43a34223871a1c8471141f9871a388c20d861d1c2e1644005817d1c1e06cc03c8055093a03ac67d8cfd05b60b1408284590f021c048d091bf0dca1254bf2822303e607e439e806904851e061c68e230016383c075801b0042003405f80cd017a389c211841f1c521ff4712461d804e18743c09353105a386a3c0c61d0f02009c037876c8f030e34711801b00420034204841b083210347168e291c4e0a6490a80bd01c25a3c69b461d804e187414b97e704551876715861d019a4d4c7138e1b05164a7a30ec58f1c3e38ac2cf85a50c3a0e347118e2d0e43106c390476d871a388c390c00b1c1e01e40d980eb093a12448df461d871a388c716841b0016383c0d9807900aa12740758029004e003416d83351c364d4c11597130df61c0c05d8e190e361e1418e818509b217cc1f08e2506a23cec1cb8e29091614ca1c6c00b1c1e0e3430e8e1705ba387c3908d3705b6003439a83368e8f003419b4735851a23fa30ed2d30c391c86390800b005200548c3911301520e7c0b4846d09511c8600a922c8e27002c707801b00420034389461d805218741d04713a50e039c70f920105ba385a30ec38d05b6002c7078027017608cc70b851d85ba5f4a1c6c38d085a38a40058e0f081206ec2108e27019a03ac24e84271c4a01f424791be871b005428e8e27071a441469b438d871a386c01483a1047255621c6c51d1c4e00a41d0839f00360084006838d01ce1fa48e392050c3914760058e0f0a3a38a428f85e9877634da28fd7ed230e0544709451d819a00a41d0858f073e11b4245800b1c1e127407581bb081e46fc03c80051c22385c08097d489470edc71096eb1c550e360058e0f01d600a41c6828b051a0a2470b8e1f1c320e7c1d0848b0b1e4fbc1e3c7131a8d0e360058e0f093a03ac014801b0042003405e9809017e038c69b8e13029e06b48d080791c22040408188051c550cd614580272fbd03ee8df806f85b608ba032c7210eda0b7415183348017005400580a700ca38b41478e1b0532385c11c89131a6d01961e3800b01f6384403c80ff01fa12740378e1b0516128c0328e2b071a44e4711438d9c2e015c20d86fb019a0e3471340658946002c0378e1b0516385c02b80fb1c220a3470f82891c320c741e38079093a1cd437d851d1c461644be88e1d1a6e03240328e1302ca25a228ec00b017600a41d044a381f63844005806f1c360a3470f82891c320c741458e1703ee0f1c05d849d01d600a48da871b049206142ed85df09b20f84712406f80de385c01380fd01fe38ac70e82f3045e16a4b95406f8016029c00a82392fca34dc0378e22889708d4bf18e14878f002c05d80fb1c22006c01081ab036a384c70f97ed1b060a5c6a98d368017002c70f800d06820bbc70e4133a3ee1882005d3811c2e015c07d8e1100f212740758027036a04cc0f0851f0e3e002c204842f086210ac3818e231c5238943c684dd1e760d4418e851d078d002e09980ff01fa002c9cf8e2a8017008400d800d017a147c38f813303c203ec70881b52702385c07f80fd01d600a4013844b094617a47128747049e1cec70c84d9001517a6014813309461e0471181e101f6384403c849d036a4e0470b805701fa03fc010801b001a02f422587030f1a0d4431e8057001a176c1e384d90f5619fc2f585e88f57128429944a38266078407d8e1100f212740da93811c2e015c01480fd01fe008400d800d017a112c381878d0a3e1c7c07580271c521eac71284dd1e760c7470c824f0bd6176c33f83c706a2388c25194328f5738443a3878389e60f823a3c0570bb617b42f4c7471c31112e2258e29083210547118e25286617a4b96444b801a1e04711840d1c4e112c2098e24889718ec225844d27da19fc25085308f03127ca19451f8266078407d8e11036a4e0470b805700f203fc07e849d0052027c28f8e290f0210342058e231c4a127c2d6970e8f0300a407e80ff026603ec70881b500f212749c08e1700ae078404f80210036003420480bd0a3e) (ReplayFast.packedGroup 6 0x4ce03080051a6e08e40998e1a80130024005c1851c35002600480051a6e08ec11c800b1c2a07f470b40cd814e08aa005c061014e001469b82390456385a004ce1f001601e47088009001a061a005c2db0016383c0dc8061017e001469b80530dfa1c44066800b1c1e01840028d37001200341738e131752601a0fbc1fd26290616099806080170184005813381ce0334713400b800a34dc70d98010012003400597eb0279002e09981371c3601840538005001634da099c009001a051409f8061000a34dc0668e2705ce039c0bd98031c35033600285e880c301840668e17000a1d22066c0051a6e04cc71392630266389c06680bb000a128c69b41339c5601840998e230b564824954835f030a35ecaa482071c39061600297db1a6d04ce00297d6825f0b2498a40cd800a34dc06683b31c4503360668e2700be003421080bd004a38ac2d592a8819b38ac0028d37019a498a030ce1b1c56061419a8e2700c2385c14580cd8b560c02030c3351c4e386c0c28061001a0f1c0668411081638b4712828f010a02f2066ce1b1c5603349478e2c819b386c097838d1c3209f419a8e27019a001469b8053055e01ec37e87371a8e0b6c38187af078e06140308009001a04cc7128085017a0a3470f82dd1c1e0514245849f2fe238a2099ce1b025e0e3470c827d066a389c06680051a6e014c157807b0dfa1cdc6a387010e961c0c3b781f70266177c146862504920cc470f42af9c3a0abc70d43c7871a386413e80051a6e387419a8e27019a386c0c2812f00a602ec204842d084e10bc7148e251c5a04ccbd981bb1c1d04ce2ef807b0e061dbc099438d840a386a19ac3351c350d361fc8452830b061419ad3771c5506160c28e22855f49fc89e412f9c5604bc9bb8e26840b0a24155412f9c564a3c716812f1c2e1644711858f000a34dc1db8e212cba14b2097c58f001a0a2cb2e93e4813345f41164005800a38aa037d11321aa3f1200dc27b0df9001600d80051c5a01bc71197c5111901be00d8184800b006c713838d0036389c208806f1c36081406697ed1c260cd470781ad1c3a04bc70b82af00f601f403c8e191c4a384489784e70916163c00280070132387a157c3351c1e0abc28f8e28855f006c71380cd08220cd4707805500de386c10297ed1c2606b438187af1c3a04bc70b86410a7e10fc1f182af1c4a44bc28d910c855f01bc70d801b1c4e0cd470797ed11b2384a097c01b1c4e16acc0690d5040e5ccc1af83a52a9208ba037d2cb1c425ca400dc01b055e386a00dc06f003638b419a80e126ba444c00c90f9301a04ba037c20526a6006c71683351c1e5fb470980e126ba5fbc714841d035a388c8828493002e0104a0b8e212a1a0d3470b83970b1e01bcc094335866a389c07097cc871b0ebc711433f88560a3cc0443358012003419a8e231c3a059c95081f1027a4514054849b05d6006440243358752388402092311c390c067159733003d088e21684a283f30bb419b41e189ce4aa41af85f0825f188c70b40958abe162a00dc12f01c234dc04a801a825f025470d8e2b084a00340978e170472603c69b412f853216949f240fb86a6223204ac28f2ff1019669b8065012a4ac470d406581f60034032828f242903ee0048023002600940428e251c56104c71185a32811025602f980080cb34dc00dce1b04725a3c70b400b9bc65f6a004c00d0042006c014800b1c1e0e3471180651c220024204841b0832104c2068e2d1c52389471384ed07b2440c41e8e132b160a6414781511c2e386cbf7874880130024714809503c207e40328e11071a388c0058e0f093a03ac00a801b0042003407d8e1b243a389c0978e13035a0ec469b980901be10a48cc8e25028e01f48d1412f812a0024714801b01f6386c010965d26e903ee1c68e2301f65f9470b409583f203ec70b838d1c46002c707849d012a088c7168591000e387c14697fa812b02ec0fc80fb1c2e0024714838d1c46002c70780eb012a03349a98e271c361c4c1478289025e38b470c87150b2221ba111c1f901f6385c0058e0f093a03ac14d82951c3e38640dc82dd241d07e61c68e230016124470740fb871a388c0058e0f092203ec0058e0f03f20a2c70d9353052e387c0dc80651c22040c08093890d46088a07dc00b1c1e0e34711849103f20a2c70d93530016383c14b8e1f03720a4470c807b093a03ac01380fa83f3019470881030052005400d8021004e08ac11681f92bf9088e33f81f98b3e38aa0f0c01b0042003405f80cd017a108c7134009804e078470b81f9052e5f7c0f08e1703f20a5c0058e0f03760e34711849300ca38440818101093a03ac013925b0e2e1e1411191bf00f601f40048e191c4a0e5c2c78881046617bc180867e8447009c19a41f983c2385c0138e1f03f2088c9a98e1b05160cd63c0858f0459088e70f8335071a388c075800b1c1e07e492d87170f0a1c440f08e170376124c0328e110202015424e8027237e60140048e19072e0a442c78223046638b499d86cd11d50cd61c68e2301d6002c70781f924b61c5c3c2871103c2385c0dd849300aa127419a91bf300a5fa219ac0651c22040c9a98e1b05160bd42c7878083f3078470b83351c364d4c16d800b1c1e06ec1c68e230926143c0328e110206009c117822b095e4e220f0c00b1c1e078416e833f1c3d)) (q (ReplayFast.packedGroup 6 0x370e0d58dc2a703181ca9d514981ca452275bc6911d6d431e0a890c6a6f30f3cbd353738bf659e29b0c6012d154d76301974aa537071494d50b7882642da789c0e71e25476606f91d8a6b700fc90c433f810a0cfa035c15f00d54d4e0a696e8a69b0644b7249958d56265298fc4612ea1136e36084daa6230af4aa752f38d7651da8b5c0ed22d54bc61629614a5db17f49ad52d98c124f3a4cac6891329264e4c992d8a5b7140c98852d38bfa515a959c4fb27354ac616194e4a543035c96d529da7fe508c7a64f5d88c23d728b7c04922dd370e0618dc2a51f06ccb9d434d883e0d32940c1c926b144fe0a8913e9ac319d46b050a3837a1b349d44e019c020ecc1d783ab1bf1380685183b9076a3802851d0a3077637d2701ce0320f549f6339867b100505860b09244a41b0ca490652738eba0b82934c5152459498e34d83950aa608842cb525b855253c2928c699285148de34e93fd283a514414c8de2a463183c99a522d83b23aea90ecd91296e478290ac227041d1eae30287aaa41f19b4170520d856e457a904c693065a477ca159166a4075c9493e8482a3ef13fc0bf9542a38f4d8435651bf83aa58c28dcc68124e546d63bd959aa30f233ca7f930aa2d3181c3d35149884a031a39cc739090144f61bc94cea237154c2c951038442403a75dcebb1e11438e23194c724bd43563039516a03b3abc2298546a02b153c8c081729f770e047c3c387008e100a7beccc702fe2a2279dcf3b19d2186c6764f3b8c2618646734f1d99d633cc3088cf09e27109491b4eb78aae186c2ca4e97a57613d273ac0890a16438c138474b854a1d2a735c60d2f253966301861328364f6231dc5f70be20a5431d442f8c3210ba4c9c4bf132538d6af3865a986b54fcaa08997098230d267eccfd1c6a38ca716c4630a425a249618355094f4b3c25347398a8e1ce42a44e2b8aba532a714c5cd0b0d0266185830d052e0262713cfe1063a3fc2712c2d32489388e0bf81d5065206849789720917b19d445e4637a59e0c2a1c2c17f2e41058623093310902012c1c2802906b20d4c25284ab039e058409e863727bd388615e96429c3f45a41704e1da2fa57fa3f3c6c1056e1f9a70dc469264538663db955c9c2f15443328eb70be5385613c86792e15384e18b92449c2352143294e0f865a1b4a6c1c15724d135ce0ab92548ce3154c34b86709acb118c1e9975f090d35662fe95b88493157c13c809527a207fc02282489aa71694b824d37830e06340e584f099fb021c71a8f1d04c63ca267dd2ad073d32de00b8027024132c605392b298ff009c015952326320e1a5d4c04b24ed250e06b80909227011c93b48ffa3724f6247ec6c10f1d23e605080ab03d90cd6123833491c71e9c33585728ddb50a4376955c8ecf178c3b3831e91b31614949856128b121be15e96912b0520b698f81a0903b010c9a6408f81ae010c0474803a55a0e8a3fec47108de43d23f4ca9315511ebe3068c0c8f5b547466c47ab886e48323c6c02b049a094c14a88348f03372c81d83b7206902c63c080b11b2608dc7c340b1847602c23c0cf7f1b1e08e47be476d804e005410e474b8c0e18644718d908e9356642ba436386c60f7a3a3c5cd260a01349494745a02a3f7c11b8e0c8e7b0ca40ea93028c5718ac94041ef86de07ba39bc67904360dfc2c5473586f6121a391c66b21d11c8615e831302320b62389c2bd06264bb2381c1d524a11c063448cb108171a242058cb70d1632f43478aef0d1a32143328625137a2f0437bc2170c160a8c2ba87bd0ef61d148f0815b0485189631182290bdf0af418992ed2f020cf2205c68911fa1a2c65e868f15de1a3464288f90d0e15743128229057a17bc09b831325da1bdc1cd85ab0b0e086c20546f7895a14a419e46258d121a3c577868d190a17bc311c2bd062645e230ed06f20420c747b845ef89ae26f22f4c0691bc9177e203840306aa0f82264c81d0992133c26a8c348b1302142149372801b003473a8e5904ae39aa264c81d191a20742648c3e8a3f3ce4774814b1bc1147663f85151959146e352830a8947128c4e389a1096226c2257c4af1d2e05646b944af82a605346ac44a3894655cc4cb44a3898e480a24ec6750cfa0c2a24ad5ff0be5112e05b822c885f180c2a98643277615ca1f8c4fd0bfe0efc1f892f283ef4c9cb9785f080bf017c0fb440da8723c4a205d60727f243d21e3c4612eb10e363069480866b17eca8343018c1e5b7a173c5d92b650ac69778588855f091cba2427d865e544a13cc3d30bed092604680a701b645441274223af3e14242828c5883f310044078404830b1afc34295b6826719ec339830881a3103c0de86f8818f0a6c9bc406581ea45fa00dc0cf003501864a19569065e0cc44ad4001881e031c1f384dd03061c8c38f878d0dee0f04000808a801b003480e825d1f8d003613182591f75002e31a863b085617da004c3cd25ad001600280091c2e09dc1428e1b1c5a38ac32682ac801300140068e1f04f2002a002c00900ca388c0998e17000a10442058e2d1c4a0d6c068400580c2001469b8e2701ce23fa099c061000a34dc0998e152d72019471180051a6e103c1118e2880cb0014206841b0832389c71680651c5104ce0fe8061014e08b471594050b4a0ac471140098266385c004800d80c2029c00681f91c39) (q (ReplayFast.packedGroup 6 0x11c633f846f88e211bc0164ee996162f8c1948b7a945328a451c84b514553ab67c88f6b1ce6150c6e14e9b8faa4862749ce9309220d0c82c4e939e86124484b4e79a56e02ec79d44398c0a10e26a3d507095134be2a781c50a8d27962af86330c7526be23f912290a31a8435a484b89ae12fc4d7484589ae25b23ffc44d0cb11fb635d86c116fd1c561ca8d408deb397c89683088dcb10acb6c406fb01a16ac015806f014e08b236dc0a50172115228fc9e5283a284218ed50d22410336066911285e3016c01e976483bf11a425441b5a11e5bbc7fe4181a8fa14242838a3882e33ab4002410bac0a0bc2045cee91a5a34bc0b892cf1ede03bc04582bd25f65a7c73c8033032e060408587050e121c2c38c86f50e6606d41938e9b203e096481d828d251a0aac7cc80bf0356464c0ef8f071af2140c87b41b5832e03bc03c906b036a4a249ff901f09b24db472f914b052a40ec7fc8309016e02ec139908b018a015c353809f0a6610748434181828e06047cc8155238637820c0c1c11962079c8a580e3203e096481d408b82e24b3c7b78ee90302009c01480fd05b25a7c73c808b028e0c7480f82592076451c0ac8de0863b051c8a58cb102ae3e62045c197006603bc08587050e32022c81d936d0db6407c0e6928920d5022e0cb80ef0066042c38486f50e0a1c64062808b04b20f8c80f8e5f2296455c14a8ff920d6422c02b81b520fa107420b93ff210e420c26c96fc830305c49678f6f1dd206040c881971f3239e491992291bc2011c1dc9072830305c418e81470302015c428884b108a3fe41948f1720d50c7609e9299039a07042a5906b1f322794b7f41819dd205c49678f6f01de147c16c969f1cf200cc08587050e121c6437280b7035207348a5818120d60c7480f46e5828a1b6c81d8259203e07fc8a59157052a41ac84581b520fa107420d9087093e41ea36dd36d203e4a249a8906a8a3f3ba40b892cf1ede03bc16682bf1f9a00dc08587050e324b3473c91b11bc208ec81d9669203e4a2483581cd26a105c636d903b0a3e05c491591b11f9a08ec6f046db8a3e05c48db8fcd05b24bec914867b008e162c9b5906b042e2a6228fce790a3e3f3416c82bf0db640ecb34825d203d1b6e73c851f04c63f3228fcee91cf200cc0b88f3901da1fb481d936d01c63a4c80f8ff90a3e4a3483582dd258a1c3c38a86db0dca0d2c6a3858f2cba0aac14783a121161ffc83d451f828e451c28f47ed9dd239e4019807702e23ce406296e503fe397c8a59157052a3fe405b827320d6422c0dc82dd2d723dbc0cb87ed01da49bc8ce56b982e23ba479c80ed03161fb48d08417083a5ae2b72d6e51cf15ae684384ed2105471627386a309511fb60a391c50a3d05c67748f3901da34b46978f99029206b40b88e7900660664061810b23261c14384870d0dea1ccc3f6808b1e0e077c16d8503259a5ae483590f71d365b9612c901ea59b3f3416c826304ba0afc81d9669203d05c68d88de12d3e3f340b880d9047640ea0b8d69f05b219ec33e92fb1f3246c40b88ee91e72052404680910e6a011c839858b2dca06447b792cd0392018483556e592720db4498569f808a5a7c04656b9835e03b408591930e0a0d0c386903b258a46147fc569f81ae3e6477480d51bc2055401880d9207602fcb4f8f39259e3dbc07781910356464c1a1906b04723c5c7fc569f81ae03547cc81ad1dd203b46f081550062036481d80bf014a029c02282cd2d3e3dbc0c882a323255a7e0c38027020608e47fc821d04564ba41164f3b81ce115278ecf3b1e395a46223865b08060364b45568f83aa564a3a4c60b0546085c3a44f41891a123c7a0568b880620a420056878c16183461056798c16180467056778c9a5b7ab21c32d151558561e992d6abcf33ec2e2532daeb219e499655b98bae4bba70fce1f068d56de0bf8760ab3305fca1855838d06180c47e529786524a5c8085573a86245668ac9010a2631a0c89847d38ec61e74190866f0fa520b60e5818a830b05fc36081850a7a20b23b0c3290ec250c28b8caaf0c122a9221cc4390c9106868b881a0aad303748d45559ac0a00b42b693deaa9f004cb9e5543865a54faa2bc5470a9e143caa1481783aa0d1a3d2c7a50f461dac40b9456aa87074c75d53b38a524ecaaa0c10726613a666ad81531d3135360a88d4ca8c30cf414694608677108419d553f868e1e5e3cb91d49eab184c2fd8f54820b04e40825517848a3d5a58bc9fd09fe2c5aa86d639289d541e2a48165038253c2319c63325ad466e0569605233546ce02691b293cb2794a0ed41d2a0e289a8cdc6a723365a1aa83c33113cd53c675781e70a9153962ce852ca997074cb4f53a9a7524cc2a3cc50528f152063349672a8ef0cb4a2bd6772ce55156595850513fd50e65b28505141d50c61949720a85729342828c5aa83b0cb419489faa7d71a7c23496890a424faa78cd41b065a5ea275fcebf2da63c62253c469094d506ebd085090a02286aa0bd247281e5c64203540583b2564a9fcc4470cb5281e0ed81d5140d129e25384f0a7df148498049c5938a26040ec893ca42f335c90b8a86894f11a425388f295332a64be153cf81ba38029d4d6890a425152463c8c7257e1532572c68f0d122b929cfd5950d362c3a9cdc511086a0fc29c4d51d19914e1608a811b0059) (ReplayFast.packedGroup 6 0x1ff22c4c0110b1131fe0088c7e913f004444f51d98022561a8e9c0112c4121be008886e8c57004431551a78022469a8dbc011262904be008812ea3570044b7840c78022031a8cfc0112bf94676008930ca3270044b2b516f80224c42710c0111c41455e0089606a28f0044ac5512780225812891c0112631448600893d4a1eb004490250f380224dd2868c01126b1433e00892dea18f004497250bb80224a12859c011250d42c60089126a15b004487a40bd802202f2016c011005942ae00890cea14f0044868508f8f961f02845c1d50691421e89785c4a1075b543f850818442387a83dc17f2ae51ceeb45873b011941ce22393010a9e0f2406b92292d161cee00c873aa0bf1594b5a5059848a17ca817c5091d41049e0939420a05b011c914501f842e5192806c5510be53f763478ea29f9b364410b82a3024f049c3de4fcb85525e3a7d4c0272ab53e6610b91329f0f024c9e08043090d3e1604993c1008a02527bdd33309e13dae2eb85869ec7004423796f3005916ce00885b29ebb09141804f4b848a09b27a4cf8722a13d1e35f90f29e8b0dcc2404f3b844e567a79cc0e724013cce079813e9e575f2c09f4df59b6e16446fa4f298aae4e8a417c221105d3c862858ea29e1f091c9694eff846a40320b5c0b12e82056c0a8816b2e7d3bf611b8f209deb34fc0a98cfc9d5b3c343584da19f0a368411b8f8c9d3f0c4433e84aa9d3718449c04e9389b2060a743c67d090d3a166b5814d1aa13916194967f219538de2e88fb29a8b1afcb6347859e763d1238bc6030d9619ac2bc45c18b823f2a37ccf330922417a2fcd0b31b9d17062c88fd08b7713fc47e45b9a5a219e499145af823a4d1a1f5c67b0cee19f42e093fb0b750e5e2f885f7052a5ce21c5c3791df90d86aaf95390c890d2e30293ae86830bf411742ffabb211fc8b742fd8ac607f42c342f9865250a49ce949685e34f641c594ba825b04b474f423381024a52096ce450332064471b406f85e201bc17c8227046616c42dc809b025a0b62178c06f01360bc41cf80a90e42444a178c71300dd0ace73d81991f3904b601e980b05e101be8ec91b100de026c0964233813601bc8d8831323b204b6b89800c824f1d5c9b04115996a144c66640cd884e5b5c897405b80de026c020835300b6444c8a280a902da0e84093839e80b701041a9806f0136016c066811521925694b1c83a109ce493c05780bb017208cc013820918fe3d742fc83410c3a4234837908f1a8a1b345bc4115a81e03348ec804100de026c02d97f306a6048c2dc839f08c2049c08a917d005a020c03f800c824f4cc4091d451070d0336020911306a6010402d80a1015258141d0839f044e16c4264409b80b600fc0fe9113019a028405380a9270e026c03785b102460d4cb0284c9073d026e0fe803f019a444c0539387013600fc88991c32c223ce2091c03f0245026e02d803f03fa444c04d80a1019a029c9c385af057a132435284710b4a484c091c58504390276add9694813707f401f80cd2226029c9c391c301c255a474d809b27ee04b404e83af02460eac7d541238b1e051c16d80bf0246124486387170f0a049c20d943f0565049e1d590aa82470eac7a4409d80b600fc0fe80cd2226028405393871d3604b47b580e101520294ab481231f5a027429a853d0a6242c204ec03f2226038409190b52ad23eb488a905900b6029c9c391c3014207f40668e9b025a3d2c7b5859f028e0b6c05f80a9014a0bf420e8417216242b404e90970a660d0c276812701e23dea17ec05b007e444c0539387238607f40668e9b025a03840918f4b2ad23eb40d691b11d0e01dc02a809b0b3e1a940a382db017e445415986f923423e6439780ed1ef63c3c77c8e9302da0be47e64123807e444c053938703fa033474d91b127ee048c1da8e84824700fc88980a7270e07f40668e9b025a4fdc09183b51e8d048e01f81fd019a444c05393871d364fdcab48123076a3ea2091c03f236207f406691c32226029c9c38e9b27ee026c0a382db017e0bf40918eff02da4202091d1b1007e444c05f81fd019a0b6c8e181470136029c9c38e9b27ee0bf40d6812300aa01dc2088f990df21cbc17f83b51de90bfe72f91c302da00fc88980a7270e016c0fe80cd1d36167c3528147222a55a48d882bd1e723f347b182591d590bf60d6807701da5b848d0841107d5026e88a809b1cbe3f7204ec1fd007e033488980a7270e1a94ab491c305fe467c17c836102e9026e01f9113014e4e1c0fe80cd1d364d6c72f96df007e444c05393870b3e07f406686a50b1e470c0a380e10152028488a805b013602740968f2b04ea3cca096c03f2226029c9c3859f03fa033435280e10152029405095692386016c17e8137043a11c433f85c90a66433c2a6950a813b4454143828104f63ca417f90188137027404d82db092204b438b8785072e0d2c1a883af2c0a11c41f090bb050240ba7eecfdd20be0a0480d4fdd84ea09ec8164fcd80ca3f72771c0f51dc53e6603c91aa86c3021433f836105e13a2e27484292c910fae85383eb1d15019604090e108e201927c8ca8b14ca146452c4f6f82fe474a3dfc7bf0b2d3dae35384ab289e19f42644f438d061a146314ae58d1a2b92264d5492c15128e26484a29e77123c24890989e731a947834485a70a1212783c2bd23f1)))) (q (q (ReplayFast.packedGroup 6 0x287449c81db14d15f4683b907f07524222520ca41098e12ec51e57cd8996135c4ba57b389ae5eca501c92b0986280abe5c53329e126b626b84bf13595e86897840097c3426c6f883ad21292776351867b2f42455a39ec9dd150a2c245f0873d16f110a6afe83db01724ca42144389a1ba012c1c454cb8cfe437423f96bc9d63111c75894caaf8b182c54c57c3865e41babdac4cb09ae268abd9c4bf12ed47662309331263e045c8ec5781958e142c4fd434986925e041a257a7944e142c5c95781af020182bb9d7732a691b8e1b293d888ef1a042aa90e708ee1b8aa9ad53515a529de6308eab14ed5e861cd85c4af3f1aacbcec48313255e6662a8505148d5e3e25f84cb1881536610882d529b215ea5adca1109fe2d6abc0c1d50a3d5d46bcc84f909fe29ca619ca3d09fe30caba7d74f0a1213ec4f7574f959613fc4f5561f943a13fc5dc4735857e0dec39a9156a9d70a9c1a2959b2c3d30262848a1694c32ebc25a8b9e946b302453084fd1469302627f850b18113056a75974f0a163052b9fc6810f4e3a8c3d886650d1a1a3c2b98adcae7711941bd56219846142c53d55e798e62d1446e8ba4ab0b045c23290acaa6b31bc63b82af1681547e27f8aeaa91f0504b8391f788ce120a540c45f0a3247da506c9f71502288c46e8a0c980b5cfc2858c04a0db54d45d2506982fa068a514ca2d1452142c27f8be897df2fbc280850914d52fbe6298505148928cebc08bef14652fc65f88a470a0e28d25f8c5090a162fc2514ca2d2bce28a25f9d73b17e52b0e561850b13e53d4e7a98a490a0a315a7a9c5010a1229ba5f9cbf30a162922000d06b20d241b47b680011ced392e26384bb1875390ea8f84c72b092dcebda8b729c73392c71c8e431ea551f6ba89620a7e7523ca3e451d8a3a144c9f95621ac42290abc0cbef14894b1622e92c4aecb46042c655ab88d223cc27892cf28d612b2a14c5bf28d650a2235c02908d656aaae7c67d2b9d50a6278867528515d8ebaa8a4d0a0e28eabaac5090a162fdaa3dd47b0a12141c50954ada95a2b3428289eaaea314242838a30a14710748514afb8c02182c57d553596260abc5cf4bd18c1618045e854e98c0253a2853d535214d5d3ea758a6c95775d3c55d850b13d55d3e284850713d15d2e5c4850b14394feebce93fb18a11da615b8768995b13f42818cacae830cbc7504a6388ce42b251bd741146e13f453157418a1613fc6054f7d9efa2df255fc50b09fe2afab6ad6d510215cfe52f84fd1461301627f8c04ae7b0cbc46f573b8a12141c51b57398a1214045395733856e1392a56c509295930de25f84cb186d5cbe1ba8584ae5b5764090572b844e0c22b94c4610aba58aa58fc6c10d7a2c7ab91c46d2d5d5bc61bb96f0ae1b0de42c24b8f8c1a2e3a9e4d2c328d64f22b7fc60113b148168559204ade7143cb9156f18aba0dfcac056efa512152a902d20509055bae27f850b180d4ece23093b2892b4e4424a46298c525002b74c6c1168918be352862f045216f2a8fcc5b09763102a33d51f098e549a520d46714815abe35396aeadcb5c5c0ea81d913815b8610d8720ad6b19ecb5a5489abfe5222b6cd1c3281e1632b5ac6732d695b1e85685611c41448e2c6837522455ae60bb956902e95ad618696b506150e2eb538379071616142b19204863b158418e56b585fa58f2b4fc55d1c4128ce2838a32a92717fc1df9492acff182c3d356578056006410e56218a162fb2214c8cb085257f2b05d3910ada17cab03c20d0be958160ba8179007a4412afec4632ebd579e27e8a3eab3f0294054852eaaaf0294aab558b88fe19faac4c6270ca5159e2b48566ab0f118c33f5581a156467aaadc30902ce0c42a3ed58918a1159e33c856709060dee08f947c86e70dec241848106e648121bdc465215648141bd84888a6314c40e584f6aab3280c28c8a04922710044898402aa735d3c241550da2b6153aa65d3011c6a4c82647d4cb191e13544d954cb89765602a5fc1d10179528636094bc818f079406353c98a424f2273ac60d1ce951f608b802ca87f0a8c8ef54298cf216f2a0ec2272d35502e35d88bea7ff03cc18653fbaf3a142453453f7a89a52fcacd414988d64762086c14902194f5619896b70a2605fc3e98810a75f4504a6588088e73118439c9330a74714840ef51c584b60d128afd1c509593d6609282b706623d648af539d8662435c8de939d0fad3d663ad8f590ec64e7628793852e414e2e75d87610a1e4e160be88caa6eb05fc27f9374a6ff5c4cad94e69854e39a29bac7eb237a1f829b5c2a72b35421e84392d689cb091c272535ba716094a975d2eb1b211da6123937e89cb0efc22f817f0ed213929acc1d923c14d462168cfaa633141475153158c165282178c36505e14c4623091d8a61b075492d52e5a156120a71dc11d1c754b7e27f8ea2a59b047424483651b794b160bf90dea56f0474452529980da0b628e3c2a5238d4a562d2859b2ec54a2605480b903cd363eb9f8d8ea50f3cac18852858cf219f4af3528181b20242919c0890e910bfe10b8d9105464baa008c01105fd48a6008940a84670044119406580220192238c01108e111be008846e89930044264448580221212909c0112ab14816008938482170044085519b8022466a8a4c011229147e600892809c6b004471a47fd8022) (q (ReplayFast.packedGroup 6 0x1ab43f887b50e7a182c3e292cd0db2142413a47c58d1e1ab43f887a9842e3a9a36cc68f0d5a1fe43bd8b3e88f306545e8868f0e7a11e45cf8a210a125f6a23cc7a1097e2eba23bc6ad0fe21fcc3da87a884eb1a3c0ca86ad0ff21dec3f7875921ae1fc43b1873d028e282c542851f056e50c48659631274a3c248ef82e304ea033c20e86d8832b1a3c35e84790f8a3adc35687f10fee1fbc3fc86eb21ae1dec7168195078e11dc5068a770bf654f47558fdd219a3ec427d843303a615342908a6694ef11e475b8e2d032a1f141e38a0d0d1e1ab43fc877b0fe21af4bf197d6941b1a3c35687f90ef61fbc86b87f10ec65f4ca9e95e688ef11e43e28195078e4f0c75b41959c5a1a3c75b86ad0fde435c3f886bd19be06547558a0d2a7a3f7453b84771421283634786ad0fe21af47168cdf032a3aac3b18a0c832b11e439e8eb71c5a1e8434786ad0ff21dec3f790d70fe21d8c0ca86bd23923f720cad7f1286e50c40ca906c94ef11d435e8eab14ee54f453d53c38d1e1ab43f887630d7a4fca836c34727865f3a716ceb70f8a11e435e868f0e7a1cec3d08e2d0d1e1ab43f8876311ba5ea275bc4790e7a1e8430086bd0d1e3a8c35687f10ec641b428489fd055e289a511c5091d6d1cee990844727de4c040f2873b07911f163e284790e7a1e843478a23288e1ab43fc877b2b0a09f4a5c54478e7a11e43d0947b2b09288e29095aa9387155c30d955c931351aca23485b8a1613f450c47c588f21af439e87a128cd11e639e87c510b6270c23c8b3709961a3c35687f90ef61fbc86b8989187a111c9fb978e93131a3c35687ef21ae54f4bc744798d1e1ab43f886bd131212d423c97e314a511e635e85fd21ce11e475149898f8a1cf442d8a23186e1cf434787c50d5a1fc442d89c31446439c1b294d70fde435c3b189892e7a54d2a6bc44725365d248d8912f1c01262634786ad13121fc2a1bca492a7a2932511c9c30d7a1a3c08e934709120d948738a231fba41cc66f4a23a68e288a4e1c68f0d5a1fc43b186bd13862cdc9f9c60111ba5ea47ee4b37823a4cba4e1d3f30d1e047424494d71385216e3e2873d286e216c34786ad0fe21d8c26584bf11ba2cda42dc11d268e120c23284670c021a3c35687f30fe21af43408fdd097e216cbd584ff17f1519ea338a2f1fb950de34786ad0fe21af439e8c1d286e570cb75957f28f9570e3da86bd1d565f92a1bc6bd023a570ca1b53f3aafe4fcabf2c4b52fca28aabf8cb412a7a2d12bf7cc65096a3262bf2d79114a55f5e13e8a88afa709f463b56ebaa4e3a8aac2c68f0d7a38b2a1bc5af180a30747514d458432086c9144c87897e2cda61ec4bf187928f651e83951489288e25f8a5309fe31f24e1c4bf09a2321a3e2c68f13861f146a286bd0d5a1fc43008a231d562e84a1a8ba49447288ca1a8a269d6f13ec50c4d458e7a16bc08e860109120de434086ad0fe21fccbf28d450b765eac5c24d459426351450c4a1f8c260d2a3e2d5bb13861cf42d7811d0c02120ca06848908b2119c1bc887f215a51cc35e868f0d021ab475187f10fee5f943e282b7143e50dcb754a1f9d6e287a4e1d57f1756270c25a8b9a93871cf408e84890b5e1a3c1b286bd21ce587c4e1518d8d7a15548c64e2d8c023a8a531c379265a43bc531848693872f4475149378d7a5f4a497d16f215a448a39ec92f0e7a135c4a9473d925e56fc49b868f125e135c4bf86ad0fde435c39e84d1138524de4d6892f89ae24bc49b84cb129124de49784d7126e38b41e389470bfe24a428591b912b138b649784d7097e252a49bc92f09ae253c49489370d12256249bc5fd0d7a439c751836509fe5f5a497c6bd0d1e24bc26b89370d5a1fc43b1860111ba3a8c7168f218a1224aa716c76311ba257a4c5c50f260126263b195e6926f5f34497c68f0d7a1a0426b89891e421ab43f887f32b0a11841e386011fba24bc2408e2d183224dc29b97ab1315561634786ad0fe21a04bf597ab2fda492eb59932d2eb20de4ac284889e43262426b868f0d7a24b430097b3078e3c844b949878d0212fc4c38d451349262626b868f2fe21ab43f887b50ec62624230848106ca4f64925498989ae1a3cbf597ef135124be49797ab09fe2622497c9351a8a24ba4d4c4bf13515fc626b957f12f5216e42d8a4f215a35149968a2a98f7294427f8c7aafdf1af42fe90e71d460d9427f88cf097e269249bc4d1126d5fb625f8986afd712fc4994b75a9d62dd2b55c2a72d552cfea898329167d5fa61ba9628afcf07544df57e593fa5eac5884eb784423adc51357e38c023aaabf0c37722ad5f7e11c9032afb72c7c751473d8e72143c784873cab9f19dcae74477856e11da36ec6dd075a3792564c4bf15915f66300878eafaf233c4a657d38c025e4a925c8dd12cd26fe51181db14dd24e649c89bf24962f0ab97c3a306ba120239ac67d0e690c762ae831c85f31a2c17c539f8d1a4e7a391c6630e450a0e01182829e7715a479d557d8c063b2a94dc447080d26be1ab89aea46f039494d516f8ac25cba7a1c6811e8543be232957c91c71af487747a98d06238a376c6990dd9058634f8160871b142c1c645e18bf617820dbc1b70f5145ae33c916e9e5300c48b54c7f8b9248da338c6830ce11c8e36187228507005c63f40078506001a26fc4fd09bd29a634b8f289273) (ReplayFast.packedGroup 6 0xebc1dd8e069c17382c1d990b4a1531aeca99451d8a3a42a284fd6870996182ca8850999bde42641d8909ea8c731d43098c78a897512ca318c62aa2318345f64afb8a3e1424a5d4a2395f6313427f8a4a91e3288c47844a78a42129aa75cb6d19c62f5467295cd19b5535eb1b84cb29775f3ca5cd5e5065a0cbc54854af82fe292a685c6bb0d82342ca55ca1101122cd2a33c5f7052a17c2a31c36906da3082a25c36b06da2fd27bbc09523260e5a778c7ad0a5634c47bb8ef11d06065c52c8a8b28b62992a23d595117d51063418685133150de0eb81d51795509e71e851ea7e7271c0ec8982a7574eac51c4f97875a3e5a9e1c13d08194eae5998ac5181a388c5c851eba2ae1e348f553a38d06518a9c4c3a1280e139c05d9606a6ff58242f841f7a32658240fb5177805245da97cd6e512f94bd62d285f29f4f3e3c7d386411f414b361eb95fca3df1afc3608b58a3d719ec8b4915696ab1afc3608b5491af235c25a88eca393335428a8ca4a38b0934005517787ae5e92481c9030a1213ec49a516987a217da8a9c2b7048e186c3b34cbd8d822dba60fc6070c16183460f451d8a3a32f42888ca0a153147466950a78c0e182c67147adaa3a1eb49c48511195541b6303860b1399417e293854ca0a34a0c743504f8b0617521cdc39b07d540d6b5390aca017402c1dc901f87764142805cdd3076a373a77dc2cb175138b62118452950b132c5428e2c9d7f0224b0e412d825a34f25eec04d17b93adea138ebe9d0f15940a44e39877234f20a4d079029200b2704c4e7280e4c9a05ac0ed01690ede1db83b1209d371e2b288ee9b6736cc6eb82571b8d37f66fe83b9076a38226fecdfd077642a2716d1b92f69389601483869c075b4c6bf4de18c4e5d1c9bf8f569b93189c82f412d825a08dc71c4dc1842e39d2469c8d31ead36eeb7c83d89b1b5c4c6a996de9b0326c44dd851913c52d367d18b4c9afb054c7914d69812a464c93a4d4b9eae5b7c2ea400b801617ca677d12f0b464c9a14ac2950499337e025972c9967012c1c34cad8b062f72646cfaf1cb609747f04c15982a36ec1d78db8982b0ecc1dd900a982740dc81a83ad1b953026ade8ca5096631c24ecc60713b12f76abc838697a300a400c8120972f4ab489b8cfa971b37cc6b48d4b1b9236046e08d8d032e47aa5bccdcf075237423c5c78b23dd2dd6a258de496d319e433a90a696c342246f283b720ed2b267018ac9288237825a6cb4d09a612e44d84b4d938e1304646484190824eaa59fcde521120ec483f4b1f8c2631a430d84b319392c2661f812515a92bee28484fb14c92b266be83a91bb52b063418d58957f38949984ab38d4e04dc9d14a8589ae240a53bd19d224e4f7a53ad4ab0d5928ae5fc84ff145522e653a8efa90bb32b460384f91825215e42b88b910b929d61bc940d28b2011404680a901b60f848a94a63949a13fc627480ba602111cba48d2f235d0f269908447079234bc4054a0994122e6a4d4c4d7135129865c184c312e528365fd84b517d9282625a8baa940b282428584fd1409282659484ff13fd216e42d8b8509fe284a4f9cb2d0a162822478ca1509fe2e5a42fca270a122e9239ecc0917291b663da87cb27b24bd4a5d43cf9e06217c27f88f08793111c1e4930084b74be444f919e832b096c0ca8b09156647543fc877b287e2a7212dc19504b61b6439e89f3141a5d3c29092c3079e129a51ac08d002a061a506c9f3032a1b6455d49f3832a1b6430091b913e3132c56b49898a424b0c23489888e7b065436c84cb15911b6636c86bd032a1cf459b85af0f4218044f68ae51d4527b655f89e909fa27ba36cc1950e7a1b644f689f10e7a065436c89ed13e61a24abb49f395ae14244fd49f1959e14244f949ed8b5e1e8425f8ad909fe27b2457d177011a11242a7473b954a142c4f346d9832a407c57f8afb237111e64f884ff15cd096e12d81950e7a1b64a56425b88f2065439e86ab04b62cdc885425b832a096c0ca873d0db31e8456d447988f20654a884479832a1cf408e934715b64ce41b2847909a22b0223cc6bd0d0213444f88ae7077e0e3213ace8705b1096e80f94af159d065639e819508f2096c13a86d90d1e1ab43fc877b166e2cfc2848a628db31cf423c8275166e096c0ca8b9f0a12288213ac25b032a1cf45f885af1469096e23c81950d1e1cf436c86ad0fe21fe43b1877b141a2cdc39d827529d62dd4bb9967d1d5633bc865825b23bd1cee39e8479141a2cdc34786d90d5a1fe43bd88af032a1cec59f9513065212d45a64a0d8db21a3c35687f90ef62834a898329165d28360ca868f0d5a1fcc34087a723721b045bc46d98db2065434786810d5a1fcc5068bdd163e45a2506c73d08f22cdc0ca88af0e762982457c479032a1cf44578c15166e1406bcc85010a1229b2457c1950d1e22bc35687f10ff21d8c3bd8a0d1fba29dc53a8b6094ef1a3c35687f90ef64d64531c68f0d5a1fe43bd9513065e2a12457c47914ee065439e88af178e298c2638b9e94c704745314a77832a1a3c36c86ad0fe21fe43b1877b141a3f745978a75865247148654a0d8d1e1ab43fc877b0d82282c9ac8b608db31a3c5c697da88f30654347873d0d0211e435687f10ff21d8c3bd86d914ea28345b483292196471447e4a0d8a1213fc62f85af19651b660ca868f08f2))) (q (ReplayFast.packedGroup 6 0x10cc2a741ef8d5a3a8c3f886bf0cd61b045aa87b5167207bc59457719496283c4fc86852ee15f4622790c105524182b12cc4d15aa31ac83d8b42ab33225c3428a2329da330c82886cb0ed6604aaa2c4830cf23daa3b4c5570ed121762a0885d299152be9208406a7575b9cabc51e9823e4c42785d3ab131d2de63039544876f58941db8b789d67451c2014e2398e214245414b0996122682641cf0b18f1225e5a18ad5174631d463488968ce319c45d148019c46273a0c2d1ef04461b2c0c28800803b00742c541858f461dacacc84b123d206147598c828963292c52c84b114e106168f48c83030a05fca188af49907320c2588caea3d330fc62691e918b1344e3428b4318d630fc6268395295e344a36ed07f20ee1b74be84f118cf6455c1be858a92af3ba475087eb12ae1d647885821802e0232785d6171e15607e3428b9ab03b29f42858c24b0375d7c1ed952f01724ca42794909872a2422c0ccc3f072a31aac0bcc310a162a2ac00d8010a8d51d69aa94749b7736ec9bf52218d0648829aad35519c9605633a86730b165d7ca91919289cb13945b8573396e229f464f8cbb16025ccc6125599969e2d942588b42a4e72dc453e8cbb2b322c0223ec47d18d533869398ce0b02748342598ca530262b8a92dd25b15f9604e46e8b4eb02330846708b6d14f22bf465a9733192d139653e8c9f19761394612525b99c223745b64e2f94b212cc525488988524fd4afe4823923621a444888c1111223da045c4370115207e411881f1c5e2092774d14124b63ba2754cbf50112292a720ce411d520012338d1ef15aa313461f8c6b18c62d0c906958d056e1dac338520d95aa31c446e8b42a0a3289455b8b9117662c8c42d8bbf2e662f7a788c1d51e21388e53c8bd515fa32d47118b6c9e2327e452c920d141d20766768c2f161632a45438a37198a5ccc5bd408f811e20742a74eb3830a2f2a74ac2cb2995255e4b7832912ad364e3068607185d27764ee905082973a547598d9302963c42716d80d2b2238b4abc580f86ee0dea760c1711d81007686e801cb01b407405c94f0b0175ebc09958078c5617cac02c36906da28c2c01c32d10b5559e30595668f1b16cc3c6802c930f135c4c352cda59a0dea61ec4cb18796006ac89578aff719949d157398aa2519a218c4310c7557e6afc9466a8575ce4a15574991e24fa47348a6394c61424ba457f98c8610cc36c551faa3e27da5b5c60b16d55fcea188e1521952dae3038b6aafe3216c51b8a0513da0ca437457e58c0e182c5e95153832a58dc5ec8bdf156e2f9c8a98b22afc7091c4ed573786ca3592b42c50f261553ae7ac8a58902f1dec40b50b58c121b2a75ed0b51d7a5cda70ac24502fa3852a1bd43729d6076c538547599c2308466d8ce5196a51d4b425631a8061ffab04cf43032a59e4a988ce11842318c66d8afd19ca582430d85070d3222faab3c60d18451c0e61089cf19ca2f5453c96090d761c0aa75c983286e2892a24c93f0a0a271a8ebc19517be2adcbcc86130d2a475a6b4c55f041e35a2963d6312b261dcc307876328925b7a54dc2a72702477cacd8619153539a635d8607054e1e3c8ef979a99c739a46718cf30d064b1a734d6370fda39a4ab38ce49cd34b1c34194eb16da2f547348818ae830cb41978a9ea58f58dc85387ed2bce5d043c787a70d961dcc40887b10ed64b1c5f18b0b16f6391448757e1964a0adc55c57db8a1e5f5e30785b8ae831aec5ec8ce92e822c02be9cbd925e62c0242ed4a910b95f3e35697aba97a1fc2af3d6092bcd5e660ca8bdf156e0abc591577f98e22d0c56a88dd17453c5678a815b02a235d278acd9702a63c52bb9d04108f63b72ba4c4fb14cd5cf636590f70ed60c8c5915567aace2f9ab7ccc31158a50bc5c856eba9761fa425a9636ada7139c92785f0ad7710c4299561d886e558ab04cbd515fa0cbc6724cfd99fa052c69f55f9804e5e92afbc5651cbe16d42f955e799c63a845ea4b17962e147aaf2c78b0902108433a8cfa962f13fc58b8bc116b60ca45774b17abca0cbc1988b16abcb47d455554f7a9ee2a3a9f9ccab27e6278aae1cae50d5a1fc43b184bf09ae26cc4a5974512c14fce0928b0e9d6f277c75089829c074fcc49f4d679d6e380c6b355aba6e23d7c3294b5189ce4e240158b50996746dc16c4bd197a232caac2d63709ae0182abfd2a7169955e669781e70a9d55760ca8cf116fe2f9c46e8b0ea8bf0cec1d25091a8be4242a9ec4fb0a12293a4e9d3d91d96274a848d091076637a2a9ad5f71a9d54cea5d84b30fd154461bf97e0a8bf0ee41d58deaa79b1594319914b0bed4e364ff81d512b92c469ce8b10951f2a3c198832f16212a3e547832d154949ce1238b6c880b517c20247158a3e1fa438a8b72a133269c84c4f979f2e424c1d790909f2f0eac1da90969f2b147c5c38c190a0a3af27b6c3990c753c2e6388c79271a31aa078cd951f2e3e52000cf0b1e6a3db40788000a047408c7e9825d1cfd42866388c6b0c3631e284ed5f916fd31ce84e90a1076237ca484c5530b2624242ba4c6998e2091c5a14c6798e631a463351698ad61e363c69168a16b2d9c5e6832915ed2d462b5937e8fd31fa45a84a938d2a1b4493988128fd31fa41988a931629382eb5d977e98e731dc9e68c72963f2c7c63384b3193618646514e079c16) (q (ReplayFast.packedGroup 6 0x59f40ca88b929fa0604b1b84732b8e60ac11782530032520cbd287bf27820104b7f81451d2e05cc28781d31d92123414f96f91812128cb068c690d0a5f4c9d7855722a5128e813902907ce3992246d0a520323edc11a8fe288e70ab431a8b551e3a413222dc33905b21aa47c2855f012a19fc1b28d452b8e4dfc1de84e90a8e152421981d3066a22e40c087ed2c6e0d8c9f087950f221dec30687e517860224684436398622b1459992c717210cd6add978f2dd654fa132c5af0635061622d833506c6099408386a9091a061423981190945116e13283631e1506162958339032a53f4b1b87ad1a6206121b1c33504ca59ec3548363091a264c08c8473032a582460e845b0ce111ce2d98472891b307cc1a436386720cd4132818d0d52047408f831b091a1394b76867f0b660d8c2b687e70baa1872272c11d24da26bcc0085d52bc9123608e8e2c866b099435482f9306206548288a2329fa255cae386852ca208bc27242f9823e4674ac5858a84cb063424682f9091a542c2468265281a5b341bf802d2a0a0bf44114265891a063413282f985f21224a8542f986720d949e082f929c25a1cb1b8ef085f359ec17c860b10ba5cfa132c6a93066123419a852b05b20ce40c686a92d9a200c9e086d52aa609941228ae50d5a1fc43f787f90ec6435c3bd8adb0fea4fdc86584d116cd1b569e0852b067206340a286d504cb5384b1b87ad1de23a0c1328fd68dab4f04295833906362b9435687ef21ae1cdc0b992cb2302196430787150a761b5471f8a728e6f2b9435687f90ef6074c8f087f4866b56e419a448d85b259ec7d4873715e228a47a18a3d032a582460e8c8308b7116c24688dc947b0ce418d818d0d52338c2b58e610baa0e04a998be11ef2426c84a91b102de3934c028a3c99c719fcb2c85f695e33ea439b8af106720b6418d967b0906122433c96ff028a40540f29807032a3074a3a88b920a21f0cb1b8683042e4ebcb068fb695e338dc1179705041217cc0ca87c319c51cde7d4818d0d522bc4401873714520074c1895c706c6065411790511a2653f4272473786721aa424186790e6e4e8c2c395991aa6352c6c5819520a258dc8529043854640627d4c6a92e26410c71b98372a8a15b4239c67f08e63ea49fa937e8adb60dc2b685eb2cd25492aa2c2d90636120c24486792a8960de876966f2a495516b7f8145202a0794aa2862b0512549271bcc1f1c6e60d65148ce315ca07ba71bc2d91c6e1222821c6a9208660cec189733ab8e094a821c6a905b20c6c5788803067259eca0684832d9a19e439b802d30660654b3788b920a253f43e19637054623746919043275e5a0cb995833adfe092caa256ff83c63e040e79014aa8b051480a915b03ca5bec05e4af18d525514c188af093b35bfc2fd89d8b063157c00e53e5814202b405793e523323eca112c0ad044a4042c17c209233a02b4116582d8bae3ecac15d19d08e12176a64821710b960a62ea8f82b04f182c3cf5825857a4f7c2b6837ab047384432a581196660efc5ac5599ab3219fabc8d795215a0252b8dd1471d66433c2a75599841e42aa71bd11f1c6d4c6e0498091002a4c6aa92c5d50ca950ce0269218a747250c6a4854ea23f010488f971aa67f59c47d952c5855a3eca939c7b51b2106260c4818f095147f610b8a789b7321946dc82351ba138de1568e369787544c5e14b5585462d52134c2692ade544a8e3c21717a94046089811900593986b878e609fd7181c8e34e61a86617d25e1ca150966285a5a4cb9117be0efc5df4b318c1a181c59847e7832a2c8c50782a31cc11f0e3e18a6509fa28e23e1c50b09fe30323dfc6790ffa162a3cfc21727451d96781855d2a22561a246c48d154227e45628aed02fe5494bc8448d8aaa1a1445c8b49091a0adc3cf87c317b21d94939448d86de15545b88b4f16b2088476591fd0f6612343df479f856e1a142ab87e70f861d6c3cf9011177e4b145124b49966628e46128b9120f63032578c1952b312b767658feb0f65255e4ab8ba28ec307643b042f985f22b7457842f9978612ec5d58b4905f232425e1cbc319960be45ae4add89762b7245cc8b915c61a5c58048b98d321a6c64f4897a67e22e219ac897032a0cd446e57d1af2a544404a577181123002645cc8b18a90cd66c98334ac4b085c5b642fd845e363417e48dd832a2c1c5ef88dd150557b616b932c9e1704745a64957ac4a292a40ec2ad032a54c4a7e8f0b20a220741548e6d1a3e57b427e8956abdb29940448c0caabf3014c0843358a822074b9982a50c2219143ed87dd0f961edc19a955f15411da6bb88a2489cb13943b4558daad2153a9cdd2811a9219628f7c0e708a145668a595c704993ba61178fb2912f4d1c2eb81950a8254c4a7682ad112e57b434297d1242e3ba27f5c75924a1351616895b8998302dc1264823832a208c6608d452d9933060ca905106ca3fac6608a6514e228e452c939b150533060ca8cc09fd72d645998b4f16ee4e6c5b24cc1854633041238f5b15ea2b14571939b15d933066608b0691bb33045bb4769a3de299451c8a59141e29f44fc8a832b1a0efc34b876889cb0a8cb128e611fd60adc66088dd22b213927f5c4b315c53306660907b19cd39865b88aa116b22ccc5bb8221077e02247f592811cc12d561528be296735f94a6e8ea29653) (ReplayFast.packedGroup 6 0x28e46128b3317220d8c0c8957285f3264c107c09d0cf654442c5420d830a0274160867d151630c4044820d19ca1cdc1078c7906de0ce4b1b8e5527823f4a107d161028211ccbae931b27824d0c17c420d830a027415f867b041a31e43428a8b186202243069817161e1fb419c963717ce4d8c67994730b1608bc67593c104423972106c185013a0afc33e97d12a22094c243975d023a5c1c1074185841a061484f845b23aa46e43fc8afb2d7e51ea22dd76306722b94b75856d1d4506160c2809d0cfa4582106c09d041a0b0415f867d032a0254bc781952dd61fec406860f0a1e5b7c1f79159016e0da60c384f2859f59347e4420dafa206520c2c993032a061404e820d059e0afc33d937f063619dc13a940f225e37241179828841b061418d83390bb256148374185813a0654be88992813b02740138015012606141068369243e58dc19c944b0ed2408ca2597132cd2400411a85a086d3027400a8093041a06140c087ed067258dc1c48029004e51cca3f86790aa2157ca7e82532906454ca7e963706720604049838308b630c463c83692045116e45c963708b613c428791671012204434287632efd116eb1b87ed12ae1a14a614389855a2d546c98d2321ee39bc1c48b90841f2a2c61893f32c1a0224719420d830a027400a802706720654106921f041e116c7ab9747049a44bc053909f222616cc57d909088b72b9460f857084cb2beca3d86e917e5083e0c284e5041b02740ca8185229a02520d4c31b05b1061604e811723ed02760c281a9041e099422d8119113e083404e45a18702512c820409daeba0ce4b1b85a103021b54b438f432c6e0ce43f681810d961dac1c0944b20ca5c240b696872b2a3d0c40483812896424479f912f013a123cba3925b241a356465245a1951630c439b80891ca90836b1b83390fda0604a39820d055a2d546c98d230d961dacaae90f72f31116e0a081210096116cb438f4306720c6cb1b870320ca3cd4b8e836f1611116ea3986a884cb083c0d4818515ca264c08c889f0ce2264c0ca8119041a427c2d9420d812a4bbc6c69523299635a48c985a10c660832107c1a92eba061408e814104ca116c2d4820f08e61dbc19c831b2c6e39dc79a971d011224fca7589f88d530ce418d82ad0f5911ce5458c3127e61cdc354420f841e06140d4826508b616a4231811d0636065496684732bee44e4936926115921b963288da8841f06140d4826508b616a408f889f041d0b9ebcb9454841f57f42318195259a45dcafb820f0dca0b9a2d4c5a90f291eb65aa9637206516a608e85a88f2b4bbca958377085116a6a3985a924da0c6c1568da88edf2a84507896f16da2d3c5998125042e1aa60448e3085f32dfc5458cc927e61cdc0bf8f0484cb06140d48265023a041c19c831b05f258dc4008323842e3f2217cc19515ca0c6c17c8f57048a570a17cc3392cf6307c2ec8ea3162e41ba132c18528e606a408f889f023a5d74083831b05f2207498485a10be2025487d81efb0022d320d4c18504ca07bc19186a903511da61c0944b1fa51cde10b8ce483533d0c0c087ed2d0e1fac8de878f0ee61b54b1b83390702512c7e987372b2a2024a23850f0c1e10749cd8e7f03521886c0997988353183c31f858f0bb615947ab82452e26421c8008675050a13cc310817d030e1dbcb9e81a91da51cde5878b7f1c8a2f9a36ad6370fda3d0c19c82ad2bce2d5410b8fbe8d532b9484f85b30ce32beca3d96c10d5916ce8dc978e8ae315c457d8a2f2ec62aec5f9947b101a4c0c154935f0a1e4bfa2b8cae50ae115b6360856d1a3515c67938ea323721b0468e856d842e2dba239c6270aca0cd632a97c9290a5622191c3390aba51cc2c582ad27825bac685832303022d546c98d2321ee5a52191c55d0b164f0419c94732dd6342c3408ae50d5a1fc43fc877b06461e3cbb18abb17e64daca3d4323a8e62b9435687f90ef61fc43b1855d0b165bac5988bc30646183c3fd978e864706549e083392dbe09141919395066907be1328339030a59ec0c68a290ada3d0c0f796372d0e11cc2b894c320a115c6b43963714520ce4313939b0702512c7e98eed1cfe3dcc13181970ed107be0c282650ada28a4572909f03dd15b6514967b06721574a399451003a162ca9185a12dd60fbc0ca94fd08e50fbeb6f9327049a02eca00438981122892132c185268e0ce4b3d818d04ca1f0cb1b83ef2d0e120c33a84730712557c82884a38d06530a239c2ad16aa348c87b8bbf17ce2eccae48b9087df51ccb6682ad16aa364c9e08e6f1ece348c76e819721ee2892132cae5032a09941f797f11e1a0e221f7c19515ca59ec24186750712307c75143899b924434ba34265832a2b94a288cef1b1a1ab43fc877b1e1a06542b2826521b6544cad74265897e1fa20c2c2650d52061422d84a307120fbcb1b833905a6512c83243ef95ca0ce435483892eba11cc68582d320ca3f2473b83ef1d46085ca3e43ef8ae20fbc50644e9aec62fcca1a8bf089471aa40c2826508b6128cae3982b0032012c3df981a89471aa4132855f2996025222dc11f2b0e16cc4444265830a0b64132845b067213a4b1b8381094513a60c282d904ca116c272c339070211cc251c6a91006175484d83ab212911ce3f484b52975116e0c282d904ca542c0c282d904ca0ce418d86a908b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df23dfc7232ff63a8a3d6c61906951e5600b822e8edf132c64347699e06118c46792b12de11d967818463233d026609c80988ebf3cc4bfb854887ab148c1ea930a8e07183cb6d46d5897e2382354d645090119ee3068c0a8ce312fc653448588c21212335c4bf09ae26ca314c55f0bee18a4b6f46338d761af465346218996319a2d9d28920bd16a605d875e8b4321946dc8dae8b13089c188457188c20ddcb57837f06ee29da214d761268e233c1aa842885870b0c90a456d8d4a44b4440825304a243b49ad820b0176536cbbe849b250913d6b5a858688e7135cbf5445b89ae5fb21fac6a72a424cea1b4d06720d60ec46ec43638a160fd2112cfc91fe208d481941ef83c6079431541858ca259b4a86411f8cc63942089c3d325a218ecbfa84252d150196285948a803b1aac0c282bd023e07bc352855d28e6089418988a50e42044c2c592e921ba4aac190901100ca464cbca97af12324ed43898433003a13d428788d7187a302434495b08643089c90a94a32bde04d49894225830a07bca39855d023e0af4355868113265f34bda93dd23aa1fc43fc877b287e39a442241ef823e0614355832106262294390811308e6161c2c585d708b6542c0f7836906ea111c990822506c50da6355811f2f1e061415e8369299646e4c0a8a2883df15b40f7968d06c515b6a9181f688b70af4aa4845a8643047c3558321012a162c4c995bf1c920c7430092cf2d122a12274d65d0cb11396048940327350d26b8c93aa8643061408f832109ca0d2427495bf2f9a392430091d523721fe43bd943f2f364fbc9e444e98d56047c4c94349a81e047c0c282bd0d56175c1a48283045a02b405d89930d4e43741d084e91ed65ac449744e989d230a48dc4321823e061415e86ab0abe4bbc2eb84e513264f74aa482cb06425a34a9191591b75139608f97b488e7158c2b08313114a1c840899011305e602a112cd2f02ba0894a30830688b71c8418981370e26466cb0895d707134b240bc43698996549a1b1c547264222bc0f2858908050c867249321260234bcabc92b50a1e48c43ff41ef87f2192c993411f83de3b9c0c281ef2d9a047c08b92b70b164a9c1904349855a60b20f7c349030a0ddc0f792b7265a47543fc877b06c62cbc26b8601287e25fa1b1d1b9064610a49a34349830a0af42af93df03de4adc99691d50ff21dec1a491b906c650fcbd9436389ae280c285895c8693183453082a323be0d22191c85b0646544a1a4c60d271a4782191d803140907be0f78ee703de4a9c0c292b703de5b3408f81170b160c8615e8673233a60bc05597af27cd07be0c292b7265a0af40f786a50aba51cc3b293df064107be0c292b706ee07bc99682bd06461184b57837f06ee4f7c53b857d015659c49f24323864610a419184632f3d0c8e4ca8c2d0d5a1fcc4c341ef812a061415e855f27be4cb40f786a528e61d94190ce2d1f4507be35581850abe025497782bd27be175c4ca940f03de4d1c16995af169a1ab43fc877b23c2074c2a7864b0ca25b7c9c88da885f32e4c0ea899083df025497786ab0bae0b2c0c282bd0abe4f7c0f742cb8c9643ec99341858d56046404e932d030a47543fc877b0596132c553943f15210b2e3558119013a4cb40ca855f030a132c8ea87f90ef61fc43b1819529761fec30785f3048a5d1413e8b12830b1aac08c809d265a27c43558119013a4cb434786ad0ff21dec26594bb2a262e9208cd7950329027604e81850231083610686c11d4619943cf420d8f8a2a8a08cc2cb0232475410687ef0ff21dec17c83212a2651ea190c20d06721e8418d832285f330144f9947d273a2b0a165c11923720ad6be2860b23aa1fe43bd8c1f032a0ad416591d50fe21d8cbab9745048a3d5c3068c1a8597544c8b842b58c1a2cb208cd567056a5884bd397812ec61a3c35687f90ef61fbc3ac87f10f6a1e8495383650af604641a482352d9d0ad615a86c12ace3a8c332868f158e2ae44fd923315fd0ad6ab38b6f164a2a8c5088b3524661a3c3358ea2830b061404e82b5032a08343fd880d0c1e143cb6f80952b8e45641f7914d016e11a41b442b5832a4bbc6c68095067202743d0831b281e0b3c106c51f151e1834a7b4185830a5d8c34081951f0a025497783651b1a083436082b5158e2ae44fd808905460e3430683bd0d9649d43ab8f4a856b1b0434786ad1d461fe43bd82cb2a260ad2165c329056b18345c9420d964a2a8c5088b35054618340448fdd1a02340c6838237259633d20c2c09d0f42065497797d11b1a02541bf8377067206a418d940f022e0dec6b4824b059e36a403092a322b64f0a08ccb2512e25264508409d830a046417c809d041a0604b1b96870fda3d0caca88bf0c1e2024287833903023d0cb4387ed0d961dac15a838128961da483a91fd05963bb4b128321032e064473f89431f3d0be608c8185013a19f48b0963706725a1c18d8d2b1f92085c381420facd259da08cc18505f2083c1069595013a0b0415f867b0cee19f408c83392c6e19ec0c083630b164f041c482bf28e608bc3f686cb0ed6188433d858b05820afc33b867d1eee010416382ce87131a147548d0886c758dc19c87ed055a2d541c48d2321ee3e148eb8be2823358dc19c94fd1b26161c2c58f7728e6363408c804106c63b3c6ad82371d890d8ea7e860d158a) (ReplayFast.packedGroup 6 0x14dc361879f11a659ec3e297cf2d562d6a469c1130aa252c23cfcd91160515ae19f851f065a234a23cc68315562ad454689e70c0616ea1d3c3a70d760cfca8486ad0ff21dec132856f0ad62ce413e847910d515ae35d9509032a0f4c089867926465c2c28781cb101a1e7c75e93190a3d0e9e19f856f0ad614d435d86ab2a121ab43fc877b0fde435c2e88265032a0ce48b49389074e0cbcacd8f09289a5f0c981909b0832183c13d831b0362033c02c89ed028e401c4f9860b033e08d47ee92591fb2066c16a8ef2874f15ac1d3833f2a121ab43fc877b0fee1bac4358a9b2a3d15ae1d386bb0d560cfca8486ad0fe21ed42b785d12fca2644156819506723a8c58b898d209613fc1528bbc874f09940ca833f0d56044c33c9345079615ac1d385512a121ab43f887b50ade174443586c90ae60d949e891b10f151ea639a8dc68a6f36445ed433f8a6e0654132833f0aca37844d789f113fa198cba886ad0fe2182c3d449fda3aa1fc43fc877b04fa1aec23c94bc93e353744f88bc10cc61afcbe749f1a9ba21aa4d7c5650c4e111c0c28658867f14dca8486ad0fe20cfc4d797512cf652f24d7c537067e26bc35595090d5a1fc43da89f10ff21dec3f790d70ade17540ca82650d760cbc784944d2b3654fc307829f106a588c4f689fd0a3a5b943d08c43297927f619c89f3a136164480349edac1608ba19fc56f0d5617541328195088e526c9fc969116a24a8c19f85c28a6f065413283d32e8e54244f683d30ade1aacba385d52d221ab43fc877b0fe21ed430589f113e614dc4fe935919a527f635687f913eb1dec13e453794fe29ac29b91b893e70f4c02e836522a24f444078017002a4dfc33c97a493e336442688bc493db065413283d30ade1aacba385d52d2226bea8486ad0fe21ed44c895090d5a1fe43bd87f10f6a36448f089f503b22bca4c8cd911561205ebf992d10ed6183c40b498d8d1e1ab43f790d7144e27f446297a291a759ec54f8aa3152a180c34492de918b159419147c7a89a5f6c784479faf8a594c74b46638cca198c3478af713f6182c282879e8d871b0c36497ce8dbb118c1e98d652f4a0d9401397390ae511e623c850509f227ba312c46308ef4b44991860f2bd50c8e8ea87f10ec64e947da9744856b118c3e342658ade027410882650c161efc60c8f95170e5b048ea4265813a08443918195056a0c8c60f87bf04ca2b1c51d84770d1e13fc3568c0f0fe21ed43124265813a08441918c1f0f7e065434491d50fe21ed4132862510b628dc4f6832f0dd11896108857b06ca595c35583d508c6438c2d7934329b205a42ec86dc86470ad404e82110e4606543058323158e28ec7ee975509fe52a46078c27298e234a191c09d042247548dc87f10ff21ed43bd857b05ae0d944f88a0326860c8a23bcac72ec63f7215ac09d292a08444d782d105ae4cc457283390c121efc356850b0fe2147c3da8e7707da15ea04ec01d056a0f3c5c48a31013a30440ec8c232a862cb204ec3cf003a0ad4611809d171228c48ea87f90ef611dc5f692b72932263223bc3cf003a0ad423b84b517f511de04e83cf003a0ad417c84cf13190f3e23b801d056a0f3cb1091d50ff223144f943cf803a0ad430683cf2372326434686251d450f3e23b83cf13fe283400e82b5032a264460293a92991283615a801d28fa27fc1e78195132211da4ffc9ff079f11dc15a801d0c1a02745308991057a4f7c2b583cf1419298615a801d28fa02744c8d1b9023e29ec4c882a305f2422c4e8409d8d560ce400e82b51532027451ed6712f6d26468dc811f26b2333a40bc8192899189635d8cbc8bdf5d5c58d4477803a0ad45eb86890d765d2c3068ea285f31c4c2f782970c450ad631282b5256e11dc4f888171726264417c86f723c219949f148178c16189415a92b7057a11dc8ea87f90ef61fc43a787b52372205c51e819d2a8528f6a4c895c941b6094998481790b6085c6c88575102e2e2a08fc6810ee61dd408f878e8c4b18945178a058c16261a4ffc01d1839189623b82b50c1627fc5018bf72ec62cd43608ea3096a133ca668c030c4a2642501d1d523721fe4a3d85090ef650fc59349ff88ee27c64ff8a3b23aa1fe43bd943f142511de4d7847709fa142c15a92b7057a18244f897a71282299c10b94a90dee205c53f49f1a3aa1fc43da860906d64ec223bc9af056a4adc304847706ca4a9c4f4d1b90cd5279604493c4935f26bc28585072ec651ec5008947a3aa1fe4462c77b287d205e2a886a52b0d1cee28587be856b1cec4f282b5102e1a3c35687f90ef609f4462481793d22b1c55d89ed23aa16bc3fc8a8f102e251a15ac73b056a231646286ab01390ad68dc801d0569279639d8aa51726475443587ef28f62c4442d486b8c1646e239dc9af0a161cec35589e50d1e1ab43fc877b04fa21ac04e49e58d56212404e473b8e761a3c4d7850b28f6216c3568a270fde4e744fe49af8c12261e10b87be8e77182439d91b915711ee612295e888ef1a0423b86650cc61ee21dfc089077e3a32371c6e32685255e1528dc092330af4ae748dd80525c8a161c5690585235e245939e918f11947a248b98d764eba457c6bd29252226360937490bb1a9494a47178f7a1c5a422c2872145208e6d28f62903b02ec4f2480181ea231a3f3c2a51ce91f166638a890b76)) (q (ReplayFast.packedGroup 6 0x1600280ab015a0cdc010814100264514011822f014201fc04081e705a6207c78a8e911a7a2124427832910a9001616887c5000a49b4a078488800b1f141698b1f268e001418d8095090653ec2338651028214ac19c8b1100c2269c7eb8def04764122592c9a715e12c7e00287c505a612249a395a50906119c0a08b11100714ac19c8b2e800b1f1418d8095000a523c4018445088e234c930822f05a63ab424193470ca219e4b24937f04a6352419c8b1100c21232588c33908de13043f448d385a61222401c7c51a5e55e405380a905a64d1c46947c58f8a30d403980e1281e2c423e2cc350636025400282c7163e111c3e28802963f2c5c1c08b26962f24441d28f5f2ddd2bc67eb8def046e40123e2d321088e4c049448cb1205a4abc2018d2f0cb21f141e9863c88df3a640ac814d1ae9044e0a681591afd02561688005012a503c2e982d308de044a4ecc0151c4911be2e98ead06350df67ec8df10476412a089c283045e4b1204ac00505a6122461a945f0692174c3c54005863600142e682d126910016168837d0abe2c5cad2831b25de1abc0028c35058e157c33f8095079a044c31d90fb1a5e1f142a34095812a6034745881c800b503ca88837929964f04002437d85a20c6c58b82d316620ab4a07837d05063ba21becb1705a60c6c59886af0afa503cad282ad166a46ec19c8635163e2d6c1be83751e22474c23797132e223bd4592446fa9820ab458f967d067218d4578825308de00b407f81031672074c77a806113b2240c69a914095e30ce40139505028209446588af1164b01845924b5ba81e56941568b35237618d4a91914d2e4e08bc1298141030e2ce4944922296730ce45788061171a3f6c11d904c966b18d47038b1f963e56d2598d5a5281e0de49e080050b063ab2002d347055a0ce42418e2d08ce07ac227852b02820014597c06121312cb6053928a964f0ce459348039bfa38043578802962f0b4c2448339162e5c647af8b27a122018426694ba964b41347ed823b1be52c5e61a8b118a8e153cabc8911279d2c36ab1892c9613122461a4b03875e374a57dcdb91f852bc6a608e911d7207547424aef80d2305477f8d57029a3cba002c14b1d22363c1318005029a34e224ec0bd2436070c24e48b580a601646ee4891ace2020c45a892711220264196904281333d4448d404995de012410c80991c412bbe15e82d90432086c04c84c895b73d7c1d2937109d12b1e1518e7493fb33949aa8f6f16d927b6889817a88970af435089ed08960af44fe40998cf215843539127013200b24d7c6a7135d2b0e3038b8e95774814855837709010edebd083b694cf4a8cb2e853283ef157cae3947f0b1600a40fb4105858a041204ac55f14ce02523e2d5910f892ac6488970f07460d742784aa5adaa1b42471ccf12c1a238c675400b8abe002a2f1d08f0bc5238e2ab88e28ed31a4ca5996f5294d17ae6558c9f169e3294b078bb2829f43b42f5814f283d15c646787690ae12a8e6938d2484bb097480d4a9b8c1e2a562af92d0951b181c30c8a8c951f181c546d3972a952a2693e95a50b0907f60fe8494950b1a84013849525e129de2b28e5f25e9299ea9191c4947b0dd41be91269477224449388b52f5e0cb451e46c38d4a1b0a2e8c5d116aa0ab451d4a61822e47a251dc6351e3a418a518c50b2ed928462ec8fc6941b18ac32947a5865a144c191817f0f49280e870969893ff5f8c4b7490f988628bc3648bef0d22243c3d98f1921ae4df48b3860f0c36143c2dc850093db0af44f689fd85b21db4b239183270e0c2c05b813e93e31544b20444b8896045c45e917d2c8d27b665b844b889658f49ff964688970c2c184844b1e651016202844e82e300140b882631db126be16296ac888302f431594712c0d0f3605483cd08825a2a2f0c55326ba5bcc2f048ff8272484a46fc8ff11bd264621b9560931b1aecb74498786d655b2469c5331d5e02f2435d68319d5217e60083951849203e8e48cf089f30f4c8a893d128ce005c40744bb8a0a13e425d8a4e8f8b46bcb45410588da04123cfd1b1295d04cebd7859f02651ba630186132ff11b7605b80b90c791b0e05d829b26cd198e2b28de08ad7038c119453780820e1a23cc3d31e9110c621885f087a30f4401644779c96322a1d3c68926bd0cfe1e99760864705fc9594265a59e05da106c323067e0994331820c867f0c8c19f86832cf60e9c23b868f0d5a1fc43fc87630ef611e4301879f0f1d11e65be8f7d286111de191833f161a27ec577860309fe261a1d3c33f15721a3c29b4265864606541d38565067e09949688279268a183c1228ae50d5a1fc43fb87630dd611dc23c97f31f962df223cc76317ca2c94bf09583064a217c0be919088ef2c347e58ab8841b0cfc35687f70dd61fc43b187b504ca06541d3856504f20914968860f06461b0c36e95e108ee11e4bf98a110a12083223ccfeb17c911de586938115710c8e23b91d50ff21dec3f88689032a0e9c2b2826525060cfc341856f22d211e41918b6b23725d2458b8735101a4764aac95db09fe1ba45ab447988ee47543fc877b0fe20cfc43584790ad64744a8f4477832a0e9c2b286ab04ca4b4423b860f08c611a4b7587fa8f3f2c5c8e8453797ca289c5e0860325bd0e9e1d3833f2a121ab43fc877b0fe21ed40ca82650d06) (q (ReplayFast.packedGroup 6 0x49e0938bef28365ea418f84f91ea64f6c23e87d921ae5734a1544f9a8365ea418f81272eea4fec10b890f285511f65178c431d364e0454d8500824f506c3528a2f18860a8cbd49379063e527418a82ad0d6e4fec10b8fbd024e52d4280856509f10c7e1118947285509c64df89c484c329dc97c4001a726000212fcb7119d629f4138877121ae1dcc3a7825f303a30941308bd9065a085c151860d0112336c47e826d0cba091412386d10602339a138d43f17b1097e130821117b20cb4360943f042e1dcc3b88cdb0ec6435c9968c6b1d56097c3009341063e339c0bf866919762a6c368426197b20cb453e89f1287e0a8c3b987710e9e1d8c86b936119ce213c75f8c250fa63344138860b19b6157c1308267048a5b7c13c860f197653e40bf948084c32f6453e89f1054650fc3b9877121ae1d8c196874f26c2339c42787d319a209c43058cdb0d923afc6128799010e098494d9341063e0d941bc81970cde11f2138c74f1d7e30943da86c11d5609c4635808725360d941bc857919b51f4e5ec8a7d054650fc3b9874f1d7e30949b08ce70ee2435c19685050fa6383ca508cbb193e302c66d47d38a2605fc3e949f197b20a8ca1f87730e9e4d84673877121ae0cb448a8ce9055a4314303824504e2021c4f8855f2dbe49d4307925729f2513485295a71c422c024f8cbd9287e1dcc3a78ce9218a091430382a326c2339c3bb86eb0f6a336c58889f10ae9303e691976e92af1aec34189569817157c1e984692bf11c0e28993c70e0642a2602c32d0129300e35d94c491ff118447f912a97f71a4c30994f297ef032492c4bf38b060e025f8c4a5095a11b491d4b938d322e4a5f0c96f13c6564c4c14b938d222c3a0a1cb9302852f6e27696fc9793108ca5f4bc399fa05c60b88ec097832f041d983af1b392f067d683bb1b352e4e1dd83b3212d06de26e81b6971f3f4481f82631cf90e6e012839b02912e36b6f9327221a5daa5c5c11d10ee120a5c3c6072a952df688c86b896df1a7435b4b6b8d2a0b84aee87d696b715742e4869d29ea378c05d8299073e4ff259cc315245e2c2259ad6dd1c1d2cc6889872100e52cbe168801c964f0c545844b25855a3f9258fc33124a12c46305954a941b1a74a4e85cb14192c3635283150d6d2c2618c800495f717ecaa347978f2e566a506c839000a1aca43bc67510ed161615185848b6b36c41dd83af1b5d162633e86750b1116161528bd2885717fca4643d981ba4b22158c12d127d0aae04285b528860aac1ef83d9015202e450642ab8b6a196ca21856b010a0aac41e84ef05621614a67855d009a467c8c2966b07b610aca144585856216d432993ed0b0a493c88a8b089483145490442b18b6a161c9f6865285570ac42c3808505561ff427944b1948212c2158d4430cf2157ca9784f2855713b474582b10ad616d4042865323da4fb42c28355009a474c16b90ad05565aa425095568ad716d4042865b0ca647b421593ed0b0a161ca00835507b656242b5968915f65c3c292980916130b4459f456b89da15ac2a54afba2b6152a2dac5b515e1080633f8201020246aa578d46f29fe53ba2dac41f252650042af97c1268e0b5c97743eb85ea162c8c092cb0cb10bd692091150cb10ba614c82f50b6a169417483ea95df1a9c74f44ab895612b4234959e94ef051cb8b96e503ae2f124dfc9bf03ae5f9c5e443ef862a4bea0a7c14f07dd26ce24b880492971a247514943a80e4aa432949139bfa4aa43c548af83fe09349b697c72cb521963038855951e3ed4872484f8cda1ee470b481da4ea20748a548499a2a250c682481f89fa22ba1f6c6830c1a1ed43a7878f1b7a0fb41384401a25e3d7cad284009007091c4b747c58b464dc23c2d78f2d491b6e353853288df11bc36d8785046a36e42488d6e8f0b36bc2488d6c8db7219411d82391e35055e74886db029a055c6b546db9d2235346a84639854a0a8c5d0448d854a0a8c4c0446f95f6124478f8efd1ae109a67a08784831b37f4bff878a800b0b4400241439bd60ebc6f6414185460a945d84095854609a2002c31b000a1a7435882c7000a0c6c169915d0d3a0254b8985ab0b3e19fc0a0954d028601cc8a280a72829050e19c82ad186a4d1c244852b162201844d38803205646ec85241418636001434e80950b3e19fc1698a770b565c4c8ae82ad0b921f141a4814109124d1c19c980123762c4403090a51a7e0ecc8124141867205042198b1100c242444ec92772376005c11580b71962061c24641418a8e5d9c48983811c01025618d800505a602540a0940f161105062e4915d0d3a06340a0814301fe005436d9139090649dc700418da2ba07ac1568339186a4d1c0c6816b00c10636295846f16490256169831b000a457434e87c5069202549a384830cf2119c0c68638891b11bc246463989124d1c19c98012ffe46ec2e2860f0c7210cc237881f091b38fc246481f83a648dc5788f41129626cc89d8976812b0c6c16980050b921f141a48094891b2c3449e4095a2ba1a7419c8095091a18e65888060891b5ffc848838124ee0fe48dd8017055a18e42e29467215e123231cc6790aca4d6c246409586720ab42a380950a9e55e4ac8838121ba3eec6588479225e18e440f8aef00c1207e63994c12b6a11bcad6861328ae25523e2d6a32a0d025670093510a8d) (ReplayFast.packedGroup 6 0xeac20f8ff48367026476680bf083e0fe47f9847b07c60d6c213816909ce44bc04383bd02b611a40d98ffb03be23cc22884550a6a0e4c37997891f111bce0e3816329e111467fd80991d9a3fcc23d933125364574a67937b1c164c741068c59077214f46da81631f1106ce26c80991d9a056c24f84ed1e463d840d9929c883f0d6c213912f221a129c22843939fee36d407a8db5017e107c1c986f308a11c368f98f60872736d41c986f387f21b921c9cdb5013202fc37290fb268e0e4c1a646e587723fca1c9c3892f820e4c1c0441b884210221c4c6e5013201342c18389088e0e04aa7926125c90e262c19119071108167d782631fca021c64680bf04090a261449484878b3fe41e283b51fe50f167fc80bf0776265a14dc0bf25910a4e05f829b25920a4a14dc355084e05a4273912f013202fc14d946b019a159410083c51ff20d34a39933107010f162198099121e4cc40208382853702fc1fc92c9121d08ce03b80991d9a056c05f80ed0376468cb2582730e1e08cc3798d791f110a4e6da829305360fe4487429ba25e23cc8864293a25e02fc1dd8ff921f60fe427696892c05060e04c8ecd01da0664019815b24de568a067c0991d9a0644077815b078a49546da848f1fe5006e05f91a7083e0264766871d2472006c7f290f5051a389a00dc0991d9a03bc0d5871d0306136405f91a705363ffc0ad80cf1fe20a4c00d8ff506b6450c9ab85652551006e0d5807900b2106c00d429b82b60a3c14d8fe5019e3fc2247c35500823a221e2c0991d9a06ac6c18ff9035a41c41dc8ffb1fe64af420441ad8356026476680ef1e4606b46da8f2907721c747f9818309b243ea0d6c1d3013205d47918ecd01de056c87e8ff324aa1c143869743251e3fd424597fc819f033c90841298cb644542c340f9a362396a04cc0991fe602fc1dc8798813303e47fc80991fea460420740f981320ebc7fa40eb9b8a153204cc099078a36d204cc0eb035a0eec7fc8899248a026423f80f9088e5d641c440f9a212108402580bf2382114c2e38ffc81d702fc0758e5b132e03de8dd80f587763fe2075c35301e63c8c07a8f61036603e407b80eb035a14d40ad848f02521c443998dc31f1201b46da83bb1ff23ff44e2c421100926fe2ae9078932f4b246da490f9ff20eec6da427b9ffe09ec7f2484f84e602f240bd1bb1cb50e262ec8ffc835b06b41c4937b2a1602fc3119515221654641978ff124fe0a8c7f24389a48a0e223ccd2911b690e261c48ff3035a02fc61a88170f320eac8ae8ff507460e9435a801901721a848898d4e902f01b43ec479987123fcc1d58ff50f321f661dc8db48f330e247f991070dc30ed47fc4543875e3fe206ac5d70baa194406a4389878a36d41c4840987663fd21e2c04b017e444a1c9c5811f050e2602581ad235a0d4c1c183e307123d8404c802701ee03cc79183930aba41e4aec869d2a150e4e1a9815b09ce0e8c1d09639249e38247fb848b017610247fd928f09ba1c3c3c383c5049e4ef204cc099009646b41a98383017e24bc27c918b2f5a17242e38b55164902660258353235a008c0418021015e4e9cbca94091fc20e7c7fe85c90c46065404c4389817e06b48f992cf01ea012c1c48120835b06b41c98ff8891f122c247839f085a3fea1c9c0bf076a0eec7f98db50096444a0d6c0bf035a0e4c7f9926503250e4e0d680bf24ca3fd402583b3222636d20d6c0bf118e06b47fa84210726012c23f837902d2115492f9113087f1b947c14393890219d433e84612ffd06b646383931fe6120423081ac87270e4c207815f21f90e4e1ff8e5b087e02fc2a183b3072636d22a1c0bf02f2490c9658faf04c63f9221fc06d081f0ecc6da41ada1f2064e1d58ff482b702fc0a3815b1f12064c0d68db4866f02fc91a41ada46a35f20adc15b1b6a064e0a38151817e01ca06ac5831b5102fe3cc8ff901520eec1da83af1b6a3fcc7fa8ffd01be035406e835301f63f9472d8f89073e3ffc3208543091609ec05f8ffb066e06c4402840f0936015479140bf8f323fe41dd8db501be3f941d78ff51ffa0ed47f980fb1ffe09ec20880a906a60e7c24580dd1f12150c06a8e5b00ee190405f80a5257a3c8c02a8151035a10fc370925907ce3b340c98ff6866f1e647fc83b51fe60eec6da8041075e3fd41a980a1224e03747c485430a9a0cdc75e8ff0881f1e647fc840f00ee02fc21f957107c60f9c26c910d1fed1b860cc86e12b450cde05280a70142449c19b47d784ae3eba3e9c3b907663fcc7fe80fb1fe9064e0c98ee31ec11e6607380e101b6396c6d48fe5014e09648a58fe08cdf265c0ec89308beb0f4c198866f0c1e16e42fa850f048a1f5c8ee97448ecf0ca48e797f28deb1a8415e83150dea405a35bd4b71b211a6634c832f0c3253e2280c2a5042e4baa23ec6a12ba9088e2aa86c925da19a43b34127824e11f49fd820d04461f4c7a98a2f18861e64307942b295a506c19786b70f8e140430d8bef0b96195414f83450ee61d8c15797a88fa71e64307942b145e310c30c861317de58542804799a83650ac09394ad289a1ade40c877b2856049c13e94ac8cdf1a5419886d110221d8cba28e150fc113e6856801c88fb50ac09394ad145e310ca0d847d044606542af88172f5111f623e8df717dd11f609394ad28365ea418fc2a3252d)))) (q (q (ReplayFast.packedGroup 6 0x316c34a94f91eb6183c12282472dbe3152062c035159a182c300860d0c0e314462a8beb18ae03bc62c85cd260a4a4cb168c5b07f21a5432d829f018903be3068beb0c0231543058c51006a2b3434782a3018b2b3459d83291eb60d143b382450ee25b7c86b8c5b0c1e57c201acb3b006a232446681270d82031462b8607054e03bc62c86811d46047c8dc97b916f24d3c3458fb106561044b6290bc81df031462b82a70d82049c18a82ad1a3e3a841968c5a818b1b0406281272eea52746288c530193154cc1340c598b2251c62d4035824e1af430080c9006a2cecbba949d18a23f346294035967623240938c57006a031462c4035854e091c30086bd0d021f7c3f586cb21ca3a8c08f934f0c2a185c8de87c90eae19943348fb10bce09b419280352c9d032662c894b18b5031662b82a7048e176c15686f4818718441548360817f0a8c19794f881471264b92409f9f66387404cd0631c1a08ec7ef4097ac6e41ba040c62306720464448403b8d162e4a01bc1cb17b618ac993400fac6e3e4a001c00f1b6a1b940078db5006e000c245889901e9000e1e28ffd001e00dc05f8421000649941c48452800702fc01b97871cb62264210801b1fee3ff407d8fff082e026476683e300063c8c95e849b1ff64cc427891b30076115429a81b301de065c0db403b801e10fa001c0bf006e5e1c72d842100363fdc7fe80fb1ffe105c0078db500063e2401d8ffb0a8a025a01dc00f1b6a030404c8ecd0062056c0dd82332c963d8438781972f09003e14d8ff30dc2460401b842100063e2400d80991d9a056c7f9847b001e3c8c0e0816303d249ec92384892586396c498818f032e3d82007cff3017e46a47d780f901323b34076805508f6006c7fb834f007201f40ad80810076003a040c01b1fee0d3c1f480991d9a11ec01c808104260dc2040c0991d9a03b423d803902b61dfc01dc70b021d00de01b8ff500063e2401d8163081d00ee00183371f1100de7fa8f23092200ec00d8ff71fea00dc3878787216e13640408ffb09ba3d840018f89037e062a040cff500063e247648542806f006c7fb8ff51e4600ec1a88413013e026476680ed00b201f40ad80bf02563624947978305b63fec7b08ff123523ebc01b808107861e2436f81f523963f82040c0bf010242ec00d91cb2779027e2048db4812f000c7c4815b017e032488e83ff012e396c06096c90e1900ee00d8ff707c6027c7f983e91cb600ec9df409f9e46027c7fc83e31fea000c7c480bf0146396c1d98db501923fec0dd80c3018a4b2c7f240c98a8a580a061c3b31b6a124404c8ecd01da006c7fb841300b201f40ad80bf2c96468c3888ffd2596025c7f2845320fa10947ff40a38356027e1f1801b1fee000c7c483e707ca396c9508ff28007000c1e2405387d243aa001c0991d9a006c7fb800300a63fcc04f8f61077236d496780f6813f03bc0c884dd1ae6508c9a640978ca2192c13d40538006026476680c300a63c8c076809f012e44fa04fc00300a63c8c04f80991d9a03b400d8ff7082a06c403e815b2346028c0648fe5259636d204fc48b09260542029c0c3230236d404f8f610102071c029801b1fee000c20a81b100fa056c05f853d0836213c5fb409f9b6a032404c8ecd00a6030c00d8ff7000610540d8807d02b613749a6871f0e32027c397827303ba0a84a428fe482a322647fa40c381323b340cc88168007074c00d8ff71ff6000c20984171fea030c7ff40f781323b3423d81d300363fdc0ad8f2302ea03b492381ad1cb5030e04c80bf0fa636d47fe87c5111a127c00c81752331000e1e280031ffe1f4c6da80c323023fca061c0031ffe1f4c6da8ffb07563fd47fe91b10f8a396c245849f03063c8a001c0991d9a03dc72d81990186000c7f981931fe20a1c0d78ffb00363fdc03e81511b6a014c1d986fd1fea3ca495e8f2282a303dc72d83c52482081207bc0031fe63fec0e980f71b6a05440d5d1bb1ff1000e00d8ff701323b340ad847b077236d40d58003035a03e20d9c18f1ec106b61f48eb48357006c7fb807d03263fc40d78287077236d404c8ecd2362396c06183e92f161bea0c9c1931fe61f6404c8ecd03263fcc23d8ffb00363fdc0ad80bf03563ffc46d90bb1cb602041f48eb501de3d820d5c0991d9a064c7f980391ff6074405f83c5084643447f081d300363fdc14081ab2166020403f8f611c7a396c40d83e91da106ae7f08fe524821f5a0c9cffb03a202fc1e2842321a23f848dd8e5b04b23f94146929f1ff9054604c83b5075e491c7f98ff5257a05d2086c5310a55040e2e593ac819f13641f0401b8036396c1de91b1072500ce1fd8d4880370264766803302063e240618199083e0f147fd801b1ec213b487d8ff308f65b8c791810d0a6a20f200dc1031f12107c7fd80991d9a06641e280ef035606b40e7801b0e1235cc0678ff30e6243ec38d8e9280371ccc00d4103820636d420481031b6a0ee41498ff282070264766815b03260d6c14d8ff308f60f1487c81b302a2122c79181031ec23d3492e928e8207040cb4b416986b6109c897816902063cdc0ef917e82070d6c213816909ce44bc0428027002a040c08084a91d0e5f720c9c0991fea064c7f9848f0a8505460b18150883f0ef41c980991d9a00cc0ad80bf018606c40cc853d24f20f141f1848f1fe6) (q (ReplayFast.packedGroup 6 0x171c048882d003600dc0ee86230db62374b8c81e305de5b1c16981570561078e14e8aef09324d6a0eec6550082173400d833906360a743d082d12e65070630780030b2240dc0e091a9046a17020e0c0d503f503a6add978f065a1dba051c1dd194901069908037808200dc2c180e9014506be1238c04835718048dc40a3814600dc020956901ee006c08fc6510b0615fc2e382d1059a07ec7af92a92a9235ec0ca8339000658dc0d540a3814600dc32c80412ad2160c16882cd15921f1444693690a8d028e2a3811f006e0104ab485c72cba4a8c2bf8533255e0b4416682d72c7e05dc05184a10cfd047e08f80412ad259c495787fd05a20b5c13284f6823f00dc020801b0b0655a4a358e00806f00dc2a28e352ce2196a01bc01b2602151c57881af006e07048a48327008248ac07b81d30036215c45d81df10fe047c1a341df90d2246c46083bf11ed070601b8eaf24fe19520d9c61d210a60445bb40378082151c0e08037036651b40f1801b260206bc915856b05ae596c95d861d1cf642347758f712956065caac41c18366006c07b8097832a025a01bc0411d5e49340d981e703820b3416b84af255e195401b851b00c241ba0d9c2d1008106be8c381ae81ef1734063d22f018e1ae2020c0411c52173491786730d66031eb818b08808303dca39804103c6031c2a39461036610b40f441b39f2e0f640a140c78082078ca39801b088e15140d98e97018e0596954910903bd031e00d8447003a53f4020854501ee51cc12f80c702ca0c4c256833904d2329465595a1231d031e00e804101f251cc07b81e5018e444c964803d2655031e22281e503c602f40fd815d018e4a3414b80d50ca9057683383b31bb103de00e804128e6006cb1b82f906264bec95b815d00da517c07b88410ca2192c0b5909d2d2a0cb43c241f58aae17fc2f1859283df1a44a7c41e9ac7214b40efc35f0b1507762ab81c7180232acad085ff0c364f4a0e3c6910d2e32aa0dbcbdf177e2f9c5c885570c36137a0d9d46f29fe15842c541af95e23dea0d4c61b0d2217fc40f88bf065a2d62020d2af008105ae81f8fd10476379a0a7c0ad015e18f2020c0410cb21ffc65881e703860704028c447003a5c64a39801b0c7e53f40a7831b057a0144ae3822d06221a9c4c94051a76601420a7c01d029e0af4b5083072676162c11680512a45053e1188da8808351cc01bc01b2c621b740f3401baf2a157c00d84472d1a00dc0e9804127f25bec75286590b9a42fc30781ef029e5b4c816858308060f4c2f69301244e007412f891902d606641698840833306a4b1584991de905ae4f1869117c1053e01b801b0abe162c074d22b2535010601b801b0abe111cb46915a806f4c8400dc16b043605ac3a3814f0036157cbca858b06fe06bc32c803703de264a01bc01b029e3a942af96fb074a05ac3a3801d002e125412f858b008206bc0cc804700960064bca80e9025a00dc2a541af82d6157c2c58047009601043a3814f1d4a007412f8017092a161c00a801b2df60e9432596df035e06640968cc1030d06be2af858b0b0e0b2c32596df089a05ac1bf804b00821d1c0a78ea5003a005c24a801500365bec1d2854522424afc0d7867d09e506be0c081d3049a1fb416c8cb1062605942d0846f0fd2217cb4a83b319f218348a0416b82d64414b739112835b142c30687a6833303ec2d0416b829e3a940cc81ad0a8e192c0b5801b0abe5bec1d281b3059606ba0d9c3a52c4e4f5c1c181b2835b05ac0cc814f1d4a006c2af96fb074a15140e28e010a66160c42082d3268e07da0b5c14f1d4a06642a7864b2dbe4e44993844d0a92173400d855f2df60e94bca81ad07ae149405e824b0366160c1c1801d15764d1c799816b08de26c20d9c55f035f162c16881fa835b192cb6f855f059614cc2c580b722950666977856b110906164c78089127d053e0a7855f0309053e2b5855f0bee4c9c326936d25dd006e0a7801b2482563200dd3a1029e157cbca8e21033207f4b16856b0b06086410792a705a20ce4a6b801b03575f7c6ec414f829e157c2c585870356192c1659627094d053e2af858b057a4f749ef86292b8e053a0d5c55f0332162c9d0801d0b0e5e5417e963706725a342a78d2f030a0f6422081e506360b3a0ccd66b1d49064e0ff818e8323085c57e418f849e540491e418b97ce33640ec8a8a83070b048568f1082b7159482c4151a8b20234a2e81f88257091c11141298442000a087d181025103ee1ca8a5881f35e54bd78890811f0224682405180a2086c10c808f021e03ea047d173011e120c47390aa80a345cc15e812b011e03e45a6934705b25b3424187c3223e0dfc9e098010cea19e423385870ca20b2c028815111ce56620a8c2ed05e633f44c1896f13c60a8c1968c0e825745cc65484c113bd043e16a821910a22484b9d980f090103ee24184890cea42ac2c186b111cd03e6bba8b4d011e120c9a38489274619e4233980101f2161c32882cb02e201464408251225a02dc09f805081f30b442c18eea811f0b5cbba8b4d011e49b408b875f28e61aa458b80f705a651cc42080d50ca2192c9c88ef52dbe27fc73140f785a613d207ac68b14ea1652077d6d11bcd031630183b90776558201acb99006a2b3459d8329024e1b040778c510d060314a6140ef854600d45668b3b0652) (ReplayFast.packedGroup 6 0x281c0aa408b815a2d940558111025a2d8c0558b37023a0c64595844f011502b626b84bf12ca1e845a340ab81562d7408f80ad16ca2d9c0ae8b5f0d4a47543f886bb02ca4adc8718b53297905965b391d50fe21aec0b5415da3aa49cc3f840ab815602b60568b5c823f2d740c780ad82ca02b408f815c831f259426b8b6482d7049ca5e416596320c540b28b8b12ca07ac5038069031e36520b2c31516ba00d41b6816512ca01a40b58ddb031f470c93683ee82d70c5435082bd17524d9416c4165806a384c2598b46825b04b40568b5c825b2d7c54b85cd245e2a245a383952eee440a056c20d16ca085c8ae80ac823f04440968b5c82232c642e4811116c60aa408f8965055a5b640348dd6825b2a5c5b18b19055204b45b2868f0d5a2d9c8da87f8825b05945c59117025a2c220b2cb19152e2d8c15486030d06049c6018b6682bb2d8c54b850116bd04b64b28b19152e07ac503812d16be08840aa8b5d00d2361a0aac3c727422cac5b182a90f5504b658c915d16c60aa47d887770dd604b45ae85c91dc22cac303975a825b2d8c58c82a91f621ddc37586030c9210cc322860f1d7a0ce41568fa68223533c63f83532742044208fc69d107104465ad9450815b2a5c5af927304421cfc3e087f1047e498ca4b8069168e2d9441b896481572a5c5b28b6723aa1fe43bd827d1631028e679832d17c5027ebb88a58812f1554910404187c60f3a01bc2a92f75006e3098f0e8023004401b80ab0146173404b85c70082047c0c0809f30321a1400d8097014617342e3825f072a17aa04fc0a30b9a010404b8181003600442e3825f015a2ac4a7e84e5022204b404f8c08825b58345f380891cce0a8cb378e72813f155c0e395310c36027c2c98c690f821a143c7411198562fd46188b912c362cca056c1c714722a0c5458a59294e1f043e584b30856292c1de96850ed1028e00880410146044405680292f4902b600881112586010405184f1025a11340aa8523073e047c056878a82ab46a4bb2414f82ae0b4c206411f8082004400d84288223510c08840ada29a5e92051c4632665025e01b85490082004405694cf012e028c35e86810a1e14844ca86ad0fe21fbc86b97d92ec65c045194111808200dc00d952f28de152a056c041003a16042c1809700224534999934b2f49025e020801d0022118c2d782d723863e1c9a18583012d028e00d8041014610a400840a3802200dc05180ab8a421522051c01b2b79027e348861b03e9020604084d71a75025e01b82d105ae37947ce8e7b1dd605540884081927e13345254051acc6161a008c011006e1522008c05122ba01442e680110102006c533809f0dba1952028c01b0082025c00880510a1e299c05585c71222097c05180ad039e1b7437c82a3036e117c5df40adad7647fc32c40ab802256440208a670122025c040850f006e006c32a809f0cb6072c36e843328e6533c1b2815d05a20b5c71e409fab2247fc85840978036010400e809703260044533865b2ea60b449db40978022006c2e38a67013e025c32c409f80361aac0089591003a46a408f40978dba5aea008c0370a9e006c04b864b03ca02040088051012e027c325865102d602ac2c583650036020402093a1003a53f43e1801102ca014404b809f0c96113432880910a52431c2198cc3058e0b4c0ee93310522548c11782f90332263c0c28d0f279502ae0408011003a05940288097013e192c32885290cf219cc18e816b03ba0bccb76409f8ca2192c226804101225c6487f91a907d6513c0b38b8e812f113404080110a4e014404b8561074202ac04f91a92592163204fc6730cf2027c2c0878a8157025c9d0801b010200442b19489031e14a4863844d00a20a3c0e0927f03660b442c691810e89025e22680812742006c00885270b0e064c04b8655038249fc16881b2812f161cb1d8e2105a2025a008c6a3299e1574a3985c7008202ac99896a7002102ae026855d07064ccca91962b0735020600d804107ba02049d096710156053c32a8659035203e2055c07f004a004c2e394cf03be0e0cb948194810302bc055853280a3014405580af0a66014405680ab0042008c307801b274259c432a85c7045a078c00e8081059a0b44bd7830f0231078e48a89270c36246a028c051025b00dc2a740518c1e01440e081e30ca242cc9518445089a43d490081b300824a0400d83dd006e0b44169882d28e6163412f909d02ca4b2c727812d1692590c4f941b38082006c1ee882d0365078e2e6922f29224a8c8ff41c1803a006cb2e8195254607042bf8e210a65070600d819503824a8c00e865323fe2374b6341c18b8e15743178e1082bb28e45418a5907e22992028c60f0cb219542e385cd0ffe010400d850f006e20b4048815d016e07440e785291ebe06a412f80a3072a0794028960505a65bfc6a086a91c5d06a60f2801c82bb183c32c8655088a006c299815d003a06542bf8e2082bb183c32c90c70caa173422285330ffe01042e3801b006e097c3e181e303820a5c0f2815d22262cc43ca415d8b9a330c2e3815d05a64cc4ae390a1045e1a1438982f302ae263c4f189db0352260a0aec1fb02ba15f4b1b82bd07e907962e682f5023d078e2e385cd21fe047c0b241c18c1e195432c85cd0b8e1ffc12f81c103bb19542e680410cb2431c22285330ffe))) (q (ReplayFast.packedGroup 6 0x7b40a884bf00ba004414391b9194e3264898946506ca0844467880b01390a1e0f68011097e18043058c928357017447681ab11c105460a88c37050e12d434686ad0fe2567402e94bc850f017431982870542329cbd591d485430a1c319805d053f1554c13428782a2017464981ab2fdd054625f84cb188205442658c3b0bf61af4344805d1d45054615881ec8237231c44b83790236233c0a841ed81d2017414f811d050e065415e8313256e120c1088a030cea122402692192bde0c34b08813503da023471e941129d21efa14fc05d08ee06ac7214287803a086c10c811d032a0c4c24190ab014223e44f640e980ba26b407481ab191d03a633589ad01d201748dc85fb059503a64d685fd13d2017614f805d054203a416684b50d1a0a1c8738365059a1a3435687f10fee1bac3558a2914c6202c37493e8850f312427f8a4681d312fc150820d00ba0a7c36480e90aaa0b3c27f840b21d2084426b92b7050d0b3e02e80e9054211cc2aa820d0d924adc52d821124a50a8602e84bf059a0b3c5278a5309fa0a8451542cf859a142c27f8bf9054231f2166d53d18650a8646396b32eb2119c27c40e994ae13fc640405d8d5603a460488cf0ce2017425f8c9314ae0de42858bfe80bb083435580e91812233c1b293470096118c36a86c90d1247543f887b50ae615ec2a88211013a231c08e805d233e130c4e940e9853e1b241508555059a1a248ea925321ce1fc43fb821106ca1bac04e88cf01d21ba461e40e9a602143c074880c859b1aac3c285af0cd50b2e425801113510a8614f82a12f1e56ec61b81fd0563004461e42a1a68e233c08e84730a16116c1bc89a880bb1b2410690e70eca017464d429f853e049c3558f0b268d0a7e25d84bf18f50a4e4968929127a0a4c49d429ba81e470c2c5429385524a5a142cd9d07723eaa0c4c683303d00e63378974800f0a6c5938315091648bc34f900b00724b5421083b91f820b5416482931dbe4ab47f38159138a4aa44d9888d08d2126c2c7905320ae019c796841d050a001cb6490411ed207240c44039a016122c6d38dcf05aa0b241d58d571ba200e423d8421255a27144d9849b1baa35c47a781bb01690a6e922900b0d6a1a747af92d50bf10a4e2d58d7a833b182c3a7819d1d4d08fe10b87730eea1ed43a0962f1b790806151806903b6090c8b291e0820308040458101125614144ad81eb03b20a6c11f896d0b9a45744b3921d12d108fe4b886bb05523ec43b98777047e1bac149896685375c0c03083391f490a4e100808b12e204042e4896908761864323423f8d064922100c20112ce08fc4ae836b0c1225c435d892b0a163e6211fc20112ce040410b860b12e21aec412829312da08fc4af836d1e4244ca11fc447157e151c8ae823e852708044b38101042e25c4412874b12d21a74149895f0ace09cc463867f2a72455a149c9710d760db479091348403256c100810112e21aec008896d0526257c790860716f2530c30c8061161a25a2149c95b002225b41548201020225c435d827312565d644ae86051461080608086830d0a259c4af827322e6018419c97591a6634ac3578160820325bc08084bf12c10406149896712de0a6c00e895d12e2209414f87f70dd60a844b68a1f06961eb44b5860f12d2157c35181011c422e32080c96f12e20a6c4ae829f054225b43fb86eb143e25ac14989670696183c99384d101161eb44b486a30abe007423496271c565a2410081012f210a8614f87f105362574149896712e21aec4b786810022022c735892a853f25c48ea896e853725bc14d84cb12bd0a6e14983c712cd0a4e495897112de47543f886bb0526257c28494bc852725bc49589710d121aec3058ea3263213fc04593a912c5030e2fd80c285231adca89428fa7762e1a146c60306d62642143c9a509fe24ca0d7c601035d07f61548afa82ab18e41568ba103960554219843717021e7c80541559742181c31c82ad0abe0a342e48b9d03fa05547f68221154e0c5481d41559742181c31c828d0b920ab41438b810abe07f45ce821b04322274168924522d24e243c68b95150a0e540aa8aa6850f072c31c82ad07c65d4c143428d97460e9c5d24287a48228540448d43077239c2140c4d3099a00d213dc7e921210586139848309021ac435a8b271d2a15f40b042738cea118459386b484cb2afc593424f86f25d6445e8488849717342af970c847f4c846589289088e071429990f32af25c6c1e9963080935a7c02441f78d0607da08fc627023d02fe34a80be84675ec4c0341e58a160792032c60d00c9088e2b4941c838f1a2c0e34213ad660e2a004c6310011083e33e8320840b03cc3af41ff8d2a4b1a0fbc5fd231907d635f8a8083d31a0c38b41e58c1a0fda0f1c60725f90776abf937a8397013465641c1a48a434c2a785492a6a4414b028015039e05120dbc69d16721aca0d9d5b3264d06a6156903283331d8c3dc4193a48a112a0c7d5cb15e905ae32e94f882cb171c331415d8aa6180c30c8811102620543da87b70dd655f440383a90c8505561108fe8825b0ab482e411f8aca172c19a411180d25b646df40ad8d5a1fc43fb874f0dd643147ae93808157544c6cf8772811702ac5b2808b2ca902ae0458035099a12cc4b28837168d022e0568b6522e602b45b280ab011625942608b471632) (q (ReplayFast.packedGroup 6 0x247408381a30205066e0818107033601e403d891d034747543f8876306e1066e081807900fa01dc0cd87cd0fa21fcc3c987a323aa1ab448686670d1601740cf81a31186074c86f892311f64b6c4c489068347040c1e384cb11a9066e081810700fa01dc03d819b0bf6179c33286ad0fe21d3c0f1419b8206041c0d1819f00f201ec0cd81a503a624348ea87f10ec64d0444141d3820606542ae94730b8e18bc03e807b04aa0aac81841a5834a040a0cdc1030336069649191d50fe21d8c1bf419b8206068c0cf807d00f60694332866d0d5a1fc43b181d30336183c30085e483a7041c03d890d2bd2220a0d2c07d00f64c5a0cdc103032a1a9403a855d28e6171ca67862f00a216f479d87d5147a0bf444c8471033654b432b41a380fa01ec2ab9316833701f403d9143003e40c2083c10300ee01ec08388b10c0e22dc15291d50fe21d3c1358211042e007445441078206041c454801109a2229a083c60b020622dc8ea87f10e9e22aa081c07900fa01dc1c981030336209c0e9889b116e1aec08388b1047a099c0f588a70a0a075c0d187290e4a1cb43e7879b0d960cd42718d171a2233fc45688a307a613bc7c34107834a041c08181d311360e4c98387550f26092c4548361265e2252125c103072622dc03e807b260e1d343e49325115a1d5c3f187510f62181c35d8217071215d4588895709fe154430782e71129069608181d311360e4c03c807d00ee01ec12588a704ce22c4983874d0eaa1f2439581a509fe142c45188b7112a233c2319347264a5d6446383291159099e1a88103002208f48ae88a9033e22acab28d908497040c0cd84d3104d08f608181d311360d44300860b0c1a22b4454824b1129074e081839300f201dc0cd8827021214240d2872506a201f43cd92e1114612dc45093eb09a6229a0cdc103033621b403c88b703a61c948de87e110f9074e1c9810300f201dc0e988a7047a041c08e81a50a12226a11ec103033621b41a883190d6a1a740cf82210cee22dc03b82d906720cc46bd8e5d245607020e9c103116e0d4418c819b10da01ec43e83312e8a1dac40c86d3248a22820cdd0d306a1040e1c9807900ee01ec1518103033609b436481a30e561de48f04103854608f41c9835100f6074c0ec81d5064e040c7ad808a82070d4411e810303a60e4c0ec81d5064e085c151807700f6099c4198011108620ec19786070155099e1a881d304cd0c9e439882104cf0c640e0410385460e4c03b807b04ce066c0ea810283371d4c3bb91e082070e4c151807700f6099c3aa872b25ce1d4c3bb823d06a2066c0818319108609f4410410382061d4c3bb874d237a01ec865827d1125040e03b887310f2004408183a710e9066e151807700f6099c3a98777047a0d448e8819b0632210c1978820833718fc156823d072601d403c807d00ee01ec68f8d211cda40e47b290171f7a0d2ca4a803322da13fc0cd83371db613b4bf4974d215908f61a8807900ee01ec350823d0c7e0a9c0f182ad0ea61ddc1a28327062a0af431b8f64847b08f41a883bf2eea0ebe03c807b0546085c4868883075e4d021dfc92311160a8c1bf83af8dde477a11ec3510d420c5415e807700f60a8c13387510ea61d043bb823d2dee0d121d3c19f0aa61d221c9c85305460d4403d9173108e3d6c426438b8d0642d21c4c68324d50dfe03c807b11164d044584371a682221a1b0c07d00ee142c987435191660d8448f807700f6078c1a8874c86c3219c4598361120a4b9c3928351a37a0d421b0c8b3124a0044485807b111e085c3058c0486a3223c459807900f64d04492434b80ee01ec3038dde866f21c419788fa866b01f403d86010bce197c3654331865e0cc443e42e7a5a2228a0cec20d05ce0cdc0ce860b0ade0af410b94a914fe1a9451387bf2ea2438cac392b70aa21bdc4a042e7a3aa1fc43da860b0d121aec7518337033a15bc19a82e714265374abb8dbd2e6e2882173d1d50ff21dec3f887b50d120cdc0ce943f2aee36f45a982e72e6e282a19bc1271409067610b856f066e083430587bf0a0a049c95b809d06961fc43fc87b50ef650842ba8551033a53745e68625178d0d2e35691d50cca2f3437b89c8866f182c10687bf0a0a13fc09394a92cae0cdc356868721c61c0219bc505024e182c3f887f90f6a1dec2ba8551033a537419b8bc4833b06748f04337a98e1d9219ac04104220cd4304873b0082084419a8723066e286c53982a323aa0fb43f843378082084430485030f7d0cd60208211066e1aec6678bd714f6076419a43378c1a0f8ca64804104221a043c787f1066e475453d43378d0239d415191d517ad0cd615191e12ade3afa195d33116990ca6a6983d32ebd0c7651c8b9103b2305a142c31d076a0a12192c5b5182a08d411b8b030b410c7618e8d9881d74b0c29094ff28d603aa007c339001d044e08981531d390c8604283d0863b0eec142430fa86e380a162c46d058a5f544d742fd947a160426442f980fe020c9db42f5ab2a235c65542cf866220ba165c58326c90ac671c8e40854301cc8a280a91f890a1e91d80fd20f107b62e195a51bf906ae35d8a8c82a3325c4fe8cb480bb06540a880e9097e06ac0f6805d003a0474b70821925c9017602e82871926180c65142878bfa17ec64a405d82a203a402e91b9194e326471d946483db) (ReplayFast.packedGroup 6 0x8c00b835311ea0af42d483111e0e0c2c02f8227062a0e8c03c93df003a0e1a019c0270046005c1a988f5057a0e841cf82272622188c1868387062a01e48b5801c804b00cc0158029057a00941ae801904b60d7c26483a5015201d47af8dfd006600a41af8019057a009401584c906ba096c02092ad0d42076c2ea801116990106019835f00320af4012802b099200a41ae825b074a02a403a8f5f255a0c4c5b08adb03b500ce02080330086020418a8313057a041405c81c303a20e7c402854d08c24dea082c0410066010c04082ef11ea0af40828113271e12a2089c105008200cc02180812f5e0c5423681130bb242b4a294113806651840404105810258cc1cf408180820c4c47a82bd01020e7c1d181f1017206342d5859d250d02060198041062a0c4c0218081009e02bc1ce85d50bae23740089289050a42b400e830e810301d4054804f809e0e82021c315062637f442c926d0912153c9bd403391ea0af487c92a900660204027804304525df424d962b0b5a15949ad829c809f0af489c85ab09365df2021d0f900820c541898043008243e4954804f062610840f9803301020af416882d3020a02f409d977d0b6e397c32a8db302260ee42469054820b008c041801300fe4e64006821d0022236422940818066010495490f9057a5214114977d093e541c18a831300874a9c9bd4033acbe01041688421009e00cc8fc97af0086010417692a903e643e415e82c3020a0522019c041009e00cc18981f321f243640e482d50101072602797af008200cc18990d900860bb495481f321f223d415e808114c25cb4082c59d1f65010e020804f006607cc02182d10081020618a831326720ac404040338066072451a40458292157410e4033a3160c4c18a81f3255243e417681cd30425ebc082802d008a352401992d7244a3ecc99c8f2720e64dea0e6d2a90b4602340228fb2809f4aa487c82bd009e073409c96112ef9073605092a921f20af40e6802d04b6126cb088588839b010416880db03e6010c020404f81b602840f992a921f2010415e82270b620524168804385a6013a020c8f503c643e495480412c2223d495490f900825ebc16282bd03ba528c0e6849b10de011402192fa83bb23d495490f900825ebc21082bd0b5608a4bea8f17093a2f24b0297030a9207720e6c8f5255243e402097af057a528c4749179247e073424d91e7138a19540f38549080907ce070807483c723d40f1807501520e841cf961100830af499d80410611078e15e8b6103c607cc89c859d0b5657bc6b081cd09361b0c19e41f3911a13a41d041e3a2e62d8447a82bd0bae17642ae92e90b564bc4af782ad2f5e1e0427c8b5483b71a842d385d683af2bd425c8ae283a75de412f41c584e612020dfd569253106d60da81d703aa2eda0dac97903b226d20d8c2a3177906960ec920a8347157c2738e091eda4dc2077c0ef02d3139c993411184420b6c1a0811081fb03f40b48cc9099612fc62787a1190905a607e8169189e12cc41b8c8482d32e2c07ec9bd2b8a135c2608c4f19922afc642406f84b2098c7dc405385d603f491d404189365f52017c02f01be029c8d8903d1cf6098c9db914b1f9d00be9649077005e0eac83f402f805e4234889803d002a4b248d48073236241dc775847b028e39ec02081631e7a4d4c38787870e0e3d347b881bf22fe05a426c908507d20d3c20a83c0808341dc775847b1cf63e740d8853d21d6014c1f18041210a443435c93431d5100be889803d002a46c40178eeb1cf60acc0cb81c5030e3dc2017c05d222600f477592c920ee46a47e7802f0032004c00b8073028e068c0d2907f073e127cb1c84851e7a54ac037805501da11ec92a8a4300061c140f983670dad069696483ab20ed068e216842320fe422496483a920ed067e78981b4833736fc70285911c1906160ed8034822f0274a2541078d2a476a055c4cd18c501ee5438a830c262a2a03cc10113c6260c19686bb287e0a8c3b987630f9602ac4d08685020e273c03c89db0c02200cb3390f70cda51249b9801113bd01e608389cf01562684342807913060a8c08089e3065a1aec03d81171d6e004460589c7127e1e944dd411780f2260c151807b01562684a2484fb268a26ea083c0ab134201e44c1810113c650fc3b9832d0d7652f410b860b052213ec08340ab80f2260c08089e3287e1dcc196893f0156273c34182170c160a442dd8107835e025412f89bb13b609142b28278815701e44c1810113c620fc99683790422086c10c9229035e07e408b832113b501e64c1810113c650fc3b982a3065a263c3068079139e24fc0c2850b11fa02ac32e8245100653e418089da82071a14181407d854a215203dc9e313621a4c4c18101065a4824a7c850f2fae360203cc21713c6263c341893f130601de35d8ac680eb46a4598405d80ee017408180790fe201ec356868b033e159434691d500ea23ac710801c80ef040c03c87f1020e1ab433291d500ee1d24486407b80f601e43f8810322f621ea03dc0790fe24754081407980f6041c1d7807880f71d3c083810300ee01ec00e82112c3101e63a7810700ee01ecb0c405d8336040c0ca807900fa068c97187cd0fa21fcc3d887a323aa1ab49ec805d06ca4a9c0d288d525c2133c2058ab31085069608188d5098e241a0d1c07900f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9415e83150bb2010c2cd8049015e02e402d965d0cb2110c9038381266204fa024c0130042009418a85d9057a1a9486e80430b361594a07804f07b653fc32c92af264201245e0404f8042009418a85d9057a1a9486e804f07023eec223937a809f010c33c97bc808700843528013001a0bcc01283150bb20104a0785c50c961934192404185a2013435282bd05962174a6d821c804b503c0098b750042004c00682f30b7e0094a0785c30c9e3a3a012c02100260034a0786a516ea0bccb4d867905e60ab4aba8fb28043008401285d3281e00340218047258a0b440204047857a0bcca1982d88087008401285d3281e004c1698b74804b0084a078025001a010417982ad008616047d940438042009448b80418042503c0098b75004b45cc2eb4021801a0af4010804b01e6009402085cd0afa004409093df16990096010940f0026003401282bd0b86010c22382052a9e4984353804e8087004c006940f2e06009415e80430d4e2d32021cbd108fe503c2e190dd0cfe534c1fc9761220250f45a6402581e6012c00881210b8611fc1bc9553027e1a9c25284232c0614bc05085708043503c006801300425c0c012801103d6010c10c8047167e4b3c8dd8e3d115e52247ce9717033e4eda023c2f704321604b818011057a416c8db883101f1010e0f582bd05b20074179830f1b4100960109703281e004c012838126f6111c2e14025801a0094010970326622d34b9a9506804b0094010c0210083175418a8192804317340088050801b0084a078041062a010c00680470baa175c00e801100f207ac1698156809f4374027405b8ad20d64027c37b1751011e02082d3001a010418a8021281e004c15e8047255e597cb2e967125460ab4bbe8f390b8e2f042a78049809e0c3a023c04700861a940068041062a0084a07801300920bb4b0890d900b601e40a58b551b9215b45e1405bac224364bd7801d013a176402d804f0161016ea4f90bb2399013e0ce89388093011c02182bd001a010418a8021281e5df472f85a5009e1964024809d088e0146195937a809f010c0068e5f008e010418a8021281e176400e8049978601e2023c043057a1a940068041062a0084a07801300fe011c816882923760294054961101b25df411385a50b3e196426484710bb25f2c00e830f1781003602180410042503c00982bd00921a9411190dd00a2013cbbe8e5f00b6003481691bb1ace196c2468db320ba0ec4830405b8042503c02182bd00820124009804f2efa08a4a4285c280a3012c091837b010601fcb38800c809f0bb4027404980860104010804905da503c027d61124fe3eca024c04105a6004c010940f0b86010c0208315009212b45779331289e3b2414181572bfe08b4a44849500f20a2c31080988093004c010940f0b86010c15e91bb008201241889391290e0032024c3150cea5e72021c2d10083008415e80410d4a528c18582272f5e013c02f804900860b2cb49404fa1ba0b64025837b2e5a00b42ae89d88093089c35282bd00be010c4ec80491325010eb78876c80830084a078013057a0104185933b060e1a849c88043009a4e1c14c92192dbe32c420680e900f1010ea078b750baa175c00e801100f207ac20640418042503c02091730baa413c00e80792c224364206404180420096a07801316e90086012961100ea0c4c01086a50d421a9cb2f803300820b5cb5c4041862637947e7823b2079009601086a50d421a9c01280338baa175c8278011256e542a012c313005e00843528313060e004c59f91bb27220c4c0bb811d05ae0a0c116828b276d00867838313057a0c3414b96112bae01d40bc4013857a00941a988f5008200cc009802106263c1c18697af052e4044b4e4021802600cc012804106a623d415e80210086016c1d0804f2f5e58448db802d009632cc1f790d905da597c7d994e511de26cc040404f804a0d4c15e88f50066004c021805b07420084188830b009e16c4b658229062a4f744778051025e4d9407c84d7099620aa028c3530742048c0238051049a0e042f985df290a0032021c02106a623d415e92dd24e243e45cb804d00960fbc944854b169900861a988f5057a008400a804325ba56942d48311061616c418a95811325010e1a988f5057a010c02dc0bb0b520e7455e404388da0d4c02095f3002a008447a82bd07425394bea83112c2249fc0228fb2802700cc012835311ea0af400980432c26016c24d962a80870d4c47a82bd0085004e019802506a623d415e8013008704dc0988b97009a1c82009c02506a6004c96e95a5225e43e402d80a90aba5a2c9034013804a00cc09c813b00865394b818353074215942ae82bd0cf25f5495e804111ea042c1c38381020a004c02380a7259e1e0c759937a8217157433c9575267e159a082d70303ce02062a4937a808719e41a9913722e60ceca9c937a806700941a980170046009c0198569233a139c1d092a924c202a4b454033804e01041a988f5057a00cc021805b093619fa02dd2dd017204fa021c35311ea0af4189813725ba56942d4972a80830d4c47a82bd281e01d402d96112ab500ce019814700460d4c15e804100864a241d091d9073d010e1a9952311ea0af4816867f19625eb4aeb85888083053c019c023002e0d4c47a82bd00820e84113830d062200cc0854041804e) (ReplayFast.packedGroup 6 0x198c018404b8996012a02cc425244501360178b3e8077003431f82ad16aa28440c88737238e18fc15685d9001a0cbc19c904a801f00ec34294730422171c008800f1dc201640d78b42801f51cc10c85c70d0a533c026855d05b600440078383006a0e6ca9b8515187d003e2e38011001e017403f82ab2616143ca9b407faa3a54da02ec11d0b8e5a9ca399495299e01342ae86a30c5a11849a394450cfe077c8ab403b8b8e004402e803b024e3b842a0405da9fa180402cd16f123654dc4978183137e203a01dc6bb13ea1b2a018c01100ba01fc01884d1179900c603f805d0076157cbe498230c1e4a4c087800d2eee0044006803109a22ab2018c00d2a124a4c97782110abe5b4c04094972772088499a87fb0fde0b5407a91e5201e36fc76b81bd06661d6433685590ab6016420c803101960b94076803281034e9458e407f80ba00ec2af97c93046183c03f95c1001a004404084d115e5020600680110ff60cb404594970ff21dec9ac851e80ff017401d92ef0422003400882a30102525c03f87f913f6069457b408189a2334a03fd55123c6525a02ec03b0abe5f24c11860f001a5ddc07b801104be017403f818b161e08841518f8d22b63fba03fc00d01ee0a8cb1b81ee80bb4bbc07b800d156e088416880028077004407b800d032a097c01d868500ba28945e58be7156e2f7c49b87c11385017607b800d032a097cbbb83392c6e017403f8b7f063e2c3a02ec60f13e6194c32a828900b901fe15181ee807700340ca977701ee0044007803b00fe001a01dc0f7001a065412f803b00225a9c109894329fa150419c963713e634cca0588e280ff2b5485080bf18f1003e00681eb06360c3c007407d8a26022a03ac4d1098a313202fc05f1922182c5d6800d19422b7c10b827d065e02fc3b980950c1e09143da805f1922085c30597690aea403464d405f80be26ac03e825f00ea327400884d5191101f602f89ab00fa327400884d3191101f602f863f055a181c5d682a3135601f43bb86eb164e01a4bad8dcb282e2ff202fcbad00be004464e82a70c0e01d415690d315be2eb418c8b8b1942347c61c8a550a12300a03ac07504bd017e644805f09a2097a03ecca1175a50fc5a54075803a08444ca8ca1175a07f40568c9a80bf29545d68c8903b247843bb86eb00be2b7c18b89012a06327202fcbad191207648f0877121ae1dcc1518b8b194230e435d942f0d0a39ac28e893717fa1f1c64d405d802256ac2738943073249d48b791ef23e1001e0068007173a2a9c0288ba1174a0b3c5894007800e2e8c02e820d173501765d2800717460144553868f17421ab43fb86eb032a159400e8155054a08445c391e50c1e087c0d94007974a37dc5cd805d173e15940288ba10d76180c0c482ad0c72085c1468b8100fa001c30792d111e1001e10b80510c722e845c388e50fba0d943a0824300c6001a02ec0511742184c147976880a301745d18ba500a22e745899757001a2a9a02ec05d00a22e742e6800d154e5ddc1108003063204444ba405d973601445ce8ba51b221ecc3ac800d154e2c7c589405180a200445cd915d1746016e006820c80a34574006805117362e8c2e38663032901460ce8ba2809f5354961404b89a200d2024c05d24cd011e02e884480870174068403380ba4652012c05d23410086a1f808a8027180c341930c801b00940108313069200840068313062a0094009878b0066010c02382d309120b446d68f27013a004403c82170155011e0218021062a0c4c023809d00d201e2023c2d10041010e00680130f1638040128021062a0b446af403380420b4c00680130f1638040128021062a12241688f270022111c08b402580420c54189937b004200344694021801a004c0fd8021057a01d40f991c3037e026c019854f004901062ea80110bad00ce15e961108f9009603a80212386026c3119557001a004c01296112bde121ca85402582be0474b1a4021857a4bec010807503e649b40df815f2c224adc2a791732676542a010c00d002607ea006c013057a00340108313004a00cc39088a5256e057c0214033804a0084189800d00260af4026804100660474021d2770d421a942ea8b748067008400680250082013410e8bdd0042434c0118313001a00940238135026e004c0bd884109060394af7923f23ce536c01995f4808304d4189807502be026c053833d17ba57bc2414025801a00840988135026e0c4c15e8025236201d48c0816302be028405388a5067a026c2c192cf08fa40d471e854f0961009601083132dc200941ba8093001a0af486e86a106b20d5c17d83550082004c45a81311a6e010c82782d7110a596c842907f1bca3dc48378e7b1dd6408420980c1032e4492021c00d00420af4189802521ba1a84182804100264c2406a8840804b00340108313008204c409b8025114a4adc00e96bd22e628ec019912280830c4c09882bd0d4a157497490dd16de0094452801d041e28ec80840258b0601048564021804a008400986a5001a010c2ae82bd25d20c54024813b039e541c5a640499e5623bc24c94f126f5010e2ae86a5057a4ba486e80ff00860b642c18219215a1f5414a807f2ce24eda021c47f19bd0106b3882f8804b0084352800d00260af4012804100864bec02580f3175211fc33f813304b5010e0068021004a)) (q (ReplayFast.packedGroup 6 0x3dc5d88bb50d7618142af850b1d561e3c0038b8b12ee0a6c593806919ed01760018bb280b71ed410b8d9100b6017a00ec01d00bd016e3da9421175e01745d886030af60d9402d81c506da001a02ec11f00b7016c5d9404b976a03dc5d88baf0c262ed435d80070d0a1cf45474003801a000a022c683262900c64fc869b14b100766bd8128800702c400e82190436020c08c86ab006201146c68583009605940088b5100ba192c32891052dbe018c18d81eb0006304c0788261047203ba031cb37165a093202ec21b043248a416a811d24da2b22025c0b10062011404186ab0bae012c03180b90d5a1fdc37587f10e9e0074108805c80c702c40418031008a1aac2eb804b003a160c10880ad254e2b92025c119003a086c10c8d8d00960ab4ad486ad0fee1d0c04282a30b06086410d82110486018c60982d525c902165f28ab5118a2c82022c0b1010600c49498119003a086c10c980f25c900c602280310162007404180850abe4d2c40e4085816200c4042404b99de168c4ee404581620044025403181ea00c405880830232007410d91eb01fa086402284cb0d5a1fe43bd94bb0c720d1207ec4cb000d00c60588083003a1aac0b28031209e2d443cf81fa81eb2cbc0584045aa12011457240b1841a02c205cc6890d1e2ae2058c0b9155e2bfc05891d4819b0574a0c40cb801a001205ac60f0c32074a03ac0750196003405a8cb514ca539c5df80cd00f201a40ea83470eea1d04079c2172cc1033606580b500ea32d45df800d29ce2bb453280fd019a313408e848906ca09f4a5b8dbc819b03f4063c6bb0a12025205ac00d00ea03f435d80c7019a0c6405a84b301e620dc1668ad901ea2e9a079d24518f902d607e8075018e001c00694691596311406683190d7654dc04a850f024e02d49808b7c819b031c03a80cd018e003407e86bb01e6240c4bc894d01eb0cbc04a40f3818e03cc266800681e7031c00680f3099a2b2a079c0c701e607542668a3e81e703f419780c7068e1dcc3da80f32b1e28fa079c0fd065e0d1c3bb86eb0ef63aec28780c70d76133414080f300260e2c625930117d103ce05a8547260210cc8668c4a819b26dc2668c44818f2e2c006807501fa031c15680cd01e6099407c80691b95031e13280c70b962e2c0068075248a03e407a81c5162e2104223865124c255ec1178da881eb07ac29580f5036a3e6ca1289a681f3470c936940f04e903d603a8a5f1432297449a8217040103ce15281b0819b26dc4bc848d129a26e413e832f047e558a05aca2d17d2142c51f407580ea032c05a80f30f8628dc066885a81e702d40068075019603d407994e7177e587460640f5855a03f435d8aeb177a0a8c33d832f29860ce469140f3816a01d415680fd0d760a940668ac314322e14074c089086e28c455180d19a923412066c2a501fa02d40068df701a24744a1687770dd6181cbad8c06816b02d4066924b11e103360658075016a0ab400680cd198a2d54a738a232ac62cdc1bc83c70866505c1db40cd80ea02d407482a5019903a612793e8819b02d400680fd1bee093cba7979b2b2e02fc34c8f5b1eba32e205ac075019603f405a8bbd177e492c0038685035637dc5dd40b580ea0ab400680cb01fa1aec06680e916aa02d46268d1f166e0c6a074c2ad01d203cc9258c4a81e70a8c07e86bb1d4250b469485c92496311a074c00d01a203f2066c0fd001a0334068c32f23e9033607e86bb00ea003434294c32a263a8465f877315d61d8c05f860f2dbe0914ba28b56816b3314a738ea080eb032c07e86bb01ee00445328caf29c2003457694e7177e1a54a9b827d24d2145ca8e87730eea1dec3ae80b5078e01d205ac74f0e4e0a8c60687af011239ac08184d31d7e069c3308215016a0b8a065c00d041a032c05c8ae88197032c31f80d10105032e02d8083001a033407e8689001a032c5748aab003a084405640cb81720a9400e82110abe03f434486810d761ab43fb87f90fe61d0c3bd82432b3601a450c89790196219459b88f081a30034066801102ca03f48ea87f90ef603444f78aab26b22b9a068c01d042203f406882a309a22eda06ac5990b2e1b3490740d1a3aa1fe43bd91e52b365992066c0fd177a0a8c3cb8aea81971a0435d81ad04fa2e12060c10918c502e606082db041a02e4ba58b8916360adc36082db032a1a3c5eb8a992eae2f3c9c18bd31eae091484186ac818302e416d820d0182282405c82db041a2f5c0608bab143a2c6c54c84c312f616bc5dc961f1edd030606080b905b608340ca868f17ae032c5e78f57048a1ab43f887632e8a2c6a065c0b905b608342f78bd681830b6c10680b9143a1a3c06080070a122f5c35d97e51d45030616d86ab0f4217644bd831b282e17a205cc68f05b6083435680b18ff21dec1518a99068902bead186f11af102aea318c70813b0cb48a0409986723762042c01d17e61aac02584bf010a01040068339032a535cbca821904360b240228cef04f644147cb4085801a012c008801d0afe1aac19c819529ae026405580850be202740d140ab8132419a042c08520ce139c897835b019a157410d86a323a502769e6801c81332fcc83283a9075a41ac9208dd880ef085c03b40958d06182ca6140938c3254ea041c00d03290206020865280ff489c980405d970e3d7486a4031801a) (q (ReplayFast.packedGroup 6 0x4ec29f813f04360dac8aa41418c02014209dc18b001a083c3fa87a10276001a09fc1770a1e06ac28a8e1b0039014609f81c303161aec107800d02820524078813303b61a540a580510d0a3aac36588110ed612cc00e81510a1e06ac479817d036a5c840bc414b801a062c107813f038605040a4811d02964d1c0d5414b801a04fc0e181410316083c0a48b37023a086c21a814b102204cc34a8151836a459a0a5c0f1043602240ed818b0d761df4bc981e507e60d949a19339035607e42958f851a19052635d81d9054602bca17827d0a2a144c29c8773016201d43c7868522c602b20a0c18b0d76083c094817702a21a54197827d05461dcc3ba874f1d561d7401a8b37033a086c3c78ebf0cc208441709473031d04fe0c586bb041e0034303813f025205dc0a8832f23a2012c3b981931d562cdc01a413f8c7e0ab40e2843b031604fc0ec804b065e02ba09fc6490fb618fc0c586bb041e03c40ed8eab1546001c59b844e82771314094953702ed04e63428af919ba2f3c60d86bb065e5a0209bd719063200ba09ad0451ece1374824410b9f72395c12c8fc28173044c0919479018100b6016815f0292042c09f80b9086e003409d80c5865e558a055c339206500b605588c707c60524085813f054e04dc925800d0e6a1764156805d03f640f410b91d9000a0314016410b829604d40a480b9001a04eca9b898b021504d60a580ab029202e40af813502720034269813b00f248b42d781ac826b142c0a481a7002201741c5875713c9042e09c8149017248b40d681e7040102ae05580750282069408581cd002204e40a480b90296076459a8135044e079e05c8149245a143c479810b02fa1d820a0c1410d0a079c08581a702921e3c3b9943f017102ae05c84d9015606b40a480b92a6e089e006813a815702ac0e68011034902ae0a4814109f61a1405c81a70f1e1dcca1f810a8007000c055405d80060172018c003006102d600180b4801f000c007422380061cda01dc0030075087e0018ea880f7000c03d4079800601e20ebc00303ad087600182f48437000c18e40a38006028a0c7c003031d027e001809e841f000c18740fb800603ea106c0031f21062e001818a840b000c12f4203800621aa100c003101d07f6001885e83f7000c2e841f980062d220f9c0030f85079e0018e2283c7000ca1c41df8006364a0eec00328c5076e00194d083a7000c51141d18006429a0e7c0032141073600196788393000c3f641c580062d520e1c003242d06060018180837f000cb4341bd80063c720dac0032c6d06ce00195e28363000cb0b41ad80064fc20d5c0032bbd069e0019530834b000ca7641a3800653f20d0c00329c5067e00194e0833b000c2a04195800623420c9c003218106460018862831b000c4344189800632a20c1c00315c505ee0018b4e82f3000c591417780062f2a0b9c00317c505be0018bf482cf000c5624163800630020afc003185505760018b9082ab000c6174151800629c20a7c003150d052e0018a828293000c5ef4141800631c209fc00319d904ee0018b068273000c66a41378006246a09ac003194904ce0018ab68263000c56a412f8006335a094c00315e9048e0018be6823f000c6794119800630c208bc00316fd04560018caa8227000c66c411180062c3a087c00318f1042e0018b76820b000c599410380062dea07fc003154103f60018b4281eb000c58540f180062892077c003141d03060018a8a8173000c67840b180062962057c00313f102b60018a4a8143000c63a409b88c601d2047c02b0052208a042c2b500e9020e70d807480c713c403a403f919601d2016c02d063217646eb402d828e46c4038816702de018cb2b876d2352026c01f83190006028405491a5005a17442ec82032a1d018e7298ec31e3e3dfc05780ed09663ad202ecbd514f233940318ccd00ba2db2031c08300c601d427f8ce516da0544a1f817f0f421dcc6318f430f3a16ec22e84e1214e262cb43408380c601d403c81d516da4d5404180c10341020e031807509fe2db49aa81512a820682031cce516da4d540418c970d2629e435d943f0ee60a8c90494f90a1e183c031846318c63aacb4385b92cf1018ea1f87730ec613cc0be806281072db4672805d199a5a240be943f0ee61d8c031c7e1010901765ea832d0a6a0a8ca898a410ee61dc464b876321ae017461080630106391c53c408397aa0cb4a89805d18421dc486b87730ec60a8c5208c972cf2020c03a96b7010b003457e408388d25c2c991817d0a1e51da031cbd5065a19743308f4322ce57a4230850f022a4c8c670405d8ee2435c3b987630ef62f5419686bb0a6a183428181030f1e318c32e866122ce59cc28793850229012e154804a80b705cc0ab848c809755548e8401d80962ec402e801d1756003450687e91552017c58a925100b61d6a025c01d00ba2c9c31f8b7c803b018c5d7805d01ee2ec45da804b171625dc593800d142e01a4041801d1705020e35e84370a163d54696971919ed012e031804b00b9018e02e80f71762018c593800d176a0074003873d0d0a0ab40a081ab207a172402f401d9552017499683791aaa0072031c0630fb62e0c02e80f717622ed450b8085292a020c1568141011d0216b8a87ad00bd020e02e80f717622ed435d82110fcd018e5c18a1700ba) (ReplayFast.packedGroup 6 0x1f61519537252e01f203fc55f00fd040e0a48607020604bc0d241038206053c0bf811f02e6040ca1f87730ec61f840a5412f8abe0104041927528ce10c4105812e82a3180401641498c0e052405084b30311028e051810282930044a8541418a1e144c041407f806201fa09fc6bd1a0e3e14016410b9cea042ca4a8d18825f00c47154063806200ec8af806282570104ba34097805a069c04b40f9957e00340da83390f4201e418d80f90101033606680ae8237062c8f0406f9a7e0ecc03740d98d0a0362085c089055a07146838e7481f7125c70040998132060a075c6190409036627d90f0819b02240b340b18112041204cc11529be0072049c11901120302047c09b090502360d081130a22045203fc04128ce010c03180272e3d01ee35d87eb0f361c0c9e3869100eb0ef4ba3820480db026c031404f89b214ca026c4d907bd01262798074808713dc03a404187a601d201dc52100e900c6234807480374da44d9401980aa0122002c00d0369000e00280410036142c0b181f3000601342d7800d00f2059c7ac80188037001402681f30082000c05885af00f200340578f5901dd0016020801b00f200c4a0b8069001a001428f8098806300ec001803100ba57b444b4031800613fc03a9379008204bc23183cb073e006c0188447001a0014a0b8339036a0da2018c4ff00ea000c00d8079008200c4081818902a2047a018c56f0036000c0208031001a00142ec819501f23792018c00d007600b4309800309fe01d402086c9043a013c1b288ce8037000c020801b025e231c01880751e06118c1e59347119e5d841b992b1073e0ff41fc880102be0ce40da816d00da4e4c0978003006201d49a38f0306e6006c23192b12ec2233c1fc88c700820f2c1cf815f00da4c841b2803b0236017401683e308ea14d40c880b10182053c03d80428063000c01d811b008213fc05880ef08be003405782b7005a01740208031000607dc1b2811d091100ee00d80090082000c097808d0b5e00ec03f9320811b00340da8339008201e4a0b8005010301a46ec403b8006003400d800900822cdc2d7811d118e120c2ec8075073e2da427f803b029d013e2aa857310c21ecc1de90d7266e4c2a021c6930aaa1b242b98e5925a6237c3d9843d04fe435c5fd86cf00861432020c003025e013c9d4807509fe0304020805d003603bc040808d005a03c4196812b00f61e841e4408d8d4611842b283968103000c097804f275201d427f818d118e006c35184610f52546a027c041000604bc02781f28083000c09792a706f20ddc25381f28037000c097801b03e63c0c231804126624c7c953852101d6023c47f87388083006c0268205025e0104008808d0c3202040fe8093100e1edc3ee8b868127006c040812f000607cc02081fd156208140268011011a18642ab802d07aa024a037c10b00de399c12b8e7280df01bc12e40938bae0a9485c910f20b9020600d812f00820044046800303e6081402686190d221b2428580b1086e1eb422b87dd0a1e1edc534802d07aa4072020c05d0082142c00d8019009a08146c887bd0ef650fc07840418036006402e804d040a36443de877b287e057200dc003040a04bc00d83c7254e4ea402e836500ea13fc0608093029e0104758401b8006081409786c9038e04fc02e801b088e033406c81150102183c111890881b3111c10280fb0a1e036436788110f6a1b640a48eca81f7118c223854b2616232c99183bd258200b4243861b05e10336097801b088e081409f805d038e01d427f80c1041a03ec06680d98c1e0202066d11b2dea1b3a00dc205027e01740a0801b00ea13fc060820d0199006e0a08003040a04fc02e846315620cfc01681bd01b20e54101817b0bc20ea400d4141827e000c10286c90d8e040c0a78189023e07d41ca807515620cfc06cc1bd0c6a036209fc003025e1b243638011027e0504081814f0312047c03c81f500ea05467ac814b801a03d2049c6c91d961ed43ed809301e103662e790b8811b053c2858154809b030428581188033041428580ee800704bc00c805d00220604001817d009a14240068007017e04c2026c12f003201740088181000605f400680f1017e02ba00cc019005a085c0c74019830204bc1e6856f0326052c0e9934502fa17640268433089203649e891b1011a00641cf878a81b30f4c2b7836517ba10bc14182050aca519a026c3cd07a64d148a884032d16054423c8bdd236203640268357106a0ba47d941938302074c1e9812f2e8e1754b48418f82fa063c28480fd035e001a0c7c0ef035e03c20bec10f0a1203020afc339036a050a0a8c39f25ba58a20a5c0a10a12053a001c1d30c1e2a5403d8509000505060208212827f00341e3863f166e001419c81c5036a06a2097c141027e04ba0a0c14b033e06740938379049200b4231933d02821b2489e81e32bfa08141de918f065a076a09fc14b024e06740cf814106f20924016861302960504364800d00a2076c89d813e829701740a0819d024e067c0f1800d03b604fc9c585f5273a083c01687b3023a1b8a0a4d737005905060898505018104fe09f8128825f053c282812e827f1414057413b841e062c0bb81db027e00b40a0805d0276145400e87a11582001a09fc18b0292183410d813f027505260bb80f103161aec028805d0d06)))) (q (q (ReplayFast.packedGroup 6 0x3c004800d038a0ab40018b370636001405540038082077c15681c50006003c00680f9003a05740b1816702aa54dcacb832f017e300c2878519005a348c01f91cb01690076020800d003a00dc0668089086e0314078401d803a01040ef82ad038a000c006817301ea0cbc6018d231a0a4624048401d803a077c15681c5000610dc0104041803a077c15681c50006046408f80e90181008655180d1269d007615681c500121aec049813e8013008400481c9000a0074004805d0d0602e430481188043003c02080f9001a001419c802100f2032c83381f1010100860108009001e003419c8003037e03e410e80050086017434191611f0222e42a386750cfa480c08a97ff04d10086004800f001a0ce400181bf01f20874002804300820174341802108ca13ac9388f7520ce032c08e93a311723bbc740819701810086006800f01f23e1c8b0807901965a8c73b8f350042027a021c05d0012057430481230d761a0c00180f112ae05cc1b580748013003c07c800d043a0024021808d0d7e000c02e86830c1652f404c88110fea12e40eb8f090225010e02e80030392010c14f802c8087003c0028009008203e403b807b22ea10042ea909a8013003c07c800d001201e40659417000a0ce404040098006003c02e811d09120d94004913100590026007811d21de03e41e6839f008600242ea8eb0808701040e285d902590106020805d009e010c03280f1024601f40b94065837e000c02e8683038a0ab4032806d0232088c085406d8d0602b2032c06d0181010e021804f00ca03c4036c32d01dd0196021804f008201940ae832f001a059a032c05d06d6010c35d8041037e000c02e868300e9010e0278041037e000c02e800f024604640608223011201b404b8065040a154c96c92210af25e341de86bf0f760d0c04d804280db04641b5805c809f01040df800300ba013c03681190182088c1b5812300ba025c03282910409010e39590690085019604497471eae0ef412292f700c901b6020801d8d7606fc001805d0d06003c07c87e50f22020c00e80f102ba1a4ca2d80891012143c1b5806d077a0d8a041c6bb037e000c251805c809f01040df805d009e1a0c00186bb0fca1d4c041815502e627940a740838d76000c3418ea101e201f64ab815c809f048c08c80c1023e0a9c1a287730e9e088c75f4041800601740028041009e00b40d3829e809f074402e8683009e048c08f82a72ac60d141d4877b044607a2027c00f01f21aec027801d1d420622027c69328b602144044041800a0104016807d00ba15540019826808301f4001805d009e01046c88204808301743058683001e03e4ba38009077a010404694bd1e8e2044333845f22ce0452027c7b100fa000c02e86832cfd0026223800f01f2189cba3856500125a348e680412546456c027854a80fb003c07c86bb0d7e069c095820280f7002407c809b0082043403bc04100d900de0aa8089029d008609280cc801f01f40078003004202840b986850546047c35d80a321ed008603d800300fa0084003810f055203f403b803723be183c3308f430ee60664b6f4021800601f43428021010e03c2010c00300fa020c342812302f200340da80210265020e03e81c91d561dcc00681b523a101ee0168083024601ec342807d0c26000c0bc977b0209021e060803701dd020e03e807b005a1af43428003000a4d8a03dc00f005a043c0ee8077800e000c03e80fd03620aa40b5803680431a5401080eb2815008634a86c10fd6502c8de860f0c260084ba240518082159496b85f70c1e0914552402182b600b2007c00f00223d0c041807d001a000c0e481b52985003e0418021034e0144093807d01161a147a1800f001a04c2007c0bf001e073a028c12700fa043c342878f0ee6046a010d519024e020c03e802100ee19743308f43001a01440b28131040a0cbc84040778d7601f40d894c280431aec093808300ee01f4342878f0ee6021cba38565008201ec0104087840a1aec093807d0d0a1e3c3b98083010e017435d81270191021e02891e0810701f4003808700ba004409381230d76020a043c07700fa085c0bc80b1005a02bc1238087000600b48cb8097077a55aa058c00700ee01f40bc81230d76000c07880b101920812058d747077a01040bf80d8815f085c003807d02f2091c13787510f620db4792407780fa000c05786bb01fe01747a1807701620574078836f00eb085c064838d00ea025a058c0ff1e8602bc35d800300fa1e3c3b980b1287e03ba058c07d000602bc07f8f4300ba02b635d86cb0eae1e3c3b9943f01624f1203bc16f000e01dc05640ff815e01f40088103000e02b410f8035054603fc0ec884925024a8c7c58cfe820702bc03e81030d76000c041c6850d961dac3c7875b0106041600681328207004434280ff8d76000c045c78f0ee650fc8f080ef03b2022a057c0c10232043c3428123054601f40e481171c8e044c00882231ce9020e16d81b302f249441579745040a545c016407d8c1a01f408c81a3037e077c008800d02ce057410d81ff020901f603e860b00b901fe15b86c5044249445b5875b0a1e136c041407d820600440a4800d02a2059403f820500fa05dc0bc80f102464f54099407d836a01f4060818b022256dc08b407daa261dcc03e879d025204c4057832301fd) (q (ReplayFast.packedGroup 6 0x1f4016911d00ba00c49b7802a8063001403e9377254a013c01f8031001a0ce404183b91b9900c601f800500fa4a949bb802d01ca00c4210943b223a168c2ce804f00ba003400a802106720a1c03184a908da002402c834d1df65efc1ff92d704a64afc008813480b3373c796904102a60182004c005001a0ce400a8bdd05aa3b7c6e78009208100fe03e802d0c7201f401684cd002a1232018c00500fa00b488e805d005700840068bf0804f168c02c8e00804b003c526402381da0b740124013804200ac0118013122603e414182192f7d008e006800b8062004c0538231015200ac1d0800b014a009c0118017000a00540109157043201ac09e95050956153c01080f9014e00ac01384492a465e441284031815200ac00983a10016029401385d30062001400a802100d604f42554031889a153a009c00d00fa013c038800b015200ac009803f073e126c24b80f92f7e46240188015055a153401380170242055c02d80610a765dcc01a403181ce004c01580a9007e0e7c24b807d231200c435f80f90936013c038800b014a029c0138023002e0054b988065228e5b5c090815700b6018409a4065802a10cc0138017024e04840ab805b288241b4030934f04e23e3a01fc07d009e022470080db01ce01f402780a72312424454c821700ca00fc2d083b3075636b2032d7131bc601ba009c023004e005c44f805d0056474a005c013001600540f5400b81ca00ac054800b073e03e41d0804f2f7e035c2038071203a0afc00d4013805602a4036800b81ba0394005801300e607b2009c07d00170084005802700ca12ac002800d2475002e04580a9014e039406e8e01006e5efc03d85832a46035c071802b0806004c067800b27220c92045c0e501ba38040278089806e5efa043c00f148900ee032803a810b10b433e80fb19f5020ea5d836d153102064c38c64800704dc001407d836e000a03dc0f7000501e6139800280ef058400140758166000a039d22f000501c68ae800280db44a4001406b8d5e000a032c69f0005017634e8002809f1724001402d8b96000a00fc02d003d013616a8004803f007c77c83b3009d007e001805d1e0201946b1806b009a00bc05d91b31d8e08ec11b8ee51daa47ec00f80f72f7d01ae0018f0100ba01946b185cb0b563b5403580f925ba47ec373406b80063c042d58ed50b92172c02e8353296a3b1c11a82ad1dc901960018353259202a429692dd0b9203e429b405d9dee0ee4027c0011ac501361dc83b31dee14b477c4049801e2922021c00f1485010600789ea807f0b44002403d800600040068339002a001459c803d00c237b41dc83b32126425c8d98fd5047608dc82390030b56362a01ec0691bda00ce26694b8803300cc1c880188077005406540398196001201bc00304ca0012017c0f92b4a5cba016c2d30009005600183190009003e007800309160052014ccb12221003e007812709fe004e00e8020801f004c010800f005200345674029805231840038c65065e47443bb86eb0ee61d8c15494a518be57440168035003a0e1459e402d98ca001c154814108722fb2014c00d00062b3c922915d18ba088418c8c65159e1a54003832f1332075470f82b71679003e0068003004203dc003800500020ce418c94bb00520aa48e887730eee1e74375800f1bee00b42af96c30006007400283190d3e16cc31d83bd09ce246433f84592a52151a016cc670c6a191c1dd8df2801f00d400781eb08763e8473c8f8e8053000ca5d898d01ee001c5698c771682267c34a82b7237e0754034968f0ee607fc67c87630f1e31bc2ee95e88043000c00acb270009004e001800506320c5434180070042180c15480150d76300c0098948802b000c0038021002a00d400283191882268c00e86bf002500860018015006a00145938003000a0c5400e80210006001418a94b90d7e025400340218006001c56b8c7722ba31b483d8b44803b000c922869f006200ec6a34015802a001c0ec85350006001418a831903d6268c000833900d252ec6cb4015801a1aec00381d90d06182c979809d152100160018005001a49143f480150982018200ac003000a003492287e9171612cca5d40058006003492286b50d3a000419c8dd907660ee483395a520c90006001801500020384002401580060c648a28073014e005c06580f9257201c48e191b1001a0ce4126967500230184a5d851f021205c2000d1b1001a0ce400091c324da451403988592572005c00a80a7014a08ac0c39427044900060018001000b46a4889803d05b219dc35a40018006491400180dd00020704aab4001800603740528b8b2362003419c854d000a01ac994801d1d7a00448978000803b003419c853b098a52ea008c00d06723af4134939314a100160018b8b01ba153406f80a9014a029c01791b1001a0ce443b8175259e051401482c1073e0b648a581cb0eda1e7c02480f716de002c0268715000a38fc0088a6d143629ac0618a6e802338fc09a89e7055227da007c007030a00e2004c15900c1001629d84b90fd1000e004800f01f2000c0088005022a12e40894005801e007408e80090006004407c8005011a023a002c0050012000c008800f01f2003410e916710321dec01095130275008600480030022003c07c83470fe9007600480030022003c07c8b4c8007) (ReplayFast.packedGroup 5 0x5e2a986ec8027051c039803880131bfcba095d2800b01c400a80090006001400b803901f22dcc00e808709f6004a00bc003001201c400280150d7600e407c8b73024e004c4cd8007008a00d2009c6bb099a02544be4005802a272c5e795370a1e001466584bd00be03e42668c5c800b4c04002813900ee3172004c009000601c400a8951007203e42668ad08013004c00a8001002e00e407c82ad06720a9400c806112920db410b80091f7d006619c80690066373200bc2ad0672253c54c858500d23732001c00d0032186400b8019001a000c00a80690022251403082908007183c2c786190c3600640068003003e005401780410542004419c84e7005e0db4266895300c207846f483531f75007e03d81691609000e00680190c32000c00bc07b0027005401c895501f213345694003801a00640018011802a00e44a780f9099a2b3a001c217002600342c780031af6004400c86190002005401c833901f211ac00b807b0b062ad454f832d2121005ea5a8df501064242009c00d0006006430d8619002e0004008858f004e1334b76801300f22b4a00bc00d002a00a2009c07b0b1e009c6d790c9045e08c400f83950756005c1048013016e36b493b823301f22b82014c339000201846d5400f801e2802013cda30b2236ba001c00d002a000c00c861b0672000401680150672183c30d8019000600c4014858f00ea5ddc01340298b1e0ce40008029005b254c54e8069005900c600180190c32003400a8955067200040348a9f005b0cb46f8402983c2194a013c9f30d9a404a001c0190c32163c307800d002a57ec4a28ab50ca65ddc001858f00d207840cd40198c36186400c802700f6005401c80f9000e0b6c014802b899a0182014c0f9000e1a44266897b12fe04042a9836d15ba182403f8972804f005401c80f9000e008e26689808033187c19786912a6e09f411082a30eea1d043ae87b7229e0b7c15c82bb00aa06ec861824101aa08540348067071e0062002c03b0009007e1038004802301ac002400b806e0014005802b00fa4a94027802d070238042d580110046007c156901f1b9d008e80483bb1b6d007e002801100fa4a94015804f00160e04016802704ee08e46fc8dff01a6190411a8dad009a357400f801b1bd1007e002807d254a013c0058381005600446fc802d004e37fc20880571c0201742c780471bf6021489c80531aee06e40a680228037003419c401180fa013c005802b076a007c23d803d0101002e0028037005601f4952802d001a0054010833903d64a240148cb1276a151c69780bd219e002c12682d105a60b1c008801b028500ae01b800501ca))) (q (ReplayFast.packedGroup 4 0x54002810100060aa400386850d8243dc0258b290079001e00a80050202000c0068007005e00b4154942d0d2a3d6ca5294f900660914018860f2ef1001600d8001000618fc03484cd000e0aa41568dcc8007005400180070046001c00a800d00f601c4002800912f625f40808985002e2512004c4cd000d001600a800d0055000e006800300e20024009804f002a00fc26689cd13c2031c49e4003800600d40018043099a01ec00a800d13ae00140108015001a2544080893b020e1a54a02817f003a2702001c015001a003c00184cd0089000e03d80030022005400684cd05fe2562008c015099a2742001c07b001a00940088015001a0db4001806100d2007a001c55300061a44368881110261ed43db81ef282615da007c00d0076009c03d8041003200dc00780178006005a013c00d004e0094014404593c200944aa4043802a13344ea4037806e010a020c037008100fe01b8048807b00dc093403b806e52ea01cc0370701001e01b8006806b00dc043400f806e003a019c037133500c601b899c805f00dc4d1402d806e2522014c03715a5009e01b8c76804b000c110832f289a2a4c409866d1c31007e6de8d8501e5006601b8024802700040068019002a004c0308339055a0df403e8d7a80330ab400a8013001a018419c80012c01) (q (ReplayFast.packedGroup 2 0x1b0400d8001001e25cc01c8507001637a411d9132801f00544c2800d128a1a5415b8051111224b2005c003002a0014004863f002626140068945105e25f4027897b0c06001c34281010d82141cbb64009800618fc0048015000a040400386850d82003481782928013000c31f8015000a004c005804f20da) (ReplayFast.packedGroup 1 0x68015000200ac01d4001801200540028003130a00344a286950c7e004c003882f12fa013c4bd836d11be25fc30186850202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35888 : (runProg 6 (evenMask 217) (s35888,get4 s35888 0) p35888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h36 h44 h52 h64 h84 h90 h94 h100 h108 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s35888 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,Z7597,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4969 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5723,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6864,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u93 93),(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5051 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5792,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7002,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4655,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5501,Z1385,Z1385⟩,⟨(R u62 Z2360 62),Z6047,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z7165 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4835 u96 96),Z620,Z620⟩,⟨(R Z1759 u100 100),(R Z5598 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2596,Z6763,Z2596,Z2596⟩,⟨Z3645,Z7403,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3991,(R (R Z7650 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R (R Z4987 u78 78) u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2010 71),Z5741,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2848,Z6893,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),(R Z4435 u96 96),Z7790,(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),(R Z5429 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2234,(R Z5810 u127 127),Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z7055,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4724,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),(R (R Z5518 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2428,(R Z6495 u28 28),Z2428,Z2428⟩,⟨Z3447,Z7216,Z3447,Z3447⟩⟩,⟨⟨(R Z675 u30 30),Z4866,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1814 u100 100),(R Z5614 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2644,(R Z6791 u52 52),Z2644,Z2644⟩,⟨Z3738,Z7456,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u127 127),Z7697,(R u65 Z65 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5014 u78 78),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2058,(R Z5760 u127 127),Z2058,Z2058⟩,⟨Z2888,Z6924,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5457,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5833,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7083,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z543,(R (R Z4750 u78 78) u127 127),Z543,Z543⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5548 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u44 Z2467 44),Z6719,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3510,Z7258,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z736 71),Z4884,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,(R (R Z5631 u96 96) u127 127),Z1893,Z1893⟩,⟨Z2663,Z6817,Z2663,Z2663⟩,⟨Z3786,Z7514,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4103 u78 78),(R Z7725 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1086 22),(R Z5032 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u121 Z2112 121),Z5776,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2937 57),Z6965,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4608,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5477,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z5858,Z2318,Z2318⟩,⟨Z3322,Z7121,Z3322,Z3322⟩⟩,⟨⟨Z575,(R Z4817 u93 93),Z575,Z575⟩,⟨(R u65 Z1703 65),(R Z5568 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6742,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z783,(R Z4902 u127 127),Z783,Z783⟩,⟨Z1923,(R (R Z5649 u96 96) u127 127),Z1923,Z1923⟩,⟨Z2740,(R Z6843 u28 28),Z2740,Z2740⟩,⟨Z3830,(R Z7568 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,Z7607,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4973 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z6876 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4408 u93 93),(R (R Z7761 u28 28) u52 52),(R u22 Z267 22)⟩,⟨(R u71 Z1158 71),(R (R Z5055 u78 78) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5797,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),(R Z7020 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,Z4675,Z453,Z453⟩,⟨Z1389,(R Z5505 u127 127),Z1389,Z1389⟩,⟨(R u62 Z2367 62),Z6065,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩,⟨⟨(R Z647 u78 78),Z4851,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1763,(R Z5602 u96 96),Z1763,Z1763⟩,⟨(R Z2610 u122 122),Z6772,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3665,(R Z7413 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4010,Z7655,(R u65 Z32 65)⟩,⟨Z961,(R Z5002 u78 78),Z961,Z961⟩,⟨(R u71 Z2018 71),Z5747,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z6898,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R Z4447 u96 96),(R Z7810 u52 52),(R u71 Z322 71)⟩,⟨(R u20 Z1200 20),(R Z5434 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2238 u108 108),Z5814,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3069 u127 127),Z7060,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z515,(R Z4736 u78 78),Z515,Z515⟩,⟨Z1554,(R Z5534 u93 93),Z1554,Z1554⟩,⟨Z2434,(R Z6525 u52 52),Z2434,Z2434⟩,⟨Z3455,Z7227,Z3455,Z3455⟩⟩,⟨⟨Z705,Z4870,Z705,Z705⟩,⟨(R u36 Z1819 36),(R Z5618 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2648,(R Z6796 u28 28),Z2648,Z2648⟩,⟨Z3752,Z7461,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4064 u78 78),Z7702,(R u65 Z69 65)⟩,⟨Z1049,(R Z5018 u78 78),Z1049,Z1049⟩,⟨Z2071,Z5764,Z2071,Z2071⟩,⟨(R (R Z2904 u52 52) u64 64),Z6934,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4561,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),Z5464,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2255 44),(R Z5837 u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 Z3191 62),Z7095,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,Z4803,Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5553 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6724,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3522,Z7267,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z4888 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R Z5635 u96 96),Z1898,Z1898⟩,⟨Z2694,Z6828,Z2694,Z2694⟩,⟨Z3801,(R Z7522 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z4116 u78 78),(R Z7735 u28 28),(R u36 (R u20 Z161 20) 36)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z5036 u78 78),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u121 Z2121 121),Z5780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4618 u127 127),Z386,Z386⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨Z2332,Z5866,Z2332,Z2332⟩,⟨Z3333,(R Z7132 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z583,(R Z4821 u93 93),Z583,Z583⟩,⟨(R u36 Z1723 36),(R Z5573 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),Z6747,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3595,Z7345,Z3595,Z3595⟩⟩,⟨⟨(R Z806 u78 78),(R Z4955 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1931,Z5709,Z1931,Z1931⟩,⟨Z2757,Z6848,Z2757,Z2757⟩,⟨Z3837,Z7581,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R Z7621 u52 52),(R u65 Z19 65)⟩,⟨Z864,(R (R (R Z4978 u78 78) u93 93) u127 127),Z864,Z864⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6885,Z2826,Z2826⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4416 u93 93),Z7769,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2198 44),Z5802,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3029 57),Z7038,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4699,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1393,(R (R Z5510 u93 93) u96 96),Z1393,Z1393⟩,⟨Z2402,Z6233,Z2402,Z2402⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨Z653,(R Z4858 u127 127),Z653,Z653⟩,⟨(R u36 Z1770 36),(R Z5606 u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2632,Z6780,Z2632,Z2632⟩,⟨Z3675,Z7437,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R Z7676 u52 52),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z5006 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5752 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z6903,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z327 71),(R Z4459 u96 96),Z7824,(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5438 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2243 44),(R Z5822 u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7070,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z522,(R Z4741 u78 78),Z522,Z522⟩,⟨Z1566,(R Z5539 u93 93),Z1566,Z1566⟩,⟨(R Z2452 u127 127),Z6589,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3470,Z7245,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),Z4874,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1825 36),(R Z5622 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2655,Z6801,Z2655,Z2655⟩,⟨Z3763,Z7494,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4069 u78 78) u96 96),Z7707,Z88⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5022 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z5768,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2923,Z6939,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z343 7),Z4582,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5468,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5845,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R Z3233 u64 64),Z7099,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u44 Z553 44),Z4808,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1672 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,⟨Z3530,Z7293,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z751 71),(R Z4893 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,(R Z5639 u96 96),Z1903,Z1903⟩,⟨(R Z2714 u84 84),Z6832,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3808,(R Z7530 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4339,(R Z7741 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5040 u78 78),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u121 Z2128 121),Z5784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z6984,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4628,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,Z5488,Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5871 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3372,Z7142,Z3372,Z3372⟩⟩,⟨⟨Z593,(R (R Z4825 u93 93) u127 127),Z593,Z593⟩,⟨Z1737,(R Z5579 u93 93),Z1737,Z1737⟩,⟨Z2579,Z6753,Z2579,Z2579⟩,⟨Z3614,(R (R Z7360 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4959 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1945,Z5713,Z1945,Z1945⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6854 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3859,(R Z7588 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7634,(R u65 Z23 65)⟩,⟨(R u90 Z899 90),(R (R Z4983 u78 78) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1995 7),(R Z5737 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z6889,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z306 7),(R Z4430 u96 96),Z7779,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5425 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,(R Z5806 u127 127),Z2228,Z2228⟩,⟨(R u57 Z3033 57),Z7044,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z480 90),Z4712,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u90 Z1436 90),(R (R Z5514 u93 93) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2413,Z6359,Z2413,Z2413⟩,⟨Z3441,(R Z7200 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z663,Z4862,Z663,Z663⟩,⟨Z1802,(R Z5610 u96 96),Z1802,Z1802⟩,⟨(R Z2638 u52 52),Z6785,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3708,(R Z7448 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R Z7691 u28 28),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),(R Z5010 u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2044,Z5756,Z2044,Z2044⟩,⟨(R Z2875 u127 127),Z6919,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4524,(R Z7832 u52 52),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),(R (R Z5442 u96 96) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5828,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7074,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4745 u78 78),Z535,Z535⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5543 u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2458,Z6714,Z2458,Z2458⟩,⟨Z3503,(R Z7252 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),Z4880,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5626 u96 96),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩,⟨Z3780,Z7505,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4086 u78 78),Z7713,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1079 22),(R Z5027 u78 78),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6957 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4590,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5473,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2295,(R Z5852 u127 127),Z2295,Z2295⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z561 44),(R Z4812 u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1695 65),(R Z5564 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z6738 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨Z774,Z4898,Z774,Z774⟩,⟨Z1919,(R Z5645 u96 96),Z1919,Z1919⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6839 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3826,(R Z7537 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4359,(R Z7747 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5045 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2147 44),(R Z5788 u127 127),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u121 Z2961 121),(R Z6996 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4646 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z5993,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u108 108),(R Z4830 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1755,(R (R Z5583 u93 93) u127 127),Z1755,Z1755⟩,⟨Z2585,Z6757,Z2585,Z2585⟩,⟨Z3618,(R Z7368 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z825 1),(R Z4964 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1951,Z5717,Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3864,(R Z7592 u28 28),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7600,(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R Z4970 u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5724 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),Z6866,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u93 93),(R Z7754 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5052 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5794,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7006,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5502 u127 127),Z1386,Z1386⟩,⟨(R u62 Z2362 62),Z6051,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4836 u96 96),Z621,Z621⟩,⟨(R Z1760 u100 100),(R Z5599 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2602,Z6764,Z2602,Z2602⟩,⟨Z3647,Z7404,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,Z7652,(R u65 Z29 65)⟩,⟨Z943,(R (R Z4988 u78 78) u96 96),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5742 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,Z6894,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z319 71),(R Z4439 u96 96),Z7798,(R u71 Z319 71)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R (R Z5430 u93 93) u127 127),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2235,Z5811,Z2235,Z2235⟩,⟨(R u121 Z3058 121),Z7056,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4727 u127 127),Z493,Z493⟩,⟨(R Z1471 u30 30),(R (R Z5519 u93 93) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2429,Z6497,Z2429,Z2429⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z676 u30 30),(R Z4867 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1815 u100 100),(R Z5615 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6793,Z2645,Z2645⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u127 127),Z7698,(R u65 Z66 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5015 u78 78),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2059,Z5761,Z2059,Z2059⟩,⟨(R (R Z2899 u52 52) u64 64),Z6925,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4551 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2252 44),(R Z5834 u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u62 Z3181 62),Z7084,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z544,(R Z4799 u93 93),Z544,Z544⟩,⟨Z1614,(R Z5549 u93 93),Z1614,Z1614⟩,⟨(R u44 Z2472 44),Z6720,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3512,Z7260,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),Z4885,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,(R Z5632 u96 96),Z1894,Z1894⟩,⟨Z2664,Z6818,Z2664,Z2664⟩,⟨Z3787,Z7515,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,(R Z4113 u78 78),(R Z7732 u52 52),Z141⟩,⟨(R u22 Z1088 22),(R Z5033 u78 78),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4610,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5479,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z5860,Z2319,Z2319⟩,⟨Z3323,Z7122,Z3323,Z3323⟩⟩,⟨⟨Z577,(R Z4818 u93 93),Z577,Z577⟩,⟨(R u65 Z1704 65),(R Z5569 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6743,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7336,Z3591,Z3591⟩⟩,⟨⟨Z791,(R Z4903 u127 127),Z791,Z791⟩,⟨Z1924,(R Z5650 u96 96),Z1924,Z1924⟩,⟨Z2741,(R Z6845 u28 28),Z2741,Z2741⟩,⟨Z3832,Z7569,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7613,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4975 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5729,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u22 Z2790 22) 62),Z6877,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨Z269,(R Z4411 u93 93),(R Z7762 u28 28),Z269⟩,⟨(R u71 Z1161 71),(R (R Z5056 u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z7021,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4687,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1390,Z5506,Z1390,Z1390⟩,⟨(R u62 Z2368 62),Z6067,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,Z7185,Z3417,Z3417⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4852,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1764 u100 100),(R Z5603 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6774,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3668,Z7416,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4012,Z7657,(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R Z5003 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z5748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,(R Z6899 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),(R Z4451 u96 96),Z7811,(R u71 Z324 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5435 u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2239 u108 108),(R Z5816 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨Z517,(R (R Z4737 u78 78) u93 93),Z517,Z517⟩,⟨Z1555,(R Z5535 u93 93),Z1555,Z1555⟩,⟨(R Z2448 u127 127),(R Z6533 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,Z7237,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),Z4871,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5619 u96 96),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2649,Z6797,Z2649,Z2649⟩,⟨Z3754,Z7463,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4065 u78 78) u93 93),(R Z7703 u52 52),(R u65 Z70 65)⟩,⟨Z1062,(R Z5019 u78 78),Z1062,Z1062⟩,⟨Z2072,Z5765,Z2072,Z2072⟩,⟨Z2910,(R Z6936 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z340 7),Z4562,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),Z5465,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5838,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7096,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,Z4804,Z548,Z548⟩,⟨Z1659,(R Z5554 u93 93),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),Z6730,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z4889,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z5636 u96 96),Z1899,Z1899⟩,⟨Z2697,(R Z6829 u28 28),Z2697,Z2697⟩,⟨Z3803,(R Z7524 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4120 u78 78) u127 127),(R Z7736 u28 28),(R Z188 u84 84)⟩,⟨(R u22 Z1099 22),(R Z5037 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u121 Z2123 121),Z5781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2942 57),(R Z6980 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4619 u127 127),Z387,Z387⟩,⟨Z1370,Z5485,Z1370,Z1370⟩,⟨Z2334,(R Z5868 u127 127),Z2334,Z2334⟩,⟨Z3335,(R (R Z7135 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z584,(R Z4822 u93 93),Z584,Z584⟩,⟨(R u36 Z1724 36),(R Z5574 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z6749,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,Z7346,Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4956 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,⟨Z2758,Z6849,Z2758,Z2758⟩,⟨Z3841,Z7582,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7630 u52 52),(R u65 Z20 65)⟩,⟨(R u20 Z868 20),(R (R Z4980 u78 78) u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1990 7),Z5733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4419 u93 93) u127 127),Z7771,(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1169 71),(R Z5422 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z5803,Z2207,Z2207⟩,⟨(R u57 Z3030 57),Z7039,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4703,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1423 90),(R (R Z5511 u93 93) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2404,Z6265,Z2404,Z2404⟩,⟨Z3427,(R Z7192 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z654,Z4859,Z654,Z654⟩,⟨(R u36 Z1771 36),(R (R Z5607 u96 96) u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2634 u52 52),Z6782,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨Z969,(R Z5007 u78 78),Z969,Z969⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨Z2864,Z6905,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),(R Z4463 u96 96),(R Z7825 u52 52),(R u71 Z328 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5439 u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5824,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7071,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z523,(R Z4742 u78 78),Z523,Z523⟩,⟨Z1571,(R Z5540 u93 93),Z1571,Z1571⟩,⟨(R Z2453 u127 127),(R Z6593 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3471,Z7247,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4875 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5623 u96 96),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2656,(R Z6804 u52 52),Z2656,Z2656⟩,⟨Z3775,(R Z7499 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4071 u78 78) u96 96),Z7709,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5023 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2079 u100 100),Z5769,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6948,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4586 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5470,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5846 u127 127),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R Z3234 u64 64),Z7100,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u44 Z555 44),Z4809,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1689 65),(R Z5559 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6734,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7294,Z3531,Z3531⟩⟩,⟨⟨Z758,Z4894,Z758,Z758⟩,⟨Z1905,(R Z5640 u96 96),Z1905,Z1905⟩,⟨(R (R Z2715 u84 84) u100 100),Z6834,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3823,Z7531,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4343,(R Z7743 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨Z1129,(R (R Z5041 u78 78) u127 127),Z1129,Z1129⟩,⟨Z2131,(R Z5785 u127 127),Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z6985,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4631,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5872 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3373,(R Z7143 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z594 u108 108),(R Z4827 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1743,(R (R Z5580 u93 93) u127 127),Z1743,Z1743⟩,⟨(R Z2581 u52 52),(R Z6754 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3615,Z7362,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z4960 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1948,Z5714,Z1948,Z1948⟩,⟨(R (R Z2767 u118 118) u125 125),Z6855,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3860,(R Z7589 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3898 u78 78),Z7636,(R u65 Z25 65)⟩,⟨(R u90 Z910 90),(R (R Z4984 u78 78) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z5738,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z6890,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4431 u96 96),(R Z7780 u52 52),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5426 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,Z5807,Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z7046,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,Z4716,Z481,Z481⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5515 u93 93) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2423,Z6367,Z2423,Z2423⟩,⟨Z3443,Z7202,Z3443,Z3443⟩⟩,⟨⟨Z665,Z4863,Z665,Z665⟩,⟨Z1805,(R Z5611 u96 96),Z1805,Z1805⟩,⟨Z2640,Z6786,Z2640,Z2640⟩,⟨Z3733,(R Z7450 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R Z7692 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),(R (R Z5011 u78 78) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u36 Z2047 36),Z5757,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2876 u127 127),Z6920,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4532,Z7836,(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z5454,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u44 Z2248 44),Z5830,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7075,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z538,(R Z4746 u78 78),Z538,Z538⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5544 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u44 Z2459 44),Z6715,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3505,(R Z7254 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4881,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5627 u96 96),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2660,Z6813,Z2660,Z2660⟩,⟨Z3782,(R Z7510 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4088 u78 78),Z7715,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1080 22),(R (R Z5028 u78 78) u127 127),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u57 Z2086 57),(R Z5773 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6961 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4594,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨Z2308,Z5855,Z2308,Z2308⟩,⟨Z3319,(R Z7118 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4813 u93 93) u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1698 65),(R (R Z5565 u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),Z6739,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩,⟨⟨Z777,Z4899,Z777,Z777⟩,⟨Z1920,(R (R Z5646 u96 96) u127 127),Z1920,Z1920⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩,⟨Z3827,Z7538,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4367 u127 127),(R Z7749 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5046 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2151 44),Z5789,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2962 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4647 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨(R u62 Z2354 62),Z6029,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩,⟨⟨(R Z598 u108 108),(R Z4832 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1756,(R Z5584 u93 93),Z1756,Z1756⟩,⟨(R Z2586 u52 52),Z6759,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,Z7378,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4965 u78 78) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,Z5719,Z1954,Z1954⟩,⟨(R u62 Z2774 62),Z6860,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3866,(R Z7594 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,Z7602,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R (R Z4971 u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5726,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),(R Z6867 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4403 u93 93),(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5053 u78 78) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5795 u127 127),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7009,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨Z1387,Z5503,Z1387,Z1387⟩,⟨(R u62 Z2364 62),Z6057,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,Z7174,Z3412,Z3412⟩⟩,⟨⟨Z625,(R (R Z4837 u96 96) u127 127),Z625,Z625⟩,⟨(R Z1761 u100 100),(R Z5600 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6769 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3651,(R Z7409 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u93 93),Z7653,(R u65 Z30 65)⟩,⟨Z954,(R (R Z4989 u78 78) u96 96),Z954,Z954⟩,⟨(R u71 Z2013 71),Z5745,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2851,Z6895,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),(R Z4440 u96 96),(R Z7801 u52 52),(R u71 Z320 71)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5432 u96 96),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R Z2236 u108 108),Z5812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3059 121),(R Z7058 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,(R Z4731 u127 127),Z503,Z503⟩,⟨(R Z1472 u30 30),(R (R (R Z5520 u93 93) u96 96) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2431,Z6513,Z2431,Z2431⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩,⟨⟨(R Z677 u30 30),Z4868,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1816 u100 100),(R (R Z5616 u96 96) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2646,Z6794,Z2646,Z2646⟩,⟨Z3741,(R Z7459 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4061 u78 78),Z7699,(R u65 Z67 65)⟩,⟨Z1023,(R Z5016 u78 78),Z1023,Z1023⟩,⟨Z2064,Z5762,Z2064,Z2064⟩,⟨(R (R Z2900 u52 52) u64 64),Z6932,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4552 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5835,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u62 Z3188 62),Z7086,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z545,(R Z4800 u96 96),Z545,Z545⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5550 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6721 u28 28),Z2489,Z2489⟩,⟨Z3515,Z7262,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z740 71),Z4886,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1895,(R Z5633 u96 96),Z1895,Z1895⟩,⟨Z2665,(R Z6819 u28 28),Z2665,Z2665⟩,⟨Z3789,Z7516,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4114 u78 78),(R Z7733 u28 28),(R u20 Z158 20)⟩,⟨(R u22 Z1095 22),(R Z5034 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u121 Z2117 121),(R Z5778 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6973,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4614,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R Z5480 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,(R Z5862 u127 127),Z2320,Z2320⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨Z578,(R Z4819 u93 93),Z578,Z578⟩,⟨Z1712,(R Z5570 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6745,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3593,(R Z7343 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z802,(R (R Z4952 u78 78) u93 93),Z802,Z802⟩,⟨Z1925,(R (R Z5651 u96 96) u127 127),Z1925,Z1925⟩,⟨Z2743,(R (R Z6846 u28 28) u52 52),Z2743,Z2743⟩,⟨Z3833,(R Z7578 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7615,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4976 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z5730,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z6883 u52 52),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4414 u93 93),(R (R Z7766 u28 28) u52 52),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1163 71),(R (R Z5418 u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2194 44),Z5800,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3021 57),(R Z7025 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,(R Z4691 u127 127),Z462,Z462⟩,⟨Z1391,(R Z5507 u127 127),Z1391,Z1391⟩,⟨Z2370,Z6089,Z2370,Z2370⟩,⟨Z3422,Z7188,Z3422,Z3422⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4853,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1765,(R Z5604 u96 96),Z1765,Z1765⟩,⟨(R (R Z2612 u118 118) u122 122),Z6778,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3670,(R Z7421 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4014,Z7672,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5004 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5749 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z6900,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),(R Z4455 u96 96),Z7818,(R u71 Z325 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5436 u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2240 u108 108),Z5818,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7068,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4738 u78 78) u96 96),Z518,Z518⟩,⟨Z1557,(R Z5536 u93 93),Z1557,Z1557⟩,⟨(R Z2450 u127 127),(R Z6549 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3458,Z7240,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),Z4872,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1822 36),(R Z5620 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2651,Z6798,Z2651,Z2651⟩,⟨Z3756,Z7469,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4067 u78 78) u93 93),Z7704,(R u65 Z71 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5020 u78 78) u127 127),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2076,Z5766,Z2076,Z2076⟩,⟨Z2911,Z6937,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z341 7),Z4563,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5466,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5841,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3231,(R Z7097 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u44 Z550 44),Z4805,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1663 1),(R Z5555 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6731,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3527,Z7284,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),Z4891,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,(R (R Z5637 u96 96) u127 127),Z1900,Z1900⟩,⟨Z2703,Z6830,Z2703,Z2703⟩,⟨Z3805,(R Z7526 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4319 u96 96),(R Z7738 u28 28),(R Z189 u100 100)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5038 u78 78),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u121 Z2125 121),(R Z5782 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R Z6982 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4620 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨Z2336,Z5869,Z2336,Z2336⟩,⟨Z3339,Z7137,Z3339,Z3339⟩⟩,⟨⟨Z586,(R Z4823 u93 93),Z586,Z586⟩,⟨(R u36 Z1726 36),(R Z5575 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),Z6750,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,(R Z7353 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4957 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1942,Z5711,Z1942,Z1942⟩,⟨Z2761,Z6851,Z2761,Z2761⟩,⟨Z3854,Z7583,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R Z7632 u52 52),(R u65 Z21 65)⟩,⟨(R u22 (R u20 Z876 20) 22),(R (R Z4981 u78 78) u96 96),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R u7 Z1992 7),Z5734,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z304 7),(R Z4427 u96 96),(R Z7774 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5423 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,Z5804,Z2209,Z2209⟩,⟨(R u57 Z3031 57),Z7042,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4704,Z470,Z470⟩,⟨(R u90 Z1424 90),(R (R Z5512 u93 93) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2407,Z6305,Z2407,Z2407⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩,⟨⟨Z656,Z4860,Z656,Z656⟩,⟨(R u36 Z1773 36),(R Z5608 u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2635 u52 52),(R Z6783 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3679,(R Z7445 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5008 u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u36 Z2041 36),Z5754,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2872 u127 127),Z6906,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4464 u96 96),Z7826,(R u71 Z329 71)⟩,⟨Z1235,(R Z5440 u96 96),Z1235,Z1235⟩,⟨(R u44 Z2245 44),Z5826,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7072 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z525,(R Z4743 u78 78),Z525,Z525⟩,⟨Z1574,(R (R Z5541 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2454,Z6597,Z2454,Z2454⟩,⟨Z3472,(R Z7248 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),Z4876,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5624 u96 96) u127 127),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩,⟨Z3776,(R Z7502 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4072 u78 78) u96 96),(R Z7710 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5024 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2081 u100 100),Z5770,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6950,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4587 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1328 90),Z5471,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2261 44),Z5848,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3235 u64 64),Z7102,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,Z4810,Z557,Z557⟩,⟨(R u65 Z1692 65),(R Z5560 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6735,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3533,Z7295,Z3533,Z3533⟩⟩,⟨⟨Z770,Z4895,Z770,Z770⟩,⟨Z1911,(R Z5641 u96 96),Z1911,Z1911⟩,⟨(R (R Z2716 u84 84) u100 100),Z6836,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3824,Z7534,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,Z4347,(R Z7745 u28 28),Z194⟩,⟨(R u7 Z1132 7),(R Z5043 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6990 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4642,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z5492,Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),Z5955,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨(R Z595 u108 108),(R Z4828 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1744,(R Z5581 u93 93),Z1744,Z1744⟩,⟨(R Z2582 u52 52),Z6755,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3616,Z7363,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R Z4961 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1949,Z5715,Z1949,Z1949⟩,⟨(R (R Z2769 u118 118) u125 125),Z6856,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3861,(R Z7590 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u78 78),(R Z7641 u52 52),(R u65 Z26 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4985 u78 78) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1997 7),Z5739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,(R Z6891 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R Z4432 u96 96),Z7781,(R u7 Z316 7)⟩,⟨Z1177,(R Z5427 u93 93),Z1177,Z1177⟩,⟨Z2232,Z5808,Z2232,Z2232⟩,⟨(R u121 Z3046 121),(R Z7051 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4719 u127 127),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1461,(R (R Z5516 u93 93) u96 96),Z1461,Z1461⟩,⟨Z2426,(R Z6395 u52 52),Z2426,Z2426⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩,⟨⟨Z667,Z4864,Z667,Z667⟩,⟨Z1808,(R Z5612 u96 96),Z1808,Z1808⟩,⟨Z2642,Z6788,Z2642,Z2642⟩,⟨Z3735,(R (R Z7451 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R (R Z7695 u28 28) u52 52),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5012 u78 78),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u36 Z2049 36),Z5758,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2877 u127 127),(R Z6922 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4535,(R Z7842 u52 52),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5455,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2249 44),(R Z5831 u127 127),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7076,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z540,(R Z4748 u78 78),Z540,Z540⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5545 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u44 Z2461 44),Z6716,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3508,(R (R Z7255 u28 28) u52 52),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z725 7),(R Z4882 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5629 u96 96),Z1871,Z1871⟩,⟨Z2661,Z6815,Z2661,Z2661⟩,⟨Z3783,(R Z7512 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4092 u78 78),(R Z7716 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1082 22),(R Z5029 u78 78),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),Z6962,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4602,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5475,Z1358,Z1358⟩,⟨Z2310,(R Z5856 u127 127),Z2310,Z2310⟩,⟨Z3320,Z7119,Z3320,Z3320⟩⟩,⟨⟨Z573,(R Z4815 u93 93),Z573,Z573⟩,⟨(R u65 Z1700 65),(R Z5566 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6740,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩,⟨⟨Z779,(R Z4900 u127 127),Z779,Z779⟩,⟨Z1921,(R Z5647 u96 96),Z1921,Z1921⟩,⟨Z2723,(R Z6841 u28 28),Z2723,Z2723⟩,⟨Z3828,Z7547,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4371 u93 93) u96 96),(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5049 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z5790,Z2161,Z2161⟩,⟨(R u121 Z2963 121),(R Z7000 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4648 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5497,Z1381,Z1381⟩,⟨(R u62 Z2356 62),Z6031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3385,(R Z7156 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4833 u96 96),Z599,Z599⟩,⟨Z1757,(R (R Z5585 u93 93) u127 127),Z1757,Z1757⟩,⟨Z2589,Z6761,Z2589,Z2589⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u62 Z2777 62),(R Z6861 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3868,(R (R Z7595 u28 28) u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R Z7603 u52 52),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4972 u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5727,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6868,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨Z247,(R Z4407 u93 93),(R Z7760 u28 28),Z247⟩,⟨(R u7 Z1149 7),(R Z5054 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5796,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4671 u127 127),Z440,Z440⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨(R u62 Z2365 62),Z6059,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4850,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1762 u100 100),(R Z5601 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6771,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3663,Z7412,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3999 u96 96),Z7654,(R u65 Z31 65)⟩,⟨Z958,(R (R (R Z4990 u78 78) u96 96) u127 127),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5746 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,Z6896,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),(R Z4443 u96 96),Z7802,(R u71 Z321 71)⟩,⟨(R u22 Z1197 22),(R Z5433 u96 96),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2237 u108 108),(R Z5813 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3060 121),Z7059,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z514,(R Z4732 u127 127),Z514,Z514⟩,⟨Z1553,(R Z5532 u93 93),Z1553,Z1553⟩,⟨Z2432,Z6515,Z2432,Z2432⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩,⟨⟨(R Z678 u30 30),Z4869,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1817,(R Z5617 u96 96),Z1817,Z1817⟩,⟨Z2647,Z6795,Z2647,Z2647⟩,⟨Z3742,Z7460,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4063 u78 78),Z7700,(R u65 Z68 65)⟩,⟨(R u22 Z1032 22),(R Z5017 u78 78),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2070,Z5763,Z2070,Z2070⟩,⟨(R (R Z2903 u52 52) u64 64),Z6933,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4554,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5463 u127 127),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2254 44),(R Z5836 u127 127),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 Z3189 62),Z7090,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z546,Z4802,Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5552 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6723,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3519,Z7265,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R Z5634 u96 96),Z1897,Z1897⟩,⟨Z2693,(R Z6827 u52 52),Z2693,Z2693⟩,⟨Z3792,(R Z7520 u52 52),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R Z4115 u78 78),(R Z7734 u28 28),(R u36 (R u20 Z160 20) 36)⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z5035 u78 78) u127 127),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u121 Z2119 121),Z5779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4616,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),Z5481,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2321,Z5864,Z2321,Z2321⟩,⟨Z3328,Z7127,Z3328,Z3328⟩⟩,⟨⟨Z580,(R Z4820 u93 93),Z580,Z580⟩,⟨(R u36 Z1715 36),(R (R Z5571 u93 93) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2547 121),(R Z6746 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7344,Z3594,Z3594⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4953 u78 78) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1928,(R (R Z5652 u96 96) u127 127),Z1928,Z1928⟩,⟨Z2744,(R Z6847 u28 28),Z2744,Z2744⟩,⟨Z3835,Z7580,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7616 u52 52),(R u1 Z18 1)⟩,⟨Z859,(R (R Z4977 u78 78) u93 93),Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z5731 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R Z295 u78 78),(R Z4415 u93 93),(R (R Z7768 u28 28) u52 52),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5420 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2196 44),(R Z5801 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3022 57),Z7037,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4695,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1392,(R Z5508 u127 127),Z1392,Z1392⟩,⟨Z2401,Z6097,Z2401,Z2401⟩,⟨Z3424,Z7189,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),Z4857,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1768 36),(R Z5605 u96 96),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2613,Z6779,Z2613,Z2613⟩,⟨Z3672,Z7435,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4022,Z7673,Z35⟩,⟨(R Z967 u84 84),(R Z5005 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z5750,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2858,Z6901,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),(R Z4456 u96 96),(R Z7821 u52 52),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5437 u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2241,Z5821,Z2241,Z2241⟩,⟨Z3106,Z7069,Z3106,Z3106⟩⟩,⟨⟨Z519,(R Z4740 u78 78),Z519,Z519⟩,⟨Z1560,(R Z5538 u93 93),Z1560,Z1560⟩,⟨(R Z2451 u127 127),(R Z6551 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,Z7241,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),Z4873,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5621 u96 96),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2652,Z6799,Z2652,Z2652⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4068 u78 78) u93 93),Z7705,Z87⟩,⟨(R Z1072 u86 86),(R Z5021 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2077 u100 100),(R Z5767 u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2914,Z6938,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),Z4571,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5467,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2258 44),(R Z5842 u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3232 u64 64),Z7098,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z551,Z4807,Z551,Z551⟩,⟨(R u1 Z1666 1),(R Z5557 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6732,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3528,(R Z7290 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),Z4892,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z5638 u96 96),Z1902,Z1902⟩,⟨(R Z2713 u100 100),Z6831,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3806,(R (R Z7529 u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4334,(R (R Z7739 u28 28) u52 52),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z5039 u78 78),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u121 Z2126 121),Z5783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4624,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5487 u127 127),Z1373,Z1373⟩,⟨Z2339,(R Z5870 u127 127),Z2339,Z2339⟩,⟨Z3341,Z7138,Z3341,Z3341⟩⟩,⟨⟨Z589,(R Z4824 u93 93),Z589,Z589⟩,⟨Z1729,(R (R Z5576 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2560,Z6751,Z2560,Z2560⟩,⟨Z3613,(R Z7357 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z809 u96 96),(R Z4958 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨Z2764,Z6853,Z2764,Z2764⟩,⟨Z3858,(R Z7586 u52 52),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7633 u28 28),(R u65 Z22 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R (R Z4982 u78 78) u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,Z6888,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z305 7),(R Z4428 u96 96),Z7777,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5424 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨(R u57 Z3032 57),(R Z7043 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4707 u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1430,(R (R Z5513 u93 93) u96 96),Z1430,Z1430⟩,⟨Z2411,Z6325,Z2411,Z2411⟩,⟨Z3430,Z7199,Z3430,Z3430⟩⟩,⟨⟨Z657,Z4861,Z657,Z657⟩,⟨Z1791,(R Z5609 u96 96),Z1791,Z1791⟩,⟨(R Z2637 u52 52),Z6784,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7446 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4031,(R Z7690 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z5009 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u36 Z2042 36),Z5755,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2873 u127 127),Z6918,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4467 u96 96) u127 127),(R Z7830 u52 52),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5441 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2246 44),(R Z5827 u127 127),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7073,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z529,(R Z4744 u78 78),Z529,Z529⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5542 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u44 Z2455 44),Z6713,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3501,(R Z7250 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z4877,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1831 36),(R Z5625 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2658,Z6810,Z2658,Z2658⟩,⟨Z3778,Z7503,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4080 u78 78),Z7711,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1077 22),(R Z5025 u78 78),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2082 u100 100),Z5771,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2927 u118 118),Z6952,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4588 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5472 u127 127),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5850,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3317,(R Z7105 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z559 44),Z4811,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1694 65),(R Z5563 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6737,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z7297 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z771,(R Z4897 u127 127),Z771,Z771⟩,⟨Z1914,(R (R Z5642 u96 96) u127 127),Z1914,Z1914⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6837 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3825,Z7536,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4351,(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5044 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2141,(R Z5787 u127 127),Z2141,Z2141⟩,⟨(R u121 Z2957 121),(R Z6992 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5493 u127 127),Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5989 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3376,Z7147,Z3376,Z3376⟩⟩,⟨⟨(R Z596 u108 108),(R Z4829 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1746,(R Z5582 u93 93),Z1746,Z1746⟩,⟨(R Z2584 u52 52),Z6756,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3617,Z7367,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z823 1),(R Z4963 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1950,(R Z5716 u127 127),Z1950,Z1950⟩,⟨(R (R Z2770 u118 118) u125 125),Z6857,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3862,(R Z7591 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u78 78),(R Z7647 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4986 u78 78) u96 96),Z917,Z917⟩,⟨(R u71 Z2007 71),Z5740,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2843,Z6892,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),(R Z4434 u96 96),Z7788,(R u7 Z317 7)⟩,⟨Z1182,(R Z5428 u93 93),Z1182,Z1182⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7054,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4723,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1469 u30 30),(R (R Z5517 u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2427,(R Z6493 u28 28),Z2427,Z2427⟩,⟨Z3446,Z7204,Z3446,Z3446⟩⟩,⟨⟨(R Z673 u30 30),Z4865,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1813 u100 100),(R Z5613 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2643,Z6790,Z2643,Z2643⟩,⟨Z3737,Z7453,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R Z7696 u28 28),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5013 u78 78),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2054,Z5759,Z2054,Z2054⟩,⟨Z2878,Z6923,Z2878,Z2878⟩⟩,⟨⟨Z334,Z4540,(R Z7852 u52 52),Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5456,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5832,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7080 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z541,(R Z4749 u78 78),Z541,Z541⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5547 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2463,Z6717,Z2463,Z2463⟩,⟨Z3509,Z7257,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),Z4883,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,(R Z5630 u96 96),Z1879,Z1879⟩,⟨Z2662,(R Z6816 u52 52),Z2662,Z2662⟩,⟨Z3784,Z7513,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u78 78),Z7717,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1083 22),(R Z5030 u78 78),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),Z6964,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4603,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z5476,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2316,Z5857,Z2316,Z2316⟩,⟨Z3321,Z7120,Z3321,Z3321⟩⟩,⟨⟨Z574,(R Z4816 u93 93),Z574,Z574⟩,⟨(R u65 Z1701 65),(R Z5567 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z6741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩,⟨⟨Z780,Z4901,Z780,Z780⟩,⟨Z1922,(R Z5648 u96 96),Z1922,Z1922⟩,⟨Z2735,(R Z6842 u28 28),Z2735,Z2735⟩,⟨Z3829,(R Z7566 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4372 u93 93) u96 96),(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5050 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z5791,Z2171,Z2171⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7001,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5498 u127 127),Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z6041,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,Z7157,Z3386,Z3386⟩⟩,⟨⟨Z609,(R Z4834 u96 96),Z609,Z609⟩,⟨Z1758,(R (R Z5586 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2590,(R Z6762 u52 52),Z2590,Z2590⟩,⟨Z3637,Z7400,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4968 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,Z5721,Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6862,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3873,(R Z7596 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35888 ok35888)
