import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22511 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150539918246993887276) (lf 155653) (lf 155653)) (node (lf 10994736874783114616866) (lf 8560226075896518934540) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6107586627) (lf 3178785)) (node (node (lf 1433745) (lf 112162400469046) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 8560172046994641551398) (lf 132504104607889) (lf 132504104607889)) (lf 15101305037) (lf 3375461)) (node (node (lf 50031738740763) (lf 8634040102376557953088) (lf 50031738740763) (lf 50031738740763)) (lf 4094124061) (lf 132506789404841) (lf 1474612)) (node (node (lf 11476983971) (lf 9150593986731289870426) (lf 11476983971) (lf 11476983971)) (lf 120410282221763) (lf 2007221) (lf 116558702215196))) (node (node (node (lf 2483101701) (lf 7896026217641687826484) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 7453223278585886048278) (lf 33538124898341) (lf 33538124898341)) (lf 119311307530437) (lf 3195179)) (node (node (lf 10805715085) (lf 8265096208204882935862) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 909820590599782442) (lf 12550824083) (lf 12550824083)) (lf 193520556769360) (lf 3309935)) (node (node (lf 33537051025429) (lf 126457528238156) (lf 33537051025429) (lf 33537051025429)) (lf 4362477601) (lf 1062978719843958954) (lf 136351656640566)) (node (node (lf 99517145063557) (lf 1103492970789290026) (lf 99517145063557) (lf 99517145063557)) (lf 130305886871693) (lf 1007677) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 112162266251316) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 7674755346455666966554) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14430134423) (lf 3391803)) (node (node (lf 12013707411) (lf 112162668904506) (lf 12013707411) (lf 12013707411)) (node (lf 3691307031) (lf 8560262136579375169606) (lf 3691307031) (lf 3691307031)) (lf 6913024067) (lf 3449251)) (node (node (lf 720662262378037388) (lf 136353804124246) (lf 720662262378037388) (lf 720662262378037388)) (lf 8338874188302428700867) (lf 13503516619794991923246) (lf 1884262)) (node (node (lf 1035927981531652258) (lf 6493992579054663139336) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5302214727) (lf 3178761) (lf 100067101294636))) (node (node (node (lf 9887797112474236461060) (lf 9150548929844295155764) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62126769446929) (lf 6494001601647080685604) (lf 62126769446929) (lf 62126769446929)) (lf 136354476007636) (lf 3424597)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 1405189058732671016) (lf 57731273252903) (lf 105564391079976)) (node (node (lf 123705863938193) (lf 7896161338824648720460) (lf 123705863938193) (lf 123705863938193)) (lf 56630151012419) (lf 974947) (lf 128657491050586)) (node (node (lf 128104984289447) (lf 7453160222693544607756) (lf 128104984289447) (lf 128104984289447)) (lf 123709085573325) (lf 3293455) (lf 8855301941074556616748)))) (node (node (node (node (lf 548899) (lf 8855401020266358947884) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 7453205263087864905748) (lf 129205167038635) (lf 129205167038635)) (lf 14295916691) (lf 3293473)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 909818391576526886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738461) (lf 3506533)) (node (node (lf 10404369013426366930962) (lf 8855419045659984740416) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094074925) (lf 131957033582760) (lf 119858847760436)) (node (node (lf 15235113123) (lf 1103492968507588616) (lf 15235113123) (lf 15235113123)) (lf 1053955576194228418) (lf 7986798679) (lf 126454307012636))) (node (node (node (lf 4630618117) (lf 8855256909476329340980) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 7674755344256643710998) (lf 33538393350157) (lf 33538393350157)) (lf 119311307415701) (lf 3375405)) (node (node (lf 11879456905) (lf 9150548930943806783542) (lf 11879456905) (lf 11879456905)) (node (lf 3557187605) (lf 7453376415266868084784) (lf 3557187605) (lf 3557187605)) (lf 15101305049) (lf 3457393)) (node (node (lf 10478020867438799962124) (lf 117661971955796) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1597507) (lf 15906726061) (lf 116561118134336)) (node (node (lf 810740302977712260) (lf 1103500669115629636) (lf 810740302977712260) (lf 810740302977712260)) (lf 121509793800333) (lf 1941725) (lf 128654135607336))) (node (node (node (lf 1188972292932182020) (lf 123157382692916) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3288719399) (lf 8560226083593100328986) (lf 3288719399) (lf 3288719399)) (lf 53332287348821) (lf 3350935)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (node (lf 100617260679318) (lf 1044949470142070864) (lf 100617260679318) (lf 100617260679318)) (lf 15772442819) (lf 3219847)) (node (node (lf 990879889489035404) (lf 131956025983066) (lf 990879889489035404) (lf 990879889489035404)) (lf 5704818755) (lf 1657386792662138960) (lf 119860458373196)) (node (node (lf 22542605918217) (lf 8560036922513145774088) (lf 22542605918217) (lf 22542605918217)) (lf 14027448519) (lf 3293449) (lf 8264961094718503436332))) (node (node (node (lf 95118293049477) (lf 9150593965840568942644) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 7453277329477995986980) (lf 106114751783085) (lf 106114751783085)) (lf 1558312547387064346) (lf 3359063)) (node (node (lf 7822230220957683957892) (lf 8043699256020504772672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32439015923739) (lf 127558852821190) (lf 136350717116456)) (node (node (lf 123156108116112) (lf 9150593979034708475980) (lf 123156108116112) (lf 123156108116112)) (lf 127008023044291) (lf 811091) (lf 131957099724906)) (node (node (lf 128104984289417) (lf 7969732107153134878732) (lf 128104984289417) (lf 128104984289417)) (lf 132505178579089) (lf 3277077) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 9150566939844758159404) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 7453277320681902964756) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8043744303020015894674) (lf 3309861)) (node (node (lf 5435957261) (lf 136351656640566) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 7453277332776530870314) (lf 3959857203) (lf 3959857203)) (lf 1843415) (lf 3359083)) (node (node (lf 102265051635858) (lf 9150593972437638709312) (lf 102265051635858) (lf 102265051635858)) (lf 1581239) (lf 61030076604459) (lf 105565330604086)) (node (node (lf 3020234789) (lf 1103492969715548186) (lf 3020234789) (lf 3020234789)) (lf 44535388921925) (lf 1693419988264484952) (lf 94569274638376))) (node (node (node (lf 10000343173) (lf 7527136372163099492404) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672459788) (lf 7453205266386399789082) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9003002017000365523092) (lf 3211569)) (node (node (lf 14027202705) (lf 9150566945342316298294) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 909823889134665776) (lf 99517816152213) (lf 99517816152213)) (lf 15101206689) (lf 3424627)) (node (node (lf 121506840682651) (lf 128657088397396) (lf 121506840682651) (lf 121506840682651)) (lf 13624713411) (lf 1080994218401956012) (lf 128655746220096)) (node (node (lf 10847144907794660253730) (lf 6272523563778688778248) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 8707800064226900869260) (lf 3195139) (lf 7084360466799689891884))) (node (node (node (lf 9664798852) (lf 136351522422836) (lf 9664798852) (lf 9664798852)) (node (lf 1450159) (lf 7453277327278972731424) (lf 1450159) (lf 1450159)) (lf 123709622509781) (lf 3342661)) (node (node (lf 10182836931262867980292) (lf 136351925076026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362526761) (lf 7046996005) (lf 3441021)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 11953868503918561476612) (lf 132507057856721) (lf 117661971955796)) (node (node (lf 7046766631) (lf 8560081958509419560968) (lf 7046766631) (lf 7046766631)) (lf 1695943) (lf 3244301) (lf 102266124582956))) (node (node (node (lf 918820095555379332) (lf 105565330604086) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766697) (lf 909817292064899108) (lf 106114751766697) (lf 106114751766697)) (lf 14698569931) (lf 3440987)) (node (node (lf 12215050386) (lf 7896161332227578953792) (lf 12215050386) (lf 12215050386)) (lf 94905178115550791936065562) (lf 7584161895) (lf 116559775957036)) (node (node (lf 1335331) (lf 8634058127770183745620) (lf 1335331) (lf 1335331)) (lf 126458200178887) (lf 2007251) (lf 94568469331996)) (node (node (lf 1044931881915941000) (lf 7453277316283856453644) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1080978823360118928) (lf 3277079) (lf 128654404042796)))) (node (node (node (node (lf 106663500726404) (lf 7084369478396991160372) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 909808495971876884) (lf 1417261) (lf 1417261)) (lf 1531272257522516036) (lf 3260711)) (node (node (lf 3288604689) (lf 8633995060882726027318) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7453376411968333201450) (lf 12148170915) (lf 12148170915)) (lf 1761487) (lf 3506539)) (node (node (lf 18143888236565) (lf 116561923440716) (lf 18143888236565) (lf 18143888236565)) (lf 1499311) (lf 130307900137643) (lf 117659958689846)) (node (node (lf 88253503491431971867082756) (lf 1103492970386636836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1495237412451287052) (lf 136905574121688) (lf 105564391079976))) (node (node (node (lf 11074117765) (lf 8265006135112823734324) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 7453277323980437848090) (lf 130304007577741) (lf 130304007577741)) (lf 14564384979) (lf 3522869)) (node (node (lf 1812111379) (lf 8855491097756464660534) (lf 1812111379) (lf 1812111379)) (node (lf 134152566636692) (lf 8560226106682844512324) (lf 134152566636692) (lf 134152566636692)) (lf 1859683) (lf 3252619)) (node (node (lf 88521223348365) (lf 123159664394326) (lf 88521223348365) (lf 88521223348365)) (lf 14161600707) (lf 62129856897103) (lf 1736788)) (node (node (lf 819750800968704162) (lf 7453160220494521352200) (lf 819750800968704162) (lf 819750800968704162)) (lf 1695823) (lf 3416479) (lf 8043591158634331406380))) (node (node (node (lf 92368641532036) (lf 8265096207105371308084) (lf 92368641532036) (lf 92368641532036)) (node (lf 1450033) (lf 8560199065293870940192) (lf 1450033) (lf 1450033)) (lf 1117015867454570708) (lf 3490125)) (node (node (lf 117108525670547) (lf 119859653066816) (lf 117108525670547) (lf 117108525670547)) (lf 8120705077) (lf 195720049623076) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 136354877866086) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 954875284410613892) (lf 132506990739632) (lf 136353669906516)) (node (node (lf 3288670217) (lf 8560199052099731406856) (lf 3288670217) (lf 3288670217)) (lf 62128917192781) (lf 3162383) (lf 8043645201829859950636))) (node (node (node (lf 385041) (lf 8043645207327418089526) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 7453277330577507614758) (lf 132503030833297) (lf 132503030833297)) (lf 14832853205) (lf 3408225)) (node (node (lf 32437673631771) (lf 8855392024062220468288) (lf 32437673631771) (lf 32437673631771)) (lf 102816283967642) (lf 8121098345) (lf 136350985551916)) (node (node (lf 11208532131) (lf 8634058128869695373398) (lf 11208532131) (lf 11208532131)) (lf 58829979623499) (lf 1728691) (lf 102265050841116)) (node (node (lf 58827831877675) (lf 7674755338759085572108) (lf 58827831877675) (lf 58827831877675)) (lf 5839167571) (lf 3244315) (lf 8486421102795223040044))))) (node (node (node (node (node (lf 286725) (lf 8043744281021662281772) (lf 286725) (lf 286725)) (node (lf 10994736881380318601250) (lf 8560262104693537964044) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14430150867) (lf 3211553)) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (node (lf 7084346957107568115856) (lf 7453376409769309945894) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15101304989) (lf 3391845)) (node (node (lf 50031738707987) (lf 9150548936441364922432) (lf 50031738707987) (lf 50031738707987)) (lf 4362575925) (lf 136904835915945) (lf 112162266251316)) (node (node (lf 12013854883) (lf 9150639022727563657306) (lf 12013854883) (lf 12013854883)) (lf 129206375243971) (lf 8121147495) (lf 117658213859356))) (node (node (node (lf 4630585349) (lf 8043600170231632674868) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 7453232285785140805654) (lf 24741897609229) (lf 24741897609229)) (lf 119311307530389) (lf 3244331)) (node (node (lf 11879456909) (lf 8486457137089800208438) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 8560226092389193351210) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 193520556769312) (lf 3342703)) (node (node (lf 18143888187405) (lf 128656551526476) (lf 18143888187405) (lf 18143888187405)) (lf 1441187618913386528) (lf 129207784521898) (lf 1523770)) (node (node (lf 99517413499013) (lf 909820591472197674) (lf 99517413499013) (lf 99517413499013)) (lf 114912724033677) (lf 25502367804) (lf 119858042454056))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 7969903251635556663322) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14430036119) (lf 3440955)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (node (lf 7986405415) (lf 8560226109981379395658) (lf 7986405415) (lf 7986405415)) (lf 15772475619) (lf 3473785)) (node (node (lf 990879889489084564) (lf 123159932829786) (lf 990879889489084564) (lf 990879889489084564)) (lf 1613893) (lf 1974385) (lf 1917034)) (node (node (lf 1384489) (lf 7453223270889304653832) (lf 1384489) (lf 1384489)) (lf 7449731147) (lf 3211529) (lf 7527091331768779194412))) (node (node (node (lf 95118293082253) (lf 8265123228703135580212) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 7453232293481722200100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1794139) (lf 3473749)) (node (node (lf 810733704834072708) (lf 136352327729216) (lf 810733704834072708) (lf 810733704834072708)) (lf 1531963) (lf 65428391780423) (lf 1376296)) (node (node (lf 123708011454621) (lf 9150539935839179931724) (lf 123708011454621) (lf 123708011454621)) (lf 56630687948871) (lf 974931) (lf 136354072559706)) (node (node (lf 97318121808009) (lf 7453178237092054122508) (lf 97318121808009) (lf 97318121808009)) (lf 132505178595533) (lf 3178773) (lf 9150449846254446313516)))) (node (node (node (node (lf 1161964990027153412) (lf 9150548925446248644652) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 102816082649251) (lf 7453223277486374420500) (lf 102816082649251) (lf 102816082649251)) (lf 14430134467) (lf 3178789)) (node (node (lf 1140957193) (lf 126456051843126) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497287824) (lf 8560226090190170095654) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8265136760400524181660) (lf 3539301)) (node (node (lf 102814874558611) (lf 9150566950839874437184) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 136355080093864) (lf 123157382692916)) (node (node (lf 8338730055520019054755) (lf 909804098797781004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1053962173398221003) (lf 7986798647) (lf 128653330300956))) (node (node (node (lf 2483200005) (lf 9150404814656219037748) (lf 2483200005) (lf 2483200005)) (node (lf 11068316686594672508964) (lf 7969903249436533407766) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9003002018649834406084) (lf 3457325)) (node (node (lf 14026940553) (lf 8265123229802647207990) (lf 14026940553) (lf 14026940553)) (node (lf 4094074901) (lf 7674755358550294872112) (lf 4094074901) (lf 4094074901)) (lf 15101305041) (lf 3482023)) (node (node (lf 10478020865789331144716) (lf 119860995244116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4765294659) (lf 16175177933) (lf 117660629778496)) (node (node (lf 810742502000967812) (lf 1103509465208782916) (lf 810742502000967812) (lf 810742502000967812)) (lf 130305886822541) (lf 16376496348) (lf 131952670539816))) (node (node (node (lf 145138219294724) (lf 126455917625396) (lf 145138219294724) (lf 145138219294724)) (node (lf 3154468903) (lf 7453223284083444187168) (lf 3154468903) (lf 3154468903)) (lf 66526426882133) (lf 3408193)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (node (lf 4362526773) (lf 1044953868188581976) (lf 4362526773) (lf 4362526773)) (lf 15772442787) (lf 3375485)) (node (node (lf 2214846491) (lf 136354072559706) (lf 2214846491) (lf 2214846491)) (lf 5704884293) (lf 1657386792662138928) (lf 123158993305676)) (node (node (lf 3288670247) (lf 6494019600652427411464) (lf 3288670247) (lf 3288670247)) (lf 1712335) (lf 3326217) (lf 8633895976193365557292))) (node (node (node (lf 112710479093893) (lf 9150639001836842729524) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 7969786163542802956324) (lf 132503030849709) (lf 132503030849709)) (lf 1558312547386998810) (lf 3424599)) (node (node (lf 1252030385236402194) (lf 8265060184905422045248) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11585104750433446281258) (lf 127558852821158) (lf 100067101294636)) (node (node (lf 123158188531868) (lf 9150639015030982262860) (lf 123158188531868) (lf 123158188531868)) (lf 117661570228418) (lf 679987) (lf 136355146301546)) (node (node (lf 792726454291169416) (lf 7453232280287582666764) (lf 792726454291169416) (lf 792726454291169416)) (lf 132506252353681) (lf 3293461) (lf 119858310889516)))) (node (node (node (node (lf 1335443) (lf 9150593961442522431532) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 7453367392674450538516) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1744981) (lf 3162407)) (node (node (lf 2214731785) (lf 7822338321638029361206) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 7969786166841337839658) (lf 3959873587) (lf 3959873587)) (lf 1843407) (lf 3391851)) (node (node (lf 981886983818403986) (lf 8855473088855513284672) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581231) (lf 13355992209000575549514) (lf 1490998)) (node (node (lf 3557105701) (lf 909811795379175450) (lf 3557105701) (lf 3557105701)) (lf 42336231399437) (lf 136905574121688) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 7822284277342989189172) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 7453223280784909303834) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834291348) (lf 3244337)) (node (node (lf 7674638256168252833928) (lf 8634085132875273601078) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134152566751396) (lf 8560181070686570725444) (lf 134152566751396) (lf 134152566751396)) (lf 123709890961569) (lf 3473779)) (node (node (lf 86322065875085) (lf 131955623329876) (lf 86322065875085) (lf 86322065875085)) (lf 14161584323) (lf 62129856929895) (lf 131954281152576)) (node (node (lf 10847144912193109426215) (lf 6493884492663606050824) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 8707854109071898132620) (lf 3227907) (lf 98967589650476))) (node (node (node (lf 92368641532036) (lf 8043699249423435006004) (lf 92368641532036) (lf 92368641532036)) (node (lf 11745452199) (lf 7453367399271520305184) (lf 11745452199) (lf 11745452199)) (lf 136903762043093) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 112163071557696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8120705079) (lf 195720049868868) (lf 3473789)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (lf 117111747289283) (lf 132507057856689) (lf 119860995244116)) (node (node (lf 3288670245) (lf 7453367386077380771848) (lf 3288670245) (lf 3288670245)) (lf 1712209) (lf 3260685) (lf 105564659515436))) (node (node (node (lf 918828891648401540) (lf 7527136373262611120182) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833321) (lf 8560262117887677497380) (lf 132503030833321) (lf 132503030833321)) (lf 14698569883) (lf 3473755)) (node (node (lf 14362534034) (lf 8043735284817523802176) (lf 14362534034) (lf 14362534034)) (lf 12550824107) (lf 8121032807) (lf 119858310889516)) (node (node (lf 2617548835) (lf 9150566961834990714964) (lf 2617548835) (lf 2617548835)) (lf 1035945575865442498) (lf 2007219) (lf 8855211860285916020764)) (node (node (lf 1400875) (lf 7969786150348663422988) (lf 1400875) (lf 1400875)) (lf 1080987069898670224) (lf 3293463) (lf 131952938975276)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8560226080294565445652) (lf 26941055131685) (lf 26941055131685)) (lf 1531272257522515988) (lf 3309863)) (node (node (lf 5436088337) (lf 9150503894947532996662) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 7674755355251759988778) (lf 12148170899) (lf 12148170899)) (lf 123159933796558) (lf 3539307)) (node (node (lf 18143888236557) (lf 117661435084876) (lf 18143888236557) (lf 18143888236557)) (lf 105565600006318) (lf 129758144512202) (lf 119858981978166)) (node (node (lf 99517145063587) (lf 1103500666968145956) (lf 99517145063587) (lf 99517145063587)) (lf 121510062301387) (lf 1007723) (lf 8043645199630836695080))) (node (node (node (lf 13221601413) (lf 8633941016587685855284) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 7453367395972985421850) (lf 130303739076749) (lf 130303739076749)) (lf 14564384919) (lf 3227961)) (node (node (lf 1812127763) (lf 9150639002936354357302) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 8560262135479863541828) (lf 1499191) (lf 1499191)) (lf 843875) (lf 3375481)) (node (node (lf 121506840682645) (lf 126458199326806) (lf 121506840682645) (lf 121506840682645)) (lf 15235342531) (lf 13503521126143666995246) (lf 1753174)) (node (node (lf 1035923583082487970) (lf 7453178234893030866952) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5436465227) (lf 3482023) (lf 8264952087519248678956))) (node (node (node (lf 1155085) (lf 9150539922645040398388) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 909815093041643552) (lf 35737416605737) (lf 35737416605737)) (lf 123159866687700) (lf 3342673)) (node (node (lf 117110136283283) (lf 123158187999296) (lf 117110136283283) (lf 117110136283283)) (lf 8120606761) (lf 1892455) (lf 92369446043676)) (node (node (lf 10625756967207516225552) (lf 131957099724906) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 112163408068740) (lf 132506990543024) (lf 119861129461846)) (node (node (lf 7046832169) (lf 909801898902110216) (lf 7046832169) (lf 7046832169)) (lf 62127843418129) (lf 3211535) (lf 8265006130714777223212))) (node (node (node (lf 647185) (lf 8633941017687197483062) (lf 647185) (lf 647185)) (node (lf 106114751733905) (lf 8560081975002093977638) (lf 106114751733905) (lf 106114751733905)) (lf 14832853197) (lf 3440993)) (node (node (lf 32437539397651) (lf 9150539929242110165056) (lf 32437539397651) (lf 32437539397651)) (lf 4362575931) (lf 7584161833) (lf 100067638165556)) (node (node (lf 11476967587) (lf 9150566962934502342742) (lf 11476967587) (lf 11476967587)) (lf 58829979639883) (lf 134155586912434) (lf 105563585773596)) (node (node (lf 58827831894059) (lf 7969903243938975268876) (lf 58827831894059) (lf 58827831894059)) (lf 6107603027) (lf 3277083) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 548869) (lf 8265105209906579554348) (lf 548869) (lf 548869)) (node (lf 129204361732267) (lf 7453160227091591118868) (lf 129204361732267) (lf 129204361732267)) (lf 14698586323) (lf 3244321)) (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320616) (lf 7674755353052736733222) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14832804045) (lf 3424613)) (node (node (lf 10404224882845128286226) (lf 8265123235300205346880) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362575917) (lf 136905372803241) (lf 116560312827956)) (node (node (lf 15235080355) (lf 9150639026026098540640) (lf 15235080355) (lf 15235080355)) (lf 129207314784459) (lf 8121147479) (lf 119857237147676))) (node (node (node (lf 1409392645) (lf 8264961099116549947444) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 7453250300183650320406) (lf 33538393350181) (lf 33538393350181)) (lf 117112149942421) (lf 3260715)) (node (node (lf 14026940557) (lf 8634031089679745056822) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8560262121186212380714) (lf 1482805) (lf 1482805)) (lf 193520556703776) (lf 3408241)) (node (node (lf 33537319477269) (lf 131955086458956) (lf 33537319477269) (lf 33537319477269)) (lf 12953460897) (lf 16175177963) (lf 1572928)) (node (node (lf 6641602578041397330052) (lf 1103500667370799146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 121510062301325) (lf 2007277) (lf 123156577386536))) (node (node (node (lf 1188972292932182020) (lf 117659824472116) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1062946280693858444) (lf 8560199061995336056858) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 972895731106496662) (lf 3506491)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 8560262138778398425162) (lf 12282388647) (lf 12282388647)) (lf 15504007363) (lf 3506553)) (node (node (lf 990879889489084556) (lf 126458467762266) (lf 990879889489084556) (lf 990879889489084556)) (lf 46734412128323) (lf 62129856913489) (lf 1966192)) (node (node (lf 26940786663461) (lf 6494001586253917896712) (lf 26940786663461) (lf 26940786663461)) (lf 7449731143) (lf 3227913) (lf 7822239236948668891180))) (node (node (node (lf 112710479126669) (lf 8634058110177997701172) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494582086001678942224) (lf 7453250307880231714852) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50033349713947) (lf 3490133)) (node (node (lf 954848892909928580) (lf 7822338327135587500096) (lf 954848892909928580) (lf 954848892909928580)) (lf 33539064487963) (lf 61029808136231) (lf 123156577386536)) (node (node (lf 123708011454609) (lf 8043744298613848326220) (lf 123708011454609) (lf 123708011454609)) (lf 1468220762757849154) (lf 1007715) (lf 128657893703776)) (node (node (lf 128104984289445) (lf 7453205258689818394636) (lf 128104984289445) (lf 128104984289445)) (lf 132506252353741) (lf 3195157) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 8265123224305089069100) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 7453232284685629177876) (lf 129205167022243) (lf 129205167022243)) (lf 14698569923) (lf 3195173)) (node (node (lf 2214731789) (lf 128655075131446) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 8560262118987189125158) (lf 1466419) (lf 1466419)) (lf 15101288655) (lf 3359079)) (node (node (lf 120407060603027) (lf 8634085138372831739968) (lf 120407060603027) (lf 120407060603027)) (lf 4094009373) (lf 136355549880488) (lf 128654940913716)) (node (node (lf 1351717) (lf 1103492969312894996) (lf 1351717) (lf 1351717)) (lf 1053962173398212802) (lf 7986667575) (lf 131951865233436))) (node (node (node (lf 4630683653) (lf 102266661453876) (lf 4630683653) (lf 4630683653)) (node (lf 11068316686594672508940) (lf 8560226081394077073430) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 9003002018649834406036) (lf 3522861)) (node (node (lf 11879587985) (lf 8634058111277509328950) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 7969903263730184568880) (lf 3557072917) (lf 3557072917)) (lf 15101272273) (lf 3359091)) (node (node (lf 10478020867438799912972) (lf 123159530176596) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 5033746499) (lf 16175177901) (lf 119859653066816)) (node (node (lf 56628540153895) (lf 1103496271471706186) (lf 56628540153895) (lf 56628540153895)) (lf 8707854109071898132676) (lf 3162371) (lf 136350717116456))) (node (node (node (lf 145138219352073) (lf 128654940913716) (lf 145138219352073) (lf 145138219352073)) (node (lf 7449468971) (lf 7453232291282698944544) (lf 7449468971) (lf 7449468971)) (lf 66526963769431) (lf 3522881)) (node (node (lf 1220629) (lf 128655343566906) (lf 1220629) (lf 1220629)) (lf 3691421737) (lf 1053968771877191842) (lf 3391869)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 5167947781) (lf 1657386792661942320) (lf 131955086458956)) (node (node (lf 26940786663433) (lf 7453250292487068925960) (lf 26940786663433) (lf 26940786663433)) (lf 13893198023) (lf 3178765) (lf 8855256905078282829868))) (node (node (node (lf 112711552966797) (lf 9150666023434607001652) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849705) (lf 7674755351953225105444) (lf 132503030849705) (lf 132503030849705)) (lf 12765696388194831515674) (lf 3359067)) (node (node (lf 1252047977422446610) (lf 8486421113790339317824) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11585104750433446281242) (lf 127008761233574) (lf 105564659515436)) (node (node (lf 1008911880453062800) (lf 8634040113371674230868) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 126457663250626) (lf 13651140118577370775602) (lf 136355548954736)) (node (node (lf 1044931881915957412) (lf 7453250294686092181516) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1080987069898670284) (lf 3162391) (lf 123156845821996)))) (node (node (node (node (lf 1597587) (lf 8634112148975479734316) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 7453376399873705295892) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734814781461) (lf 3211559)) (node (node (lf 3288473609) (lf 8043699250522946633782) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 7453367404769078444074) (lf 12282405043) (lf 12282405043)) (lf 1794263) (lf 3441003)) (node (node (lf 119859250946194) (lf 8855491103254022799424) (lf 119859250946194) (lf 119859250946194)) (lf 1532087) (lf 13355992209000575549482) (lf 112162400469046)) (node (node (lf 3557138469) (lf 1103492970118201376) (lf 3557138469) (lf 3557138469)) (lf 44535388872717) (lf 16712106216) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 7896071253637961613364) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 7453232287984164061210) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 3309873)) (node (node (lf 1204243) (lf 8855446061760190873654) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 8560199085085080240196) (lf 134152566751380) (lf 134152566751380)) (lf 123709890896033) (lf 3506547)) (node (node (lf 121506572230805) (lf 136353669906516) (lf 121506572230805) (lf 121506572230805)) (lf 15235326147) (lf 62129856929871) (lf 136352327729216)) (node (node (lf 127004935774371) (lf 7453115184498247565320) (lf 127004935774371) (lf 127004935774371)) (lf 8707854107422429315212) (lf 3293443) (lf 7527082324569524437036))) (node (node (node (lf 11275411588) (lf 9150503893848021368884) (lf 11275411588) (lf 11275411588)) (node (lf 1433771) (lf 7453376406470775062560) (lf 1433771) (lf 1433771)) (lf 136904298930391) (lf 3293511)) (node (node (lf 10182981059645083369476) (lf 116561118134336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8120623145) (lf 195720049868836) (lf 3506557)) (node (node (lf 53330676293661) (lf 128658296356966) (lf 53330676293661) (lf 53330676293661)) (lf 117111747289221) (lf 132506789224625) (lf 128657088397396)) (node (node (lf 2751766537) (lf 7453376393276635529224) (lf 2751766537) (lf 2751766537)) (lf 53331750412365) (lf 3293453) (lf 7527136367765052981292))) (node (node (node (lf 918828892453732493) (lf 7822284278442500816950) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751766673) (lf 7231889380094826070054) (lf 106114751766673) (lf 106114751766673)) (lf 14698504347) (lf 3490139)) (node (node (lf 14362787991) (lf 8265096213702441074752) (lf 14362787991) (lf 14362787991)) (lf 12550824091) (lf 7047274537) (lf 123156845821996)) (node (node (lf 2885984291) (lf 9150593983432754987092) (lf 2885984291) (lf 2885984291)) (lf 1663051) (lf 1859795) (lf 98966515908636)) (node (node (lf 32438747504683) (lf 7969876222341210996748) (lf 32438747504683) (lf 32438747504683)) (lf 1080987069898653840) (lf 3162395) (lf 136350985551916)))) (node (node (node (node (lf 872488965) (lf 7527091336166825705524) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 7453178242589612261398) (lf 33538393350187) (lf 33538393350187)) (lf 1531270608053633044) (lf 3326247)) (node (node (lf 5436219409) (lf 7896161326730020814902) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 7969903260431649685546) (lf 12550856883) (lf 12550856883)) (lf 1843297) (lf 3244399)) (node (node (lf 33537319477275) (lf 119860458373196) (lf 33537319477275) (lf 33537319477275)) (lf 1581121) (lf 129758144512170) (lf 123157516910646)) (node (node (lf 99517413499043) (lf 1103492970520854566) (lf 99517413499043) (lf 99517413499043)) (lf 114912724082829) (lf 1007707) (lf 112161460944936))) (node (node (node (lf 11074183301) (lf 8855301945472603127860) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 8560172040397571784730) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311441649815) (lf 3277113)) (node (node (lf 10134659219) (lf 9150666024534118629430) (lf 10134659219) (lf 10134659219)) (node (lf 3691405351) (lf 1044942873072304196) (lf 3691405351) (lf 3691405351)) (lf 876643) (lf 3408249)) (node (node (lf 121506840682637) (lf 128657222615126) (lf 121506840682637) (lf 121506840682637)) (lf 14161633475) (lf 110620845065368920025317422) (lf 1785946)) (node (node (lf 1035927981128999074) (lf 7453205256490795139080) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5436465223) (lf 3514795) (lf 9150395803058917769260))) (node (node (node (lf 42334217805837) (lf 8043744285419708792884) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 8560226086891635212320) (lf 62126769446957) (lf 62126769446957)) (lf 136354006221012) (lf 3375445)) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (lf 8120705065) (lf 65428391796839) (lf 1277980)) (node (node (lf 10625756967207516209168) (lf 136355146301546) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 116561454579844) (lf 132506722107568) (lf 136353804124246)) (node (node (lf 7046766601) (lf 8560262102494514708488) (lf 7046766601) (lf 7046766601)) (lf 62128917192721) (lf 3244303) (lf 8486367059599694495788))) (node (node (node (lf 647199) (lf 8855301946572114755638) (lf 647199) (lf 647199)) (node (lf 132504104607913) (lf 7453367402570055188518) (lf 132504104607913) (lf 132504104607913)) (lf 14832853149) (lf 3490145)) (node (node (lf 50031738724379) (lf 8043744292016778559552) (lf 50031738724379) (lf 50031738724379)) (lf 4094124085) (lf 8121032745) (lf 102266661453876)) (node (node (lf 12013838499) (lf 9150593984532266614870) (lf 12013838499) (lf 12013838499)) (lf 58829979607107) (lf 2040053) (lf 8855301932278463594524)) (node (node (lf 58827831861283) (lf 8560199054298754662412) (lf 58827831861283) (lf 58827831861283)) (lf 5704933443) (lf 3490077) (lf 7896161321232462676012))))) (node (node (node (node (node (lf 286739) (lf 8634040091381441675308) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 7453178241490100633620) (lf 129204227498147) (lf 129204227498147)) (lf 14295916739) (lf 3277089)) (node (node (lf 13825851536) (lf 119858981978166) (lf 13825851536) (lf 13825851536)) (node (lf 8855234388183685070992) (lf 8560199068592405823526) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832803997) (lf 3457381)) (node (node (lf 10404368998033204142098) (lf 8634058116775067467840) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362575901) (lf 136355549880550) (lf 117659824472116)) (node (node (lf 12013887651) (lf 9150666053121420951658) (lf 12013887651) (lf 12013887651)) (lf 981897982156300482) (lf 8121147447) (lf 123155772080156))) (node (node (node (lf 2483134469) (lf 8633895980591412068404) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 7453277321781414592534) (lf 26941055082509) (lf 26941055082509)) (lf 121510599237781) (lf 3309867)) (node (node (lf 10805715081) (lf 9150539923744552026166) (lf 10805715081) (lf 10805715081)) (node (lf 4094074931) (lf 7453367408067613327408) (lf 4094074931) (lf 4094074931)) (lf 1585320401054597152) (lf 3441009)) (node (node (lf 10478020867438799962132) (lf 136353133035596) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12953452704) (lf 15906726093) (lf 112163071557696)) (node (node (lf 774711505958748292) (lf 1103492971191943216) (lf 774711505958748292) (lf 774711505958748292)) (lf 130306155323533) (lf 2007261) (lf 126455112319016))) (node (node (node (lf 145136608681988) (lf 119858847760436) (lf 145136608681988) (lf 145136608681988)) (node (lf 3288719403) (lf 909811794506760218) (lf 3288719403) (lf 3288719403)) (lf 1777753) (lf 3522875)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 8560262142076933308496) (lf 12282388631) (lf 12282388631)) (lf 15504007331) (lf 3187075)) (node (node (lf 990878240020267148) (lf 128657491050586) (lf 990878240020267148) (lf 990878240020267148)) (lf 5167947843) (lf 62129856716849) (lf 2031736)) (node (node (lf 2751782949) (lf 7453232278088559411208) (lf 2751782949) (lf 2751782949)) (lf 14027448523) (lf 3260681) (lf 8043600165833586163756))) (node (node (node (lf 112711552868493) (lf 9150566944242804670516) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491159056) (lf 7969759141945038684196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1558312547387064394) (lf 3539285)) (node (node (lf 954862087049461892) (lf 7896125303430559924288) (lf 954862087049461892) (lf 954862087049461892)) (lf 33539064422427) (lf 108203214782563847118798886) (lf 128654135607336)) (node (node (lf 105563922071696) (lf 9150566957436944203852) (lf 105563922071696) (lf 105563922071696)) (lf 1468229558850871362) (lf 1007699) (lf 136354475212896)) (node (node (lf 128104447385737) (lf 7453223273088327909388) (lf 128104447385737) (lf 128104447385737)) (lf 123709085556881) (lf 3227925) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 8634058105779951190060) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 7453250299084138692628) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698569875) (lf 3227941)) (node (node (lf 3288473613) (lf 131953610063926) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 7231916403891613597738) (lf 3691421747) (lf 3691421747)) (lf 1843419) (lf 3457383)) (node (node (lf 120409073885339) (lf 8855446067257749012544) (lf 120409073885339) (lf 120409073885339)) (lf 1581243) (lf 1925227) (lf 136351522422836)) (node (node (lf 3020202019) (lf 1103492969447112726) (lf 3020202019) (lf 3020202019)) (lf 1679437) (lf 66528440295513) (lf 136349911810076))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 8560262110191096102934) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9002984002601856041108) (lf 3178801)) (node (node (lf 14027071633) (lf 8855419040162426601526) (lf 14027071633) (lf 14027071633)) (node (lf 11363464594523139899412) (lf 8560199074089963962416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15101272225) (lf 3391859)) (node (node (lf 88521223397525) (lf 126458065109076) (lf 88521223397525) (lf 88521223397525)) (lf 13356277955) (lf 15906480301) (lf 123158187999296)) (node (node (lf 10846928735012546469922) (lf 6051162634893771505672) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 8117504253868195217548) (lf 3187075) (lf 6715425585324827770924))) (node (node (node (lf 92368641532036) (lf 131953475846196) (lf 92368641532036) (lf 92368641532036)) (node (lf 7449468967) (lf 7453250305681208459296) (lf 7449468967) (lf 7449468967)) (lf 66526963769429) (lf 3547567)) (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 8120623157) (lf 7047241797) (lf 3416479)) (node (node (lf 2080595991) (lf 128657893703776) (lf 2080595991) (lf 2080595991)) (lf 5704818693) (lf 1657386792259289136) (lf 136353133035596)) (node (node (lf 2751782921) (lf 7453277314084833198088) (lf 2751782921) (lf 2751782921)) (lf 1695947) (lf 3195149) (lf 9150404810258172526636))) (node (node (node (lf 774704907479523460) (lf 102266795671606) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 8560199067492894195748) (lf 132504104607919) (lf 132504104607919)) (lf 14832853195) (lf 3391835)) (node (node (lf 118209782145171) (lf 9150503900445091135552) (lf 118209782145171) (lf 118209782145171)) (lf 11585104750433446215706) (lf 1908841) (lf 1409068)) (node (node (lf 123158188531856) (lf 9150548947436481200212) (lf 123158188531856) (lf 123158188531856)) (lf 126458200121538) (lf 2007267) (lf 92369446043676)) (node (node (lf 1044928033423917192) (lf 7969759128750899150860) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1008921229322190992) (lf 3227927) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 9150638997438796218412) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 7674755343157132083220) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 48933972254741) (lf 3227943)) (node (node (lf 5435957257) (lf 8265060179407863906358) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 8560172049193664806954) (lf 12550840499) (lf 12550840499)) (lf 1794255) (lf 3457387)) (node (node (lf 1286173) (lf 9150639008433912496192) (lf 1286173) (lf 1286173)) (lf 1532079) (lf 13355992207350703931434) (lf 116560447045686)) (node (node (lf 3020201989) (lf 909815093914058784) (lf 3020201989) (lf 3020201989)) (lf 1495239061920104516) (lf 16712106200) (lf 102265856147496))) (node (node (node (lf 10000375941) (lf 8043645206227906461748) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 7453250302382673575962) (lf 130304007577765) (lf 130304007577765)) (lf 12618104419557713788950) (lf 3424565)) (node (node (lf 1543675923) (lf 9150593966940080570422) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 7969930296323065118788) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1013430876934635680) (lf 3539315)) (node (node (lf 121506572230797) (lf 119861129461846) (lf 121506572230797) (lf 121506572230797)) (lf 13624729795) (lf 62129856929839) (lf 1671244)) (node (node (lf 127005875314855) (lf 7453151213295266594824) (lf 127005875314855) (lf 127005875314855)) (lf 8707854109071898083468) (lf 3318163) (lf 7896017206044386557996))) (node (node (node (lf 11275468937) (lf 8043735278220454035508) (lf 11275468937) (lf 11275468937)) (node (lf 1433767) (lf 7674755349754201849888) (lf 1433767) (lf 1433767)) (lf 136904298930389) (lf 3457357)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 4362510377) (lf 195719646969892) (lf 3539325)) (node (node (lf 10625612834976808796176) (lf 131956831289446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 116561924366530) (lf 132506990739664) (lf 131955623329876)) (node (node (lf 7046766629) (lf 7674755336560062316552) (lf 7046766629) (lf 7046766629)) (lf 62128917192783) (lf 3326221) (lf 7896071249239915102252))) (node (node (node (lf 253969) (lf 7896071254737473241142) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 7453250308979743342630) (lf 132504104607917) (lf 132504104607917)) (lf 990912328639266970) (lf 3318163)) (node (node (lf 1269787) (lf 8634031095177303195712) (lf 1269787) (lf 1269787)) (lf 12550758555) (lf 66528037642343) (lf 128654404042796)) (node (node (lf 2886000675) (lf 9150639019429028773972) (lf 2886000675) (lf 2886000675)) (lf 50033081294923) (lf 1859763) (lf 100066027552796)) (node (node (lf 32438613270563) (lf 7453376395475658784780) (lf 32438613270563) (lf 32438613270563)) (lf 1728595) (lf 3195163) (lf 8043699245025388494892)))) (node (node (node (node (lf 1409359877) (lf 7822239241346715402292) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7453205264187376533526) (lf 26941055131661) (lf 26941055131661)) (lf 1531272257522401300) (lf 3162411)) (node (node (lf 9731940489) (lf 8043735279319965663286) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 8560199070791429079082) (lf 12550824099) (lf 12550824099)) (lf 53332287299617) (lf 3285391)) (node (node (lf 15944730714125) (lf 123158993305676) (lf 15944730714125) (lf 15944730714125)) (lf 35738221944865) (lf 129758144315562) (lf 128655075131446)) (node (node (lf 99517413531813) (lf 909818392448942118) (lf 99517413531813) (lf 99517413531813)) (lf 130305886871749) (lf 1007675) (lf 116559507521576))) (node (node (node (lf 13221666949) (lf 9150449850652492824628) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 7453376403172240179226) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14430134471) (lf 3359035)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (node (lf 3691405335) (lf 8560226107782356140102) (lf 3691405335) (lf 3691405335)) (lf 7181492323) (lf 3424633)) (node (node (lf 121506572181645) (lf 131955757547606) (lf 121506572181645) (lf 121506572181645)) (lf 15235375299) (lf 13503521126143666798638) (lf 1835104)) (node (node (lf 1035927981531660455) (lf 6272631650169745866760) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7449747535) (lf 3383707) (lf 7084369473998944649260))) (node (node (node (lf 9887652997286160605188) (lf 8265105214304626065460) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62126769446953) (lf 8560262115688654241824) (lf 62126769446953) (lf 62126769446953)) (lf 136354476007638) (lf 3391829)) (node (node (lf 117108525670533) (lf 128655746220096) (lf 117108525670533) (lf 117108525670533)) (lf 1405158271735988264) (lf 61029942616103) (lf 98967321215016)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 116561924366468) (lf 1007735) (lf 123159932829786)) (node (node (lf 128104447402149) (lf 7453151215494289850380) (lf 128104447402149) (lf 128104447402149)) (lf 12396716473473078771728) (lf 3260687) (lf 8633941012189639344172))) (node (node (node (lf 1216014783430770704) (lf 9150449851752004452406) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 132503030800529) (lf 7969876236634862157862) (lf 132503030800529) (lf 132503030800529)) (lf 15101305045) (lf 3514795)) (node (node (lf 32437673615379) (lf 8265105220901695832128) (lf 32437673615379) (lf 32437673615379)) (lf 4094124077) (lf 136905372803303) (lf 105565196386356)) (node (node (lf 15235063971) (lf 8634085152666482901082) (lf 15235063971) (lf 15235063971)) (lf 113813212455107) (lf 2007253) (lf 112160655638556)) (node (node (lf 10994520702001000833058) (lf 909804097925365772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6107619411) (lf 3522845) (lf 8043735273822407524396))))))
set_option maxRecDepth 524288 in
private def p22511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad636985a28adb1adc2b646b38d6a15b2356c6b30ad916d6356856c801716d400545b38b66002a2d8c5b1001516b62d6800a976f024c5db4bdf82962f7a5bcc0bb16f12ece0a58be29737027c5c3c02f009d2ce62ce8bb29623121c59c42b1807a0ac257cc04115f12bee0578afa856f160415b442d8afe10b2219c57f086510be2bf842e885715fc21544318afe10c215ac58105690ae62c082b88b2b15f42ca4b0d8b022c4219bc33716192d460558b868c3f04e40b44613874e16aa2fac61f04010c7e0e68099029605dc12480b902322f7c00f8b9b063e170436385ad0bea184c0058be3020e2e345a884c108020ba45f34beb8912050a5f4c0d307fb0ff45724be78b162b925dbcbb70089171631186b90b8a2b725f2c9b7023e26d25f1c0b9023204125e2c49f17892f86264801897bf025408c8bb717352f7609e8bcd8a4e16aa315c6ab0c552b7604a8b9a8c630e9c57a4169814201c40378add02d1189e313811b0232277a313c9e5023e2822310c2010c42189c36486770c621754131805f063a2f325edc21f0436279a5c1cb830c412f6610c8b4c976300cc58141a584c6099c10c84f7153e079c0d245af813e181431181570402045c10c85ae960b12c458245fb976217ea5ebc1cb17ad00060a782c100012f5e0e789ce97ab014c1214aef8d8e17d2029c03300a5177e01a8aee80ff177c03f4bd381620f240434bd181620f2c0434bcf805e2c0a2f4c69f0bd12f3608b8166979708641314bc984962d425e3c279010d2dfe03f8b7f01d92f160268b9f02b52f0e5ce8622978302941224b5585d22b922ecc5d900fd1b3e5aa81b08d5f1b3c357856c96c31554145461b839200840224001800219dc30d81af000e000c5b040018b9217cc0004bbf846a2ef62aa828697770c7410c828296e3002c03f8b710b612ee633b8626887710ec07945db8bb601fa5dbcb9f02ad2ed65ce85d097670ffc23446418d9e19025d8c69f0c492ebe31386770ba92e4e051823505051afe0518235172516f62de86648cdf1b3c337465f8d821afa2f0c5e100fd18be367865e8c3f187c3178262975b00bc5d5c09f00a12d360508b4c8c7f0bb42dfc5bf0c7d2ea60198054974f0ab40cc4ba5813e16ba5d1c20100fe2dc43104ba18d8e187a58bc033162d185e35c8616973f18145cec6b90b892e6e0e68b7697331b6431f42658c422e0c13245cf8d92173a572c56d0b462b943564b9789aa2d6e2b68b5b0d012e560bf84d48da31b442d14b93807201ba5c8c177171a080430a8b8f8d9218822eec163064d16de0a5811b00fe01842ec86c70b9916be017806e800b184c30d85af0b6e170432a80048093177403f4005800a01225c6c17703612e2e0448b58969f00740458b4e971300c45814001808a00040754b8780662be25c2c05f04c6173c5c1c6c90c612e06018804e80b300c405380588bdf1ae42f74b7f8bde1ae42ee46358b6e18d2002c00506cd2d3609c8b4c8bdb1b1c2f64b4f808a01fc5a785c096fb1a7c2fd4b7b863a055a5afcb5f0c252de60a780ea96ef007c0224b758d8e184a2fbc6c90bed2dce0bd82168ca71b1c3294b718d92176a5b7c60102b12db6123832101322d9a5b5c1cb064206bc0ab86130d8e18025b4c3b916cf055c5b2c07f169e18025b1c0bd01e117c62f8869f0c312d8607580450bda2d7e36385c096bb055c06886030bcb1b242f24b5b8db21ab25acc02f00a12d5e2db861a8d271b3c3494b558c3601fc2db85e096a709541094b5182ee06ba062c0c502292d3e36385d8969b00dc0374b4b84ae05e40dc46a98a9616ee2dd86a896930f4c1d645978afe114c2cb4185830606142bd4b2189122c822dec5bd0d892d1e2bf85aa824f03f40934b458b2216e435e46cd8b021b322dfc5bf0d971b2c2d14b3396821282366c295056912962d184a516661b325a1c4a3168319e42dcc5b90d9a168a2c9c57d0b252cfe25183f90cf62cf6330841a967700e40d34b398afa100c22980e108592cde2be829705692cd632f8b338d9e19e2598c36906811ac6358856c965f0fa42ad46618d821982596c57d09fe1652595c65d0cdb1b64336459389fe164a594c469164f15b433886c10d6119a636c86688c6f1b0431b426f850209bc0434b25802600542664b23891201940b081449643057c0328144963f0954107421184a6084258ec52708f60e141d643f58d7e1b0433d43ed87da020c1fa4b1b85f205ec58cc25504212c5e0f3805485630ac406080e295ef0cdc57b43cd879a0cdc1c642b38b020aca317c6c70c5d2c561e8844309352c4e041816896230a5c1594b0f89b205fe2d186850d821b420bec17d02fe15ea586c3cd06d52c2e1e7838c9613029c0b34b0789020eca582c3cb09352c0e053805081cb02f40724b0189020eda57fc52f0b5516662be859895fb15f42cb4afb89620f2c1f940538152078c0294af983ce014a57bc3cd070d2bd625a85aa95e712ac2d54af187920cbc1b64aef81560142576c4890b552bae2ce837915d3119c573c5a30cda2b9636c86ca95c706041074ae18d7a1a0e367868295bf168c31586ab0da52b762978adb890216aa56cc59d06f211b23bec307061a1f823b9c77d060a1dca56bc4070812006256ac25d0a9d2b4e2cf829305f60baa568c18104a60702567c59d07fe119a566c25d0455) (ReplayFast.packedGroup 6 0x2b740228023142503b60bb8247035e0af45c6858b0576074c07685c10b862e842f282030b3e08ec50280b9003e16b406984c107f903b656e823b1409000e04a8177048e000c100831d0c462e741f940438a7e02840218177048e07ac4cc86e70c3e03b41d38a0b04322b742e08b75035e0aec078800d02d22f74039453f812a091c10d8b8487e7028436b8167027205bc2418add131a16aa1d3c09502ee091c5c282010b8a282a1b1c49d02dd08ee2f880f0813f13841de86ce801703940058089011e027c4da83f3011e05dc1238bdb13ce08043118617035e0aec4f086c116c6277a04fc00b0112027c5ac89bc813f03945c5823b013d0cbe29f89da847700e44c48169027a16ac11d8b4e813f05dc12389c3043608043118617035e0aec19789b716c6027a197c6c1138509961d3807281db074c51086c1140900b60448050801703940bb8247005a002c4f2821f0402188c5dc86170baa06bc15d80ed03a62d8c50f40ed93ca189c1328a08801705dc12385b3136a087c350820109b6188c5dc85ef0c2e17540d782bb17c62d8c4dc814f017603b42f0843506c60ee44ea837306520cbc005802913a52f8e4da8be504ca26da326c64d0b4516ce5c485b28c7b186431e82de8b67029c1f985b293c3074c4f045b3814e05dc1d4831d0b662be60b786c78906051a2d9c17707520c7458443a9856217d410f89e684cb009402f402d81ca00b401b8265175626f2132c17701422d3409c82190bea0c740b3409f83a626e2016c0e502ee1b1c4de809f005e00b4228824704ca0802016c02f013e110450486c1149605dc05c802f013e091c10c823b0d4208042fa86231772179c30b81af17c60ea42f08071029e045c0a18a1f090611f458a8a55059613840688a59005a2be452943a9817226545f185e1029e287c2d5848108f60ea458a8a5314aa00b419585b297c714e452d46c781ca2f3c4db86c1138602e43638219169f00e4050806f027a01cc4c485ab0a4e1d0a363c6c1138626240508177048e08042fa8623063a179c30b81af05961b1c08b813d01a200b43b989d28d8f00e44c480a102da01bc03884810d9117c600980c7056a06aa0e9c2c1179217c45bc40e581ca074c3634acd8cda119a0e9c1db03a62a1c58b8a6281d702ec0a585d10b9a174c2f78aef0c0e03ac082815705760b8c18e831a81cb03945268099169e271c56680990296091c19082b114c600e4001821917c6045c03780a5150a01345f5c5c10b8e17242ec86070c6a2f9e0ad83d704cd2f8e19080991787055c3028bb1973a0132001c24704c617d431980030d612ebe1d18072970b05d40108b6b84022f0c0224b4f81ca293404c8bad159b27ac08d8321043e091c5c280030be9267e01381750efb017c5d7820088a30864220cba5066b2fac03942b1843605d42fa40e5848e11044f5821f011e039436381c3014e0164506811f004a017c2e68ba1040205d4531816b8066013a072c9eb011e087c3be8a6301ca283408f802500be17445ce8bb1008a271a072c9eb1712271c00e877d14c6023c10f899d048e267c18e8b6b015e2a145a78a23017a03cc56680bd007a0ac40b580e5080611fc228817d0af610ac19a8018969f053c5a78b91877e2a225b5c01d02ce2b3608b805f0d6217424cfc01d011e087c12382630d6218ca3bec08f043e091c0138175040217d43118bb9063a2e742ea805f022e011458489c6888311040e181d91736271a363c1d9138d110622086c68ee71da42d54333866a0ccc2bd4769807208ec369c3ab00e51b2611d85aa88831b2450686c114c600e4050899d02d2045c09e8773138e025400f86d3008a288c2e482c70c6a0ad422085ab0daf00e411d876900e6149c37b825d0e6111064ce82470dae004c0be844101e51dce3648a0d0d82298c050803900a11da601c823b00e614ac29387688d93267430f46c7975a271c0ec8bad138e267436486c714c6007c04a80450b9218d42e185e5017200e4050899d048e05a408b80d1054a1b4c51180f101ea004c36b86d9892205ba36bc039063a098c36ac21903551b4e00f8095008a170c2f280b901a20aac06985c115de17b44cf814f01da041c1fc8ae88d93267436086c78c3e2832360c247043600ac307c175055a08040cc860f0c45071612481c5011e009c1138b848c6302bc1f743f3806601421f8c3f30c620fc230fc0370c3d1ae604a81cd13422b740228a0f0036187a0d2c2a503491ac65ce80448d5702645b545f5848e17d22dbc08d0b6d1a8e01880508d43092c5c845178b36145a28ac59b0a29144e2cd851288d7167423544678b3a119a175c59f05d511b62ce846c88d3167423442f18b3e0bc2177c59f05dd0bb62cf82ec8d3f1df43b94685860a2b3233fc6c10d6119ae360866a8c9f1b0434245b38d7216ca31dc6b90c75183e35c860e8bcf1ae42f345d98d8e17622d6c6c70b591936327864c8c8f193c32346398c9e18e2316c64f0c5917fe32785fe8cfb19fc33e46758cfe19d2332c67f0cc9196633f86588bfb19fc2fe46978d561a5a347c6ab0d1d195e35586568d0f1aac34345b58db216d2348c6d90d211a3636c868c8c931924351465b8c92196a328c6490ca119de33b86a08c2319dc308463d8d3e18f2303c69f0c0d16c636485b08c1b1b2430645a38dae168a35bc6d50b45)) (q (ReplayFast.packedGroup 6 0x293c1908a37029602640e58249012a057408d8157038a18143048a650c2e18ec31a808f0d5606cc17082df02e20692047ca37149e026412481cb0642023c5bc8a250296046c0ab86030bee182431a826304520aec15e8a37149e046c0a589a301e202d408281698b7e0baa04acbad13d9023e0a580990be617b431a860104c6055c10c811702362e944f6400980060024044808f012a27b45ac89cc801303940018a37039a05a44f682b100fa072c4e6801d008a17045ba86530492000451281ab001a03cc078843508860aec54c81af00120d920d5c1cb139a007402285c30bca173c2e08b750ca609240008a25035606bc0b88009000e05cc53282c1141e02f4079843508860d9454c42c1939a007408f80d100be0a9436a42b18396273400e80450b8209240008a250bb20b0400682b101e50b0612481cb139a007402285c10bb20ee45ba8aef000228940d581af0366001c26d82b101e6005405e8373141e2a6408f83bd020e2a6c2318b048563110c54c83c5154106ae4e6801d008a172431a85c30bca0aec0788b63016a283c08f80d1055a06ac53241698006039451b81cd02d1099e1e885c482d309240e589cd0002289400d8aa113421ae430f81690b82170c2e48a0f022e2dd42f286350172007c06882ad14ca06ac0d984db09ca2a6411dc3d1063d06ae15282bb05962f2c0d5401b803600dc01c803b008a283c5328a950b8602e40b982ad0bca16c41a480d4839b000c51b8bcf13da2c0c0aec01b006200cc5078a650172047c113815b855a017c06885e70ba1000e07281770492056c10f82010c46185c5ce808f00b6000c0e585f517920c7419082bb058228c450e8b63140e0ff401289bb170a045c584400381ca05dc124815b043e08043128607011e000c0a5811b0642055a0adc0e5039a072c4f181770476026419082b10bea28cc10c803902b6053450e83a91376099c19a80a51482284c0ae4335932201bc0398117027e05743098a4082bb02f4078843b0576290c5e4849f0c32181c0ae4267839605dc04c83210bea08641588a330492281c56e85c90c6a099c19a80a51482151c52343358072054419a43a9856228cc01c8baa82b702640e58321056228cc01c81770bea08641d489bb02b6281c5e18081014a2814520415b8132092400f8add176e17042e385c9022e1764303863500de056c13380a507ae29021d4c1cb02ee026419085f5043209245d285af022e185c5b68157171a182431a82670a72291a11dc1cd13c62644518861f039a278c51880e503962f3c4dd853f146600e40bb8249140e2b742e08b7517422f2410082bb0582086411d8a1c863f110c1b841cd81ca000c0e681cb02ee026419083a91316052c4f089ff136a0c7c4ef803d07e6284e08b863c93ff072c4f0817701320c841d4814b02a200cc1f981170c7a189a1f9c1cb01320c841248b6d02ae181430486170c6a2e34133853913fd073600180e5175a2ec40e6814b013205dc1f9803714260c842fa8219178602040528a29140b28140264a29864207340bb8249145202f4078863d0576045c3554bc3864200dc0e6809900de045c5e14b9f893e01345cf8158942707340e94a0581320924502499987a20daa1f9c1cd0a7e052c04c817704920c845ef85f51416086401c83f3014a285c5f5899887e70c840378073022e2db45db83f300460e8c5094bb18132072c19082b1138600e40a581d313722ec408b8119136e18f605e80f101c60aec152863d17912ec619081cb013209245b681570c0a182430b8635171a099c29c89da8bdf17bc5bcc2c116f1267e111899e8efb0074045877c97170a441754b85843e1df2072ca3501ca29da5b7c0a5049605dc00d8023154e0e8c039821904022dae5d8862287e302841f845518aa216aa5a7c0a5027e0e940384a058b82171c2e485d90c42181c31a831d17cd27f65e2831d13a7274c02649f7863a274e31085c093330224026499782fa069a36bc57d0b551b3e1df8ab08d8f17645b746c18c8e15b22d9c0d7033600621f9ca17077e2862001c0e50396000a07cc9e716a227f2005c21900e5000e0728177048e002c04a800301f216cc4f240f98006002c07283f3010202540bb824701f201342e08b75174206bc10082bb043e2d8c4f040f982ee091c1fe85c116ea18840d782bb01f118860bb8b75174217ee0d782030be30aec171831a87fb025456e8045003a277a1f9c003001603941f983fc8b67087c00e8b6a87e705dc2d9809507e627821b0c4db06520ee41b089f70b8b110c1b943fd8006002c07281770b66277c1fe82bb17922d5c2e48adc87fb002c00183fc8b670254123821f003a18821fec0e501f205bc363816681f302540bb831d0bea0ea410c821f13c203c400685f08007000c00580e507fa03e21f9c0bd07e50ff60e98a1f017a02541f9c0f105762f245ab85c900990e9e08285fb040503e6001800b0a7e292c01c8997012a03940bb8247141202e456e801f0b82170c5ba8ba10b5a17940d78b8d0402080c260858b0432087417480f917d10cd619a806e835703c400981aa81f3045c07c806f0bb20294076ca57077e296a001c00b00060392021c17d0355000e05080430072000c10c8b4d00de04f40768b570b922b741d3898d0ee503b601c80a1000608640378117169a087407643a7812a) (q (ReplayFast.packedGroup 6 0x9441708a4a82b3016c128824b02ee045c08d8627006202f45c081c303c618f40718a4b063a0a9401382230c42182c0cc407f8582092c03f899f02b2070c1638251049605dc04383b90bb2176c3008b8f0402086419a828316f6287a0acc05303a6288203fc05b0236189c50f803102b1016616082df00fe0c7c160807f13ca052c128805905c10d16292851e80ff09441258177010e0ee41ac81c3068a052c11a85e100fe045c5dc860702ae2eec100435984a2021c1dc824b06b2052c12483d114b6295c52a84e50d422e3410c861d0c9214f42a18545050e07a452c435984a2021c1dc802f049605dc11a80490bc2185c5dc8bc904020aec10c807309122d8c0a142df85be278418fc1c700a6279a16fc2c705be0d644c78229063d0d661288334868b265411481c714950cd61258087077217bc024431f838e288216fc2c704a20b7c0e98a1f05c3092c04383b904760c745b342df858e09441258177022e08d2163c14b029e287a160c32502de094415ec493010d031e18d80f1018e0be211dc24b02ee01242f08617177217ea11acba5010e075e10c83b9174507560298a328357070c5cd415983a603ae0e1804e80b31a8c313400b822e2e9403789bd006e04644db400794ee06ac0018a3500b2271c00589eb03ae29340a581d50116007400380b1150a011c2e085c30b8e17642e7860700c20f540ac400794ee000c51a8059138e002c4f581d50116075c526814b003a001c2e085c30b8e17642e78607077201840ac838f093a0f541f78a84800f08d40a581d504a2022c00e804503862a2414182190efa017c00385cd0ba62bbc2ec8607020e0f140ac84631506127458a80eb144508d60a581d50116007418e81e782ae18145ce804683af000c53b8059001627ac0d58a35138e0c9405681d504a2022c00e81d70b82170c2e585cf0cb6017c10c82890a86079c54281ef896205ba0f3c08b03ce01f41b183de83cf2e442ec41d78116007402341d5822e046c5268175815a0352005c059138e267400180a30016070c12881d514c61afc01c81e68017000c0518059138e28d453b899d0016293412881750042008c00f8a6314fa283435f81c58ed204fc2d541758126052c0228b9d010e0ee40d58048813f12142d5400b8006028c02c89c714ee28d44ce81c504a20c940d28a630042002c03c8097150a027c09c8a0d0c1e086414182890aaa07ba04fc02102ea012c2e0809f174228345ec8200834b0c9412880a30d7e00e411a81a4801701142e185e502ce04e450680b90015071600180a302b7045c06ac32502cd027e2e1860d0bca170405c82ad0b5a066406a8219069201bc01d8a7c80b3000c53b81c5047627ac51a8059149a046c0ad809e836717442e985e70c0e034416b815682b702340d9405993d6070c0548a7700b2283405c811f04a20c94145815b1752298a0adc1d702b62a1c0488555150908ee0e281c3000602a45c341c594ee071415e8003149a27ac0468a35023602a40298a63133e08ec3518a0c857b02ac00142b180561144307424984a22f4211dc175017200ac156808f0bc617ac5778611176607d40cc4229805e094405481e30d7e079e11a828700e607362958aec838b000c53b80ab038a27aa0aec02502b9056e012822302b5071619280a900a6059c5318117004e088c0d980790122183c5428a0d0bbe016453e81e909a22a1a0d9c99f0357093454441a580e60a2409e80b58a5616aa055c0a916b1027e0298a6280ab15145c6853d0067192430e4003800628e45488a79049600cc4e78bd703a6289c0558a510296024c02a89f1003a046c0228bb70b82170c2e3831d0bb2173c3038621077201840ac8081071e12741ea83ef15550156049814b04960154554809f0169015604981a500aa2aaa0d2c0930296092c36780b58bb2170402640ab9522074c513824b015601ec04b808b155627c455880b5155205ae2728b8d0c3a19242a040b595622a4412589a7079202d426d8b8d0c3a192429e854307e102d61e489a715e20db41b88aa706760ce421e85230af62ab41638b63142210bc20b8930815705dc12580ab13e2007402285c10b862dd45d085cf0bca2f2410082bb04462d8c5348a110172047c2d680d300c20ca4209838f068a2a9c0208358815702ac26d823b1562139455440ab84961a845c6821916ae2d342e48b77142101561258b6f008a08ec2e084db16ea2e32019c00314f200cc0e181c7175229a2019c003006629445488055011202345ac89f0813f0f14558405594f228e40e98a2714a2052c0bb824b175a27c408d80b5133e29a4028808301562aac02a81e7155e05ac04f8aa882d7110c079801506d503960ac80610b9e180a019c00314f2029c01981c3038e05ac5344033814e000c5488a79049603945e789f101222aac2ef8aa700522e240288a11006629a40aec2230c1d03960018a9114f228e4053824b179e27c402880b5806200cc5088a69023e267a047c02b00170ab4068400986660d72001c0e50006072c51b8009149e052c190808f139a002c4f68099803a046c5db400b8492072c04c814b064200045128bdf141e02d454d801b001502d605e8bc5012b10ec54e400b8132029404a811702ae2edc30480230c6a2a5413183a300150256052806f00e208641d18263152a18cc01186b0811f) (ReplayFast.packedGroup 6 0xc9404381c70c1e08640398283051207a429583e30aad00760ae81d480370004003800304a2006c00e802d136a024404689d7137a0c94022801b003a00b44da808d137a0c94128817703a626e45b182bb1792185c026402d806200b200ec01b003a262401b8089004e26f404d89d700bf2d3c027c04f0b55014604480ea809f08e413240278272035200dc25102ee01dc03c8027003626dc5f289b50172024404683a713ae26f4171832506360aec0268617179201160e181d100b2276200dc17700ee01e40228627003602e41d3859f05d20b9c027805300a202344f3802b000a178c5778b750b5a041c5e48b8d0802162c2608ae480a327940ae8a4a809f013c028808d038e074407c4051838e07445258b5114b1013e027808d013627e2027c9e50122295a022c089064a2be4584402784a201ec03c8089004e26dc02289bd0136275c0278bd313b605ac4ea404f8386071c0e889c3177e2762026c07b00f20224311869d0402086409d8288808b26241288325034a270c0e386210bc6056c00240358cfe19c42334027811200bc075808900f20b041288177004e026c0228bd30092086410086a10c46189430b8b7d17920aec026831b05c62ecc01a404d805e09c40274049805e1102022c02f00f2022450b89ad04520ac453640359432139450a4027805e265450482290562292a00ec089006e014200dca09011a277a000c0010006001c0138035141e28dc0e7801b13da007402285c10bda2de451280bd009a017c527814b009202c454d8b9f01290126128804880bf02f405683250db203ca00dc035141e073c1288a371342028c00d8139027e293c024861b008a29940118773152901260a58b9d010e0ee4024404d946e045c00d89ed023605d4527401b806a283c0e78a371342028c00d86bf00de01c45328219047205cc010861b0b82170c2f6860d16f2066451282a5017a027c0744035839e28dc12c80b9003e01142e085c315de173c2f28035000a034406982ab055201344f6805f045618a45cc866d05d604241fd8466809b28dc0e7801f008a170c2f28035000a29945ce82511342028c0d28087149e0ee40a580498092093c5504035839e007c02285c30c1a045c08f89ed0146006c35f806f14ca08640b98ba6804f0004003800304a227340548a37009a27b4013803505060a2c2968bd4806b28dc4f6802701520c741928a4f0296046c0ab86050bce2e040298a0f000a2992013c0a903c607a45328a9f00fa009c0b980b9023e00142f185e90b5a174c194806109a20e3c54a803506b5023e14a82b280fb1a8c507404d81562732005c05314c9001605c808e8003001c001800b000200144f181cf009901660588b60809b00744c9824b02ee01142e08b7517422f24101820105fe00ce149863e800b073c0518001132200142e0861b008a28cc011801f0d7e28ec0e28a06800b028c128824b16ea2e3404383d1148e139451f4001839e00040a5824b02ee001401982c713ca007402285c116ea2e845c6820309b603fc2d6832914b613941338a54806709441258032800b0004128824b000a00ce19289d2800b028c0a5807d04a2092c04383d114b629542728005171900060e7815904a2092c02c803301620004026801d003e27944fc89df13fa02f421d89fa809b05dc1258b6b040601142e085c716ea17643108607171a0c74076809902ae03ec1b085ac8003092c4f08001003a02644fb80448067092c12880330099016612880ad064a01620acc2510146092c0ac80338b8200cc2ec40018002287a0acc1cf0099011e00e8395008e2ed4030407f827a16aa02ac5270a41002e0038003001626ec03f816700fa02a4128824b00aa021c1e88a47147e13943508b8d043218740ac828680ab092c0f48a450492291c52084df00a9059e054825100b202a4128824b02ee0c9451881671702281c1708117024608d44f14167864a28c40548251049605dc0f18a33010e0b841dc81170bb608d45c789e30446080203fc1c703a9016611d80338772021a005c251049605dc00580a9014602b405889b5137a275c08d814b00fe070c02c80330bb617845c7867704020864142813b8a860cba02cc0a90162275c05689bd04960c7402c407f829601fc18e8033047501fe0a5824b00b3055c30085d900670efc4ed400b84a2092c0bb8059006626f40a5800b0386071c0e889c313b204ec4da811b00fe055c18e8283051608642aa820113b6275c5c783bf0bb501fe3018601171e01fc2ec413b97261afc043831d022e2da2005c059006626f40a58251001626d408d82e08017052c125817705c2021c0eb800a806701640bb824b13120944192815b036626d44cf89c30066070c1418219046e08042d58bb90baa2f8c09d816680670164125815b036626d44cf89c3064a094401989d903ca0a0c11b851f0dcd00ce02c8251064a00cc2a1828904321a8426f89da8067092c4ed84df0a7600cc5c641b3864a2624128824b034a021c4e183b9038e0f444ed89d509ca1a845c682190c3a0a240acc6490a8614f203fc20104320a1c2aa89db077e275a02cc25104960164160807f02b2267c16f81c3170206cc0a58053149506ce125899f00a6070c1258a4b1416074405c802514de06cc02f8219050e0a0c2aa831d14e229b40ab83bf16c90b7e0298a4b0296)))) (q (q (ReplayFast.packedGroup 6 0x145a2e7c0cf02b117362238afc8b97033c0eb454785b2151a2e4c9170b8f0b2c45d45c585a622922e1c67f0d2917064ba82d911e916fe32382f081d3166c07445bd82aa048a09ec13d09a916ce35e85908b63112446b45af889e11244a045ad85a6209a2d0c759089a1d422b2c6ff0aab0b4c37d454d8b3612f40744547859e21ea29fc44f0892218229ec81b05a6214229dc44f0e1d0dc62418370836706842d94025811a0092093c301024d02c627981b2803f02c400f40478122011a1f5c48907d514e6278815a89c300dc5a7425384a62b8a26fc3d9094108be0ca822e89b72b7c11644cb88ae2bf2260c5030b2912c6277859483ff13d40ff41af835e1472253c0a500e911ce17d86fe88ab0b6437e4451869606c2221c74d06961d5a220c72505b21c0221ec34b0f3910ee27884f912b10ee606583b88423131c00c4181889e074a053c1810421015e05380568707149c26483830a3510d624183fc885f10bc47a844b122110be224844d11f5053e01d806e817702ec0a78b70882f0c0c1478ae4882b12240a440e587f61062012c02501c9048e5a084a681cb048c072440188c2117c242840308610ff629685aa87e716d435d43f18b022bb21f5c52f00da0eda0e2c14f03890f7e0ca84d887af14ac2928388879b12ec26943c988f6034a1e2c3f908310efe23e85aa877b130c27443b988e604521dac49502290ea60c281b8874f102c19f857a87470cc401f801886e7160457f4371828a009c05f811486cb1ad434b851286c719141b0c67508d10d7e34b867286b300b458343578b3a0a4c07e8b288677160c2c84339897a134a19ac569082a135a197c52f00da0902194c3050322096c118431f819a0ae2170c19109b10b7e066841a858f12ec57242c387b22cca160c45b15f90aee22a8afc856303f401942ab85260bb2154c34b09a50a2e1a582858d6609ae332841884cf0f4c25042658986148a131c29302d1093e2bb82b2849712f426a424786f2119a11dc3fb083508de25e81f906f2145a11ac6390ccd08a629485210ade16aa101c6a90d69080635a868709a507fe0c8815a82d3167c17f816883df1ad42dd854c83d3167c0b441e38b7a106a0ebcb3d0da10756082841883a7164435e86830b72159426a41cb84a606040dd41c9807601ca0b4c1f902d1061e0c381890af5071e2bd818905f1071605d8b7e8387070c4e881cf14f5070e0ed81cb03b227220d9c4f912ad06c625e84d6835f148c29383868357092c288899e834b09540434199879a2bdc293851c82ef032408a4175898a15ea0b9c2750a5e019c120416d848e098c5c181fe82d708e4051807282cf1224036814882bb112459f415b897613520acc3f90892106a0abc5a109762e5a0a5c5250b5504f63278694827706341594129807e0d6a08dc35700220d7a084c6b50b76153a083c0a500e5041633286b681ff11e4202842c81f718bc34184d30ad2106207cc297056d03b614b82b481d709f42ac40e98d6a1a5c28b40d5852a0ada069c5810b55031e10482f8817b19e425040ab84fa0c9a054c5ff0b4502660cf808e812f037c2184095889e106c20c80cd068605241db815107a6129a045c26b178d01f60b0808680f7038415b407984ba08b203bc277064d017e104851c80b309dc2ad4053860e01460aa8128809f0f2c1f58086809b12f428b404b8a5216aa024c3fb08d90116050808680732c84043403188f611da017c4e70d1e1ab2016c38b071a0cc4580402b8986146a013c4830291008629783b4803f07945de401d817e04bc088401b80761b4a005c4cb17c1001e2428b46800b121c2d5400386760ce42bd40018006001c000808900f201dc00d89a1000a273404980970116293c54d89ed005a28dc4d0800b00422992005ca0f003e26840b981c904a20c945e98a9900162a7c2aa8289047200c457a811702d9002e270804b16be06c2002c01b000201dc03c80070006002c527800501362a6c04689ed13420224017805e800b293c51b89a3141e014c05c811914ca05cc0158005055a178c2f58aef16ea16b43088bb3020e10040e38173035e06c4260819905260bfc16186c105d5002e5c480070002006c00e89ed01222a6c0138a3700ee01e40018a0f023e0944192800b006302e40b980050bc62bbc5ba81050be206ba013c1c703a229945a88a9e803b2e2400180070002006c0d58a37134201e4507825104520c9453281731612045c00285e30bda2dd45bc81af144a0aec063401b800201e404480070006006c0498097011600744c88a311482278c0138a07005b00dc02f4027839e007c12883250c42170402540218d7e00e409e804e803b000400d808b012e024c0448003003a27944fc832503dd0076000801b012e024c0448003003a00dc013899500be295a00ec0010036001c00181cf04a2025c049817700f2022400e8a0914ae02e400f8bd314b629542728b8d0d42185410c85b10656294c01d8bae803b094403c83250c42170400e801f009500764c681a514160084025401b800201e40038003003626ec128802d13c602440468a4114620c94018801d1712281a018c1c303a20164522402d93220224017802d004e28c404d805f148100b601780790112281c0168051132208a45198a07005601e4044860f04320122016c991045228cc015802f04a2) (q (ReplayFast.packedGroup 6 0x1ae44f18acf05420d942a6824d0b3603c42e685b90cf212845a1809b07aa071439c873b08a628aa1ccc315097a166c46a882f11a61f4c43884870612065414786d10d7215e41cc46bf8dce0c5435f474989de1662384c845032a1fa2379c4b10d811b4e44682cb10991afe20985fb0d7e1cb43b0859b0e921c243798303032a196e32d86d08d7f1b4c519874306f2283c35f86ee941f0c0c18287b28da71d0c417872706f21b4c3e946e78e861b9c4dc8a0f14721cf4087847d092a264c070845b0b3213bc51b4a3991aa236423c80e1021e264a507c6e708261c9450784ef0b32116c24a873c941f166c39b834b06721a1c35a83050ddd26e64dc85948dcf1b9c3a1485d831a2c32373c85d0b291ae61bc859d0d96153437389e280930de41a580e50092198c07b86970d720be242ec2970afa13bc4dc885d141e0acc15a80e101ba116c0d3843902f9283e2be8a0f11aa28de3f383050c4e06443cf4a0f890e038421982b700820ccc1ad49b9852e15f42828a0e90bb167439b86ef13a21c92429c85d10a626e4510c34b041517ee087847d13c2288423b8829092e0a841c485fb132528d62c68ae494671c0c16587148f371f640c8879a945320a417c8013145128c633686809453005c2088186941f14c42d58a0f13f9278e33689e2944f0d2c07285f309b128961a5867694470334223841a9443003c00989d2943f050c0a2803701cd287608789fc8d9f166c36749f18d6e19945a2856313e128661fd8a151671285e1a18b4893a30a5c18286cb0cda281c4e848b585a622d250aca090ce1284e1828a0a942319944f841ef84ba0c140f740bd817a119a205c40b0af5283e09a82b4941b0b743cf4a0b8da2282633089f0940f03dc4fd4a05860a2d124f8c9f10835080e12e820293ff033436649fd852e27ee58d8b0c93f32b9c4ea49f78cda11a24f8c0cd0569274e07389d293db19c433080e493c3043c23e89e093d70f6449949e793a6279601d814693c70de423549c3801e004c4e149e18af2103c414800f1385277e0c682308bb311242ec49db879e0e224ecc0cd028517862f0883c93af13bc07549d587f611a24e9c143028e028403949d187f62b624bfc59d0b3625fa4e7c56303a9273643a883f060a1ef24e4c59d0b3625c2451c5870b06228a4e3c2cf1105270e07389928a77212429d8842937b11043a346e985b20b6c37045af85ae1ba2105c3f903a9062e0c5820b010d16864de85af0b4126f649689530ea7112c49c47518ea22ce43a949bb817a2ce21c5c3cf07151ed63da8305106126e63dc8305106d1ede3db8305106921962ce859b10c926de2c38585104126d614b89ad81c20ad2226c70b089a1c1a0b5c16b064d269e22f842a9347113439d49a1932a00644cfc10b10512676041849a932b0a7c150801890ef161c2c288768e43265418e881f05961c824cac81f0e69264e0a18147014205ba4c5c3d91315260e2ce859b13052646458889b15d622ea4c7c59d0b36241a4c5c37913151c7638e82cb0e5d22ce18188b2931b1b2c3368ad8931702f4567498981ee11b24bac15102851b662ce86d8917b13e44ad47738ee6241a45cc52b0dad22ce18487da8cb30c240ca8658800b15fc00248ad832a0e6243ac30306121f8a319c63312151eee3dd8305107120a658c82f8903f0b64388c2cf0e21027e2bf852b013d1a6e14786598da20e6631b864f055e207c26b412b8d361a642ff8659061a04aa094c479080a04a2028c05d00a10cc616587ce825310ac07f8331025104ae02e83990256207e1a180cd0861207623c8b468ffb11e42028041007a10c23bec3ff0ff901662968058857f113415f4773859622b23abc28f051519de19c826b84d61a22335c58b164d0afe56786710cd619fc15f84368cab19dc32a474d888e075237ec4e909da14040dc45f98696248a2f3c34b03a903462fc85e701a11b9e07b81f305f11b661fd81d48dab0d2c07d46c186121b02369c3090d7d1b3e18286b68d83065431346bf8b361a8a35cc1f30099194e32986888d630b3c3df460180ca1802355c2cf0e3d09fe137832684db09fc13680868d53193c25884d48d470d2c35b86d10a9a1964327839904461142350c5050b291a7625886268d1f0b4c3d74667888e166232dc64f08a117062e088588c2b1854303433b89e60cea329c665083d1936165889a8c930b3c439464590620b4c40e43c7878e156a31fc44b12790416082841e8c7b0fe42e5463b86960f1231ac2cb114d18ce16588b08c5303dc23546278b3612f45ca43658b3612f41b2462586021dd2311c2d31165188627c884e8c3b0b4c456461b89f21e321fac3f50b21186627c895c88e71864239882c812f12141aa80968c330c0c17e88be8c2f058c1b840bd8cde02f230ac2d90c270b3c43a4611859e21e2307c3f90cfd183648a82d31171182e13882448c13107c20c82ad0669181e41982d3103d18162f188388c070b4c411460181ce051a2fdc01101cd17de19f838c812b122435e86c50c5e19f404a45f58116156a2f9c6650d1117c622787648bdf13dc19d45ed889e25422f5c2cf10f917a65678b2b02b1179616588bc8bc70b4c41245e185a620a21d3c3a70719177e25d84f1040101261fd8049165610622edc1551685176616588a88bab09d412245d38c9a0c8a2e8c67f0d2a) (ReplayFast.packedGroup 6 0x114416580af1135062e18a87bd1056218429f886b060a16341fc859b097a0754572834b051a062c42a40bb874605bc1d081b101760c54388898f089e20ec40c89b7106a20dc25e83f9057e0dd41bc8831091214ac0cb80f7031d065e4dd8a170731063e0e685730e3a14ac24482f91052003c00b8601034a0f8c1ae83ac81770c5405d83a70d6102ee4c7844f0f6220ec41e8819136e20d441b84bd09f20fe415f82870b222d141bd837d0442065c0c782250d7a1b0c35d866f0d2616ec33484690a2a153c21b853707ba02ea1d1c31502de0e8422781b107460a7c41786070fae1f7c3df87d50b0a0fe42cd84bd0ead181e0ca83090c92151c217c59b0cb50e8e18a844f07460e9c3eb87df0f7e1f842c283f90b3612f414784f907e70fcc2c843a7832a0c242f584f903021b042c3887a87470c5441d883d136e20d42cd84bd09f20fe45a28591144a1af43da86af051a062a1d0c16f0362007c48189170fc620fc1fc859b097a0c243688251062a21fa14fc1cd0ae6062a0b7c01f03620e9c21783150c0d02be087847d031615e423b82a1053e0c540b78a1f1326019405783a3076e0e84373460785b2181a0c5c10f08fa125c38e8b1b05f220a4053800f031218040c5442f90b60c5431a43a791f620cc18a8612850f1644570824a836328740d882970b02007c38583a7039a1c54217897f052e0c543a9876307f6282414386d0885f243447f842f0f751c564c289811026244438a8968874f007c14b8a1d03621c2c38c8759062a1d4c4bf876307f60e9c505476385a622aa3acc90d11fe243c217858507f21d4627c85910e5b1af438dc6830c5e092c4ca841a8e3306c4369432980b60ca2369c01f0ecd06c650e8581003e06c40e686d30e151c5618286a28da70a5c18a86d30e2a113c4fe80f705a61c6238ac7630e9e1dac3ae844900911b4e14b86d3089e27f407b872d1432239c02489008e17287400f83150e521d644fe80f705a61d422f4c2d3113d06c650e81b1052e007c18a87650e16113c2f482d30e2a1c6c024871e8bd30a5c50385e88e1727243cd89fd01ee1c2a3cdc8f111e623e447288f7085e262a3b2c29713061d64369874f0ed61d8c4e886f88da7242c48b86d311dd06c637a8a1d052e007c18a89fd01ee06c422787650e3117a622785e8836312240d847198e36286438c476d90fe22ec3e788a9109a22c23b2c44f05a617a63968a190e5506c64c1873505660ad43b6876b0eba1d8c37c818d019a06c42f44751913e2274452884d0f891c2e3788751060a2b9a37ac315003e1ca438b82d30eb11a761a5891e8ccf2b3434040b391d223f43cd834b07f209ac228401f803e02cc3b2401f81661bd433380b3003e0a5c1d382b3031a1a72351c59b0d451bd637a880d0e16065434e480d86121c2a333c30f0ccd1c76009899e8ccf0c5405986670e3920162da86810495199e33382f5135a0b023ddc905009223aa333c3150166199c3dd871d8e3a1c2a3ddc48701c2264a333c57d062a199c25e859b016628a4146829711ea12243dd88b30d6a1b4434388a1104a065440687c9100a0fec128482588a2225a3ddc863104a217c3dd885907f628d247ac6670afa28a41508297133a05be0b78a1e8ccf0c3c4f68666912f23ac16588969143228416588f493db0c54059871c8ccf02cc50e870a8c1f13bc33343a78e5e0a1e18286f484170d2c224820a84a30a3c0f2c58d0cfd04ce147858d0c1d04be327867a803f15f414b8b1113fa0acc15a8595021e04cc06e812f026a0c9c2d5825103ca007c2a981a70a620a1c00b808306ba0e9c1d749e3889218ea4f0c48911711a8e1bc86a2932b03340c682b68da716c4024421d87b2048a09ec4bd0a960874112813d0a2906c61ba825d060a168c316823100b61a1435a8687036214441a186d303dd0e0602d83808ddb097419146eb897a2b9228ac4bd0a29071e0e3882889b7166c0bf833887030c1412e84da81670c3c05940e784ba12c408440b3862a02cc07382cb0b2a1c7c34d86ea838b16742cd880e81cf02cc37686f30e6102ce38089b507021c04073857d052e0c5c0e282b3056a165457e818d162e04bc09984ef03ca111c05947b789f61e420e2c1c50afa2bb429585950a122bf414b857d08b610e415982b50af605f406e84c5134102ce22d8439093215ec04384b901660f4c25086790d061352369c3d3075d039e0e2848913fa1b4c1508a1f132605bc07380370106004401f838d015e0eba1c0c1c5091215f408789c3080a00c404b83811326265407087b69387125416043a1854a122408789e10da600c415083a1143e051c0a880cd13862d0c181830902ba1f5a4e1c72905961c5a456c10f13f5139e0d684e6909b2ce433a86ce8f6f122424b882905f2003c0098255030e021c20286008dcf122436982a1143e05442bc80310742051c0668705168605743db46d3938620a235fc35f0a251aa650a84688bf7005c20841c5861e07121eac309032a1aa4368439993da27520e2c6e7062a071436988de838b1b9c35f81c5097a166c18a83990e020f542fd469b89de1b021eac10f141e1b441ea8487080a11dc24b8389002e20a414688ad0ddd17ee165888687ab17ec495439991b2235441787d310e211f42028309032a1a6a0e2c39908c60e2c2cd8315141e1b2c3368a3306f2))) (q (ReplayFast.packedGroup 6 0xc140538a28816702cc37b86f100921f92059c0b302da0fec1ff896c82db16743aa85f903aa0c1446f40b381660fec1ff88f112c20c1435c40b386be15f451480f70166012446983610d9d02ce23486750d9e1ca2035c02f06be01ac0b6898312e625ec510896680d70d7c18a806b0166203c0e287c70ffe200c3fb84bd051e16341fc828a81670c54379877280d70d7c3f5835f016601ac4bc83f912e101ae1af856702e201ac18286cf125619941fc828712c902ce1af80b30b361d82059c35f0166241c4b885f9060a0752059c35f02e202cc035417190a6215a059c6cf0cca0c141af892b050e2472035c83711e626e4059402f861e131c2a7802f0b3a21d4365866d0b5a01ac04ec0f708d101ae00f82f91646124c0d2402f8b3a007c24188b90afa0c5438e835f145210442bd84b9062e0f5404e818b05c6155403584cd07ce003c0b8802e83171f84404818b0f990f9e40a87df0f96201c2c48416813b0fec3be402f81ee167401783030d9619b4236837506ba0f9a017c7bf0fba1f5c147858d04a213c4299802f0d2a1a9c2a485150a9606b404e43d58b3a0f522a7c35f0e79131e2a78851003e15f438e835f08220c5c2bd801f0afa0d7c2aa806b099a003c1ae83e709260e32035c01f098e2684035849300fa17dc20a803f07cd16b61fd83ff12dd1556199833f07cd04f627885330279153e00f871d06be160420880098b0215ec1af801f062e0ad42c080dd092617dc00483e688231044199833d062e0f9e24183e1075e019415e43e187ce0f84043435f891e007a110c35f15b106860bd8b3a814f03dc262401f8342007c0538221053a1aaa053c1a1003e0a5c386401f861e029c0d0829d003e1c8414e82970df60a5c16986fe814f007c37c801f03420a3414b859b097a029c2bc870f090e1962262c59b13190846262821085bf06341fd82df056d0f8e1a98430834306841f1830f0a7f0c5440f41a1861e06820b7c19102dd114618a882683430f8c0d08437862a1592217c2cf110d0f8e1878315003e0684112c7210e1d06864d680a682db242c18288108267066c0d08018815f0dd423340a7861e029c0b680af02660c5416c8604815f029c0578225062a1f22112c16d014e02bc16987da815f08940b680af014e0c5424a872f0c460c1418a82970b020e9c45a81cd0ebe1a8c3a543a7860a13e40f7c13b0c4d05b605386d2813b02740b640a7844a07bc05780a7062a0e9c1eec2d90aa90e9e0f7830f062a1c4411280af014e0c3c41743a389de09221bec33105b2180a198c611106d07be00f80af044a029c187831503de1f8c19887bc83df0c54187801f015e125411280a706fa0e8c0f785c710d507be18a8495061e07bc1d18305074e1a8c1d083dd0d8221421eec4ef0a5609221d3c5e510d90e8e18788e284931564124855683df260c1be81ef0b9221aa0f7c3fb11c60c1412e86cf0b721a8c33286750c960c8c0a883a1091207bc1c0c41b019a0f740a141ef82a21b3c33a83fb093e275423381ef01ee14441c081448743193442a437d8c66219a053c30f014d071e33689d4814f029c11041818ac21352053c495062a06040e383a10732125418a81c70742113c14b837d09de13cc1d183fb00920e9c05387f887bb03dc4ea43a7862a16040e682d30f990e8e24a829e8743113c14b85810fc21cc43ec81cd00921f520e3c315092a13e40e3837d07330b4c3e5437d889e0a5c14f83fb161a06341258a110d110a7e16987c6838f13e418a844f11be0a7c3df4181862a113c2c084950302071c39883050c3a1b64169860d0696073444c41c783020c5422782970b0212542cd81c7060a1b3c16986d10cca0a1c1bdc2bf07f6282215fc8af039a2252143c34b085e265420f41c783020c5422782970b0212540e382bf00922c340c682870b0e21f40e68872857f21e44848587039a164447486d50d79071e0c0844f052e160424a84ef09e623641fd8049057e029e05380f70d51029e14b8581038e0be42ba80a709d50afe48981cd11d9060618a844f052e13e415f88df060a27c42af885d03010afe27c844f052e166c4f88305161a0634143858710e10a7e2c3885d050d088600f8746827b04f42dc86cb0c4e1a94348854b0436145209ec13d0d4a1a0c349824b04421452112c30f0de9065e18a819683630b4c3e241978e2e0b4c394418f862a229a0b7c4fd050d02be18781b1015e007c2e0816f031e0b6418a801f036202bc2e0816f0bc6063e00f898512fa21a40c78315116d063e1fc84bd0b36062e2c6841682df2444099c83901770c5438840af817602bc16c81b102de02ec05783150b5a1a3c4db813310ca113c18286cf05a62d1433a8823104213e43518b39159e178432280f706ea063a099c2d9062a113c2d683150b361a3c18a89b7060a0b4c5a2882109f20fe42f081d5053e0d2c32240af817605bc0d8801f015e04cc0c5844905960c54454418b803e04cc18a898310ea1adc332863307f6106c06682cb13061db44c880f7091225d45a1413393061ef443088670a7e21ac18286cf0d46199433a8b4313aa21540ac815101ee12244ec40af817605bc0d8801f062a062c2e3801f036205bc05d818b062a176400f81b102de02ec0c58875062a166c25e86d10c9e02bc0ca880b02661f3a057c59b003e0c5405d816f0362) (q (ReplayFast.packedGroup 6 0x2144308c0cf0f1d183616c88448c0f15fc2c08842841b0a440fc82f0834f082410681a689cf162c273448d8a4a09221d4c4c30a390b1612c848c837313b41d482c50af5060e12b8b4b0372060c15943a984ae0ea21c6c33d08e20e32115c2ff0455181607d85b28c07061430142478d3219d4123460384ae0b140dc46018c6202aa2fbc3cf005517ae1fd84bd0696134c1bc8666848f0ffc12345e989860ec21cec39d006e041a2f2c4870861178e2d381428bc313e426d43c181fa27e2107c187041d0d9e0c38b1e865b0cb41e083668bb311fc5a345d78b0e1614442400d801a17122eac015001a149c1ad45c986221bea2e3c2cf0e01171600a835a8b83005c00a82a3066516be32885d6818714a406145ad8a5a08fa018c3850061074e27c81d30ac2157c5ca457381c21b322b3c18d011d159623e86d68aab0f3c1c3454f81c203fa0bac58102e9152629386d68a8f130c27543c7878e146a2a1c3e9010d123625e86870d2e123426a41bd830a06f20c4c213041e062428d453f897a1962299c4c300bd144e07e8b3889ef0ff400f41e785220bf417640938126079a263c0cf083d078e0f18590891b14540c681f3047d114629682770ab1017e294805e888b169430f43b18a4a1472010c06d00410ebe1d885a9075d09d62cf82fb020909a613a8269010d10de0cf82b282cb05941ee4411860a1bb21f9c59f060216e21f7c19f16190f9e27b8b4487bb0c4c04343d582aa128a1d3c0630ba90e8628e825309d903be07782c88733058c013438982be0c9a198c40503b7102408a41d183b60cc437481d082eb0a540ba422b83f208aa1bfc37f152627cc1118a6a86ff0dfc10d822713dd0dfe4f4821f14cd0a0e0428083050508560bd821486fb232422788c286f709dc122437185fa2e2a1b6c255042d0d8619e838686bf15e415a435984ae06ea198c6e90dfd0c261e8836c85eb220c444844f11210b8e4d1873e857f1ecc3e982d90fe90af606b801885430a6414d8018853f0f2c1f7429d8e72113c39f41dd91c6235422788da83b71c3c2d7873483a30b7436f41c3838607740ed81d11389030e24186d681830304061857a80431224010428b93c21b5c23e8386838b018c0a2418f80fa021c031837082c32354225872a80130c3c18a8008805b00b45834009805e111c00f848300120f940b084b6805b00b41bf8b0a82c3007c0b0831705790026004802f031e0a5c4d6801f092207143f3844b0fd107160e281cd8c7e24c20e2c2970e72112c49f83a711ad03c6495844b126d002600480f10449002600f8491001103c62e6802e801326d42c0829700120d7c38e8411003d00be187802e80d703c4222402f805e14fc03541b186121f4a035c02f00d610da0c7c81f0ac900be017806b062a2bf41124181896e124c03e402f803e00bc0358457021f0c54112409d897a144a035c9b5005d012627e84f90f5500be187802f00920a5c14e81b1013a12f42cd8049053a0a5c2b9828d005e01ac0e6810f03020b642cd84bd030219141a5818f0f721ebc1fd85870509063e18286a306f906060c086070d61060641b881910620fec2c3828a821f15cc0e6810e80d7012414e8297005e01ac16c868f003e07142f0406b813a012414e8297051a00bc00f848f00d60cc41fd81810d8213e42f54181897a166c41e881909f2161c1f9409d805e012414b829d0c29012604e802f03020c540c78049036306c416982d9104d06c62a3883a80930c540c083dd009101ae35887b080930c541af83310092007c388806b0c89063e18a818e80d714ac18b806a831f00bc04e861503030d7c18a81810362063c30e839907f61674509418f8b0207342cd818f07f6012450982d30f85063e2a1829f0b020c1416986cf031e0afa0d8c31506be27242e28581039a17a40d8830505a61b3c35a88930cea1a5c1bc804d03e618a417c41818e521cc41af88d90b0207340248726813b0274017818105420b6418a85e0854320f4167831510f9060604e802f03020a8416982d908a10a8600f82d90f6607162cd84f9060a1b045a28315092226da0c0c02f06be02744c784f9038a20ec3ef8309032a1b445a2864f0301071627c81c50f620c5435841c58d8220ba0cbc58516890276017801f0906160445681c50542027418a82d30e3d02761508315032e241c48a887b07f613e42c38a090b2219c435e862f0836033415b809d16350a8618a82a10fa60b4c3e042a18b360c540cb838f0b02007c1508733060a0b4c1bd86d0854313e424882a1060a07ba150c2a110ee1d42150c3fb07f223f2143c34b124d00be0178287003e1244187829d052e0a3400f848f139a1c844c1886710d6218441585ad097a28d2143c01f09060a5c150828705ea287a087c297054215e400f8483021e11dc24683890022274a143c4af15f9071629885aa805f00bc248801e82db16340b6418f8cca0a1a0c5c9f70d9505c6159884282db12f40ca828f100902ce5ad8538814f0d2c48e406b87ca124c043806506b100be187802f00d602cc0538801102e01243fd40a780d600bc05985ad0b3a05b425e80a7054a21d43688171009223bc18a83a082e316b42ce896f04a2063a0b6c977122e25ac18285e6814f01ac01780b30b5a0d7c053804910aa23bc2c086cf145219d404e40a78b5a216c47d89630b02) (ReplayFast.packedGroup 6 0x8a628380b102361d920e0c76104ca08a43678001123a230449289190fca24841fd82ff15fa111c48c81330d6a075c34380cd0a7206340ca82b91081000613286cf02661954132850f06ee230c49987e705fe08c446a82ff125e04cc36586b517321a1c29c818d032a210c1598311051a0a6444181c10b160bb40008465058d08c6132892f0266097407385a30bbe0e543168231031a0654421824f0a450dde099834b06ee233c3f9895705fe132635a86d90d0e111c3a483cc86ef04cc57e844701ca198c330868709e2232c3f7832d85fe1b42184c5cd0db10ba617f82fb0fa509361ee827b02c908a63b087370452099408d81330caa02c428387390a1e04cc1fd834b152e28f455a83770ee60ba42918abd09721324126861f06122acc271854106591dce1a588d11196160c30285f311921db624888c48ed70bec2ef4655918e24ac4a489450fd6029c17f85de8a8319542a047678e22232a3b2c34b135616aa3b1c34b0bbd1d8612a82bd0b4a14a4107475990a2210c42586e10be6211215ec5ab0ade146a0d0c2bd056e051c0cf81a081f3063406680f88c2303340764287850e24d22cfc4950b4116760ca87008b370b6442442898c2224d2099c7590e4a167c18a859d0ec2123c57e849502661c4a0cdcb3507a904ce2cd82cb05a21d0c2cf87010afa0a5c15982b5007a116c37180db033604cc26482888ec3167c3afc3150e651d763d182d1110d1d6e26485548b3b167439e4759861e167a35fc6bf0f551d5e29285588eab0b3c4164753859e21ba3a8c47b17991d3e11187d08b3f167c391418b860e062a3a5c48f0e7d1cd62ce8ae8857b037415e47338e8e0b4c389473187f2018203dc0e100f615e4216472f86021bb2395c4f507991ca62ce86d0882f163425d84168d4b01b4352472781c20d7c2f247218a5a034a278c4bb09e2134a0e2c15f038900fe01f89e48e3f1ddc1678774845f08bc4cc84ec8e3b16a428d47198f5a13d44ac462983be18a238bc2ff06021dc238ac4870865038e06780e28c330b643bd4471917a18644c3422b8c5a08aa024c04912be13ec3d6440f87fe1bb21b0c471079e0d82206c30108750a262bd840f081a00620bac33d02e902b605682888e23167410047058e66194e16c884e895b12b41f6455f833e0ae2268c2cf0e090b8e171874682cb059419343b38696194c154414f8766053c1d64235846a08ea21dc0fd0875038e22784bd020a157c07184d10aa108f602d823c8e1f140412446ff81fa0fec1b1c3630555188631088508223044423b40c98192044a379c60d11ad18e626186388b5b133437f43c78a4a0f1a242c47f0de50f2629783c8834308cc0d0429f89560a7a1f1c48507c50dee13b85ac827314b41bd4037827200da1f3c52500550f5e2c183e685170f5c1454051860a014209ec59b02790abe1578746858b14bc16245f3897613cc22585f28c0b0d2c22786048da7113c1fd86b70db219d436984668e1715ac1764707939e1542381c4a108ce0f4c1ba865089ef11f427b40058a5a001237fc223003d0e261c483dc82ff05fc0ff46fb89e62d1237cc15100ed17ce2f983c48def03dc23b46f589c20162379c45708591bc606680708ddb03f40c5438187f60e02374c3070da117ce2f984d28d5f10143fe899686bb046c1ae803b160d1aa624b80868c7300ac291852904a5138657985ab053e0912164c19f0572091427080d2855f1ce4225873a84af0a4417e82ae83770b2412b81ba8383095c0e045d3888e075a092c6750cde1adc33c8125094516be2cf85d2899b149c57643518d521472030c59f05261aba014c02906a216bc030405580aa15d401840e38d6a168c57286870c720cd4157400f88161334592800f01c51b9e38982d10e491b96001836a8dc321041a5884281af037406b8210887b10f43cf46df814201d236dc25706351b4e1c88b32808f280c5638abb008e2772367c5290dad02a6296881c80e30c040544037814200dc03846bf89e21e9a35dc38506891ae627f82488aa3113c5a243a5874a1542358c48511711aae2958ada883f03b457e80cd088e107a1fac0dd07e91a9e353873e8d5307cc17546a7892216143ad455f8ac6157c0eb46a58a5e09121fac1a301f102f605e84a10ac60fd2205c0150022038a117c4c30a0d0836264840a823f0a441858195041a07e4117811f055d1a8e225863a8d33121c4d3469388be10b202ac38500a91a3e293852f003d10ee2ce89f8816302c421d895e837706140dd4623879e188a341c0c9076919a60c38216871b0f3c1c6466780c6052232dc0870796156a14ec29d0e8d194624483ac8c9b1d3c38181a985b21c9a0bcc58102f206a2324c27304ee07462be858103a116f618385bc896b12d4318429f814a0e9414f46458dca1b840aa86da8c7f0c1c17d87788c6b0c141838770824f055409341e985f60a4c0f4463387f2112c20d45d385f6174a054c0a9024d089e1bc86bf08cd088e2978aec843f15dc274421b844e087c4d7821b1365087e10f82231381079e5cc81e6844f26c44df822713950a8e00b801505450c9629686d6847f067c11f41a7961a03b401e81a6855b0ab40e94289864a0a22317c7070eba0b64395462989da141a311c4750935187e5ad84d28c3b24b40678786840312ec10046158afa15fc2c08613926a))))) (q (q (q (ReplayFast.packedGroup 6 0x2360008003069604cc05b808d01960272062c6b506ca195c06240cb85fe0bf418080c909de13e4024862100961fd2064c5eb12ba1fc43c58311111a161c302894f09260c4c0c740b7869604cc17d809d8d961ad434886870cae02dc2388379013a03162a28396816f0d2c19c8742811b237c47184f90bd501ae27780490097067c13882b903e22e2419340158926120c0e283dc8007233446388cf11a20fec27c813f1449000639b87390e7a0d2c000800301ee0fec57e844701ca004e4fb865c8007000400184c3077204540bb80150af615542d2851a8007000407b81330162000c48e89271182249448c892107f612ec009823313f1004e09981ed13f1000e28380b10002031408d8003002624cc497804b05f60bf418082290f02120c09a813702620fb449683d9157228b450d8a0114ba0d3405b808d029a2d72025c0f702661ad43658687173214e40c682ed051a0a440b840138002000c28380b101ee046c1a589ab02ca01ac025894512b2004c15484b90ac218144a6848302260324065857a82cb0d2c4a4895700260f32035c34b135603dc099804b128a25641fd801305521584302894d00d6075422580bf892224ea035c2ff0b5614a43f7404b869603dc278873d0027071c3404003816204cc46188c711a2232c1a583fb0b0612ec3b3861f051a0a9c4168115017e0ad2000c73700d615d41b0871d00d6000c1b080010d9e2bf458f8439002617ea001c06b0af215d42b8804b00fe0d8431c84ed000610fc117413f91860df409dc44b0ed901fe1de854715ee18e2025c06b0af20fdc09980b100fe249c4608925123224842c184bb009608cc35a82c70d0e0a4429c813b1081012e2b8825305fe012c3f2407f8a0e02c4035811b00fe05944998935125e06841148361027d06862c1857907ee04cc35a82c70d0e0a4429c813b10850596035857502ca16a41b0851a82cb01ac058850700fe15e42b883f702360d2c51e821f05ce0bfc0b28a9703962a040d083110b5614a43e08791035a1fba0d0c30105f601ac2bc847305d21dec29482bd040e0cf40d0421f826609ec10f895f12ae160c25d861f06220a4c447421f843e1d0213dc13304f608044ab427b826609ec2ef88dc84f704cc3b5874082cb141c05882ff02ca16ac29487f30fde0d2c10fc2e514790596239843705d101fe3b988c280d701ac2d4816500fe130c0158af704f501fe03f873683c30ae457e80cd0ba501fe39c8165069601fc287894880ff1cf40b284b102ca01fc1a58308838304cc264407f80d605941a5811b06ee01fc2848599088e12b425480e51572198c1ec868709e2253203fc1c105f60fec1a585a70b52078457e8271088e0c9c51384b3031a122c03f860a83c304cc46e8473097610dc04c828d10e2162c30f41c18696231c46783951195059603585a70b520704261802b0af6147457b83cf043e06e40d2825506ce13b431481b703c20c6c0b283a70915070603581330162070448e89271182249448c892107f6160c25d82330d6a0b1c3438293052214e44408567108108ce2c182fd060221043bf8483123e113c2f781e30d7a033403086cd1101070628380b100d6046c09981c11256230c4998935125e129446a839306ea2bdc25583d70d9619b4119878101fa11aa255c92f12660c043c0848307da24b41ec8a49157e0b9c551831115922b442728a8a872724cc49a892b026604fc1eb85df0466122c3c080fd148a0e442558a488467120c14e413f92660bfc17e83010fce210c3c0848307da24b41ec8ab9158629241c982e714022a8c09f82330571129609982fb0d6a0b4c343888305b214e419fc5671085070628380b102360d2c51e81c11292233c4af895701fa160c3c68605090625420e0c34b02660704463894b128a160c2ef86050602250c241878483830d2c51e83fb0ee603f40e082e50f12120c1f6894d07b22ae2172c13309760f342ef82e50d0107061a58133038225643c488dd09060bec369894c838304cc1e6876b0d0e070447186c30bdd0b9609982e50b6a160c2c5824d862222420e0c1dd09061dea035c1c106ea2bdc03583cf070e0cfc13d824d123a230448c83fb0d9e1f9417f8734865b19ac233427b8afa15ec27684c10c0509361e7837502660cb449588c3126608a436787e709c623541ee85950a12093413d892d064e0f640a884a489c724cc09980e70e6a27ac1ff892d057624a2196c13309c6231c4a48945014e13c432786cf065a1faa271c37509c5143e4ab8afd088e0394331868709620f32271c34b07f62bf4223846581ca2b3432e439589e2099634486650b9a0392035c1c106ea01ac48e88c1123209940f6c2ff0fca14a40f6426587f61cd2129c1330aa22d1448f844b0922246a0f6c2fd0b561604420406b83822bdc0f683bd0a1a130c57b84ed036e15541e780150db60934230806b0935059624981650db507b60e080b103da24ac4a58945014e17cc2c1893704631814248894283db07b439c422985fe08c429487e683db0fec0f6850701620dd408d834b147a2a5c3b982e70e6907b628380b1026607cc28c8229118624cc49a892f0462168c35a85df0c5a1a1c29c818d04ca094c3f381ff0f3e07b412c8109072a08b2132c24f11aa16ac18889c70c0d093e16982d905ba220c42180990f3d08c617e80d31085) (q (ReplayFast.packedGroup 6 0x1a843d1834b0afa04cc4438b2d128a059427a81ad079a0fdc1fc8681037a24dc3468a7d09320f7427380810a2219a453a4171869602340b883fb02660594596895482f312fc0bc404f8afa149418980d702fa1b3c02c804f09160f2c04e4015802a1cda0dcc1ff0322096c0d1c22b0d15013e249804f0be905f612a818906c20d9a00ac0150e7105e6149832c802b005c000801501d61cf41a5813307f6023446f82fb02f225543a6859282f30bec0e0416589760a4c2c582850c1e187a075c8c7011a233200ac34b0afa1494052848d09de141406b81f304aa0c6c07580150d021a241328b990cca236417d82eb15fa15ac2238418802b0d2c15483cd09b212e43d381930a36005442540eb918e232c13283cc81af0d143ad83b0802f005c39b40bd897a04cc2da86810cfe190c05e824b0a220634175837105fe21043f285810a5a09dc37a40cb8526013205ec1330cfe16d434a86810a2a092c0f981f9031a0dec3f240b78d9a035c27540a58a4a130c1f385e900fe17dc57b8361070e069428084ed074206e4008827902f22f042ad40178002046c06580b7017a0c441898017071602944a3892b1296029c44384bd0526161c07584ef08a205a43f540eb8266181430f894307f2124449b40a586260c4409980eb126224d44418379097a0a4c2c3803507fe24a424c83dd04de05a43f3852d00b2029409c8b73048103ae1fd80eb12ba0de42f5846709de19cc228869702c903ae1fd834b06260c4409980eb09de13f4228821302fa0de425e8467152a19c40fc87c103430a4c2c3867e82fb114409987a90fe209f417f855d0da6013c4a740eb86260c442f5888d0b0e18144a784910926013c0e6826f00b2157451387f10a0206443d440178a4a130c1f385f715ee005c1c340bd8e7a03ac0be8931126a24bc1bc84f30b060c44441829303420ffc4948491125a05a43f3805907a60a7405e41a1897a0de4099867f0d5a1a543438517046e056c0f987e7031a0dea0bec13307f605f44ae8959097a17ac27781a109ba0c4422888910fea0a4c2e18236834312f4113418f852622420bec17d09e61d020bec3fb0bd60d2c09989550976160c30f829302e30c4444640eb8a4a03ac0b883ff1252126424883dd05021d5c2ad86010a1505c61888883126a24bc25d88a300c21af419d8161853a04c624882ae81d70c44292813306960fec0988959112212ec149858b0c3e13bc075871882630c44292813109de13f427980eb0f4d04c61fd834b026604c444582930b0e187c30284b9129a146c248837512761a8c32e866d159d04c61a581330976160c2f9861f0c0a0a4c44480bf8922221200bc0170df902de0658001023604cc05b892b1296029c46c82fb0da2197c33086a3126e126405f894709b613bc27e87a3092209244a1852d04da113c5a187eb16a60c840fc8a8e817f029c09984911286113c19d8707128a13bc03f40b78196000405f80b7126224d446a8379097a0bec07481f90fce04c4296892f0492140450640b787f602dc46f83790bd6119c277867304921a5c29682370fa502de1fd834b02660bec0b08379016e17ac23384ef0ce6092434b852d02cb08dc3fa41618266257436986d9027f253c09bc491039904d60ee849102c102fe0658001026602fc49a88d505f6168c3238131125e0f9c2f4837503e61cd42b582ea826304cc17d86d10c9e12ec27982d309aa220c06ec2d9067d02fe00080bf09860f9c03f8af706c214040e881b8817f0d2c05f88e311ba160c2f984f311ae181424888da817f000406580bf09de123205fc2fb069604cc36886d90c9e0aa41e6856112b2181422580bf1299032e00088c3118e23441a583fb019603744668379027e119206ec8c30a4a0c4409f886f01ca1994362858705aa16444eb87968197231c46183fb0696032c46680dd027e1b6206ec8bf118611cc31f83050b021f44296843506fa0e8c51240cb917e231c461813f0db2039423986650b021b1419d82d3119621bc26183e7002b0a54001c3610af5000639b800100060e2c08d80cb002a24ac053894701ba044e25884da81bb12f42be82ff05fa1fac4238afd0b2a111c27783b30cee03341fb83f90abe0ae415a89370a1205f40d1857705362cc400c4015800600540468738802b000400180cb023624c44ad85f907f6005409985cd03a9005649885f907160bfc17d82fd06021fc446f870d0f162bf42ca844709de289c072818d0cc60ae4159868701ba15e42bb817709e20a844aa8341002a0da422d40cb919a230c463808d896217aa001c0030e6d013618888808007000409980031256230c4988933126a0de404688d5009a1b2c2a6866d03f21f9c2358acf01fa24a40648780809b04cc4958931126624d404688d505fe0c043f387810622220c1498587009a0ffc49480c9893202761348388809b12f41bc86ad0d661a5c33a804d05ce2b62046c4f906f20bec36585e10a9a0d943368347069a07f40fd8535011a11ac080810316e102361ed82610211000e0008133000602344a4895b12be02dc47080c90bd612f41bc83fb069602740ea40c992920bfc17e83010fe6213c03580c8816f12f41bc83fb06960bec0ea84db013b13142a6858f16a902360008003069602344a5894709f2178419c82fb0d12236433283110d46221c49b85870461) (ReplayFast.packedGroup 6 0x92a08cc57d01a2046447087f302ca223c0f4895b0a4e0fc40db416595fa111c1fd813313fe075a08cc3fb0afa034409986ed02320fec0b2857d01a204cc3658b9905261dc43bd873502d22b4c1ba878b03e6149c28f416582320a4c2be80d109120fc429381650fa605a446f4165826616e432586b70cca1b2c5cc866d07f60aac56981010dde080c0738735082207d41e1809b02a21b1c24f838082330fec2be80d102661bb4099857d01a21adc33283fb027e15f406881330b72192c35a862b07f60e3c43880af0eee080c12e873507e20f0c293888d03f2136c29b841102ca27e206ec2a50afa034409982190a5e2b6c08c894911b204dc4a181550d962e6406e888715a616bc0f982d104b208fc3d140dd813203743d141198e8a0fec2be822301a204cc0bc81190dda1dec168876e82330fec297857d15b6086406881330d6e05e4332813f10e202bc444879502aa037612f85ae81a30bec174830104461dea05cc57d0266231c46788bf07f6012c35a8687017220b416b879701a2033c3bc82230b2a1f44281819501b9034609985cd03ad02e6099857d009616e432586b70cca0fec15281990fa2097419189f915fa111c20d80e5176602e408c834f01a106662be804b026604fc437817902fb0b443cb4179833e078209fcafd14461b32025c63f060a1d3a00ac0150e710126327856909a900ae1588780802f0bfc17e83010fce210c00b8780802b0054000802b0e8e05f402484ef027e13e44a4804b02f21882025c3110096223c3f98199036f1bfc3c641998622223c14983f10a4e05a44ad417d82fa03c4468417d827e0bfc17e830109f21fcc31080170c3504fe27c88ce805700ac3a340398626124c1b180f7007103c617f82fd06021fd442880170f1d00ae0008015005603c409f4179859e0c44447413f862204cc3898587059e15445a288490896124442240f18e4604cc2c080f112920fec188888f052604fc56d85270a5e256c3f984bd03f2068432182ea827f161c099855112a103c609f8311110e161c078413f862204cc36883fb02f2161c0d08551168a12f40be8527027d05f62c083f115b605f20bcc19902661f040bc8527111a189c0c682b3051a05a20ccc581026614bc1118adb02fa0c440bc417d8266161c2a883c10f0d05e62c08adb07f605f417a818d03a500ae00080150e460bfc17e8301005604de3f58847002e1e12015c30105fa0bfc00083fb00561ecc3ba852f00da185c424853b012a16442c385c880570c442c083fb06020bfc01580af0dde161c180852f04462b6c3c58787097a113c03085b2815f1f041118776805716041fd83010a4e0fc456d87770f0e161c22785910d7a19bc03084bb0f1202bc01540dd8a72232a00bc5810445005600080151266235446182fb126a13e41698883002e24c406e8626802f04cc49a84f905f60b4c44186b50a4e005c3f380b7031a023c0ca8842816f18ac343868509aa07cc25c851c802f093c49a40158002005439180171292252c46c894709f20b4c44382fb02660b6435a84db108e18ac2dd8343016e1fac12e81f915aa08b42a683d3017f016c1ba83ae816f026416e87a2802f1c8c00a801708e2013c3a382fb0266168c32380b1009213bc27c82d3111e06dc16c862101321fcc0fc82ef01fa02dc30d40178002005439180bf002e2574313818d11c604cc2d18647026e224404789bc826f0a4c56982ab02d207cc07e87f50f1e14bc0368242817f02fc392401785d214bc00b40bf802a1c8c17d80bf12b6189c169818d111e023c32940bf8e460bec000801507f60e3c09986b50b7218ac325817905b202fc29781bd13f21cd41e181370e1a1ecc26d85370a2209742088165845a0d3c2db4137852a05940cc81370be106f609982030f661fc40ccc5670c4d02fe17d82d908820fec099829502ca113c22580bf03de253a0bcc2fb02661ad431582d3071e223426d8627069e06340bc85350a6e0b6440d81990a5e1f0412e81f9045a16bc2db89f883330fec099817d8b022b6c17a831f03ad05e609986b50b76080c2a582c50f8105c6169886e802b1c8c00a89491296236427c82fb05a6221c078856309f204cc35a80f10d0e158435384d5089e06340eb82ad011e211a078c1330aa22d144a1849101e103ae16c8846817b0b4c447401580021c8c2938133002a13bc02480b1077a151c261802b033206dc0f9804f05f6168c3238ad3111e13e4448404f91c213e4471401587f600043918527002a02f40758171009e25620b8c3fb02f2238409a817082f30fec099813502e217b40eb82d9019a1b344274171888204cc14a829d02cb0fec0eb899503a504d61c1852709020c641f0873506ea0d741d640eb8e4602f43a38133097616e435e833b07f604cc2c18ae50522112c293829d017f04cc248884507e21cbc3c140bd85f61c9200ac3fb0a4e04cc00a80170b72168c35e8647017a02fc4718587026a164205fcad303e60b4c1d48958817b222c027c02b009b0dd439a401587f604cc25d80150526162c572801785f60c0423983f10ef50056099887111220bec2c18551168a222422580be8003000400b8015009e03ac491891d1182246402683fb017a2cb449040bd81961a843ce813309ea05e42c580bc81d71ce400b8001002a013c1c5811b062203ac0b88947097a))) (q (ReplayFast.packedGroup 6 0x1a84366808f007a06340ce862701de251a009c57d01a2165427f874102ba03f41fd8013027d057635081330ede05740bf877082bb165427f84ef052a2bf435086cd011e00f40c6819d0c4e1e2c077c38300320d64077845a824f1a8435c8127029f1d7446c412787f6049c46e88710ef604ee25d858b06ad049e093813791160b443d3412787f604cc25d80eb024b03f438981218526162c09240eb8ede0b443bb40bf918e22fc464877907f602fc4378afd088e066c09f40bf8d4205f2050c0110afa000435580148137004400089e1002901be16b87a4809b0b5c371401180221ce2025c3f110860b3c010c311110500460b080210022000400a852b02661c8c0258717009a252c368865f06762514124850106221e8c16a8886809b0044010872300961d1c206804c80c315dc14c8b1f076101361fd871702660c4436886d90eee197c0d08587099e1642025c73d0002005400880210e461d1c29583f1023a0fec016852b02661adc36c86750cfa0d0c02682cf0e060c44444402d8a560f94249826f0ab5008600880150002058401088c3002e00b4025892c805b0f9402c402180020054008816100a609dc2958133004200b43c2830100c2250c35b867d04ce156a030c94b0a5612040698847062210ba016c747005a1034188871e805b0fec10c8581062200b4030806f02661cba037c133015e1e2c14985870dd501862958301015e1e2c2c384bd00c21af41d1859080cf0b3c38940218002005400888c711a20084098837c80571d54437402180422324015804b8df200e2015c0211192014c3bc8133061602e441688c5005a12641ee808102e6019c10b817b02710086468852b0902034c41683110ea5004600080150a5604cc008892b118624d446a801705b2210c1f887810d962e6407e870b0315004600a800100560044010806f053a0ba4099804b11b2250c2ed878480970ba409983fb00961bb43bd404b809610343c7404b87f60ba409986b70cfa026c1ea82d900961dd204dc1330dda1e1a037c001002a14ac1f880eb00020054015802100220a741fd82e90a5604cc037809b11b501be1fd852b05d204cc037895301371b6436586b7068619b433e870280df0fec09986d90d961adc1a1866d0cfa0b64026c52b07e21c0c4244021802200ac00a8001009a11cc075829d0041014e11186490d4a0cbc0bd836d04461924197856f0a560f1c10285430ab500861fd81330042122404d85cb024100861fd813300a6214436c86cb03ae0d0c33680cd00420a22029c3fb0266014c41786d90d96075c1a1866d019a033c010877a80a70fec09986d90d96075c1a1866d019a008416c809a804301b4010814706ea2622026c21902660a942c080d1009a252c46c8943026e113c2ed404d853a012e1fd858101a214ac1f881330096238c3c7895301fa16f436c86cb0b460f4c1a1866d0bfe11b405f805280971604068852b07e204cc02583c10ef5012e1fd813303ae033416981330a560fc437686cd0eed00b639085810a561234016855b074a0e6c12283e7033e142a016c27904e6142c1f385e9079e0692008c02b002a0004025813b02ba004402680ea802312041f2852b024e111c25b802d0142053c008806e809b04c4174813307f60f9429581d506860134328415d8b021aaa008c011161504ee1f2852b070612442ab855b09260dac136850b026b130c1d0404b8002120400a802b0e42012c0988127824e03ae4a580eb11b1049e1fd809b024203f406780130475048630c878e81370fec099872f0ee9012e1f2852b044619242ad402b8002005429588d1117e00ac3e8830500960df446482d9105a0fc404d404b8002005401587d1118e0fec1f28481009604ec16c882d118e04cc18285b90d7a0fec29582d303aa0cec437834311960eb40ba8b0a80970c144638001026a05c2015c02b06fa232422a852b0b020fc4025809b8ef2055401cc133168500ae240872108a900560008015013600e44618017125604cc1888883052600ac3f386cb02d22e6449882ab020603f43c0402b8622220c00b857d0266088c01541038912152201cc73d00020054081872300722bf422381210b2a13bc08e84890a921bbc2ce86270e85048637787010dba1674067823504ad047617f82fd0f6500e600080150136040c391873d02420c4457e844702660fec01c840d0eee0a4c36581d7023a2e64066852705d60ad40f985770a39049633f86430555047614981330dda1dc40b4878a80730fec090831115fa111c099803908b60fec0eb80cd023900e601c871282430bfc377411d856a05dc590811989320f72081c01500021c8c39e857d0446103436e40dd85fa189205cc0b90476057432e811d038d02e6090812513a9026e04d8738816f005c2be81330a5e034c11184810f021b2c35b892d01fa2e642fe81270556033436688828137005425880150afa000405c80d101ba046404d894911b2211c3f5819502661ad436089470a4e02da04dc57d01a2026c47087f3109e065409986b50d0e0b5c0ad87ab0982255a080c3370741026e2be80d10e4a1bbc09985b90c961ad431583fb04ba1cd4073837507760f4c19189f9013604040818afd088e1b641a18349069e0ebc02d822d03ea07dc5b841198e7a15f4068843b0afa088c36e40dd81ba046439e41658346) (q (ReplayFast.packedGroup 6 0x14ac35d80bf015608140458b2f0d51032e000872300b60044035852b00a60fc424780ab092a032c3fa895d10a20a440b440cb8196048637980f1826616141d185508197166c46d40ab8a560e1435d82550311016e02d873880eb24d44968133125216842c28b45007213f40a880ab0f3d016e0008495024201d4065805b00221c8c2d081230e2e03c2091c52d04ee059c0918927128225741fc8a2509de1562091c52d0622048a0b3c13306021e3c3bf87830f160c441fc86a30b0a12f43bb865d052616d203ac0cb00b6046c0088723000214941888495017e123c2d0845902ce1c5c03a8123124e0a1c3fa878f00ba27d203ac4a700ea028c2ad41238746048a0b3c0590c6209fa065c001092a0004008805b026a123c39185a10196059c078c31102661b4433080f102e6098c0ba416782660bfc3fa87e50fe21fa4188834b097a0fe42c287c105260a12065c0010022016c09a8723091e168422c847d023604cc29687210b5626a414385f906961b8425e891b01960bf41fc858515c904d623e8525029615bc24b851b07ba11d4140815f0bc607140a2839d0ab5016e391800102ce048402d84950266062c2dc86790da2198432785a102e604d425e8179033205c40ea83c5031e15ac0b487e883330d2c0cc869c82f305e4469418f85a605d404c818f123e06661ea877e831f0d2c35184d309fa1e820c5c2fb06021dea02dc0010e46004409084950b4202fc02d847302ba05c609986d103aa19841fc86f30269016e24a8525026605c4174805b0da102fe04280830d51016e3308135017e016a09ac9271282278c4a940bf8cc2197c169833b02ea02fc09a817b924225344f1893a82eb220444489e3110905c639085810a4a125c237808b07ce12342ad850b033e13820b3c723000204840bd8171092a0ba42d0815d02cd05c60008495024216840b8817b0e460ba409986d10cc205cc0be8175052a05a42b58a0882fb1fd43f286a30fd105ee0008011024211f429687210b56125408d85a108b205744d4417582661b443658661173205d446988e302f31a8c46b417582e607e4569889111021a8c442417392462574351893c82e3000423e811b0022125424785a108b204e40ae89a90295059e15f816182661b440ea81050c9e0fe419a819510890576143834b03521b8209cc581029503c609987f10fd21f0425e83f905260792059c7710f66173c3f440af8266057449c863d0f0d025625d8589016500460088079800204844e1405b91a6236c2d8863b11ad008634e84db129d004639180010266004423d8021126a016c078848f092a254c2d0894116860fe42dc815103ae075433c834309420f4c58e895d00f21fd4188818f02d101e60668aff02ce185202dc95f126a04cc47182fb091e254c2dc86d10b4619e4330862d092a16844a08b4309420f540ac83c502a20f4c3c780cd0686105458e816700b625743fa81f900f101b6036809480431d140088723000213e40908139092a16840578157125216142c886bd0c82008426882930b020f243a887e7126207e417540af85fe0bf400b815d0622175c18082ff09f2164435e86c501f619f41a184a107a62c7405780dd07d60472057c581079202bc3f887e9097a1cc20aec7ed0792212209cc12109f20004008872302660a7424a813902ba065c494415d892a055e27c813303a62d140c685630b0e16140eb8885019a0ab406a884482730bec174830111aa236c46b852f0ef60fe42c2806d012a1642035c2e9079211ca008c01100d624cc48c8935024224b414e84f90622220c2c385910d8a19f426f406b823604841f6806b124e257c143895307b2118414e8ab680d704840088723000204cc09c8925088617b403586d1020a07543278661019a0cd4304818d0572213a035c06b0622161c44741398b3e049e022873680d7257c17f82fd00261fcc035884e824704cc3688b450c9e15842c382a91101011627c834b008a004a008c723000204cc0088933123224d446a84f905f6123c49683d9053a048c084c3210211004639181330242049417d8011124a257c22189510bda028413a81d50da203342b4864f05a6135c16c888f031a035431040118e460bec00081330da21984008892712a6278c24a8940802304cc368864f09f20b4c16c829d168a00442b086e109a5004627c81330da2193c0e98b45031a15842b182a903ae0044440412591a6238c0ee804f0142236a090c48f000103be29786d681a30d2c07d867909bd02fe2c082950dc902861a58605008b15842b1826b09a500561ec8ab680271b542d94011819a0352000c7390e46000400a801100260c4402286a10a561ae40508847110e0b343d140a193c21c4c05f83fb014204ec166884a817f1a8437140a1859a1dd2022c31106261cf42ca84ff0e820fec2ca84ef0afa1aac09984bb008a049405040b78a2628c40ff40a18a560fc436e40458a560fc418087170eee01dc149858b162601140ab818d0271004e0088001002a004c49588c311aa028429586b9125e005c09986a10f3e02dc0bf87e68143210c35082d70f3d004e00880150026026e39286a1009b0134380406f80de212201ec4bb0241004e04d80a1002215f400080150a561a8405f80d1024e004c46c878512861e8c0aa803d0fd6096c2d7403d8b2a13fc277829515fa) (ReplayFast.packedGroup 6 0x42be848300120aec39b81330d6e19942e6863b0e75013e18286ef000215f424180090186013c22387430b32123c27787370bd61cf2027c0c300020c5c2be848300120aec2478493008a01f404383f90cce018c0668145083603dc32e866d08d21cf2022c91b127a023449b40138e4a004c022804f12a60a7409980bf0f1d013e3a280450002013c14e81d3031a2c34220404f80260c1c36e401582b20c0c183852f01a61dd2009c0450026000400a868f00ea238c02781dd11b601b405d882e80db0004036858700f30c54438406d852e125446c83fb0b22282435e86710cf601b407d4075808a000400a868f00ea01e40004075808a0a740228001002a1a3c03a83f10ca501d6000807503a60b640c68b0d015501d6000830300ea02ae18a853c80eb1a3c1f8406d86861c0a00ac045024a01b414e8461002901b614e8001024e02f2022c49100270004099806d008a004c2d0807508f602ac471878f12a602fe18385da815f19e425140ab815e04cc078829702ba1b44055830711b602e446c40ab82660a5c0ae86d102b219c42c283f90f1a1e140908b3901ee031a03ac4590b4202fa009c04500da000409984810026250449f88d70f06246c071862f09f20c1c1a580ab040224ea009c06d09020004022813307f2004c062895f11c60a1c3c783070dd2177c3308959083a02ac309404580da1224241804480db01d42d0806d019602be4a0893f015e235a065c07500da1684000813307f2032c471878f060e075c066828901da2142065c00100da032c09980f10b020a5c0ae86d115fe0562090c13309f2164435e871b11be1ba43c5410f852e282a065c07500da11642d08001017f00540928013127e02be3c1830702ad01b603a85a100020114347806d128224fc46b815706060fc4422406d80ea0114000868f0b4201b4471807982460fc4428406d87f21a3c2c280790e0a13e40ab8591017e20bc46d806d015d02fe16c8a0f00da212203cc07911c202f618a80bc808b11642d08015017e049400080cb052e043c3a2858507f213e402285910e5a248a00ac3ed0236257c4938287002a254a087c001052e04cc0ae86d1060a01e449287f312a2028429980b080f316141fc84f90c22078a03ac00100ea01e40878121128224fc46b8783127a13e4183862710ba18ba090c3f9021e04cc0b380f111c625743c78851097a1ba4128812082cf0fe41c7849d0266160414b8aff02b21b442dc85a30c9618b40ae895f11c61e3c3fa825d082205440a98317004a075c22383e1096d0096066802513be0ada0aec3f9089628220acc6350ef60c343e9410f8a4e16ac2c0862f0b0203c408741238596048618a889081e3161422580f111c21dec417830b02ad03c609982d90c421dd41838b4480f301d403c80c501c7250449f88d70f06246c49e830706961782062c0010026123c06240138896032c14b8012818b04cc4a5895f11c6249c143895d0f1e0de418380c509b5004e1fc81330b0a282436880e30026013c183861a81c704cc46986e90efd02fe49f8045123501e62478079017e18ba03cc0750002160405585ab0a5203c4071893711ae246c1a5807881c70fe422580e281e302c44a588e3050e256431a871081c7038c493892511a618d40ab40e382660d2c0ea86350d3e01144714075800201d418b83e108ba0602004caff099a002203ac48f00ea24dc4a0893f11ae246c27c834b01c624f430680798b0201e42d540e386960fec157867680f3250449f84f9000202ac294893b00f21fa203ac075055e032e32683f902660d2c0ea80cb11c60c0c42840cb808a1c1205fc001017e14cc18a80cb08960892065c3f90c9a04cc1a581d5139a283c02288e0817f046c09980b10a0e05744d585ab0a521d6405786b7161e19940ca817c815f0c0c0d8407587f200042c085ab00ea14c4249831700fa021c3338063019a051415780f70836197433684691292252c022891c80eb0004294807501570a5c2c0849309861b941de84ed0a1a077c5864075823602c428380750896252c47182870fea256403cc3050e2101d60998075124e234c3f28585140901d61a5845d157501ae1ea877480b704cc22483f903ae03343d487a70ede12f42c480cf15ca16543c9828d09de0adc0c6862680a713d4512400180f20002025c6d1002f193c330817b03fe10f41e6401182661f9410587e880030044391800100b6014c00b804b091e125403a404b80a60004008805b0e46012c3c0801711aa123c49681550b3e00e2025c9350a560fc442182d900962352029c001092a0004008805b00a602ac23d852b00d6034c2478723026602bc4a0895312ba1e3c42883f9097a0a4406781590cba16d42c6824c815f02bc05f80dd01e102fe06e81330f0624f4422829101c502be0998939129e21241fc8585097a0a4430e86b30cca18ca029c001092a000402d847b002201ac29585ab026a014c069848f0e46168422c80af12ba21443fa81f9032a269410a899a815f047409986d10cbe0cec05f80f1127a21143f4869b049101ae00084950002004402d80cb0156123c391806b0a5611ec09985a1015e25041fc81d70c2a16aa057c52b026602bc36885b90cbe19e419d80bf01e2235c1ea8782817f24e44a787ed129a16140b782490a021e92057c52b04320f2409080ae8157)))) (q (q (ReplayFast.packedGroup 6 0x12bc00d802680230384243857f05720ad43648177028d0026070848708620f8c1aa82a10569000e185830d0f650006000830f0e7200442e68011000600240008013105e1a843cc8315059a21c2009c0110026000c004800102660a5c3508799002e14ac45c86b908f6237446c84f507f6005401288df004205fc3e940258c4e26540eb4021917211ec29586a1062e008402240158006005c0048011000222e423d88d900261a843cc80150ef60c5c46d813302b202e446b802189320084043401780020024009800300221a843cc80150266234c1a5801702b21f4c2f386d1020a06443278334802f000c46980010012004c00886a10f32005429680490d72235c02f88dd07f2014c46f40158afa16b400b88d30696236404680e511be198c24680150d0e13bc17087d2802326f4001801303ba238c00480010b020044469852b0b5a16ac23d88d9004a1e6416a8078804b0fec09983ef02b2043a008c8db026602841a584ef0492149429688df003e056425e86d10c9e013a001c06d0b9a0044001806d0026016c24a80010afa16b401281330da21984031806b00721b72035c8470eea02ec11d405b80da15f40008009002600442d68003062e1a84035847b07fa125c23d80250a5604cc36885a30cc218b403780b302c20d0c35c808707d22c741db832900b501ae350857d0b5a009429581330da216e432786610cf2018c03580390ede1ae40c9878909ea056a031c8491286187411d4045862e017c02540118026000c036800900220114055857d00c5011624c8001062e15f40998495008a01d4292848d09de035c04380bd0da22d0c59982f305ee193c330815107a608342ad828b0146146c0a084b9019a134c11d80a6808b0c0c507801501150046009800300da002409986a100220094368864f0cc2011405f8b2d02f502fe27a872b02b6064c37040458ede10f42638792802301b42be80130012000400880178aca149427b40118012004c03680030d4200040998045003e283c292848d017a1b4435c84ef002e0042022c13300be01141fc808b0606179c063408b81962102010c3e90a5617d2001c013001201b401080028097012c24d405b80b61e82025c0830506196a010c6a10afa00042d688b908f60c5429586b901d60c1c0008297026616e436886790c9e19841ea87a5129a250c27a82df02b5000e009800900da00042be804b000601240ac8063092a0082027c10501f2135a010c1330b7219e401083d5009d018e24a848b0295012605f83248007126435084950006007c0d380d680070c5c043852d0006022c03186b9048a063439b834b009212ec26b86890cca039439e404f809e247a025c01300da002400081330096030c368864f0cc21654586841f09de13fc0c6834b02b62482061c6a102b20c1c296805f0f061dfc3b786b90f160fe402987888097046c00086a1062a116c2cc859309de030c37783050266012a061c3170d42164c0df859909de14b40018565008a0fe406187370b3213bc1a58a25009229fc0d687a881872204512888c807305541818038817b1a7405e40bf892a122a02fc05f041215dc1a2862305f101b63af80008027004c392402f8e260b2c380401380020024017801280932514046895480431dfc0108784805f1a8418a871305a21b8a009c0130e49005610480d6802726f4004800100260a5c09987470dba0c1c368815d09221cea009c581090610d409c8131005d002639c87250012000438082cb062a1c4a004c7450092005400980010266002418385b90c9601b439f86ef02aa1042036c1330dd2198414b843707921b8c39e83fb027e1b9a004c0090db901260048015002600040998b37019a2bf42ca8b0d088e13bc0c6806d060e1ba402481d680db16542778afd088e1dfc0688786802b1d1400480130afa0054036848115fe04cc01286d10c9e1c0437782d7032a1b8c29c84c10e8101b601281330d6e1b44332864f057601b439b834b017e15a41fc870909ad02fe20e86dd0177033c380406d800201b439b834b02261d0a036c1330e6e1d8c062402586060c1c3ba4015802600242be800100da0e3c2408aff002a124409985a30c5a16e43258297093a1b74377873b04ba039c20883f907a605440a984b7004a174a036c737002600241a5800102661b743748661083d0086046878a80131d14009857d000200242d681330176008450786d10c9e01b438084b106960f7c377406d90820b2c06140218176004c2be8001001216b401084950e6e000405f80c500d9032e423808d0e1903162998740817f0d2c09985df06061c02010c0bb002615f400080090b5a04cc05f80211236210449183f9060612f4368825101870c5444040218b2a13bc57e844701a200841818848817f02ec009857d000200242d68529077e0c5406185330a12166422380c5017e2104063c2d70f39031627d86be818704cc2ca84ef0a062bf422380bf12362104440892107f2105a05fc34b01a202f64a1884906061b6205dc0130afa000400485ad052e02ec00f82c1092a083405e8afd088e1cdc1a58133017e0c1407386d907b2250a05fc7ed0f6e034205ecb0d036603b205dc57d0b5a000c16080ab892a01d639b806d8e86023439e404f929e02344a1400387ea0a5c2be85290412031c085800b00061482004c013009e) (q (ReplayFast.packedGroup 6 0x9c40cf82b30abe0c9c14680cd02a20bac09681f3047900ee16a86e2806f0054180802f80460096187872280471c940118afd0ebe1c940118afd001200443a289bd0e8e1ccc16e86e30e461b7404c86ef00521cfc0aa802480531c8c0998491091e009e39d840f0e79008e392844700120004099802308ae1b74183802680471d7c39280010046115c22380090dba00440144023804600240088447002a1c94014c133004f176c39f4023801200442238745004613e43a340238922008c3a3402584ba16ba011c133032e1cea00ac0090db9004631f818b117d002e334824080130054187801115fa000400484870016005400880e1004603bc37781030b2a0c9c27782590e461d0c2ce81648047002400a8001090e002c2bf84290b56057c2228afb075e0f3c1ee400980160004243857f0b56002401284148013000400a801100160024243845301de040c01183f70622165427781330e021cec389874302da1bba011c0150622000400a8011090e057c005857f0b5617941d581470012040c1ee8497006e05dc2bd8b250982007600e86e280130d7c004400b8022002c57e401d8e020b34389400b800200540088023003a037c06c84870b2e15fc2d584570846009c0a28313022a188c24b809d0a62083c0058522804f0004011801d01be0054243857f02d616aa00ec01502c60044000802302a2038457e84470039008e00a8001090e00642028409004604540a140238002005400880190042108422b844702a21c9c00ec1330e461d1439f87010e6e0bf410e4019890e15fc2d585e50032052401d816a8033179400684870afe057c00c8147022a125c1ee401982be16ac01d876906b60ccc18882b90545004600a8001090e15fc2d580110a4e00a406c802300321014212804f071a2bec1d74019804600042438015003a0514008802901b20ed4000857f002a004401480df01c2121c57f8043004600740a280d9004e16ac08b845f05c61a641a9839f003206140c38115092e0dac1ee8089005e0844276402f8162141c5628a8d1596280c53981ab1549007600a815f023200042bf8015002200a406f80e1090e2bfc0218b89003a008c06c80270b56149c22f82e30d320d4c1cf84770936021400c8213030a02b40f5837f0a1a070c3c8402380020054008802901b2009c06f84870afe16ac57f8b4d00ca0eac5d6802f0aea100c2118ad705c6005418e8117062203d41ee83d100a602c42838a5f15762774517814d0046024a017c4870afe16ac1d5806502321a62013c48702c6009c0a2848f0229009e03280268053121c2bf85ab005201042f2802f075600fc0a44041890e15fc2d58029080a102401b83ab08021c5201bc115028d00be24386928053121c0b18399004b050c1d583b90861004600a8001090e15fc2d5802f002214c401280d9005200dc24a8115028a00fe0af8118806f037c243857f0b5600dc0b54029800200bc00884870afe16ac298802507da045c209845f05c600fc202840706c2109402080450162141c1b78ac715822aec5628a0307220cac0488028808b01fc31c822e8083000406f899d00e500fe01780010022121c2bf85ab0a62009422f80e1007e0c4400a40258042117c243857f0b56100c2f285d5076a279a010c48701fe10b42198409080e04540124011804212540008021080a0044017804500290086000802101be036401783ed002a121c02485750806108c21282e300822b5c027811702be2e241ee83d1008e014e27684e9036a1432023c0b10a0e011a020c041000101260008011005e00540248044809f04540a2404981920052022c45f062200fa020c015090e15fc2d5803700810086000802f004200c601880fe808308e41934021805e000424380410862008438a40418002121c0208147001a0452020c011002a00042bf806906b60c442e04011800200bc00880398a9e00c624a845e80230044000402f802a00040178030802f0e642f281c9091e02040418016806300e4243857f0b5614c40b1803101b2037c2478041022a108c0a28107096d01060058313041e15ec0208311054501060058493035d00e607080318626124c2478016805f000400a84870afe16ac017848f0c2d00be11c85dc804f124c1ee40158e4a005418a802f002a26d400040218806117a00ac7250e8a000400a802700721c8c0208291004211cc09982d70b2a165c371873f0e761bbc27784c1008a09740ca81650e821cdc04a874307ee0ffc04b80310e79011609983d901ce1bba020c0270e0100c601883850a4e0434005851a804300e40138473002a00042bf813304462bf42ca873f0e6e111c2778020807f121c2bf842d0856037c2e0835a807300542658000804f005400084870afe03842d5802713260ee42168431088e0d0c004803f096200e201fc0e1090e10b422381330e7e1cdc16187448073006c11185290e460bec47088d311b6237c26f812f0671009e070848708ae121403d8715080e01041ad83ab0772051a012c03f06b500564de800101c2005424382b50af210b44c9868308bd00861ec81090439006e17488bf060a1f4200ac0151379005e243857f0b56005c03e83310285005e243842d086212bc0138143075600ec2e28114802b0004009c0e1091e1b34243857f0b56038418d808100220d7c243842d0862) (ReplayFast.packedGroup 5 0x1c000801b0b8e002a006c2cf0f65002e005813310de221c3bb881b0f8204d42028479052214fc446400b815200143c24007801e0c443918133000e002c08e800d01fa00cc3894017859e212a006c00100121c8c0058007023a171c2bf81330eee1f04243814b013e1b2c44688810d2208da005c00700121c8c00080050e3e03f42e380dd0266206c0f386ca800f0024391846300260004006800b0dde1c4c149803f0b0e1c5c0998525000e029400b82e30df61d0200bc57f08060d9c06b400b801e00243918463000215fc099852d04ee1c84003801b002e1cbc02c831307ee0a7c005401784ee14b400b82c900b1006e0098020802f1d5c052850a802b1494261810107cd004e3918013000215fc004800f08fe1244355814b002a123c39e40158afe0ff418885d70e2e005c00d80150f06246c49e80fd046e007c1bc83f702550056149813307fe008c07e8743097a07e400a402382661dfc3c58379097a07e42e8401b80762214440888d01fa0ffc00f401782661dc43f487e50fe21f0407e83ff15b212f40d08670802700042bf8009001e11fc1fe8491005a123c009814b062200ac0338133108a1ecc42088470e1a206c1ff8237097a068434a401388fe1c842bf86ab091e058c070801703b6050a007c7470e4a1d7c4de801b0026000400481330e4a1c8c39f8155001e1bbc3998295004611e415a86f10e79008e00881330b4617fc392857f016a1cfc0aa87230e6e0174028812d01fa0334018873c801f1c94099852d103a1cf403880cd05a61b34007401b80260082008c01b000a0042010c0090002003436e401380260024000847f0e42006c01440138002004c36e401f844208da00ac5bf0ad900362bf848701c204e439085ab003e14ac010803908be100c218800d022a279a007c73310e100263a280370002008c01280090afe04cc01380150e020c2c14786cb0cda0c3c2cb87230e76144c39e840508f20b3437184c10e8212ec2ef865906861bbc21880ef0d9e102c00780c113b60442013c037000200942bf813315fa111c00a802f06020a4c01384790e960b0c39b83730ea21bbc01fc1690e85009e18085970266009a01bc037004500ee1888776804b1d1401180250e8e171c01bc3110e2500963a38023004a008c099803700020c4401d84f90b4617fc3658b99002a00fc02087130b0e0a4c1558b450dde0bac0b480f701fa111c0f987430e7a130c2918055025101060118015006e04cc3658b990b4617fc00086b5062200ec01f84f90d0e1c4c2c38293168a1bbc3a082c7088e04f42ef853907ee1d0c1a1818d08560acc2d4857706a100ee01d8712807f))) (q (ReplayFast.packedGroup 4 0x4a002c0010012000c007801300161014002857f0d5e00342bf8afd052a165422980d509fe036c07981ba8017000c00080090026002c0078005001a004457e85730b2a111c22984ff002e005445f88d711b223743cc87d3016e1dea00ac7230036005400f815507e602ba00fc7710f1606e43c4401b82661e943228b42802f149418c804a802b1fb44a681b9129d004e00786e70dc5003e00486a10005001600080090006001423c872101350016002809a801b01343924005800a14b40088721001a003c366842715f9003e35080110d72053c350800f0036165c07e8013002e005200dc13711b9005e168813b07fe235a00ac133081e2212009c1330f2a1e843d383ff0079003e075877a801b1a8445f88c70f2e1ae44658729097613d432784d5031a0b44047886e801700042658002800f12ec2c583ff06ad000e3a3800f061e003c18880070026002400081330016006c00f800300561b2c35a86d1173218ac31b8021052600341678847080a11e400a870d097a07e407482f106ea1bda00ac133059e161c24a8015089a1bec00b40218266221c40d87c1080a11e4148811f0cb20b6c44684bb0f2a1494387888a803f004c003800b022e0024000809f0e7a101423c849508be03fc09480db0221006e004800101521cf2005c009001e) (q (ReplayFast.packedGroup 3 0x440078009000a002c00186a1000215fc57e86b10306004c5a98007092e1abc137827f00ae1b7c377821b0dc606440e781d914c1001e00780090006000400286b115fa004c00584570b2a13fc2cb86dd002a034c21382b5051a003400b87410e7a001c39d40178266230446288cd118e0de42c684bd07fe00d2006c00d0f8100562ca8553064e2c4c24d40138afe01840a584270569003e000800900060014005800e80231a8400e400f8a5a1764358857f07fa01dc58984b500b1002e002830f00120004002800313c21a84005801c801b21bc4438885110222341238236801703843938afd08420062002c005062a) (ReplayFast.packedGroup 0 0x50622001418780090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22511 : (runProg 6 (evenMask 217) (s22511,get4 s22511 0) p22511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h100 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u67 := (R (R (R (R Z4002 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u69 := (R (R (R (R Z4004 u12 12) u36 36) u76 76) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s22511 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5275,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u5 5),Z7029,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u57 Z2100 57),Z3469⟩,⟨⟨(R u71 Z321 71),(R (R Z5443 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,Z7610,Z1228,Z1228⟩,(R u126 Z2388 126),Z3775⟩,⟨⟨Z615,Z5621,Z615,Z615⟩,(R u62 Z1510 62),Z2699,(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z849 65),Z5821,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1902,(R u126 (R u121 Z2998 121) 126),(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,Z7209,Z1081,Z1081⟩,Z2164,Z3519⟩,⟨⟨(R u71 Z362 71),Z5466,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z7677 u119 119),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3824⟩,⟨⟨Z658,(R (R Z5658 u36 36) u100 100),Z658,Z658⟩,(R u28 Z1623 28),(R Z2770 u125 125),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z904,Z6470,Z904,Z904⟩,Z1960,(R u62 Z3183 62),(R (R Z5129 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5352 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),Z7383,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u111 Z2228 111),Z3591⟩,⟨⟨(R u65 Z421 65),(R (R Z5521 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1349 28),Z7828,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2521 57),Z3861⟩,⟨⟨(R Z699 u94 94),(R (R Z5678 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1706,(R Z2851 u63 63),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z969 u67 67),Z6795,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u7 Z1990 7),Z3351,(R (R Z5210 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5388,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1202,Z7490,Z1202,Z1202⟩,(R (R Z2294 u76 76) u100 100),Z3710⟩,⟨⟨Z485,(R (R Z5595 u36 36) u100 100),Z485,Z485⟩,(R u28 (R Z1419 u12 12) 28),Z2623,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z799,Z5708,Z799,Z799⟩,Z1777,(R u57 Z2939 57),(R (R Z4879 u12 12) u76 76)⟩,⟨⟨Z1003,Z6911,Z1003,Z1003⟩,Z2058,Z3388,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5282,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,Z7076,Z1058,Z1058⟩,(R u121 Z2119 121),Z3473⟩,⟨⟨Z334,(R (R Z5447 u36 36) u100 100),Z334,Z334⟩,⟨Z1232,(R Z7622 u119 119),Z1232,Z1232⟩,(R u126 Z2394 126),Z3782⟩,⟨⟨(R Z624 u5 5),Z5629,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u62 Z1518 62),(R (R Z2715 u100 100) u114 114),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6006,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1920 u69 69),(R u57 Z3032 57),(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1090,Z7278,Z1090,Z1090⟩,Z2177,Z3527⟩,⟨⟨(R u71 Z366 71),Z5479,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1291 28),Z7712,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u111 Z2481 111),Z3829⟩,⟨⟨(R Z676 u46 46),(R (R Z5663 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,Z1659,(R u126 Z2807 126),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),Z6614,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1968,(R u126 Z3207 126),(R (R Z5134 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5356 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u7 Z1135 7),Z7390,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2243,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5525 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z7848 u119 119),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u121 Z2550 121),Z3868⟩,⟨⟨(R Z704 u94 94),(R (R Z5684 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u50 Z1720 50),(R (R Z2899 u54 54) u64 64),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨Z973,Z6816,Z973,Z973⟩,(R u71 Z2010 71),Z3357,Z5215⟩⟩,⟨⟨⟨Z290,Z5401,Z290,Z290⟩,⟨Z1210,Z7516,Z1210,Z1210⟩,(R (R Z2318 u46 46) u47 47),Z3716⟩,⟨⟨Z491,Z5600,Z491,Z491⟩,Z1464,(R (R Z2660 u119 119) u123 123),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5736,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1805,(R u57 Z2945 57),(R (R Z4898 u12 12) u76 76)⟩,⟨⟨Z1015,Z6955,Z1015,Z1015⟩,Z2072,Z3417,(R (R Z5249 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u69 69),Z7122,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2131,Z3495⟩,⟨⟨(R u7 Z338 7),(R (R Z5452 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z7637,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u127 (R u111 Z2433 111) 127),Z3801⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5636,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u127 (R u95 Z1586 95) 127),Z2735,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u50 Z877 50),Z6270,(R u50 Z877 50),(R u50 Z877 50)⟩,Z1925,(R (R Z3092 u58 58) u64 64),(R (R Z5061 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u54 54),Z7301,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2187,Z3546⟩,⟨⟨(R u71 Z370 71),Z5486,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,(R Z7722 u119 119),Z1322,Z1322⟩,(R u111 Z2489 111),Z3837⟩,⟨⟨Z682,(R (R Z5668 u36 36) u100 100),Z682,Z682⟩,(R u65 Z1692 65),(R Z2821 u114 114),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R Z940 u3 3),Z6719,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1973,Z3319,Z5195⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z5361 u36 36) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z7438,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2269,Z3641⟩,⟨⟨(R Z461 u12 12),(R (R Z5530 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u28 Z1399 28),(R u50 Z2576 50),Z3876⟩,⟨⟨Z758,(R (R Z5690 u36 36) u100 100),Z758,Z758⟩,(R Z1734 u36 36),Z2916,(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),Z6837,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u111 (R u71 Z2021 71) 111),Z3375,(R (R Z5223 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5431 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1219,(R Z7556 u119 119),Z1219,Z1219⟩,(R u111 Z2332 111),Z3737⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5608,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,Z1472,(R u50 Z2667 50),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z811,Z5764,Z811,Z811⟩,(R (R Z1816 u67 67) u100 100),(R u121 Z2952 121),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R Z1022 u92 92),Z6986,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z2079 u100 100),Z3427,(R (R Z5254 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5314,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R Z7162 u119 119),Z1076,Z1076⟩,(R (R Z2157 u46 46) u58 58),Z3503⟩,⟨⟨(R u7 Z342 7),Z5460,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z7667,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u127 (R u111 Z2444 111) 127),Z3808⟩,⟨⟨Z653,(R (R Z5653 u36 36) u100 100),Z653,Z653⟩,(R u127 (R u95 Z1597 95) 127),Z2755,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z885,Z6378,Z885,Z885⟩,(R (R Z1949 u46 46) u54 54),(R (R Z3123 u92 92) u128 128),(R (R Z5115 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5345,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z7347,Z1118,Z1118⟩,(R u111 Z2216 111),Z3570⟩,⟨⟨(R u1 Z392 1),Z5503,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7810,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2507,Z3854⟩,⟨⟨Z689,(R (R Z5673 u36 36) u100 100),Z689,Z689⟩,(R u65 Z1700 65),Z2831,(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z964 u67 67),Z6758,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1977,Z3331,Z5200⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5375,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1182,Z7477,Z1182,Z1182⟩,(R Z2289 u100 100),Z3677⟩,⟨⟨Z473,(R (R Z5590 u36 36) u100 100),Z473,Z473⟩,(R u28 Z1407 28),(R (R (R u50 Z2586 50) u54 54) u58 58),Z3881⟩,⟨⟨(R Z780 u12 12),(R (R Z5700 u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1760 u100 100),(R (R Z2926 u119 119) u128 128),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z6872,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2044,Z3382,Z5239⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5435,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,Z7582,Z1224,Z1224⟩,(R u126 Z2380 126),Z3759⟩,⟨⟨Z602,Z5614,Z602,Z602⟩,(R (R Z1498 u94 94) u125 125),(R u50 Z2677 50),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z5792,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1879,(R u121 Z2963 121),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨Z1032,Z7022,Z1032,Z1032⟩,(R u57 Z2086 57),Z3445,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5277,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u5 5),Z7032,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u121 Z2112 121),Z3470⟩,⟨⟨(R u71 Z322 71),(R (R Z5444 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1229,Z7612,Z1229,Z1229⟩,(R u126 Z2390 126),Z3776⟩,⟨⟨Z618,Z5623,Z618,Z618⟩,(R u62 Z1513 62),Z2701,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5833,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1903,(R u57 Z3020 57),(R (R Z4993 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z7221,Z1082,Z1082⟩,Z2166,Z3521⟩,⟨⟨(R u71 Z363 71),Z5468,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z7680,Z1282,Z1282⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3825⟩,⟨⟨Z663,(R (R Z5659 u36 36) u100 100),Z663,Z663⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2771 u119 119) u125 125),(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z907,Z6471,Z907,Z907⟩,Z1963,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R Z5130 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5353 u36 36) u100 100),Z141,Z141⟩,⟨(R Z1127 u94 94),Z7384,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u111 Z2233 111),Z3593⟩,⟨⟨(R u65 Z422 65),(R (R Z5522 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1350 28),Z7835,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u121 Z2544 121),Z3862⟩,⟨⟨(R Z701 u94 94),(R (R Z5680 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1712,Z2878,(R (R (R (R Z4845 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z970,Z6800,Z970,Z970⟩,(R u7 Z1993 7),Z3352,Z5211⟩⟩,⟨⟨⟨Z287,Z5390,Z287,Z287⟩,⟨Z1203,Z7495,Z1203,Z1203⟩,Z2295,Z3712⟩,⟨⟨(R Z487 u76 76),(R (R Z5596 u36 36) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1447,Z2630,(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z800,Z5715,Z800,Z800⟩,Z1782,(R u57 Z2940 57),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z1008,Z6926,Z1008,Z1008⟩,Z2059,Z3412,Z5245⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5283,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1060,Z7089,Z1060,Z1060⟩,(R u121 Z2123 121),Z3488⟩,⟨⟨(R u7 Z335 7),(R (R Z5449 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1233,Z7625,Z1233,Z1233⟩,Z2396,Z3783⟩,⟨⟨Z631,Z5630,Z631,Z631⟩,(R u62 Z1519 62),(R (R Z2716 u100 100) u114 114),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z859,Z6079,Z859,Z859⟩,(R Z1921 u69 69),(R u57 Z3033 57),(R (R Z4998 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5325,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u54 54),Z7279,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2183,Z3531⟩,⟨⟨(R u71 Z367 71),Z5481,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1300 28),Z7718,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u111 Z2482 111),Z3830⟩,⟨⟨(R Z677 u46 46),(R (R Z5664 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u1 Z1663 1),(R u126 Z2812 126),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R Z915 u114 114),Z6622,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1969,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5135 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z5358 u36 36) u100 100),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R u7 Z1141 7),Z7405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2245,Z3615⟩,⟨⟨(R u65 Z431 65),(R (R Z5527 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1395 28),(R Z7851 u119 119),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u121 Z2551 121),Z3873⟩,⟨⟨(R u7 Z707 7),(R (R Z5685 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u50 Z1729 50),(R (R Z2900 u54 54) u64 64),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),Z6818,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u111 (R u71 Z2012 71) 111),Z3359,Z5218⟩⟩,⟨⟨⟨Z291,Z5413,Z291,Z291⟩,⟨Z1212,Z7518,Z1212,Z1212⟩,(R (R Z2319 u46 46) u47 47),Z3719⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5601,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R Z1469 u31 31),(R (R Z2661 u119 119) u123 123),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5748,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,(R (R Z1813 u67 67) u100 100),(R u57 Z2947 57),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),Z6965,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2076,Z3418,(R (R Z5250 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1073 u69 69),Z7146,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2136,Z3498⟩,⟨⟨(R u7 Z339 7),Z5454,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z7639,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u127 (R u111 Z2435 111) 127),Z3803⟩,⟨⟨(R Z650 u69 69),Z5644,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u127 (R u95 Z1588 95) 127),(R Z2740 u54 54),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R u50 Z879 50),Z6271,(R u50 Z879 50),(R u50 Z879 50)⟩,Z1931,(R (R Z3118 u123 123) u128 128),(R (R Z5076 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z7314,Z1108,Z1108⟩,Z2188,Z3547⟩,⟨⟨Z386,Z5490,Z386,Z386⟩,⟨(R (R Z1336 u92 92) u94 94),Z7801,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2493,Z3839⟩,⟨⟨Z683,(R (R Z5669 u36 36) u100 100),Z683,Z683⟩,(R u65 Z1694 65),Z2826,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R Z942 u3 3),Z6720,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1974,Z3321,(R (R Z5196 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5365,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u71 Z1167 71),Z7462,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2271,Z3642⟩,⟨⟨(R Z462 u12 12),(R (R Z5587 u36 36) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u28 Z1401 28),(R (R (R u50 Z2581 50) u54 54) u58 58),Z3877⟩,⟨⟨Z761,(R (R Z5691 u36 36) u100 100),Z761,Z761⟩,Z1743,Z2917,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),Z6857,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2030,Z3376,(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5432,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1221,Z7562,Z1221,Z1221⟩,(R u111 Z2334 111),Z3738⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5609,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,(R u95 Z1484 95),(R u50 Z2668 50),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5766,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1817 u67 67),(R u121 Z2953 121),Z4934⟩,⟨⟨Z1023,Z6988,Z1023,Z1023⟩,(R Z2081 u100 100),Z3428,(R (R Z5255 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5315 u36 36) u100 100),Z35,Z35⟩,⟨Z1077,Z7165,Z1077,Z1077⟩,(R (R Z2159 u46 46) u58 58),Z3505⟩,⟨⟨(R u7 Z343 7),Z5462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z7673,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u111 (R Z2449 u79 79) 111),Z3809⟩,⟨⟨Z654,(R (R Z5654 u36 36) u100 100),Z654,Z654⟩,(R u95 (R Z1600 u79 79) 95),(R (R Z2766 u119 119) u125 125),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z892,Z6386,Z892,Z892⟩,Z1952,(R u62 (R u57 Z3129 57) 62),Z5119⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z7371,Z1121,Z1121⟩,(R u111 Z2222 111),Z3583⟩,⟨⟨(R u1 Z398 1),Z5504,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z7813,Z1341,Z1341⟩,(R u57 (R u50 Z2509 50) 57),Z3858⟩,⟨⟨Z691,(R (R Z5675 u36 36) u100 100),Z691,Z691⟩,(R u65 Z1701 65),(R Z2847 u63 63),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z966 u67 67),Z6773,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u7 Z1981 7),Z3335,Z5201⟩⟩,⟨⟨⟨Z247,Z5380,Z247,Z247⟩,⟨Z1193,(R Z7478 u119 119),Z1193,Z1193⟩,(R (R Z2290 u76 76) u100 100),Z3696⟩,⟨⟨Z476,(R (R Z5591 u36 36) u100 100),Z476,Z476⟩,(R u28 Z1409 28),Z2613,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R (R Z5702 u36 36) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1761 u100 100) u114 114),(R (R Z2928 u119 119) u128 128),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),(R Z6873 u119 119),(R u28 Z988 28),(R u28 Z988 28)⟩,Z2046,Z3384,Z5240⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5439,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1225,Z7586,Z1225,Z1225⟩,(R u126 Z2382 126),Z3760⟩,⟨⟨Z605,Z5615,Z605,Z605⟩,(R u62 Z1504 62),(R u50 Z2679 50),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z5794,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1885,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨Z1038,Z7023,Z1038,Z1038⟩,(R u57 Z2089 57),Z3446,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1053,Z7047,Z1053,Z1053⟩,(R u121 Z2115 121),Z3471⟩,⟨⟨(R u71 Z332 71),(R (R Z5445 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1230,Z7618,Z1230,Z1230⟩,(R u126 Z2391 126),Z3778⟩,⟨⟨(R Z620 u5 5),Z5625,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u62 Z1515 62),Z2710,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5848,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1905,(R u57 Z3021 57),(R (R Z4994 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1087,Z7232,Z1087,Z1087⟩,Z2171,Z3522⟩,⟨⟨(R u71 Z364 71),Z5469,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,Z7683,Z1288,Z1288⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3827⟩,⟨⟨Z664,(R (R Z5660 u36 36) u100 100),Z664,Z664⟩,(R u95 Z1640 95),(R u126 Z2800 126),(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z911,Z6478,Z911,Z911⟩,Z1965,(R u126 Z3204 126),(R (R Z5131 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z5354 u36 36) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1128 u94 94),Z7386,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2239 u123 123),Z3595⟩,⟨⟨(R u65 Z424 65),(R (R Z5523 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1378 95),Z7838,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R u121 Z2547 121),Z3863⟩,⟨⟨(R Z702 u94 94),(R (R Z5682 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1717,Z2884,(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z971,Z6807,Z971,Z971⟩,(R u7 Z1996 7),Z3353,Z5212⟩⟩,⟨⟨⟨Z288,Z5393,Z288,Z288⟩,⟨Z1205,Z7506,Z1205,Z1205⟩,Z2313,Z3713⟩,⟨⟨(R Z488 u76 76),Z5598,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1453,Z2632,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z804,Z5717,Z804,Z804⟩,(R (R Z1787 u3 3) u36 36),(R u57 Z2942 57),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨Z1009,Z6940,Z1009,Z1009⟩,Z2070,Z3413,(R (R Z5247 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z7101,Z1067,Z1067⟩,(R u121 Z2126 121),Z3489⟩,⟨⟨(R u7 Z336 7),(R (R Z5450 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z7628,Z1235,Z1235⟩,(R u111 Z2429 111),Z3784⟩,⟨⟨Z632,Z5634,Z632,Z632⟩,(R u62 Z1520 62),(R (R Z2718 u100 100) u114 114),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z864,Z6146,Z864,Z864⟩,(R Z1923 u69 69),(R u57 Z3034 57),(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5328 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1100 u54 54),Z7285,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2185,Z3534⟩,⟨⟨(R u71 Z368 71),Z5484,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1302 28),Z7719,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u111 Z2485 111),Z3833⟩,⟨⟨(R Z678 u46 46),(R (R Z5665 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u1 Z1672 1),(R u126 Z2813 126),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z926,Z6654,Z926,Z926⟩,Z1971,Z3317,(R (R Z5136 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R (R Z5359 u36 36) u100 100),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R u7 Z1145 7),Z7417,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2248,Z3619⟩,⟨⟨Z440,(R (R Z5528 u36 36) u100 100),Z440,Z440⟩,(R u28 Z1396 28),(R Z2556 u114 114),Z3874⟩,⟨⟨(R u7 Z710 7),(R (R Z5688 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u50 Z1731 50),(R (R Z2902 u54 54) u64 64),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z976,Z6823,Z976,Z976⟩,(R u71 Z2016 71),Z3372,Z5219⟩⟩,⟨⟨⟨Z293,Z5415,Z293,Z293⟩,⟨Z1215,Z7552,Z1215,Z1215⟩,(R Z2320 u46 46),Z3733⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5603,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,(R Z1470 u31 31),(R (R Z2665 u119 119) u123 123),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z808 u79 79),Z5757,(R Z808 u79 79),(R Z808 u79 79)⟩,(R (R Z1814 u67 67) u100 100),(R (R u57 Z2948 57) u58 58),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R Z1018 u92 92),Z6976,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2077 u100 100),Z3422,(R (R Z5251 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5303,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),Z7152,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2145,Z3500⟩,⟨⟨(R u7 Z340 7),Z5456,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z7661,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u127 (R u111 Z2439 111) 127),Z3805⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5647,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u127 (R u95 Z1592 95) 127),(R Z2741 u54 54),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u50 Z882 50),Z6326,(R u50 Z882 50),(R u50 Z882 50)⟩,Z1937,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z5090 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5343,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z7326,Z1114,Z1114⟩,Z2189,Z3550⟩,⟨⟨Z387,Z5491,Z387,Z387⟩,⟨(R (R Z1337 u92 92) u94 94),Z7806,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2495,Z3840⟩,⟨⟨Z685,(R (R Z5670 u36 36) u100 100),Z685,Z685⟩,(R u65 Z1695 65),Z2828,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z947,Z6725,Z947,Z947⟩,Z1975,Z3325,Z5197⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),Z5371,(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z7468,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2274,Z3649⟩,⟨⟨(R Z464 u12 12),(R (R Z5588 u36 36) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,(R u28 Z1403 28),(R (R (R u50 Z2582 50) u54 54) u58 58),Z3878⟩,⟨⟨Z774,(R (R Z5698 u36 36) u100 100),Z774,Z774⟩,Z1756,Z2923,(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z6863,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2032,Z3378,Z5236⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5433,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1222,Z7570,Z1222,Z1222⟩,(R u111 Z2336 111),Z3739⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5610,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,(R u95 Z1485 95),(R u50 Z2670 50),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5772,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1871,(R u121 Z2961 121),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨Z1025,Z7012,Z1025,Z1025⟩,(R Z2082 u100 100),Z3441,(R (R Z5256 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5316,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,Z7182,Z1078,Z1078⟩,(R (R Z2161 u46 46) u58 58),Z3506⟩,⟨⟨(R u7 Z344 7),Z5464,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z7674,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2454,Z3821⟩,⟨⟨Z655,(R (R Z5655 u36 36) u100 100),Z655,Z655⟩,Z1606,(R (R Z2767 u119 119) u125 125),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z895,Z6426,Z895,Z895⟩,Z1954,(R u62 (R u57 Z3130 57) 62),(R (R Z5127 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5349,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),Z7375,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2224,Z3585⟩,⟨⟨(R u65 Z415 65),Z5506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),(R Z7817 u119 119),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u57 (R u50 Z2512 50) 57),Z3859⟩,⟨⟨Z693,(R (R Z5676 u36 36) u100 100),Z693,Z693⟩,(R u65 Z1703 65),Z2848,(R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z967 u67 67),Z6787,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u7 Z1984 7),Z3337,Z5206⟩⟩,⟨⟨⟨Z267,Z5382,Z267,Z267⟩,⟨Z1197,Z7481,Z1197,Z1197⟩,(R (R Z2292 u76 76) u100 100),Z3707⟩,⟨⟨Z483,(R (R Z5593 u36 36) u100 100),Z483,Z483⟩,(R u28 Z1412 28),Z2618,(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z784 u12 12),(R (R Z5703 u36 36) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,(R (R Z1762 u100 100) u114 114),(R (R Z2929 u119 119) u128 128),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),Z6879,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2050,Z3385,Z5242⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5440,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1226,Z7606,Z1226,Z1226⟩,(R u126 Z2384 126),Z3762⟩,⟨⟨Z609,Z5617,Z609,Z609⟩,(R u62 Z1507 62),(R u50 Z2681 50),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5800,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1888,(R u126 (R u121 Z2992 121) 126),Z4988⟩,⟨⟨Z1041,Z7025,Z1041,Z1041⟩,(R u57 Z2091 57),Z3456,Z5268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5281,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1056,Z7062,Z1056,Z1056⟩,(R u121 Z2117 121),Z3472⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z5446 u36 36) u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1231,Z7621,Z1231,Z1231⟩,(R u126 Z2393 126),Z3780⟩,⟨⟨(R Z621 u5 5),Z5628,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u62 Z1516 62),(R (R Z2713 u100 100) u114 114),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5869,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1919 u69 69),(R u57 Z3022 57),(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5323,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z7242,Z1088,Z1088⟩,Z2175,Z3524⟩,⟨⟨(R u71 Z365 71),Z5471,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1289 28),Z7706,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R (R Z2480 u46 46) u64 64),Z3828⟩,⟨⟨(R Z675 u46 46),(R (R Z5661 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u126 Z2806 126),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z6510,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1966,(R u126 Z3205 126),(R (R Z5133 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5355 u36 36) u100 100),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u7 Z1132 7),(R Z7387 u119 119),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2242,Z3596⟩,⟨⟨(R u65 Z427 65),(R (R Z5524 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1379 95),Z7844,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨(R Z703 u94 94),(R (R Z5683 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u50 Z1718 50),Z2888,(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R u28 Z972 28),Z6812,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2007 71),Z3355,Z5214⟩⟩,⟨⟨⟨Z289,Z5395,Z289,Z289⟩,⟨Z1207,Z7508,Z1207,Z1207⟩,(R (R Z2316 u46 46) u47 47),Z3715⟩,⟨⟨(R Z490 u76 76),Z5599,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1455,Z2635,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5730,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,(R (R Z1788 u3 3) u36 36),(R u57 Z2943 57),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1012,Z6953,Z1012,Z1012⟩,Z2071,Z3415,(R (R Z5248 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u69 69),Z7112,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2128 121),Z3491⟩,⟨⟨(R u7 Z337 7),(R (R Z5451 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z7635,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u127 (R u111 Z2430 111) 127),Z3789⟩,⟨⟨Z635,Z5635,Z635,Z635⟩,(R u127 (R u95 Z1583 95) 127),Z2719,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u50 Z871 50),Z6210,(R u50 Z871 50),(R u50 Z871 50)⟩,Z1924,Z3079,(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5340 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u54 54),Z7288,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2186,Z3545⟩,⟨⟨(R u71 Z369 71),Z5485,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1313 u58 58),Z7721,(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R u111 Z2487 111),Z3835⟩,⟨⟨Z679,(R (R Z5667 u36 36) u100 100),Z679,Z679⟩,(R u65 Z1689 65),(R u126 Z2818 126),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R Z938 u3 3),Z6717,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1972,Z3318,Z5193⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z5360 u36 36) u100 100),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R u7 Z1148 7),Z7428,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2254,Z3620⟩,⟨⟨Z459,(R (R Z5529 u36 36) u100 100),Z459,Z459⟩,(R u28 Z1398 28),(R u50 Z2563 50),Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5689 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u50 Z1732 50),(R (R Z2904 u54 54) u64 64),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z6833,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u111 (R u71 Z2018 71) 111),Z3373,Z5220⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5419 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1217,Z7555,Z1217,Z1217⟩,(R u111 Z2323 111),Z3735⟩,⟨⟨Z535,Z5606,Z535,Z535⟩,(R Z1471 u31 31),Z2666,(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5759,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R (R Z1815 u67 67) u100 100),(R u121 Z2951 121),(R (R Z4909 u36 36) u100 100)⟩,⟨⟨(R Z1020 u92 92),Z6978,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2078 u100 100),Z3425,(R (R Z5253 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u69 69),Z7158,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2151,Z3501⟩,⟨⟨(R u7 Z341 7),Z5457,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z7665,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u127 (R u111 Z2441 111) 127),Z3806⟩,⟨⟨Z652,Z5648,Z652,Z652⟩,(R u127 (R u95 Z1594 95) 127),(R Z2744 u54 54),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u50 Z883 50),Z6327,(R u50 Z883 50),(R u50 Z883 50)⟩,(R (R Z1945 u46 46) u54 54),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z5103 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,Z7337,Z1115,Z1115⟩,(R Z2212 u47 47),Z3566⟩,⟨⟨(R u1 Z389 1),Z5492,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z7808,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2506 u128 128),Z3841⟩,⟨⟨Z687,(R (R Z5672 u36 36) u100 100),Z687,Z687⟩,(R u65 Z1698 65),Z2829,(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z952,Z6742,Z952,Z952⟩,Z1976,Z3326,Z5199⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u100 100),Z5374,(R (R (R Z192 u67 67) u76 76) u100 100),(R (R (R Z192 u67 67) u76 76) u100 100)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z7474,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2280,Z3675⟩,⟨⟨Z472,(R (R Z5589 u36 36) u100 100),Z472,Z472⟩,(R u28 Z1405 28),(R (R (R u50 Z2585 50) u54 54) u58 58),Z3879⟩,⟨⟨(R Z779 u12 12),(R (R Z5699 u36 36) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1759 u100 100) u114 114),(R (R Z2925 u119 119) u128 128),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u28 Z985 28),Z6869,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2038,Z3380,Z5238⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5434,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,Z7572,Z1223,Z1223⟩,(R Z2346 u125 125),Z3756⟩,⟨⟨Z599,Z5613,Z599,Z599⟩,(R u95 Z1487 95),Z2671,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5784,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1873,(R u121 Z2962 121),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨Z1028,Z7016,Z1028,Z1028⟩,Z2083,Z3443,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5317,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z7196,Z1079,Z1079⟩,(R (R Z2162 u46 46) u58 58),Z3517⟩,⟨⟨(R u71 Z361 71),Z5465,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z7676,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2472,Z3823⟩,⟨⟨Z657,(R (R Z5656 u36 36) u100 100),Z657,Z657⟩,Z1620,(R (R Z2769 u119 119) u125 125),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z901,Z6427,Z901,Z901⟩,Z1956,(R u62 (R u57 Z3131 57) 62),(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5350,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),Z7377,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u111 Z2226 111),Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5509 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1344 28),Z7825,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨Z696,(R (R Z5677 u36 36) u100 100),Z696,Z696⟩,(R u65 Z1704 65),(R Z2849 u63 63),(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨(R Z968 u67 67),Z6794,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u7 Z1987 7),Z3341,Z5209⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5383,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1200,Z7484,Z1200,Z1200⟩,(R (R Z2293 u76 76) u100 100),Z3708⟩,⟨⟨Z484,(R (R Z5594 u36 36) u100 100),Z484,Z484⟩,(R u28 (R Z1415 u12 12) 28),Z2620,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z798,(R (R Z5705 u36 36) u100 100),Z798,Z798⟩,(R (R Z1764 u100 100) u114 114),(R u57 Z2938 57),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1000,Z6895,Z1000,Z1000⟩,(R Z2055 u36 36),Z3386,Z5243⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5441,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1227,Z7608,Z1227,Z1227⟩,(R u126 Z2386 126),Z3763⟩,⟨⟨Z611,Z5618,Z611,Z611⟩,(R u62 Z1509 62),Z2697,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5819,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1898,(R u126 (R u121 Z2997 121) 126),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨(R Z1044 u5 5),(R Z7026 u119 119),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u57 Z2095 57),Z3458,Z5269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22511 ok22511)
