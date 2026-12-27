import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22882 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 109962706092076) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 1130496974890811412) (lf 3154468903) (lf 3154468903)) (node (lf 119311374647496) (lf 6493929535256949604372) (lf 119311374647496) (lf 119311374647496)) (lf 3473749)) (node (node (lf 3288604689) (lf 1117002670965063734) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297269) (lf 1130534359763107882) (lf 136901614297269) (lf 136901614297269)) (node (lf 134155788370084) (lf 7453232285785140805654) (lf 134155788370084) (lf 134155788370084)) (lf 14362001419)) (node (node (lf 14631010459) (lf 16107864148) (lf 14631010459) (lf 14631010459)) (node (lf 98531217821735768226848774) (lf 6789077433839769534472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 999887085186564128) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131955623100440)) (node (node (lf 88859811084653856798556166) (lf 136355549724758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 972852293282758664) (lf 6375989323) (lf 6375989323)) (node (lf 3375385) (lf 882806687403638840) (lf 3375385) (lf 3375385)) (lf 1144040759659118620))) (node (node (node (lf 1613989) (lf 1117021361991925804) (lf 1613989) (lf 1613989)) (node (lf 3959857203) (lf 1130507970409906202) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 6789122476433113088020) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 46732801155093) (lf 128655343566906) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 138001460822078) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273498697) (lf 7010483408616565243930) (lf 57731273498697) (lf 57731273498697)) (lf 1053928081825431576)) (node (node (lf 121506840682651) (lf 126459138850916) (lf 121506840682651) (lf 121506840682651)) (node (lf 57730333745221) (lf 7969714090555602108424) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 8191147092427720228900) (lf 7986798679) (lf 7986798679)) (lf 16644964376)) (node (node (lf 57727112241161) (lf 1080992568865276006) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (node (lf 3211559) (lf 972885277557784644) (lf 3211559) (lf 3211559)) (lf 12214255656))) (node (node (node (lf 106507) (lf 17047126068) (lf 106507) (lf 106507)) (node (lf 101716973625493) (lf 137999447359520) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612375) (lf 6494019607249497178132) (lf 140202699612375) (lf 140202699612375)) (lf 3162479)) (node (node (lf 1753239) (lf 8634112156672061128762) (lf 1753239) (lf 1753239)) (node (lf 140200551866551) (lf 16442523728) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407411765419) (lf 6789140497428692369440) (lf 131407411765419) (lf 131407411765419)) (lf 11543085080)) (node (node (lf 6375612447) (lf 7896161336625625464904) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 7010510420318724866056) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773386943) (lf 6789167522324991524902) (lf 140203773386943) (lf 140203773386943)) (lf 8486313007608072929308)) (node (node (lf 90068884532267570048622602) (lf 134699301781512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406084) (lf 7231817308207136849932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3506485) (lf 2080808))) (node (node (node (lf 112711552966797) (lf 8634103146174271488052) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 1103483074916057126) (lf 101717107957911) (lf 101717107957911)) (node (lf 1859683) (lf 6493974572352735019030) (lf 1859683) (lf 1859683)) (lf 94560952975371)) (node (node (lf 31338296188937) (lf 16107765832) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953940561512800755778) (lf 5534689829625983565832) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 140203773485287) (lf 7453313356075991760928) (lf 140203773485287) (lf 140203773485287)) (lf 14630469656)) (node (node (lf 2886000675) (lf 1117019165116121164) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 828737102924939272) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195149) (lf 8781478932684030279718) (lf 3195149) (lf 3195149)) (lf 1117002669220233244)) (node (node (lf 1351106279510409228) (lf 1130493675819008012) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 118761685926038) (lf 6125057699778824273932) (lf 118761685926038) (lf 118761685926038)) (lf 3293511) (lf 139652607197224)))) (node (node (node (node (lf 548883) (lf 119858310889516) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 134700107169812) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 675621314945531924) (lf 1794139) (lf 1794139)) (lf 3408215)) (node (node (lf 10805715085) (lf 8486457137089800208438) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 1130525564072607792) (lf 16644513974) (lf 16644513974)) (node (lf 61029942616135) (lf 792716004769005590) (lf 61029942616135) (lf 61029942616135)) (lf 2031627)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 7969669054559328321544) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007219) (lf 7010510435711887654948) (lf 2007219) (lf 2007219)) (lf 136353803845656)) (node (node (lf 15436529831) (lf 8634112174264247173210) (lf 15436529831) (lf 15436529831)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (node (lf 3522841) (lf 972878680487936056) (lf 3522841) (lf 3522841)) (lf 139654621003804))) (node (node (node (lf 319495) (lf 8633895980591412068404) (lf 319495) (lf 319495)) (node (lf 12550856883) (lf 1130525562596212762) (lf 12550856883) (lf 12550856883)) (node (lf 9224362949183415074970) (lf 720657309608706068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457381)) (node (node (lf 14295474325) (lf 1117002671233499194) (lf 14295474325) (lf 14295474325)) (node (lf 9224218816401005428890) (lf 134703328591940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1621353597059760200) (lf 7969714100451206758426) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 94560953106456)) (node (node (lf 121506572230797) (lf 17047519332) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852041) (lf 6272631650169745866760) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712106168) (lf 7969822192339821985828) (lf 16712106168) (lf 16712106168)) (lf 10469310492)) (node (node (lf 31338833158153) (lf 139654621642858) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933972254741) (lf 6051207673089068548108) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 999910174259494982) (lf 3195179) (lf 3195179)) (lf 136351924568104))) (node (node (node (lf 1155085) (lf 8043699249423435006004) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 1103475378200330276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790294) (lf 828743702276407316) (lf 139652943790294) (lf 139652943790294)) (lf 3359091)) (node (node (lf 13745439023113) (lf 1080992565912485946) (lf 13745439023113) (lf 13745439023113)) (node (lf 17047216310) (lf 1130534363252768862) (lf 17047216310) (lf 17047216310)) (node (lf 1126030764498567338) (lf 6272640670563140157472) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 12080021528)) (node (node (lf 4228112407) (lf 1117018065336041544) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 7969741112153366380552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1148555359906676926) (lf 792724798580326438) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 102265050841116)) (node (node (lf 15704883371) (lf 137997836746760) (lf 15704883371) (lf 15704883371)) (node (lf 9003002018649834291348) (lf 7969687071156861091852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3440955) (lf 136352864206888))) (node (node (node (lf 647215) (lf 139654621200436) (lf 647215) (lf 647215)) (node (lf 105015642841255) (lf 1130514568285077542) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504023779) (lf 720658408449245206) (lf 15504023779) (lf 15504023779)) (lf 128649974185995)) (node (node (lf 84628054252200188107210760) (lf 117661435084876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125908377215173) (lf 6124985639985762959368) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144046262788374734) (lf 882793492593016864) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1966104)) (node (node (lf 55528894308389) (lf 1117010369559838804) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793800333) (lf 855758702970912776) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162383) (lf 91266445000742) (lf 3162383) (lf 3162383)) (lf 1144026466007744540)) (node (node (lf 103915460059301) (lf 1130507969470382092) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 7453250294686092181516) (lf 48934106603593) (lf 48934106603593)) (lf 3195211) (lf 136354877718568)))) (node (node (node (node (lf 1220745) (lf 16107536428) (lf 1220745) (lf 1220745)) (node (lf 11215841098488869093392) (lf 1130514567211335702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558297154224209946) (lf 7010456383720266088468) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391835)) (node (node (lf 11879587985) (lf 1117021362663014454) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 1103500668310323256) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 108203214782563847118798918) (lf 882787997316579350) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 819740897712504856)) (node (node (lf 18143888187405) (lf 16644751446) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 6051252706886319079432) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 7969741127546529169444) (lf 1859795) (lf 1859795)) (lf 1035953265466703896)) (node (node (lf 31338833174565) (lf 139654084640858) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448841) (lf 6493920523659648335884) (lf 5436448841) (lf 5436448841)) (node (lf 3375389) (lf 972878680488017976) (lf 3375389) (lf 3375389)) (lf 1053936877918584872))) (node (node (node (lf 40134926082057) (lf 116560312827956) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363446580124630417428) (lf 1130496975696117792) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853149) (lf 6125057704176870785044) (lf 14832853149) (lf 14832853149)) (lf 3178857)) (node (node (lf 1237015) (lf 1117009268303364154) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 138003608223814) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 6789149501329412243482) (lf 1925227) (lf 1925227)) (lf 112155286634520)) (node (node (lf 8117288054694580748428) (lf 17047535718) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99135754527527676485861384) (lf 738665110377365512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056411) (lf 90165322760228) (lf 2056411) (lf 2056411)) (lf 6641602571436743295004)) (node (node (lf 57728186064937) (lf 1130491476527284232) (lf 57728186064937) (lf 57728186064937)) (node (lf 1531270608053633044) (lf 7231799293808627335180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522861) (lf 118754235842630) (lf 3522861) (lf 3522861)) (lf 14227767336))) (node (node (node (lf 9887797121270329483274) (lf 7896161325630509187124) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638441930791) (lf 1130507971080994852) (lf 34638441930791) (lf 34638441930791)) (node (lf 778329) (lf 81369229738004) (lf 778329) (lf 778329)) (lf 3539315)) (node (node (lf 31337759301641) (lf 139654084378682) (lf 31337759301641) (lf 31337759301641)) (node (lf 5033746499) (lf 6051162634893771505672) (lf 5033746499) (lf 5033746499)) (node (lf 1648378493627121710) (lf 7969741125347505913888) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 12214255640)) (node (node (lf 2214830105) (lf 136355549610056) (lf 2214830105) (lf 2214830105)) (node (lf 128656686547147) (lf 765686708141637640) (lf 128656686547147) (lf 128656686547147)) (node (lf 3514795) (lf 7010591501604692099110) (lf 3514795) (lf 3514795)) (lf 117658213859356)) (node (node (lf 1417261) (lf 1130534357481406472) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 6272613637970259607564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277119) (lf 131955086164008))) (node (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 855785096552530070) (lf 1130500274902138922) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069)) (lf 11543085067)) (node (node (lf 50031738740763) (lf 128656551526476) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867589) (lf 666607516339306504) (lf 14295867589) (lf 14295867589)) (node (lf 16175186096) (lf 909815090625691680) (lf 16175186096) (lf 16175186096)) (lf 1053952271081603096)) (node (node (lf 12148121765) (lf 1117021364676280404) (lf 12148121765) (lf 12148121765)) (node (lf 990904631520952460) (lf 7969876220142187741192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3293455) (lf 792726999885283370) (lf 3293455) (lf 3293455)) (lf 1144031963565965340)) (node (node (lf 792728653582860428) (lf 134699570298892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385289) (lf 7453313345080875483148) (lf 5973385289) (lf 5973385289)) (lf 3178833) (lf 98967589650476)))) (node (node (node (node (lf 1351821) (lf 1117009267363840044) (lf 1351821) (lf 1351821)) (node (lf 16107577516) (lf 1130493676758532122) (lf 16107577516) (lf 16107577516)) (node (lf 121510733439179) (lf 7969687075554907602964) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 138001460543550) (lf 105016045559963) (lf 105016045559963)) (node (lf 15973802210) (lf 82470352060438) (lf 15973802210) (lf 15973802210)) (lf 954848888546885656)) (node (node (lf 1279039888305586188) (lf 128657491050586) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57729259986953) (lf 6789122469836043321352) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 765702103586127908) (lf 2040053) (lf 2040053)) (lf 136354877718552)) (node (node (lf 26940786663433) (lf 1117021365750022244) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 666609715362562060) (lf 6107603027) (lf 6107603027)) (node (lf 3522845) (lf 972885277557702724) (lf 3522845) (lf 3522845)) (lf 981883680853491752))) (node (node (node (lf 9740205152083657170950) (lf 126455917625396) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716973740197) (lf 1103489671583268896) (lf 101716973740197) (lf 101716973740197)) (node (lf 995415378645057692) (lf 738671709728833556) (lf 995415378645057692) (lf 995415378645057692)) (lf 3441003)) (node (node (lf 84023517438318590189256710) (lf 8634058113476532584506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 851282596235411612) (lf 1130525565817438282) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1630363545428901930) (lf 882790196339834906) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 16106455064)) (node (node (lf 8117414157133615890572) (lf 2081008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118760746287240) (lf 738665112659066888) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007261) (lf 909817291662245924) (lf 2007261) (lf 2007261)) (lf 8412490002516081475612)) (node (node (lf 1400875) (lf 1130500272620437512) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 6125012663782550487052) (lf 121510599237829) (lf 121510599237829)) (lf 3375413) (lf 15435874344))) (node (node (node (lf 112710479126669) (lf 1080980470881746996) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 134701180911652) (lf 34638307581975) (lf 34638307581975)) (node (lf 729169) (lf 972858890352525332) (lf 729169) (lf 729169)) (lf 3219847)) (node (node (lf 48930482233365) (lf 119860189937736) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505183301) (lf 7231754255613330292744) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192090831) (lf 7969759139746015428640) (lf 132507192090831) (lf 132507192090831)) (lf 13422362648)) (node (node (lf 1319068) (lf 1144031966787190860) (lf 1319068) (lf 1319068)) (node (lf 1679437) (lf 7231916385199915925512) (lf 1679437) (lf 1679437)) (node (lf 3260681) (lf 828753596270444582) (lf 3260681) (lf 3260681)) (lf 128653330300956)) (node (node (lf 26941055082509) (lf 1130488178260787212) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 720652910891106316) (lf 122610110881943) (lf 122610110881943)) (lf 3195205) (lf 981902372551442472))) (node (node (node (lf 5435957261) (lf 16107618358) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 1130514568553513002) (lf 31339772813353) (lf 31339772813353)) (node (lf 13134550210374361710628) (lf 7010501420816051503126) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 13422362635)) (node (node (lf 85232590957988797898440714) (lf 119860995244116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 56630687899719) (lf 5903633718300100444168) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 7969903254934091546656) (lf 974931) (lf 974931)) (lf 131955086163992)) (node (node (lf 125356406571173) (lf 1117018066275565654) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436465223) (lf 74773770584072) (lf 5436465223) (lf 5436465223)) (node (lf 3211543) (lf 882802290967740464) (lf 3211543) (lf 3211543)) (lf 1117018062383251484)) (node (node (lf 3288719403) (lf 1103512759985618956) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043093) (lf 76971183226892) (lf 136903762043093) (lf 136903762043093)) (lf 3342673) (lf 1116991675177533484))))) (node (node (node (node (node (lf 286731) (lf 112161729380396) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 1103483073708097556) (lf 4228243499) (lf 4228243499)) (node (lf 136354006221012) (lf 6789077440436839301140) (lf 136354006221012) (lf 136354006221012)) (lf 3490133)) (node (node (lf 5436088337) (lf 1117004869988352054) (lf 5436088337) (lf 5436088337)) (node (lf 12416630964) (lf 1103483075587145776) (lf 12416630964) (lf 12416630964)) (node (lf 1099004218327990436) (lf 7969741119849947774998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 14630469643)) (node (node (lf 119859250954395) (lf 16644735060) (lf 119859250954395) (lf 119859250954395)) (node (lf 98531217821735768159698950) (lf 7231799291609604079624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 1071944679627227168) (lf 2056437) (lf 2056437)) (lf 136353669611544)) (node (node (lf 88859811120682653817520134) (lf 139654621478998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 999873891047030792) (lf 7449731147) (lf 7449731147)) (node (lf 3408153) (lf 7969876246530466807864) (lf 3408153) (lf 3408153)) (lf 1117021360918183964))) (node (node (node (lf 882795696851353736) (lf 139654621134892) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 3959873587) (lf 137999044624410) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 7010483405318030360596) (lf 120410684874907) (lf 120410684874907)) (lf 3375461)) (node (node (lf 46732801187861) (lf 16107651130) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 1130534361105285182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273498665) (lf 7231844337501482516506) (lf 57731273498665) (lf 57731273498665)) (lf 131951864545304)) (node (node (lf 103914386186389) (lf 128658162139236) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933166948361) (lf 8191075019440519381000) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 792723701350400036) (lf 7986798647) (lf 7986798647)) (lf 17047683096)) (node (node (lf 31339370061861) (lf 1117021365884239974) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698602707) (lf 666609717644263436) (lf 14698602707) (lf 14698602707)) (node (lf 3309863) (lf 107759119499332) (lf 3309863) (lf 3309863)) (lf 954863182198259752))) (node (node (node (lf 221195) (lf 7822320306140008218676) (lf 221195) (lf 221195)) (node (lf 103915996881045) (lf 1130525562998865952) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612367) (lf 792714905257377812) (lf 140202699612367) (lf 140202699612367)) (lf 3285391)) (node (node (lf 14362787991) (lf 1080990366889197626) (lf 14362787991) (lf 14362787991)) (node (lf 12819316918) (lf 138004682096720) (lf 12819316918) (lf 12819316918)) (node (lf 129207851638955) (lf 738678305187987488) (lf 129207851638955) (lf 129207851638955)) (lf 954857684640038936)) (node (node (lf 2080595991) (lf 1117009269242888264) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 7231871349203642138632) (lf 58829979607107) (lf 58829979607107)) (node (lf 140204511707358) (lf 765703203097755686) (lf 140204511707358) (lf 140204511707358)) (lf 8633886960198017777692)) (node (node (lf 90068884532267569981440010) (lf 137997836664840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406036) (lf 693631313126834188) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522869) (lf 918844280247222312))) (node (node (node (lf 918828892453732493) (lf 1117018063993864244) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015777091751) (lf 1130504672680280102) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 6789122477532624715798) (lf 6913040483) (lf 6913040483)) (lf 196619)) (node (node (lf 48930482233353) (lf 16644636744) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111747322053) (lf 5682263782215928414216) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203773485263) (lf 828750297735561248) (lf 140203773485263) (lf 140203773485263)) (lf 15301640216)) (node (node (lf 1351717) (lf 1144042961903632460) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 828737103596027912) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3244301) (lf 855775195645329446) (lf 3244301) (lf 3244301)) (lf 1144024266984456220)) (node (node (lf 97318390292645) (lf 1130496974353940492) (lf 97318390292645) (lf 97318390292645)) (node (lf 122060220809366) (lf 738667311682322444) (lf 122060220809366) (lf 122060220809366)) (lf 3408201) (lf 131956696973352)))) (node (node (node (node (lf 548899) (lf 125355869110316) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 1103503964429336596) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 6051225691885624573972) (lf 52232909840411) (lf 52232909840411)) (lf 3424599)) (node (node (lf 11879456909) (lf 1117010367546572854) (lf 11879456909) (lf 11879456909)) (node (lf 16644513972) (lf 1103489673193881656) (lf 16644513972) (lf 16644513972)) (node (lf 61029942616103) (lf 828744800177422358) (lf 61029942616103) (lf 61029942616103)) (lf 2080779)) (node (node (lf 18143888236565) (lf 126458199326806) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 7231871364596804927524) (lf 2056419) (lf 2056419)) (lf 139652338728984)) (node (node (lf 15436529831) (lf 1117019166055645274) (lf 15436529831) (lf 15436529831)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 101162049650744) (lf 3162395) (lf 3162395)) (lf 11543085096))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (node (lf 1482805) (lf 137999044902938) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 7969714097152671875092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506533)) (node (node (lf 117110136348821) (lf 8043699252721969889338) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227823600260169882) (lf 138002265882694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282128667113555558440) (lf 6125057707475405668378) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 98959536488472)) (node (node (lf 88521223348365) (lf 128658296356966) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905573990584) (lf 8191183121224739258404) (lf 136905573990584) (lf 136905573990584)) (lf 900805692213231644)) (node (node (lf 57728185999397) (lf 1130480481410842632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1531272257522516036) (lf 6124994649384040972300) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244331) (lf 1071967769371164742) (lf 3244331) (lf 3244331)) (lf 139650459451432))) (node (node (node (lf 42334217805837) (lf 8412634130898297126964) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 1130496975964553252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139652943790286) (lf 7453367392674450538516) (lf 139652943790286) (lf 139652943790286)) (lf 3424627)) (node (node (lf 31337759301653) (lf 1117021362931449914) (lf 31337759301653) (lf 31337759301653)) (node (lf 139650796044470) (lf 5460866824533992112136) (lf 139650796044470) (lf 139650796044470)) (node (lf 1126029114627145898) (lf 6494001599448057430048) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1026919677798285336)) (node (node (lf 6375596055) (lf 1117019164847685704) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 8191102041038283653128) (lf 120410416455883) (lf 120410416455883)) (node (lf 3187075) (lf 792724799251415078) (lf 3187075) (lf 3187075)) (lf 8043618171436002656284)) (node (node (lf 128655344107691) (lf 1130525561388253192) (lf 128655344107691) (lf 128655344107691)) (node (lf 1761367) (lf 693631315408535564) (lf 1761367) (lf 1761367)) (lf 3473723) (lf 954875276826345512))) (node (node (node (lf 81605370723245044590002182) (lf 109963377180726) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 137999850012710) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772459235) (lf 720658409120333846) (lf 15772459235) (lf 15772459235)) (lf 10469212171)) (node (node (lf 84628054252200188107194376) (lf 119860458373196) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14295834821) (lf 6493920521460625080328) (lf 14295834821) (lf 14295834821)) (node (lf 1144046262788341966) (lf 882793493264105504) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 2031640)) (node (node (lf 55528894341157) (lf 1144031967324061780) (lf 55528894341157) (lf 55528894341157)) (node (lf 120960038027460) (lf 882780298453483528) (lf 120960038027460) (lf 120960038027460)) (node (lf 3211535) (lf 91266445082662) (lf 3211535) (lf 3211535)) (lf 1080980469271134236)) (node (node (lf 95119232770189) (lf 1103489670241091596) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603545) (lf 765688909446594572) (lf 48934106603545) (lf 48934106603545)) (lf 3375437) (lf 136355146186792)))) (node (node (node (node (lf 1351817) (lf 16644407340) (lf 1351817) (lf 1351817)) (node (lf 1369121227842846736) (lf 1130525562327777302) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1558295504352788506) (lf 7231817312605183361044) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440987)) (node (node (lf 792721505079361672) (lf 136355549462582) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814629402) (lf 1103503966845255736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 108203214782563847118798886) (lf 82468741365782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 10469212184)) (node (node (lf 1279039888305635348) (lf 17047404630) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453641) (lf 6125039683181291503624) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 8191102056431446442020) (lf 1859763) (lf 1859763)) (lf 136354743484440)) (node (node (lf 22542605918217) (lf 139654621511770) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396576851988690042896) (lf 6789068428839538032652) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3440925) (lf 101162049732664) (lf 3440925) (lf 3440925)) (lf 136350984929320))) (node (node (node (lf 9740061028098951421958) (lf 117659824472116) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1387137825643986964) (lf 1130500274231050272) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 6272631656766815633428) (lf 14832804045) (lf 14832804045)) (lf 3309929)) (node (node (lf 30238650343447) (lf 1117010367815008314) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 16442523718) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 7453250302382673575962) (lf 61030076604459) (lf 61030076604459)) (lf 117653515862040)) (node (node (lf 8117414157133615939732) (lf 16644915306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119310502109321) (lf 738665111048454152) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056379) (lf 90166933372964) (lf 2056379) (lf 2056379)) (lf 94568469331996)) (node (node (lf 57727649128457) (lf 1130493675550572552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531272257522401300) (lf 7453160222693544607756) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178801) (lf 1071978764487606342) (lf 3178801) (lf 3178801)) (lf 14362001448))) (node (node (node (lf 11611021453) (lf 8412670159695316156468) (lf 11611021453) (lf 11611021453)) (node (lf 34638441930775) (lf 1103489671851704356) (lf 34638441930775) (lf 34638441930775)) (node (lf 778321) (lf 81370840350740) (lf 778321) (lf 778321)) (lf 3252619)) (node (node (lf 48929945346057) (lf 112163608428616) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (node (lf 1648378493358686254) (lf 8191102054232423186464) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12482723864)) (node (node (lf 10625473221738958618640) (lf 139654621364296) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1053962173398221003) (lf 765686710423339016) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3178761) (lf 7231952430489609371686) (lf 3178761) (lf 3178761)) (lf 119857237147676)) (node (node (lf 26941055131685) (lf 1103463281961631756) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511405016791359471638) (lf 6789122472035066576908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3309887) (lf 136353132675112))) (node (node (node (lf 1140957193) (lf 119858981978166) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 1130507971483648042) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 57731139018789) (lf 6272631657866327261206) (lf 57731139018789) (lf 57731139018789)) (lf 12080021515)) (node (node (lf 85231410240267290920763402) (lf 16644669516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369609413) (lf 666607517010395144) (lf 15369609413) (lf 15369609413)) (node (lf 16175186096) (lf 87966299504672) (lf 16175186096) (lf 16175186096)) (lf 131954817695768)) (node (node (lf 125906229502117) (lf 136355549708372) (lf 125906229502117) (lf 125906229502117)) (node (lf 120960037978252) (lf 882780300735184904) (lf 120960037978252) (lf 120960037978252)) (node (lf 3195157) (lf 882798992432857130) (lf 3195157) (lf 3195157)) (lf 1117012564825030684)) (node (node (lf 846773498580123788) (lf 137998105182220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5973385241) (lf 828739302619283468) (lf 5973385241) (lf 5973385241)) (lf 3211601) (lf 7822230229749414133804)))) (node (node (node (node (lf 1613965) (lf 1117010366875484204) (lf 1613965) (lf 1613965)) (node (lf 16107577488) (lf 1130494776270176282) (lf 16107577488) (lf 16107577488)) (node (lf 121510733373595) (lf 6051252713483388846100) (lf 121510733373595) (lf 121510733373595)) (lf 3375457)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1130514569895690302) (lf 105015911276715) (lf 105015911276715)) (node (lf 15503999142) (lf 6051252716781923729434) (lf 15503999142) (lf 15503999142)) (lf 963856087935844376)) (node (node (lf 88521223397525) (lf 16107913306) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 7231844327605877866504) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 6789194542823244169252) (lf 2007269) (lf 2007269)) (lf 139653412601880)) (node (node (lf 57727649128487) (lf 1144042963514245220) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 107759119417412) (lf 3244321) (lf 3244321)) (lf 1035926877187244072))) (node (node (node (lf 79791760605869320014209030) (lf 128654940913716) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716973740181) (lf 137999447277600) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 6494001592850987663380) (lf 1826911) (lf 1826911)) (lf 3457387)) (node (node (lf 84023517546408279848181766) (lf 1117012566838296634) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 138002266128458) (lf 1564735) (lf 1564735)) (node (lf 1630361895557480490) (lf 972862188887408666) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 16643325976)) (node (node (lf 2214846491) (lf 2081016) (lf 2214846491) (lf 2214846491)) (node (lf 14497161352) (lf 6272640657369000624136) (lf 14497161352) (lf 14497161352)) (node (lf 2007229) (lf 90166933454884) (lf 2007229) (lf 2007229)) (lf 1116987276057215004)) (node (node (lf 58827831877675) (lf 1103483072902791176) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 6272586616372495335436) (lf 121510599237781) (lf 121510599237781)) (lf 3391797) (lf 15704342568))) (node (node (node (lf 112711552868493) (lf 8043744285419708792884) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 1103503965503078436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973352481) (lf 5903651740395191353366) (lf 5973352481) (lf 5973352481)) (lf 3416479)) (node (node (lf 31337759285257) (lf 125357748158536) (lf 31337759285257) (lf 31337759285257)) (node (lf 55531042054213) (lf 7453115184498247565320) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203907735783) (lf 792721502327144480) (lf 140203907735783) (lf 140203907735783)) (lf 13690830872)) (node (node (lf 1319056) (lf 8486484170782192386124) (lf 1319056) (lf 1319056)) (node (lf 44535388921925) (lf 792708305905909768) (lf 44535388921925) (lf 44535388921925)) (node (lf 3293449) (lf 7969822193439333613606) (lf 3293449) (lf 3293449)) (lf 16107405340)) (node (node (lf 1351106279510458404) (lf 1103469879031496716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122609976631447) (lf 7453205258689818394636) (lf 122609976631447) (lf 122609976631447)) (lf 3162439) (lf 136353803845672))) (node (node (node (lf 2214731785) (lf 16644489270) (lf 2214731785) (lf 2214731785)) (node (lf 31339772813337) (lf 138000118448170) (lf 31339772813337) (lf 31339772813337)) (node (lf 1603336999258325028) (lf 738672809240461334) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 13690830859)) (node (node (lf 85232590957989897410068490) (lf 125358553464916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 6051207670890045292552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 999887084515360800) (lf 811091) (lf 811091)) (lf 136353132675096)) (node (node (lf 56628540153895) (lf 1117019165787209814) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 909801896888844296) (lf 6376005711) (lf 6376005711)) (node (lf 3227927) (lf 96764003139632) (lf 3227927) (lf 3227927)) (lf 1144039660147474460)) (node (node (lf 3288719399) (lf 1130534357749841932) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043081) (lf 7969903243938975268876) (lf 136903762043081) (lf 136903762043081)) (lf 3375445) (lf 102266124582956))))) (node (node (node (node (node (lf 548875) (lf 116559775957036) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1130507970007253012) (lf 7449468971) (lf 7449468971)) (node (lf 136354006221000) (lf 675621313334919188) (lf 136354006221000) (lf 136354006221000)) (lf 3539285)) (node (node (lf 5436219409) (lf 1144026467752575030) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475188) (lf 1130507971886301232) (lf 136351858475188) (lf 136351858475188)) (node (lf 134155788124324) (lf 747680008495218710) (lf 134155788124324) (lf 134155788124324)) (lf 1966091)) (node (node (lf 119859250954395) (lf 17047388244) (lf 119859250954395) (lf 119859250954395)) (node (lf 1646665) (lf 675614715594063880) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 6494001601647080685604) (lf 2007267) (lf 2007267)) (lf 139652204494872)) (node (node (lf 1491111) (lf 1117018066544001114) (lf 1491111) (lf 1491111)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (node (lf 3424537) (lf 882806689014251576) (lf 3424537) (lf 3424537)) (lf 1144042958682406940))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 1130514567479771162) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675210) (lf 7231844334202947633172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391845)) (node (node (lf 10182836931263069331474) (lf 16644522042) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227824150620029082) (lf 134703328395332) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273269289) (lf 720660607472500762) (lf 57731273269289) (lf 57731273269289)) (lf 136349911056408)) (node (node (lf 121506572230805) (lf 16107995236) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 720650714149552136) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 7010591500505180471332) (lf 7986667575) (lf 7986667575)) (lf 774704900767809564)) (node (node (lf 26940786647049) (lf 1144042963648462950) (lf 26940786647049) (lf 26940786647049)) (node (lf 119861130461395) (lf 8781316788803793485836) (lf 119861130461395) (lf 119861130461395)) (node (lf 3408169) (lf 972885278631592004) (lf 3408169) (lf 3408169)) (lf 12482723880))) (node (node (node (lf 352267) (lf 8633977045384704884788) (lf 352267) (lf 352267)) (node (lf 9002857885867424759972) (lf 134700912672800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699579599) (lf 828743700665794580) (lf 140202699579599) (lf 140202699579599)) (lf 3309935)) (node (node (lf 14362787991) (lf 1117019163908161594) (lf 14362787991) (lf 14362787991)) (node (lf 139650796044470) (lf 134705073422430) (lf 139650796044470) (lf 139650796044470)) (node (lf 1126030764498763978) (lf 7969732118148251156512) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1026915279751708696)) (node (node (lf 4228112411) (lf 1117010368754532424) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 747672309632122888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140204511707326) (lf 6789194543922755797030) (lf 140204511707326) (lf 140204511707326)) (lf 1080962877084827676)) (node (node (lf 129205167038635) (lf 1130514566271811592) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002984002601856041108) (lf 7453178237092054122508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359031) (lf 954873077803057192))) (node (node (node (lf 253963) (lf 8634112153373526245428) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 1130507971215212582) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 7010483406417541988374) (lf 7181475939) (lf 7181475939)) (lf 112155286503435)) (node (node (lf 48932092846089) (lf 17047289928) (lf 48932092846089) (lf 48932092846089)) (node (lf 125907840344261) (lf 5903624711100845686792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144046262788374758) (lf 7969822190140798730272) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 15435874328)) (node (node (lf 29140078370853) (lf 136355549642828) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495237412451287052) (lf 7969822176946659196936) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3260685) (lf 882796793409601574) (lf 3260685) (lf 3260685)) (lf 8412634117704157593628)) (node (node (lf 103915728511147) (lf 1130500272888872972) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777753) (lf 6789149493632830849036) (lf 1777753) (lf 1777753)) (lf 3490121) (lf 136354743484456)))) (node (node (node (node (lf 9518817198302440800262) (lf 126455380754476) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1450033) (lf 1130534358286712852) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 6125012668180596998164) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490135)) (node (node (lf 10805715081) (lf 1117018064128081974) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 1130514569493037112) (lf 1531963) (lf 1531963)) (node (lf 57731273252903) (lf 7453367393773962166294) (lf 57731273252903) (lf 57731273252903)) (lf 85764591550488)) (node (node (lf 18143888236557) (lf 128657222615126) (lf 18143888236557) (lf 18143888236557)) (node (lf 40136939708425) (lf 5903651732698609958920) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 747687702794911780) (lf 2056403) (lf 2056403)) (lf 136354072313880)) (node (node (lf 15436529831) (lf 1144042962843156570) (lf 15436529831) (lf 15436529831)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 1071957873766481976) (lf 3195163) (lf 3195163)) (lf 954857684640038952))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (node (lf 1387139475112869924) (lf 1130534358689366042) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853205) (lf 8191075026037589147668) (lf 14832853205) (lf 14832853205)) (lf 3539301)) (node (node (lf 14295670933) (lf 1117004870256787514) (lf 14295670933) (lf 14295670933)) (node (lf 12685107381) (lf 16442327110) (lf 12685107381) (lf 12685107381)) (node (lf 1621353597059530792) (lf 738675006653104154) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 327704)) (node (node (lf 121506572181645) (lf 16108011622) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745161) (lf 6789140484234552836104) (lf 57730333745161) (lf 57730333745161)) (node (lf 2089211) (lf 828752498369429540) (lf 2089211) (lf 2089211)) (lf 1026906483658653724)) (node (node (lf 57727112224777) (lf 1130488177992351752) (lf 57727112224777) (lf 57727112224777)) (node (lf 1531272257522515988) (lf 6272568601973985820684) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3375405) (lf 118753162035270) (lf 3375405) (lf 3375405)) (lf 13422362664))) (node (node (node (lf 9887652997286160605194) (lf 1117004869854134324) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 9002857885867424645268) (lf 1103483074781839396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139652943757518) (lf 882786896194338836) (lf 139652943757518) (lf 139652943757518)) (lf 3473779)) (node (node (lf 18143619768329) (lf 1144042960695672890) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 5682227753418909384712) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 6789149504627947126816) (lf 1957999) (lf 1957999)) (lf 131953475354648)) (node (node (lf 6375858207) (lf 1117021363870974024) (lf 6375858207) (lf 6375858207)) (node (lf 129207314784459) (lf 747672311913824264) (lf 129207314784459) (lf 129207314784459)) (node (lf 3293443) (lf 7969786164642314584102) (lf 3293443) (lf 3293443)) (lf 109961632350236)) (node (node (lf 128655344107691) (lf 134699302060040) (lf 128655344107691) (lf 128655344107691)) (node (lf 52232641372183) (lf 6051252709085342334988) (lf 52232641372183) (lf 52232641372183)) (lf 3506491) (lf 981896874993221672))) (node (node (node (lf 1695889) (lf 112162400469046) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1130525563401519142) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 7969714098252183502870) (lf 15772475619) (lf 15772475619)) (lf 100059182333963)) (node (node (lf 1269787) (lf 125358016593996) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 6789068426640514777096) (lf 15369576645) (lf 15369576645)) (node (lf 1144045712696983758) (lf 8191237162221244547104) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 2080792)) (node (node (lf 10773132750418941878306) (lf 1117012568583127124) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 112713499443340) (lf 7453367386077380771848) (lf 112713499443340) (lf 112713499443340)) (node (lf 3244303) (lf 972868785957175334) (lf 3244303) (lf 3244303)) (lf 1117009266290098204)) (node (node (lf 97318390243469) (lf 1103492968776024076) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401673) (lf 792710507210866700) (lf 5973401673) (lf 5973401673)) (lf 3457357) (lf 16644964392)))) (node (node (node (node (lf 1613961) (lf 17047060524) (lf 1613961) (lf 1613961)) (node (lf 132503030833297) (lf 1130491477735243802) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350227) (lf 693635711173345300) (lf 122610379350227) (lf 122610379350227)) (lf 3473755)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 134702523285560) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563297027211302) (lf 82470351978518) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 900805692213133336)) (node (node (lf 1279039888305635340) (lf 125358956118106) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57730333745223) (lf 6272613635771236352008) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 747687705076613156) (lf 1728691) (lf 1728691)) (lf 139653278367768)) (node (node (lf 57727112241189) (lf 1080990369707769956) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 7010429357724455305228) (lf 1728595) (lf 1728595)) (node (lf 3473693) (lf 972878681561825336) (lf 3473693) (lf 3473693)) (lf 12080021544))) (node (node (node (lf 9740205143287027277830) (lf 119858847760436) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1387139475112755220) (lf 1103483074513403936) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803997) (lf 6493992585651732906004) (lf 14832803997) (lf 14832803997)) (lf 3342697)) (node (node (lf 47832447000599) (lf 1144031965579231290) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 138004682096710) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098570) (lf 792718203792261146) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125351036780568)) (node (node (lf 8117414157133615939724) (lf 17047568490) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118760746287240) (lf 7969732104954111623176) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056413) (lf 7969903257133114802212) (lf 2056413) (lf 2056413)) (lf 7527046286976412385308)) (node (node (lf 57728185999369) (lf 1130494775062216712) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510599237843) (lf 675616915288408076) (lf 121510599237843) (lf 121510599237843)) (node (lf 3244337) (lf 999910174259544138) (lf 3244337) (lf 3244337)) (lf 14630469672))) (node (node (node (lf 13758505101) (lf 8486457135990288580660) (lf 13758505101) (lf 13758505101)) (node (lf 31339772698647) (lf 134701180829732) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376005665) (lf 909808493958610964) (lf 6376005665) (lf 6376005665)) (lf 3449251)) (node (node (lf 18143619751945) (lf 116561655005256) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530236715075) (lf 6272523563778688778248) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192090855) (lf 747685506053357600) (lf 132507192090855) (lf 132507192090855)) (lf 136351924568088)) (node (node (lf 10805805200) (lf 8412670172889455689804) (lf 10805805200) (lf 10805805200)) (node (lf 128657491853515) (lf 6789194527430081380360) (lf 128657491853515) (lf 128657491853515)) (node (lf 3211529) (lf 828753595599355942) (lf 3211529) (lf 3211529)) (lf 125354795368476)) (node (node (lf 26941055131661) (lf 1130484879725854732) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110882003) (lf 7010483400919983849484) (lf 122610110882003) (lf 122610110882003)) (lf 3350935) (lf 1026937269984591912))) (node (node (node (lf 2214731789) (lf 125356540198966) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 1130511270018580522) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1603338648727339076) (lf 6493992586751244533782) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 12214255627)) (node (node (lf 85232590831888008332066826) (lf 17047322700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 7969660047360073564168) (lf 15369674949) (lf 15369674949)) (node (lf 16175186096) (lf 87967910117408) (lf 16175186096) (lf 16175186096)) (lf 136352864206872)) (node (node (lf 15369347237) (lf 1117012568717344854) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 74772159971336) (lf 1695823) (lf 1695823)) (node (lf 3227925) (lf 828759095439196208) (lf 3227925) (lf 3227925)) (lf 1144034162589253660)) (node (node (lf 846771849111306380) (lf 1103503963892465676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973286937) (lf 828739304229896204) (lf 5973286937) (lf 5973286937)) (lf 3244369) (lf 8043591158634331406380)))) (node (node (node (node (lf 1351829) (lf 8634058105779951190060) (lf 1351829) (lf 1351829)) (node (lf 1466419) (lf 1130496975293464602) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 6125039689778361270292) (lf 122610245066955) (lf 122610245066955)) (lf 3408225)) (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 138001460625470) (lf 105015911276699) (lf 105015911276699)) (node (lf 15973802150) (lf 6125039693076896153626) (lf 15973802150) (lf 15973802150)) (lf 1026906483658555416)) (node (node (lf 88521223397517) (lf 16644784218) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874309) (lf 720650711867850760) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 792723699739787300) (lf 2007253) (lf 2007253)) (lf 136355146186776)) (node (node (lf 31338833174537) (lf 136355549839460) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107586579) (lf 666609716033650700) (lf 6107586579) (lf 6107586579)) (node (lf 3195173) (lf 909834882237677636) (lf 3195173) (lf 3195173)) (lf 1053941275965161512))) (node (node (node (lf 13490069641) (lf 16107601972) (lf 13490069641) (lf 13490069641)) (node (lf 103916265447589) (lf 1130514567882424352) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087639) (lf 6789149498030877360148) (lf 6376087639) (lf 6376087639)) (lf 3506539)) (node (node (lf 84023517546408279781031942) (lf 1144034164602519610) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732412989545260630046) (lf 1130534361910591562) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407411962059) (lf 6125057710773940551712) (lf 131407411962059) (lf 131407411962059)) (lf 17045979160)) (node (node (lf 2214846487) (lf 8633995070778330677320) (lf 2214846487) (lf 2214846487)) (node (lf 118760746287240) (lf 6494001586253917896712) (lf 118760746287240) (lf 118760746287240)) (node (lf 1810621) (lf 972867686445547556) (lf 1810621) (lf 1810621)) (lf 98966515908636)) (node (node (lf 90067113590792198824411146) (lf 1130507969201946632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 6789095450437302304780) (lf 119311307415701) (lf 119311307415701)) (lf 3424565) (lf 1966120))) (node (node (node (lf 11611119757) (lf 8634040095779488186420) (lf 11611119757) (lf 11611119757)) (node (lf 105015777091763) (lf 1130496976098770982) (lf 105015777091763) (lf 105015777091763)) (node (lf 663585) (lf 7010456384819777716246) (lf 663585) (lf 663585)) (lf 3383707)) (node (node (lf 48929945329673) (lf 126457259802696) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 630578719991365640) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058063) (lf 7231952427191074488352) (lf 132507192058063) (lf 132507192058063)) (lf 14227767320)) (node (node (lf 2617548835) (lf 1144034165810479180) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 7969786148149640167432) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326217) (lf 8191183122324250886182) (lf 3326217) (lf 3326217)) (lf 16644276252)) (node (node (lf 1351106279510458380) (lf 1130491476795719692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 122060287959250) (lf 720652911562194956) (lf 122060287959250) (lf 122060287959250)) (lf 3211591) (lf 1035947767908483112))) (node (node (node (lf 3288473609) (lf 17047142454) (lf 3288473609) (lf 3288473609)) (node (lf 31339772715033) (lf 1130525563669954602) (lf 31339772715033) (lf 31339772715033)) (node (lf 125909316706469) (lf 6272640665065582018582) (lf 125909316706469) (lf 125909316706469)) (lf 14227767307)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217785703672605851654) (lf 6124994647185017716744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 87967910199328) (lf 811059) (lf 811059)) (lf 139651667558424)) (node (node (lf 56628540203047) (lf 1117021364810498134) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 972852292208951304) (lf 7449747535) (lf 7449747535)) (node (lf 3277079) (lf 96764003221552) (lf 3277079) (lf 3277079)) (lf 8634112140179386712092)) (node (node (lf 4228259887) (lf 1103469879568367636) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026697) (lf 76972793921548) (lf 136903762026697) (lf 136903762026697)) (lf 3391829) (lf 7527109346167288709164))))) (node (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 1103489670777962516) (lf 4228243495) (lf 4228243495)) (node (lf 136354006204616) (lf 7969669061156398088212) (lf 136354006204616) (lf 136354006204616)) (lf 3359063)) (node (node (lf 9731940489) (lf 7896161326730020814902) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475188) (lf 138000521101360) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892455) (lf 6494019608349008805910) (lf 1892455) (lf 1892455)) (lf 2031623)) (node (node (lf 14631256219) (lf 119861129461846) (lf 14631256219) (lf 14631256219)) (node (lf 44535120453701) (lf 675614716265152520) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007251) (lf 6789149506826970382372) (lf 2007251) (lf 2007251)) (lf 1026938369496236056)) (node (node (lf 1884327) (lf 1144039664308224090) (lf 1884327) (lf 1884327)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (node (lf 3490073) (lf 101160439038008) (lf 3490073) (lf 3490073)) (lf 136355549249564))) (node (node (node (lf 188423) (lf 7822239241346715402292) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 137999044706330) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675162) (lf 720657308937617428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424613)) (node (node (lf 12147990677) (lf 17047175226) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 1130525565414785092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139051561) (lf 720660608143589402) (lf 57731139051561) (lf 57731139051561)) (lf 139648445939736)) (node (node (lf 103914386186381) (lf 16644866148) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333810761) (lf 6125057697579801018376) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712106200) (lf 828752496758816804) (lf 16712106200) (lf 16712106200)) (lf 810733698323644444)) (node (node (lf 57727649128485) (lf 136355549855846) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 5903633720499123699724) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 111056043720774) (lf 3162411) (lf 3162411)) (lf 981886979388424232))) (node (node (node (lf 614411) (lf 1117002670830846004) (lf 614411) (lf 614411)) (node (lf 9002857885867424759956) (lf 1130534359092019232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610177982670) (lf 7969822183543728963604) (lf 122610177982670) (lf 122610177982670)) (lf 3482023)) (node (node (lf 18143619768341) (lf 1144040761672384570) (lf 18143619768341) (lf 18143619768341)) (node (lf 17047216314) (lf 138003608305758) (lf 17047216314) (lf 17047216314)) (node (lf 1126030764498763946) (lf 738678306798600224) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 136350984929304)) (node (node (lf 6375596059) (lf 1117012567777820744) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 747672310303211528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140204511576254) (lf 7010555472807673069606) (lf 140204511576254) (lf 140204511576254)) (lf 100066027552796)) (node (node (lf 12483657899) (lf 134699301863432) (lf 12483657899) (lf 12483657899)) (node (lf 9003002017000365523092) (lf 693631313797922828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359035) (lf 1026930672914726952))) (node (node (node (lf 385055) (lf 136355549446196) (lf 385055) (lf 385055)) (node (lf 101717107859607) (lf 137999849930790) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 7231844335302459260950) (lf 7181492323) (lf 7181492323)) (lf 119852807421963)) (node (node (lf 84628054252200188107210772) (lf 116561923440716) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13758963909) (lf 6051198663690790535176) (lf 13758963909) (lf 13758963909)) (node (lf 1080995317913796814) (lf 828750299346173984) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15704342552)) (node (node (lf 55528357437477) (lf 139654621397068) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 828737105206640648) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326221) (lf 91264834388006) (lf 3326221) (lf 3326221)) (lf 1117004868243521564)) (node (node (lf 97318390292621) (lf 1103483073171226636) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973401685) (lf 6789167508031340363788) (lf 5973401685) (lf 5973401685)) (lf 3162443) (lf 131956831207464)))) (node (node (node (node (lf 1155209) (lf 128654404042796) (lf 1155209) (lf 1155209)) (node (lf 11215841098488869093392) (lf 1103483073842315286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1558297154224275482) (lf 6789095454835348815892) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359067)) (node (node (lf 11879456905) (lf 1117019163639726134) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 134702523088952) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 882787995705966614) (lf 61029808136231) (lf 61029808136231)) (lf 774704900767711256)) (node (node (lf 15944730714125) (lf 16107880534) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 6051225685288554807304) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 747687703466000420) (lf 2056371) (lf 2056371)) (lf 139652607197208)) (node (node (lf 26940786663461) (lf 136355549757530) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 6272559594774731063308) (lf 16040845519) (lf 16040845519)) (node (lf 3277083) (lf 909828285167910968) (lf 3277083) (lf 3277083)) (lf 981879282806915112))) (node (node (node (lf 22541666230281) (lf 112162266251316) (lf 22541666230281) (lf 22541666230281)) (node (lf 1387139475112869908) (lf 1103472079396962336) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853197) (lf 720657311219318804) (lf 14832853197) (lf 14832853197)) (lf 3424615)) (node (node (lf 116560313417877) (lf 1144026468021010490) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685107373) (lf 16844980294) (lf 12685107373) (lf 12685107373)) (node (lf 1621353596925313064) (lf 738675008263716890) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 109955994943512)) (node (node (lf 6936696433977169445004) (lf 16644882534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99135754527527676485877828) (lf 7231862342004387381256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2056427) (lf 882795693897973796) (lf 2056427) (lf 2056427)) (lf 1035913683047612444)) (node (node (lf 31339370061833) (lf 1103469878763061256) (lf 31339370061833) (lf 31339370061833)) (node (lf 12544182333624451366932) (lf 6493929530858903093260) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3457325) (lf 6979977286) (lf 3457325) (lf 3457325)) (lf 13690830888))) (node (node (node (lf 9887797112474236461066) (lf 1144026467618357300) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1499191) (lf 1103486373316771876) (lf 1499191) (lf 1499191)) (node (lf 1144036915530088654) (lf 882786897804951572) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3506547)) (node (node (lf 31338296188951) (lf 136355549495354) (lf 31338296188951) (lf 31338296188951)) (node (lf 5033730115) (lf 5903588682303826657288) (lf 5033730115) (lf 5033730115)) (node (lf 1648378493627318350) (lf 7453232291282698944544) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 136351521865752)) (node (node (lf 1318945) (lf 1144042961635197000) (lf 1318945) (lf 1318945)) (node (lf 119860593524939) (lf 6494019600652427411464) (lf 119860593524939) (lf 119860593524939)) (node (lf 3318163) (lf 792724800862027814) (lf 3318163) (lf 3318163)) (lf 116558702215196)) (node (node (lf 15704998059) (lf 137997836943368) (lf 15704998059) (lf 15704998059)) (node (lf 103367511432038939215151174) (lf 6125039685380314759180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522875) (lf 1026932871938015272))) (node (node (node (lf 1687696) (lf 116560447045686) (lf 1687696) (lf 1687696)) (node (lf 855785096552530086) (lf 1130534359494672422) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 128658297356515) (lf 720658410730946582) (lf 128658297356515) (lf 128658297356515)) (lf 327691)) (node (node (lf 50031738724379) (lf 126457528238156) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 7231790284410349322248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974510) (lf 882793494874718240) (lf 1974510) (lf 1974510)) (lf 954873077803057176)) (node (node (lf 10773348927599102173218) (lf 1117019165652992084) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120960038027404) (lf 882780299124572168) (lf 120960038027404) (lf 120960038027404)) (node (lf 3260687) (lf 999890383721447462) (lf 3260687) (lf 3260687)) (lf 1117010365801742364)) (node (node (lf 846773498580123812) (lf 1130514566540247052) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5973401625) (lf 7231952416195958210572) (lf 5973401625) (lf 5973401625)) (lf 3490125) (lf 17047683112)))) (node (node (node (node (lf 1220749) (lf 8043699245025388494892) (lf 1220749) (lf 1220749)) (node (lf 11879678096) (lf 1103472078994309146) (lf 11879678096) (lf 11879678096)) (node (lf 122610379350171) (lf 693635711844433940) (lf 122610379350171) (lf 122610379350171)) (lf 3490139)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 1130511271360757822) (lf 105016045559979) (lf 105016045559979)) (node (lf 131407143526567) (lf 909809593470238742) (lf 131407143526567) (lf 131407143526567)) (lf 918820090991050776)) (node (node (lf 1279038238836817932) (lf 126458467762266) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933166964745) (lf 6493974564656153624584) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126034062429536434) (lf 6789167521225479897124) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1053968763756265496)) (node (node (lf 31339370061863) (lf 1117019166726733924) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 3490077) (lf 107757508804676) (lf 3490077) (lf 3490077)) (lf 954862082686615592))) (node (node (node (lf 9740205152083120300038) (lf 125356405981236) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103916265447603) (lf 1130507970812559392) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832738461) (lf 738671708118220820) (lf 14832738461) (lf 14832738461)) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 8412697184591615311930) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 138002265931850) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 828747000811290650) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 126450682626072)) (node (node (lf 8117414155484147122316) (lf 2031856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490487432) (lf 8191093033839028895752) (lf 13490487432) (lf 13490487432)) (node (lf 2056381) (lf 8191264186018032074788) (lf 2056381) (lf 2056381)) (lf 7822194192156302082076)) (node (node (lf 89464347826474012186542088) (lf 1130496974085505032) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119311307530437) (lf 6051225687487578062860) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309873) (lf 118754235842640) (lf 3309873) (lf 3309873)) (lf 15301640232))) (node (node (node (lf 95118293082253) (lf 8634031088580233429044) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 1103492970386636836) (lf 30239992635415) (lf 30239992635415)) (node (lf 778273) (lf 81370840432660) (lf 778273) (lf 778273)) (lf 3187075)) (node (node (lf 31338296188949) (lf 117661166649416) (lf 31338296188949) (lf 31338296188949)) (node (lf 46734412161093) (lf 6493884492663606050824) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735787) (lf 765699902952259616) (lf 140203907735787) (lf 140203907735787)) (lf 139650459451416)) (node (node (lf 10805805200) (lf 1117010369022967884) (lf 10805805200) (lf 10805805200)) (node (lf 128657491869899) (lf 7010555456314998652936) (lf 128657491869899) (lf 128657491869899)) (node (lf 3227913) (lf 7453313359374526644262) (lf 3227913) (lf 3227913)) (lf 126454307012636)) (node (node (lf 24741897609229) (lf 1103466580496564236) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748119) (lf 7231844329804901122060) (lf 119311441748119) (lf 119311441748119)) (lf 3547567) (lf 136353669611560))) (node (node (node (lf 3288473613) (lf 128655075131446) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 138000118366250) (lf 1515577) (lf 1515577)) (node (lf 1603338648727339044) (lf 6789140491931134230550) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 12482723851)) (node (node (lf 85232590957989897477251082) (lf 117661971955796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026937276964864197) (lf 666607518621007880) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1974448) (lf 909815091028377632) (lf 1974448) (lf 1974448)) (lf 1026932871938015256)) (node (node (lf 15369412773) (lf 1144034166481567830) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 972852292208869384) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 855780693203468336) (lf 3162391) (lf 3162391)) (lf 1080989265364287516)) (node (node (lf 846773498580074636) (lf 1130525561656688652) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311441764553) (lf 882782499758440460) (lf 119311441764553) (lf 119311441764553)) (lf 3293521) (lf 8633886968994110799916)))) (node (node (node (node (lf 1613973) (lf 1117018063456993324) (lf 1613973) (lf 1613973)) (node (lf 3691421747) (lf 1130500273828397082) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 6493974571253223391252) (lf 122610245066907) (lf 122610245066907)) (lf 3440993)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1130525565012131902) (lf 105015911211163) (lf 105015911211163)) (node (lf 130857387704486) (lf 6789122479731647971354) (lf 130857387704486) (lf 130857387704486)) (lf 1035913683047514136)) (node (node (lf 103914654638235) (lf 17047437402) (lf 103914654638235) (lf 103914654638235)) (node (lf 44535120437257) (lf 720650712538939400) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007221) (lf 7969786163542802956324) (lf 2007221) (lf 2007221)) (lf 139653681070104)) (node (node (lf 57728185999399) (lf 139654621593700) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (node (lf 3162407) (lf 909834883848290372) (lf 3162407) (lf 3162407)) (lf 136351521865768))) (node (node (node (lf 13422952585) (lf 16644472884) (lf 13422952585) (lf 13422952585)) (node (lf 103916265447573) (lf 134700912476192) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245099727) (lf 747678908983590932) (lf 122610245099727) (lf 122610245099727)) (lf 3539307)) (node (node (lf 1491095) (lf 1117018064396517434) (lf 1491095) (lf 1491095)) (node (lf 1432179320012783646) (lf 138003608223824) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 131407411962027) (lf 6493992592248802672672) (lf 131407411962027) (lf 131407411962027)) (lf 810742494416699416)) (node (node (lf 4228128799) (lf 1117004871196311624) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 6789149491433807593480) (lf 1663051) (lf 1663051)) (node (lf 137455329837244) (lf 999889284209819684) (lf 137455329837244) (lf 137455329837244)) (lf 8412526031313100505116)) (node (node (lf 90068884478223274941366282) (lf 1103489669972656136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 7010456379322219577356) (lf 121510330671253) (lf 121510330671253)) (lf 3473717) (lf 2031656))) (node (node (node (lf 13758734477) (lf 8486484157588052852788) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 1130500274633703462) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585318751787155488) (lf 6051252714582900473878) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 2684551179)) (node (node (lf 48932092846101) (lf 128656283091016) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953868503918762827842) (lf 630578721601978376) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 140203907735759) (lf 828750297064472608) (lf 140203907735759) (lf 140203907735759)) (lf 14362001432)) (node (node (lf 2885984291) (lf 1117018065604477004) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 792708308187611144) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178765) (lf 828753597881057318) (lf 3178765) (lf 3178765)) (lf 17046929436)) (node (node (lf 1351104630041640972) (lf 1103472078054785036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 999917878962176150) (lf 7969714092754625363980) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227975) (lf 1053962166686400552))) (node (node (node (lf 5435957257) (lf 7822320307239519846454) (lf 5435957257) (lf 5435957257)) (node (lf 31339638497305) (lf 138000118644778) (lf 31339638497305) (lf 31339638497305)) (node (lf 134155788370116) (lf 6789149499130388987926) (lf 134155788370116) (lf 134155788370116)) (lf 14362001415)) (node (node (lf 12483526811) (lf 128657088397396) (lf 12483526811) (lf 12483526811)) (node (lf 98531217821732469624815622) (lf 6493929528659879837704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 679987) (lf 972865487422292000) (lf 679987) (lf 679987)) (lf 963886874261880856)) (node (node (lf 88858040197222780681601030) (lf 1144042962574721110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 74773770665992) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 7453367412465659838520) (lf 3293463) (lf 3293463)) (lf 1117019161894895644)) (node (node (lf 7449485359) (lf 1103472078591655956) (lf 7449485359) (lf 7449485359)) (node (lf 1117012018962530504) (lf 5903633724897170210836) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3424597) (lf 8043618180232095678508))))))
set_option maxRecDepth 524288 in
private def p22882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3844021814705763a64012806b0ae218643228a7714ba123c2694e558a5e14cc0e78a80918f2af4285852d0a66127c72a88c69d2f102c55b807f00c62af470881470086009471d8a79040a01ac2b786430ba214b42998e1f040a051c74b40638a6214bc75580629d63382c54f4aa786ee00941688aa69c2b0094553c31305f9018e0318ab9157e14b42998eb500c62ac4189837700fe010c01281451c7629f4101806b0ad2195c2f8839306b60d74553801b13ed143629981ce859717c41c940638a6214bc16583570a5a018c75842cb9c2a018c754840b028e010c1c68aab05961432754c52d0a66284671d82c714e5018e298852f1d563aa41018eb70816051c70a8043004a14b42978a11156e026403f837b00d615ac2b686590ca616342d485df01e63ae455b837b00da2aac18989ef00c606f23fdc1d50ff53ade70a85310a5e3aa41018eab0816051c02180250a5a14bc55b807f06f601ac2b686530bbe3adc75cc4ed090e2aac1bd8025062610f41804eb78086102c55b807f028e00941bd806b0ada194c2ef856b0cb216a42c6806d15560c4c4f781bd00c603cc00482fb079603024f7c0250016058417e8e8914d1018e084853503a227bc0318eaf80360daa4f7c5350a5a14cc1b789ef009622ba70aceaf0a5a14cc70a8eb5858e2a7a758c40b1d613abe2978eaf0a623aaa757ceaf08163ace2968eb18a66387e1638a9a9c2b14bc299828f039e29f2165cab706f60b2a546c08b09ed0b2e012852d0a662a6c55b8e1500fe0b2c546824f04da29a41008161033a387c0354eaf851e3aa2756c08900dd3aa620585310a5e3aa4755c38d06ad3aa62978533039e29e2753ca0d148d284e14788cd8a5a14bc29988cc9423284c2058a109d4b2ac41bd8aae916b009406680b88a1b143421d83e30a6214b429988bd116a102c1e68a109d47398c72e8a2c9d17080c7454ea188aa289a74fc5570be9233625988cc8687080c1478009001603ec1a181c282a703340a9459f8b3e2ad41bf8abc9d3b15a403547fb851e1fea74dce8d03fa29ca74cce990412082c5324e9994de081c5514e97851e0afa70cce1903013a56297852d09da142c24d4e938a6214b448f4e91804a064c01945b58aae16d2737ce6f143d3a3e22a8a7a9d1b080c0fc8a849d17082c5404e89890e061a714c0251d0e18642d1817f000e38a2743c0250ab600ca708c3891c213a161ec80c09d0714bc29981e7039538be147806b1c5e03ca740c08b042d39fe0128073009a00d473ec5570ac539ee14781bc9cf30e6c21e840e9cef01140de4e7589ba1262739c5370a5e14cc2cdc1cf03e9054e012807b027a054c05b857b0b3539c62fc85d50acd39be50c8e6d811607b410b4e6b8122056a2a6c6190a99196e0d38a2a8c23196c3084e699c1a28822fec65b0bf9399e110822e9ccb08841494e638a5a14bc49a4e61844208b272fca9b07062a8a72eca1d096628926e3cdc71359396e296852f071e395a72cc38f0895395e27b84e88b4f195c2d349e19cae27844f14e5783b2075452549dd801e27722abc6530aad16de013806b0b6e02f22e3c65d0b8d268624489a093c3074c4f04e5594d2123c55545618cb21582711c5011c46188a729c13b021a3946035804f0ad2195c2af4e4f8a6e14d40078011026d167e1c183871555152e2a5859e9c9b15b40354e4b80d615a42a5c54b0aa600da724c06b05fa15b4723c6530bbd299e014802b14cd39161e584488af7194c2bd4e438a5a24e22dbc57b0ca615b22a7c54f0b6d39062858499030d38fe0218045143915de32b85769c7b098c0c2458f8c86163a71dc5331c7314bc0e74e259c4a167a71bc143016d38ae08e8e2a9c6b195c2cf4e338cb21632718c6570bb538be2c686590ad538b61c5844a9c3f387c2b84e2b8a6614c40814e29816e00cc713c5771c4b195c2a945738cb215ca711c65d0c913886299852f0395387e0bf8e1d8a9e168a70dc265017d38662d1806b0a9e15c270bc5310a5a112a70ac5330a5a09941624e1382c205fa107c20f00d616cc32b8568941b042c08689fb941a005c4fd4e11870a2ad2707c50b0a06004c00a84829c1b14cc29881069c1714cc29682c68a8b136c2a24e019c02171a295c51d07f214aa704c51907fa149a02cc05906e5381e07781128b77196c2dd4e058a3e38121e7c52105f20f3a702c225048d380e28c839f07f202ac1e145c58cba1712700c65d0b7137fe1cc83ac8c97192c2804dfd8b2617fe32a85fe8c1f183c32e85908b0f14b42a245298a3214a22a8c5510b0d37ee20782930c2f185c31085cc9bf317ec6fbc65d0c1d37d604882169be714642934df1881e37be28086130caa192a303c65d0c0d37b629981c9054d37ae2c985bd8caa16f26f4c52507de02d41e84de7885e0d341b54de5872e0eaa6f1c1c91bbd07a60f481c69bc337845be831116ed37866ed8b7f062a2dd2154c533055e0aa26efc5330551377603681569bb70c9c1878b788afb190c2be4dd9855a089c1224dd787160d5a6eac4ef1ba70e3c0374dd1811a055a6e7c815055e229a6e6c813055e22926e5c5190a553726048821a9b8f271420589ca9b8b14342838dc3886e0adc29f4dc1886e14fa25cc3410971189632d86249b7f0d042094dbd8a2236ee0c2849a9b7310f41cd840c865f0fb41c882f9065d) (q (ReplayFast.packedGroup 6 0x14c429989e513ee102c0e187fe8b3f14c4299835d0ffa22ac0ea840b151115c629b81f30a6229c44f18a7d14f6102c1ae88170387004c4f041bd9d1e29f20a6c6d7028a010c01789b5139226dc4dc8029010a0ddc147816100d615ac32c85a9037a07540e989ab003226ca079c02f1396272422a89b0806f14cc71c850b0a5e14cc07980371d46051454d8a6514e62a8c259849f1532384c24780f1118100de0e18a21006e05320e1c037028d03ce2f489d91d4603cc2b880f7811e01ba079c9d90bd203cc52e857081e717a44ec80f315360a3c46340f393b2142c71f85e90ae2127c534852f0a6603cc5328a991546123c2598e13118203bc727877c81e7299c1ba85310a5e14cc14781c301e622e42598a47010601ac2b586590b1a3a9c07b41c38b3e2aba079c28f14ce284c1ba8a6f148e0584041806b0ad619642c685a903860d0450680f3012e394c4fd4571805e142c2978533136a26f44e289d1051e12cc24f8571138527667358a691422289c50a808313b23a52508ce950bd229a41c789d9146e2a045088a4301063842540cab7010628f251bca9d010628da508c40b142129de01789b1010627222f4c5e9005e26dc52ece4f1ba117a62f48e3f146229e4540838314ba00a45348a7700d6020c53d4a7795020e0c52e8029005e26dc2b686530bbe29dc1688e2b14f60bf41838ac28bd33a5453c8a7b06ee2974014802f136e29a471f838f0bd201ac03c800f13c517a653c8a7705a2287453e840b06ee00bc4db8e3f0ad619642f4834506b62b0e00a8a7494d329a4101820114c929a67588a7293b30e3c71f8ac314d22762514c455145129a61ba8a6700d615ac32c85a90b1a0e3c036821703a229a41478a6d953a28dc22a8a9e94d306f4003816101f629a42058a6c958729ec5618a7c806f0e3c74a402f9c1600bc01b8e68857f0dfc54c4037806e00bc298852d1c2e38ec72b8e55057e38b40a642bf8a6200bc29982bf1d0528b61898392857f00bc0128e0d143e38fc516807d070e01ac2b486570be200bc5168387143e01f415f8a269cab0e342b748cd871a233270bce171c76383472a4e179c2e00dc2b74e178a6214cc0838e169caf3a3474d8a709c2f00bc1c7806d144e28a422a815b142900de01b85310a5e385c71d8e0d06ae39560178ea29c2f385c0178e969c2f00dc2988533020e385a715ca81091e297270bc02f1cc628b471d8e5d0716114c5144037805e14c42998ea9006e385c017806f012238344ecca291d42285201bc02f1d163a5c017838d1cae14c42998107008e38ec189802f071e05341ba8e2b041a009450e82031caa01ac1ae856913b2195c2a98a2b1cde06b401b4eb1840e2972754c107144138ae017807b00e601fc52089f31c56289a74cce310aa53a5e7068a269d1700bc29885331d07041c5114e578a6214cc0838a24829b05347068a289cab011c18980251c3f01ac2b486570595384e5328aa30a62142c297849f1532123c4c449918a6214b44c84e11871e2afa017c02f1d2522f6298852d0a6622f2561c4551461051e0a28147153d2846298852d0a66284255aca37040628c2535c2011c25284614788bc93df1774468c6590bd1230e048806e8ba3085403743438122055a017c52d0a660d0c017807f0ba100be01785310a5a230c22548cd8a6214bc1ab48c38a5a14cc1a18a110a5a14cc1a185d1068600bc1c58eb311a20d0c017838f1546233446148d1805e0e2c1a1852d0a66387c1ba8043068600bc1c78aa31186081401280f100d615b432985df062614c429682d11ca9230e1a18ea88c8714cc4614343805e14c4296844b005e0e2c1a1459f956e2b0c259859e86870d0c03f807300fa00bc72b8ab7150e27cc7418a1314f5167e285852f0a66190c5354343805e14c42968e2d005e14c4296834306ea112a1a1c59f068623445098aaa91a30d0c298802f0a5a112c1c78ab4868700bc298852d0896167c1018043028a0094035856b0cb216a41a18a13099a15b432985df051e14b42998ab7062627bc0de81d111a22af60368216868700bc298852d0686396455e43438b3e080c0218145004a01ac2b686530bbe15ac32c85a90b1a00bc1a18e110a6214b42258e57871e2b0a708c0250a6214b472b459f805e167c298852d1c59167e01780630b3e38441058145005e010c012806b0ada194c2ef8e3b14f229dc71d80250a6214b41688a7b1caf0c4c72ace4505f5384601780631ca92b26012803694bf096471447ab86ee2aba36bc1fd040e297a2b7c52d0a5e395a031c5310a5a3962017c063005e15bc36b8eb1051e1eac296853311a11eae298852f06ae01b474546d7805e38ec53e4643893e15c624788c08adf00bc55c8eb100c600bc5648e3b142629f2017c0630ae200bc75a80631c2215c474b802f1546010c0a382050a5a14cc2b785d1858e2a722b7ce99004a01ac2b486570be20afe298852f06260e4c1ac8354805f051c021828f057e14b429987ab005e1b5a15fce1104060094035856f0c86174415f4eb580fe382c54e4e998a5a14cc508c2c7153115c629685330ae22842551ce0b154515c60318eb50ae23a62468c4f311a13a2e277821a8ae338ec7088043028e0094745806b0ae218643228a811d12134a75ac07d00e601fc53d8a871d0627ca74cc0630a5e14cc72a81cf00c6) (ReplayFast.packedGroup 6 0x1342310c4330a7d17c603e83290be118661bc8cf08c1b0b3417e460b8a820b222cbc5970a05180e14682c28bf300cc71384c48be30df41c945c58b8a16e22f7c0cd098917b608481588bd300a470c45e7810a28b22a5c02b0a9517960fe82128bbf010473f4037827a00da2edc13d116917661bc8e148baf0ca46ed4033804a00ca01cc025007100d601280348077009401d417f805205fa028c04100a106fe02281be81eb010c07a42ff80560bfa17ec02b05f90136020804c868f011c1a342fb80560bea181c02b06050c060158300830700a40c141818052060205ec027017902e601380b88177009c05d40b7804e02da1a2c0470689013e020804e8693011c1a440f9808603e2079c51901e5175632a864a8ba7195431745cf8caa182a2c2c6550b09170e32a86268aeb194c2ba45b18cae3a722d7c6570c8116a632b85e68b47175c2e7459f8bae170a2cec5d70b6116662eb85988b13175c2c445978c4218322c6c6210c05162e31085ee8ae318842f2456f8c42165a2b6c6470c7515ae32385ec8ad3191c31444c98cba13222a6c65d0c6d15262ea86348a8f17542fc45458c3219122a1c6190c6514d632c85d88a4f19642ce45018ca21402281c64f0a01132e32685008993192428044c7805229aa262c099004e38da259c4351c05127e29685448903146c24042498a3e0922125c51f0495121629784c6890714b42a442a58a660a9223fc52d0a8510ae2968546878714741e144278a62109a214c52f099510962988428881714c421243c98a3611fa1e3c51b09090f1628d8482878314741e442bf8a3a0f12155c51d07810a9e28e83c6854714bc264428f8a5e1312123c51f048d093628f824c848b147c122420f8a660aaa0e1c533054d070629982a2837b14c4215414d8a3e37620a3c02f138504d601789ce826316fc097c6470b5d03ee098853d025d03ce1fd852680d718642e940638abe195c2c5400d801a15342d14037812a031c05b40079c1a001c01b802f135a004c50f8e3b143a14dc50c81ef03a6196c3c54037800e289471d8ea314460b441bf8a21143a080c01789ad1c7e289c5158311006e04d450a4037805614b4297813f010601ac2b686530bbe0bf424384ed071e28a2003c037000e03cc542802f137a38ec5398a9b0a6e14d40098a5103de00440078e4f002a074c50289e900c62a5a079c02f026a26f201bc00714ba03cc14780371c7614c429980fb113600bc72d8dc681f700bc4e289d109e61fea079c0371c7600bc4db8a7914e214dc29a801303de00440078e4f002a28044f189e114ea018e1b8810f06be1cd201bc0071c7614dc01b80f301f6004c0318df481f700bc4e28a1313a103ce71d802f136e003c003802f1c7626dc00980910a6e03ea01bc007005e00dc09a89c4806f001c01b80f3026b003c0488e3b0a6e004c07dc1f5042d03ce14780f3005e270c07d82d1005e270c4e489cf062200ac1478203012238ec71f85030a62142c296852f0a66085c73681d1136612040af8e7b0b56194c2ef82fd090e13b41c78dc70f4e128c45b40fb805e272404885350a6214cc4d5836f06ba22ac6e98dc6806f38ec0178535136e29ec0088013001e393c70780151402292c1b789e314ea0d740878a7f08e61d92003ce3b000e00dc54d8a730ffa2a8c2598aa30a1614bc2788aa10932268454c40379c7614b4299859f000e00dc2b840f180da112a01bc007006e38ec2b7838f001e04d201bce3b029a396c0e14007806e3904003802f0a5a14bc1c784ed090e03c44de8a9b057e2a7451b8a99154200ac168831105fa176c32b85f107260d6c00a8a9681e314b42978007071e13b42438e3b1c7e14c40a280f114f22adc5408aab1576080c0158379062201ac2b686530bbe391418040f1828a14b42978007071e13b42438e3b1c7e03c40478dd281e70dfc3d540f1805e26dc53b89c91386273c101837700560b441888e48800f29b400385e91571001e71d8e3f01e6127c047821703a238ec0de80f1028e083c03585690ad6195c32c85f10b1a16a40e08abf14f6102c1478e7b000e03ea0e0c1471c76190c53e8ac715620a3c73d83110382001c1c9834101f5190e2058e92837b080c0de8ab4893f0dfc752420f841e290403a800f13e5083e041807913b903c60158ab1155e115451d4063801e07d201bc063006e286c50f802f135a14dc00986d7143228740f7818f03a61e2a031c0370086018c54d8a65150a1ffc72f8a9d09e602141078aa314ca142c24f8a991322123c0788642841f00bc4de801314a2063c0fd8029041e074c36b8a728fff14c42968e5914ca2a7c2058a85005e26f40098a51031e1b5c5428a510a6e14c453981ef03a61e3a3fece5b14d91fee017852f0a6626dc14784b311911b5e297853300261b5a3bec08902b51d2e046815a8daf003c73981cc8bd328f422a8ab68b3f29e414788a680c700dc031857189e6390a0e1c02f0a5e14cc4e889b709660a3c45040638a5e14340318a79051e14cc29688a6826b14dc29a853303e604d40e1828f0ae222f420587fb13ed15c6298853314662794544810d08161d2a0e1c53113c628c453e810d08161d4a0a6c02f0a6214cc4db8dc7051e226a031c037029a018c00785370a6a14c429981f306de15c414781c30b3e2a1c55f81d508161ffa0e1c53703e6))) (q (ReplayFast.packedGroup 6 0xa922a5c8ab0a953a361c78541089532a62208a1497930b7451847d597921f546544de1862633aa652cca51bc13a2e047821a9d07377c0f18de28baf32945bf85d717011f0e16e82db0f8525864b782dd12c11ce60ae820702fd1cd639a873905ba1cda3f7c72300621fba73fc3a1084d39ee167835b0689108e21181069ba30c7423982e0991f0acc6e847258e4a323c39881690e71323e0b281670e7d1c96392872d02d61c9a2d0c3e7120505be0ae817f02de149c2d042df86360d841bc82cd07de323c2ee853507e60b7a737c433054d39a61cc83aa9cc710242234e5f884204020f4c29703d139761278a229cb70c346d14bc98222042c5e44e598a2a09d2675cceb063e0c946d74e57885e0dba03ac11100ea013a72ac3c91ca714441534e4f96362c7c1838b1c9c6f0c4471b4e4983b20142675cceb1b2d391615881009c8718142cf82349c7314541f14ca5994a38e26c8c3131b2139061948d869c7f39f47484add96f60d7c56e4e3b81fa08a41524ceb8656366a674cce9062633aa652c313063232925bbcb771b320c946d84e399c720ca41958db09c7336b41968dae9c6f0c2c5b74e2f88d2120270cce191699370628f8dc094bf081c52f4ca5862e36da5ecc13d17092f0e5e18ca5021e2f625e1c11102162f0a634c577016d2c3663480c9184d0186030837295c70b441a24acd95562b94565810d15c52aae5558acf021e2c32555c11102162b321d7c525072e2aac1d748ab801622aa716c2e10a6a1552631c0a1076505f6748855302fa16c23fdc2cd0ff52d760c7819316b916d62da82109807087c0b484631436148c7114ae1819e2b82580c0c716012ffe5ff80e1019a03546014bff98c630840688bfe98c7032406d8c629c572c1c0638af29c4b0eec29f4e19831e2d7a50ec2b71439385e06680d5180938561928cfc9c27136c24e4e1183362caa707c2ad0a7d370615a8dc09c1b2c4c0cd8b1699a706840d98cca9647334c59181a11a01382e0f182169c0710c429f4df198862bac0d08c3a9bb702846da8dd994ba399a599cd0f03422cca68dc1990326346a6e8c17313f609126e3c19316fd36d60508a189b4f156418980349a8713042618498857b04fc15e454b8a960602684c2af054933c62188138991f0b3418482fa9847336c0cc8cd4982315042764c0f83fe01dc7264bdf883e041a5eac2b11b8102f60a480bc887f10bc1a5843e978f145c5dfc38d097a0d425dac56d0c292ec62a685b8958f030413a4ac3844603bc6f84115881e183c08a4abf89b611fa55dc39f0a2d2ae616d8ab788ca11d255ac3a307c50dc61a68370956311a41e44a1188ca284425a4a0188ca11dc500862c955f136c277425384a63422555c5fb0c0e0f42551c09f14d52a8615d8586953f026c1d64a9d87f6372a54dca9b176a0d6c5d84a9b86ba0d7c6474a9985ba140e2818a978b1a0eaa544c58d0a052a1e21b836e950b3084607810d17252a0628e853e94ff11dc53ec5690b7d29ee10f822e94f3306c0868b8a94ef2cec0d68d4294eb119423b4a7388ca06ec25b4a7186821032537c3f31bfd29b61fc8df294d70e5c1f583ac94d311940dd83410975299e1cc83f301420eb4532c22f14bb167c30245cb8ada172a528c56908e928f60b38a1a93df28f44f78c23021e2f5251eca3d1941292e1d18424948f00d473e8050948704440858bc69483135c2794a3d982204445df49ef821604345ca47d5821e2f7a3e5ce27016d1f163ea87cb05b21f121a4c37f05a20c0c4f78348947706cc0cb8d5e82db064c0ae816c946f0a7c07f4a3383c6071a0cbc19716be06746a741978362065c0d78b4c93730e8c4dc4a3188ca11ea516c35d06b62e5a3d5c7ab05f528ae0448b9c94530c4c1804a279d3e0e4a0dfc05b03e5057e0fc815f03a606fa512c38709120bf2511c29f0585288614f81c6943f0a046e54a1d886e018409c4a1b88c611da50cc39707ce0eb250ac3a3084d284e1d082aa942311d4506c5c30c71281610f8a018b3e08b24fdc513078927de21683a1078527ce2fe862508ea13ec1d549e987420a9a4f2c1730495278e17489e1873e0afa4eec51113b312044e8c0210791273e1cf83c29397089412445ad8a9a16b24e4c1c505512716235828e938710bc1a6840a937b10c44dcc0fd084d26de021804711720e6430985ff075926d629a85f293670e8420549b1855e14fa4d6c0ab049526ae051811693430714242499188d61202464c1c50381231e2b586149183088414a48bd88ca12ea45cc399082522de01485e11c8e38747268003030122d6217842491570bf474c8ac8902f15dc2af42bd83fa0af23ffc07d03660c9456447fd88da0a3a3fdc30d05fa1eae74c8034887f10fc1d1840a8f4f107c080476587ae102a08dc11b01fd1b5e03c836100a1126e275849b09d1197632e837b070a369a32ecdb506f236a232dc46f0a2d196621a853e8caf01141018e2e8b47168c148465589be11fa329ce2502fd194618f8361006a193e73e804e8c9b138c23f464b8a821132324c46b0791191e13282c28c8b135c1514643859a0bea320c4d900dd131612a84c48c6f0e3c31b463b84d6145a2bac04d014a15d42b1449b88da126a31bc54109d518d611082908c67093c161462f88660f0a314c5190a7d189e1e680bc8b47168c28045458a8a) (q (ReplayFast.packedGroup 6 0x2014232816b096a28340f0429984ae16b46e2842f08fe133471b8abf037e14cc19f87f310ae215441384670a4612d431c85c30ba60a64429851b0c7a14fc421872710a20be424884a50f2d0a6655f88550b4a1e5a12bc5ad1b8a10bc283834b0a66106428d863d0a7e1c9c12b82990eb20f4c4994299957e1d0c422885d10ca0be42158ea90532007403784f70116230c39f879c84af10bc299851b0a7e1c9c23f84cd0a0e38dc55f833f04ae17543a8875707d21d1a2eac5330a3614fc393847f099a38dc55f83d310f624bc10f84670a4612d431c85d5092b0e5c48843e988ce148c10f839714150f4e05185330a3614fc21585291be60a6413b83e5084e144424083c902c60b4c3b64257885e14cc28d853f0e4e11fc2668e37157e0cfc41c8825106620b42338523072e0be41f484b50c72173c2e985d507a6095c24a473f97861294629472799520a6421544199b8a10bc2d68507037e10643ac842f08fe1334283833f0e4e1cfc23284b50c72170c399816b03c11cfe28387548e4f2afc19f873f0e621d0423284b50c72170c2d28726883316b46e28e37157e06fc19f87f701461064491880f125621dc0b584630a46087c11985bf0b7215a42648a1b072e128448688df01e624ca20cc0a3085e11fc2668e37157e14cc20c842b0c520a64213839510c2248443a84670a46087c505ca0b0969218623284b50c7217fc7604829843e148c26444198146249c23284b50c7216f4409841910f51fde71b8abf1d7a219441487f710c205e43ce818b02ce128c0bd8d149d7b2afc19f847f099a20dc3f8883908ca12d431c85c30b4a1e52754c2f3078d16b62d689049b9f087c11645ad9b8a06fc2d6875f056210bc07e8427142b14546f1463d885e18f2433c5131bc516b66e2842f0b5a18f442080a3021223941f88dcf142a03b4057815910ce1bb26e7ca3f1275219e0a88ebd10cd28fe2008df28c7b0b941b9800f147d16b66e2842f0c7a1d7c283c533056203f428341e188ca28c4169837309de13dc02484cd041a12d42d681e08c7b18f449a48239d5208ca31ec1bf1b8a2104217892901460cfc411816b1276373c232863c9b9f3b3411a48238a660a344118dcf0c5118f631e85be9daf29946da4ed58c0a16240754ed3816a3b46302858901cd1e6e253879a9d9f08b413c87b08c7b15b431e4ecd84ee14a2764c08f042d18f631e84b49d3f10c41588e9e9b8b0d442e2c38d09dd096e036825a8a0f109c20dc5070a7d10660b5821f0465096e10b8dc4837f0abc2998039083206fc314841b0386377c11482c90caa0d420dfc903037e24ec2158e37057620fc3ae8abf014621ec497821f0a461efc0bd827904b6171453d4ec7896a133423f4ec382d21efa75dc62b0c5a167c2c6823309fe0ec231ec4cd09dd162e2c683b2883300e4157858b12061064482458b807206fc1578ebb08323b0c49a81b9067e210449488bd0c7218f42ff858b1d8d3a9e1148ea69d8f1d7c47a80a305ba3b1a75dc9331d923aec0df833f037224ec41f8e370eba028c497887b08ce12ec31c85bd14f63b2e13c87be9d9306e401c81bf067e24cc41f88f31d92028c3ae4ec9924e22f416e86390c7a17fc2c58ec787663b1622c83629d8713dc0f18481177e13ba75dc46902ea120275cc169143510662998519085618a423f829b08322f1a71bc2c10855329616e8de4837f10c407e8e36807300e415784ef071a17440df806e8c1f183c45c49b18a6626c24d7c52d0a2d1a9e4d78754807300e435381cf194a10dc15b85330a7e146449d46178c2e0a52353c6a7194a2412353c6a7194a24e2353ceb91d761a9a760c3ad1d7f0f946f946a7815e1a9a75ecc27060e30a2353c1590ebe1a9c3768151185a114c6144ebb8caa0d5a75ccca510813ade1458a4c9d6b13fc1164eb38b1a18aa758cbb508253aa627f83ac9bf336e46fc8a189d4f146429985168d4f028c05086a6994b3aac23f43a5874a145a2ebcca50bad3a961cc88b91bf20eaa700c0a301421a4a30dc45f1bee186a307c60f135537161c684f2807300e46e281ce918323047008e609b8b10bc07e8dc5084d00e601c8ea5039d168e110852108c6168a752c42f1c6f109c283853113612b161798a4582ea0f1251fc2e5066d282e2ea863893fb0dcc01081f6935f0544371486781460ecc6fe81128edb390c1d940398072073a028c3f107ce235a01cce37085e0d2c29882af0a7e01bc038851906b207441b9801f004200540fb8091042a29144338ac500a2158c2ab89fd14161db404e8111147e26bc51781ad065600e2505c51901461e1a4feca0b141211544fe4ac593e227d422a89da948b29145628455158138de1a581e7146e10ac27b84e91c6d3a8e28d853e9c6f13cc2418938947700b451d4657828a195a6d3c07f1b4d334e046803e9847334c6114c0f8082303a109c0850425179e1be85e69a37067468d4abb863238da1b8c42f06e1194628e8aba8bcb01e432840818102179274bc42d1d2d39ee1bb8e7a80c310dc03049b9886226e201bc027006d3a8603980508c4b089c31244bf897e07222a5c48f0a953a7e07e84270a2a377a74ec043008a230274dc16b03bd3a5e07e8e7e9d2b08a41374a3d87ee0aaa312c2ad038116962518a3c836f128c0b381b7143618942d24e8f84be0622455c227055a) (ReplayFast.packedGroup 6 0x14cc32c83d286c7231c1b145c58a4a0e6c6f743d38b8a367c4028f2305620f4c48f88410dda3c5477e878e87a717146cf88050f460f4c43b86e710763bf448c43d38f4617146cf88051e461bfc54e83f107a63bac4018edb0db23bf443543d390e61b8441a827b07a51bfe4028f231b3e17143d1873f05623c84294827710123b9c14e86fe90133714417473f91d621cc48388090dc220d416e83e713e517166cf88051e460eac15882271e2a1e8c39f885301e61712429c46501e60fc4429839907d228543d784a711a5214e77d88ea8e7f378c076873f11e2243448c83e71d951cfe75f873f07320fa442986da8e7f23ac4838df905ba0e5c39f8bc8942b28543a188d29b3f14cc28c88ff8562380a402cf23120a23fc47388050f4621bc6cf883102d6087c75288f91d9e0d042df85b90ad237dc5188db905b223dc07988d49d4b241479189bc9b3f24143d18f2311ce23fc1d582b1044e250447c897506823b7c07988d505ee3a9416c8d9e9dbf3b7c0768de29e4714cc1588f189e030d047804f2190ca10aa49ec435015624f237fc2b11bc6089c37f4ab9856203f46f1822913722ae2193c169064d3c7e1cf83f91e3b02fc1f045718ae218aa78dc3f9139d37be6f78db89e3310dc3144f17850214a2773cee707d13bee77d88d89e2b23d448f89350dda24141f983e89e270b4c23d4f1188ca12da532ca6508491aae0b386aa836f05ec0db43f187e23c3e1f986d89e1b023409c4f0b896e119423389209dbf3b7c47c4f098b76160a783c5871e0b0e3c2154f03873610f473cce7909920f42780c8b91dff2ed425a4ab787623acc55b4efd843e09ec5334ef98942286a77ac34106c53bce0b58dce90db23b446d8edb1245200e46986db100621b41f882db13e7028413d8ef28de323ec77c89148bc723b41c888da8b8b171437888df0dce23c43dd8ef5072200c44f985e306613bee1c882d90dc237e43da83f508f600c4253862b0ae20cc277cc42d01563bde07e893c9deb237c25387ba8de30fc41f986f09d4b235425387b087d30d0416e8e691d4a1804076856d07d2377a50ac3f10e8126f607e8431142a26f4212844306a13bce0b5876c953b0a0c54e4edf90de1b7447b85078736141a765c923121a0b747658e789bf320240b387b492830ac4113886181fa378a429c86d11d2141e21e85071cf1209e00983368e870b743a143ab90c225044828edf10a625044138df907553bc6050876c9bf3210449a891f11ea0d0476d88e501e6244c6fc8eef81421bb2776c2830a51371636d886d043e299a1e9c873106a1b846e2821f01420f4a775c82d1db620ba774c5211d8b0e5c28149419dbe0eac37fc5290f460a0a377c6ff12820fbc3774827856203f421888271d8a3af428a8a6f08493b9e1f983e70dbd3b961fa89429dc7133421d847e9dc313246dc4edf8562089c76b4edd87160d4a76ccdf7081d1bfe1f683f50dfd189616486249daf029c0bb824a9d97184c2ff8e688b17087c0b2858a942b03f41588a149d8f10ec15d842a9bd30e6c21e8de89d8b03f415882291bc53af616482a490bb028476b43ab90ba0eaa55cc2c91bd92176218885c94df0e2c1a843ab875620fa42ac43b1d8d0eae48e8853075624ec3d1885491030284537485590c20ac448188f3126621ec1cc88550682087c0768dbf0c2a15ac44082d31d8a3a92440cab11102148c497485585da2152448c4df09dd1e8e15887a2910321541e480ed08c237bc6df47eb88d20f121d5c83f1d7a214c76e891d10c223cc4408bd507320eac1a08ecb11c50eae10f894d10420b5c1d586050b3e1fac116827b0e391fae0b287ea91030e64448888115723b6276ec86112053b6e1cc834107e23b2e16b83911d953b6616b839106823b2e1d583630ad61802760c399081d3af61588e9f8f4624ea6e2c8d905ae23aa649c51b08d2145a4dcc44113712f561f98a9695730fc44404a978dea0fc43814a6587161132505c2f9192525d61a984918716124249ec2b10ef9206e36383ef103522260368446910f0ac46f6487f9d9621ea3bec1330efa04da433c2831b951e8e11482c10f452196223838f0b0d218621a885d8562146c299853e90af0edc6f9485590ce0f22429c51b037d214611482c10549211611482c10381210e0078336904f072474f45078c26173c6f444c98b9e184a12dc151022500e601c825b0a0e132212dc039085a147441383511362096a413c039074210b417882a7002e0dca412c4ed09dd141e28e84331362141a3fbc03101d51e8e0e481c08f3b0bc41b9478f845221f2193c16b0f1d0c861938321062a365a3cbc51303811d5621683a10e8f008400e82a68e871cfc55b474185b62ae439fca970c551c9e16e82568c7b0e5c4ba45d582d605a43c54059886e01622e2c2dd05b624f22d6c0a10759162e13c822c837f14cc5ea4039807206fc283c25b06ad00e60df8039099317141a94491871a11fa20cc0bf07c50fa60dc88bc87a729941d94299872e132212bc0a31d7628c20f0c58b0c5506fe2998dc5085e16b423f84cd04ae06fc28d863d0a7e1c9c47f8e37157e0cfc0f088fd11aa23dc233852305f212d431c85d3092212943d841e1867e2224443887f08ce148417c84b50c72174c24884a50f4506fe6e2842f0b5a0a6412b847f099a06fc19f88fb11fe)))) (q (q (ReplayFast.packedGroup 6 0x30665cf8c19021a30aa60ecc13021a309260acc27021a3052606cc0d021a30725decbd302162ef262ecc5d0fd93bde3f2879f02d61e4a431c16502ce218a62ec99d0946269a05cc1b30075026604c80b89813315c1898c52980303346044aff88120402570c13f18b9035e06b8ae095d7300457f8aea95c3053c5ff8ae115d92eee02280431775033e06380cf1725094663b825118e13bae45b82fd0bd3001400585e89dcf1b7c0a887509dcb1bb40a8875e916b0d3445a4edf885a32a22dac07d0b6a2b2276ec37707253b6e156824a9db314c421886289dab3b541d94ed787160d3a767c43306e53b2e22088869c97009472540f5812e042c03d80f518da00d26e8c35b1ba10bee1bf82d105f53a9604b813b01e9189e0a58626902f01d440b803689d313042744c0181aa03346004e9f88d6121274bc4d7090939fe2168e7e9cf3399c729ca5d1431392603e8ac89c6710c477b4dfd89820d426fcc9b1037137be17483c89bdb0e8c22083e29bd703240638b249b8b135c4e24c85816a3212464c2af11911ce672983c4801b05740068738842707fc1094b09818e2c2242ac43110a91e3e219878e9b7f0ad476b4d778982073a590c0771c91284e1568b2082fb10b45094029805205f2584c13d16111eae18f80348bb703346d383130afa176c00487aa9aeb0acc29f4d6d9c0e37ac73344df89be01ba6b1c34b081534f61cc809f075a37f47034d1b8036007c07d4aff81aa031c57f4c6d9c661552603c3a1020d2c0669e8b81032635b20edc1bb03b52bb65ff8b1916022bb254ec1bb153a2ec65d884b697ab0e8c28b4bc983760a425dac46b13b113b6276821693a3144c4e84b21844e091a57ac513090126f64de8c2b15ea03346034b09812a02e24dec9bd1612035463649bd818e0324590496d818209ca401c46b137918f6401863d12d92d563e483910fa52ae674084f6953f081c70f48eb91d62cb468d8d06953b05947304a9786220cac5b049bd838e10a2276c06d09d9221e1d1888691d726f447544f589da13d250acd7716d206646b14a0b849a092c112828893e72f547728a96937b06940c78b3e92d302ac126494196ce35d40cc8d5e927b145413746ef80a21bba478c70f087a1c2a475cd451a362d5213ec83f0f7e09fc37541b190f61efc13e86ea832f065c0da81b1033e2cf2463c52f0a7d21fe43f8d4503422d52443c431081521fe0cd81b3167d21de0e2848508520e341a7487590ea240a390c9730e420fac4c0487592220fac375486d91ae21ac05a86d890ab03f4212480988ca12d2378c4a1134d0f461cc8397120d04ce1cb8525016a1bc41e880ed0c1204cc2fe8a9e889f01b4227480387320e6c4b446ff886a0f0a1d5cbb51b7d06e60dc83aa874f1bfc11641b983720e9c49945c59dba1062208c4b5176a10420dcc1b9074e200c40985c50a2a08740b58229074e21fc21a822d0b7e15a451882d301520a9a401c5c5044e21523c7c2e306d50a9607e82a48b8b0e9c1588e9f037217141cf878f086a14741d38803056220fc43f8933127611940df88131bc623cc0b580ed068221b43098639101121b62e185bd046a08b404d84fd1e260a9a2e2c78f08120e9c2e2893b100a24da2e2c3a710061e3c2e2893290c305ac40945c590aa06e428e83a708ca06fc488887b11e6087c2e24855874e20fa3c7c3a70f1e2472401c803037120be1fb89ce90070e9c49983a7056202ac1258de301fa03b40b182470a3e119449d8937123a06fc47983410f7e200c23b86231bee1534404c8550821200e251892f0a03127c26d8e3d09390a6614c862283730e9c0dc893a87d30b740f08bc8837306e41d5c3ab074e249a0dcc3e90a0220244178399074e26e41d582b1126624dc2c3842b093e133421d8ded01da103c40186150a1215b40e081b91e1520be1d389b912390fa61d38813074e140440483e9058220fc499887b126e05ac10f886114ea20bc3164861955e2176497885389461efa401c465123a06fc2c388f3099a3c023d1c44508fd0fa6113851f13720e9c1588933123a06fc1cc88f307d20d0416e845108b20d8c20645a1899a12da280c7a3074e20244998937107e119448888130b420e5c0b58803100a21ec10f85250a0220be2cf887f0459200e1cb82b101fa200c42888f310f60b7410f85250a0520261d38902900b0b0471b858709be111a401c1bf0a121e3a3d1c941044e147c1d382b1120606fc48e8911126623cc2d083e88de31494378478f8562218239fced90b711bc605a8e788b8b0d042e244b3843e09ec42e43d39d662f221d3c3ab07a624a43d182b10a663c641d38ab91e3e1bc21d3c3ab07a624a43d18875074e20dc10f85330562249478c88ed1246242425989150682171423084671242178e26d849889670f4c1d58929121212cc70488db0a660ac478c85e30f4621d407e8e971bc6221c37180c30a26182c24c80b514162482259c3ab07a60e9c41b89290f4621d447d84b3122a3bf437144b387560f4c29982b11e3226f449443a78a660ac41e983ab1e320e9c55c84b30de303cc48a886d11f50e9e1e983ab0dc624a43d1887512120fbc29280b50e7e0e9c49e86f101da3c0a39fc3ab07a624a43d188750dc6242405a852507de0ac411388fb072e367c48a8de3087a03b473c46ff94fa28c21e9c5190562) (q (ReplayFast.packedGroup 6 0x3d428c851f042a0744145827d03ce055402685630aae2b240d68a9482ab1464084815482af04440ab8a3481eb0c9407a81e70a0a047410a81d10042159c1b0812b8a32147c095456780fe3a842b3854707260dd4037465780e6291a282c5190a3e0a2c13e8a8e83cf146428f828b04fa279a095c28b04fa2a2a08ec5190a3e0a2c13e8a4c81eb271c0f6802d14aa0c4c00d833701ea250c36b40f583da295410a80f50a0a271c277837903ce29240128509021204740958a17055227fc04b8657149e137c16349c783da2962282c1ed00fe296207ac0f500f601cc5178e6d13b503d619280f503a214144e38021147227ac4e685df0222007450349c7945e294c4ef89d70bbe044400f89fe8a0b03d40f6801b14a503d64e3850503da296418f89d7006a155c2fa80f513f2295a07ac1ed13ae296422a8a5b071603d402f834e81eb102421080f5142d275e28c851f154903d609d80f50daf005c4ff4505938e0b4c29c83730dae27c44ef831f03c6273401a855d0a8e11544fa8505071e27e44f6834f081210844eb813b01ea00744e949f986b63b72282c50513f212141be8a6f07260d6c4f646d783a20c9428c851f1412296436b85630aae00d4552c0e11d6d28264e680350bbe15540888561003a1b5c50449cd81aa00744df49c78a32147c145827d146926fe28c851f051609f450146cf9ce20e4a192c6cf064a2b045528aad063200544e343258a32147c14589bf064a146428f827d152926fe4df89c18a32147c145827d137526fe1828215007d1b3e18286cf063a0c7c52589cc8d9f26fc00786cf06220cac4e049bf89de0c1429c851b0a3a08544df82f706de0e3403749bf860a2aa4195803f137d055628e851f015e0554145827d146a03545014941928234b46af819316cd25064a081a1032a2cb24a0cd07035a2cfa43fc87f1a2a06d4593487f835206ac5a64197832e21fc4a04b4f882e040a59ecc231c1a2c9257cc9d102f12bb632786ac95d31af456fccbd03422c4235ec1ad032a2c4a327c1510e5115ee6f8857b15ee066461f457b9876066c57443499c320d246828b4e89b31e542ea87b6869338640d381ad032a2cf218ac0ef1bf500de01b831481af2ffc57680d715ca032c57c43159e4a239201bcc53002a13bc26a86bd0af600dc1888319062a314c26c8f25096231440c38b47091a193c1e5844b004210244c8834905ee0d345bd464f89de1364792844c8af715ec35e864f06320c44583464f8af61af43278313161515ee27786bd062a136479283d9089900de27784d909ee1af418a8c531186193c1898b251e4a00dc5b48dd301160b246288adf049e008400f899115ee0bdc1ac8816806f13bc26a86bd0c9e0c4c01b8259030e2d3201bc4f709de135435e84d918a6230c3278313164a04f404183790056061c5a6820700de022c56f8041003e393457b857b006d193e5bf8dd509ee13bc26a86bd062a136462988c319fa01ec792808b18a2061c5fe8d6b0042007c4c88d3b18ae0bdc0c980d502220d64327803298a71af46988abb10ae368c1868b7e90af0c4c1838b72862b175c00a8857062a0c2c1888da090af215c6d183091b6d215e183830f1b491af642b84ef09b213dc69885d716f233ac26a8f2511862de40c38d690042007c7428d3318a632540c98deb0d7934c652584f690af13dc525885697f30c746d64a4b811e00fa42bc4ef09b23c942eb8bf916ea0c745b5844b1e4a13dc27784d91c7e215c2108dd5089a022c1fc836f1a61215e42b834d177e31444ec82f690af10945258857080138fe1dc844b085e34c679582f697f313bc26c832b19d63c945fc8c5187f211325fcc4ef09b213dc4618cf309aa061c6b38f2b05ee0d640108d3100f6007c00d8c5117f2035471f80749e5700844c845e38a22178a60cc04b014604623eac7d5183128f61748a3c9dff0d0477f840c987706840d98c3a986b075c0ea8c348a9312bc27385490ab9302e18c8cea94f329e46054c9b979a326c0878c1a9a0b06840d981ad1a0904c609881da982b0ef41e34b2b821e2f3a56bcbc318292b5656a8b2b15a2074c56b4b2b83aa075c5954f2988d236ea708cb8b08e62e5a5a7ce11164d2b5656a8b2903b22d3a559c3a303791e7602d879c948b0bd45224703888211fa367c9cd15820c4c55943a98842111a0c1c15d0326060a06fc3a901ba036406f85190a3e0a2c51a874b13750ea628c851f04fa146428e87030752147c367851b0e261aec0b4828b151600845264e239c4611d2793c07f0f55250e28c851d0a3e250c42380a30ec13c1622286549d633c1427744b988220d0425c84fb1d6110461a084109e4b135c2774f1f89220d4278cc51d056e196278ac16904f2087c5004f13883a0d5a785c4cd15413c161c788c28ffb0e3c1c587fc913f0e8c1a7480d901a24ac0dd889e9c33353c70c8b389a9f353c0cc81931a45353e68a81a51a9d3c0e505828a9e030094013802b16093bf628e8531085a14fa716c01f055529c61cd8a70977b38b45de810f193d3bee21a82a6947b0e7c51e4e2d82222ef25dcc11102162ee22a5c97b0e320fac4b74387870e152a167c2cf06be38b4273c073159113962728f0509cd23ae0cb88ea994710cc1e04bd785b211d25e0cbc1021e042c5eb4bc1978204446514c15982a2e62606cc0d1719) (ReplayFast.packedGroup 6 0xc4c72580030ca617aa002c00500162e32002cb99000a38c45ce80c10796020c565831306f212a4180400b800a38c45ce80c10796020c5658187090e2e644e38a28800b02140028b9d01222e24060800b173e0f640d5400b810a020c56580050aa602445c48b9d00e20ca407185350f562e2c0108b96800b2e645c880e1171a07ec0418acb033203041e581410aa638c471a80050952060400582fe800b05042a98b9101c22e340fd80c10796020c5658317173e12a41ec8005174105060418acb172203845c6819901820f2c042807102822e841ec8b9f062e2b220a0c1fb01062b2c0cc8085070a06bc0a082e0835f021403885e881c32e44042807101062b2c05f8267172606bc5cc826d0aa600cc07082e197120814515426d9732020c5658b91017e099c5c981af04da2e540fe8187017e099c06083cb01062b2c2438005137e3a145d04005870a38c4042807101062b2c012830106060c4c0028a2b12aa16c2134c31f0bc1084e09e8b888167093c0598602810b2e740378ba3173202141098ba5071e2e8422a815b171102165c880851745081618985e0819f27045c44085810a121c4258453010b020c5658085034206b45c68b8b00de06141ba80cf00422e5c5cc87fb01c21b5a042c06f1732020c56582051739020e5ce808501062e944f3806e810b2e8c0478b91010a069c0098b8a810b2e7404287f3170902161708083174a150c5c68497173a023c5c8807100da121c5cc8ba3010a2e244ea89d308aa2e8417e81fd172a06142a08e8d04d22f5422642fd827a0c441bc802b095a38c42d8800505f912b618886310959150e5cc8ba3173a0c441bc808f172201c403682e1090e02145c485d903f6150a170cb99174602145c48187171a1234170806d00e2023c2ec8b91173a07ec1bc83110a871fcc5ec8eea85c3020c5d2808517122e744ef806e81072e8c1708b9d17322e8c1098b91149627c45cf8b991746084c5c88311010602145c48333172e183422a8e47174217d42a189ec93e3021422d8b8893db27e45cd49eb8472145a15ec2bd01fd1fce0428b8908aa116c3f98ba08c1b0de4183860c93cf02145c489df871e06aa4aac14117110af614682bc81c303340708954916f093c1338263170a190c5ca453580e214d45648b89034a02445c842cd88d60f120dac1851732061c166848717462e7404183790369192e1c7864a87530e2c1d445e9895222dc2f48302889f150422749db853e2e3a3ffc7ff172d273656587ff8ffe2e8a4a1cb8d0e632e8c2ecc19b03422e4407b8aca819f020c5ce4027892e145a004c149004e020c2a98e310162000400485b1040e2e3406785d91595033e06781848c87052406686430aa638c42bb80b7001217665cc8e890bb1190e0418365006917ae0cc8e488a870e2c07b83368a6b01ec071803486cb0cac5d1408380fe020c1b244cf83422e8a255c3070c85114e2468b9886cb2e240428aca85c312245cc420380fe392a0fcc1f9139a2e420dac26d04c62e145c980d10369033e0c38b85010a2e244ed8ba30026005470887eb019e098c5ca8b9717462e7418e80851712020c0138b9906f20b344a185dd1c8e14d410182e1171e0d640ab8d4314de06ae22a8ba0819f00540098e1117162e140428b891726033c0d586b4840b0de419585e10aba151c2ad85430aa616bc718807f08a62e942448a25072612ac55382cd06ca17ac2a684cf09a6081445e4453871e114c5d040859746004c5ce8b8b1732021439849db827a04fc5c2826d1729275e0fc81d30421271e4e38b9c939b2e744e38b9901222e240478acb019a04f40228025173a01c403683130bb60f3401a83cb1742154c2ab85b1040608145ca864b1749271e1bc8b9893830334301c0bf170906360fc81d30c0639da05dce310aee0634127826d04c62e145c980d1017506360c68b99090e0c0418c8ba2937f2e7c5c98dcb01ca1aea4dace3d172506d618c81b505fa3a6401d4203808a080c7264961836a2e8a4aacb9304ce2e124a1c2fd090e1234425c18717191fce7428b9e895312345d14085859a1fcc2548e6b17220214425838d173627e44da8dd09097023403745e180fe2b22254c015172e0b343f98ba5091228942f080130a86384425447f386260c1c5658731802a2e5a37bc38b1e2516ce5c78a23170d0e1e042820903320c4c1c342138b66084c0d38b8b0366004c56545b3891207fc1bc85b30b5e134a36bce6b17110a5e14b82b7038d1b0e15b805702711a3e26f84f28acf159c5b883131b41159e183830d16f914e65de8a848a0b14140eb81d3175d14165d481d518e90c9619285050e6e02843984505813a027c3f943258d861a3c05186be83cf28b4626415782ae31541af8b9c82af0d841ad8b9a809b01344e0812b8a32147c14580110a72146c28e851f01ea280c0098a4d002a003c0f3812b152a2a3c1b9847306c2255437b80a1109505564b0899681bf147c28c828a809b146428f828b042a056c02680f5146a005c4df80df15222a3c0aa857702ae115454941578a3214742018e8507962c24507415580f6154c0aa8a9101c60ca401a41558aa601ec28c851d0806101c182803508aa033454983d9141d03d628c851f04f901360f38325009a08540e885df0212146428e851f051609f40578157137d0136282807f064a))) (q (ReplayFast.packedGroup 6 0x6a668981a1166d063635e81ad032a2d2c22a8b468307060c6638d3f08aa34ea0c1c183031a064c66a84551add063659284551705060e6e38d6a81b7029c06d418189ae161a0bfc2dd08e905b61788e6e82bb029c125415394fa11e20a5c1691401050615989e481c707c40fb853d055e35dc1b740e186ae0dba06dc1710049033e72281c08197032c04f80a10e89032e3b5809d10b100160028bed17c6074c5f540bd817a301464580db160d02f605e8af301a2311205ec0cb01922d8a05dc34106c629c205bc0a31bb20eca059c531085e021628f8d7481070b8c651406b856a26b2034c1c50851019e1a68428807705c4056824a8053379c0e4400b856214cc28e8658801312340c04005800a35c40eb8d22800b07640ea8d18800710bc1b940018002093c01480e2800300040028b85010a000c0fc8b8e800700245ca800b000a2e140418acb00062e24066808500e200ec2fc8b86801302145ce800b000a2e140418acb00062e24066800100d2019c03880330aa60024634403b853e28dc510810708621b0a014c00b000a2e140418acb00062e240668001010a01c40fd8209040e08045c88b9d174a2e545c78029172609547438e1d00762e1c14f8a37020e28cc2188b8b0d86060c22a81cb090e2e8416384d70c6d00ee0028b8500522e4c0428b9d0016020c56580031712033403884c50afa156405e4029807600145c280831596000c5c480cd010a01c40148b8b1d2215542938001040e2e540fd8b9104022e3c005821903a207940b6822b0506093c2fc8b87053e28dc032ccf1020d00ee0018b89010a00041008b8f040e2e541048ba5173a07ec5c8806d13aa274c10a84bf08aa2e8430585411d1a113412e8bd4805300041038b9503f62e441008b8f04122e940428b9d001600145c280831596000c5c480cd00e228cc0f1829f043207245c384d717460b24195824f0076389c2f7400b810a01b44a180031712020c5658b9d030a22dc4b08b92800700040428083159602445c881fb03fa2e345ca800b034a000c5c5400b800202140488b9103fa2e540ff8ba503f62e340348067000a2e140418acb1732002c2a980bb07960f343258ba0801702145158083159602445c88b99062600040fe8b9503f62e340028b8500e200a401d4001938e0002001c08300ca2b2a000c0831596002c0018b8d000206141318b9303522e2c032c021036a2e5a000c003171a002c0028b8501062b2c000802981a226d2012c2271db500060028b85004a084c01282690ab6153c2a98e31000a2e140a18b870016000c5c6800102822e445cc8029171601945c78a3714420a5c0fb4065810a01c44eb4029810a28ac0108b971d121832012c00b01c200060028b85010a01c40418acb008a010c0328001171e2e1c019829f0aa615dc31980b68007020c565814b171605740428071001601ac06785531c6a05fc12780030b4e06ac5c8818d171e06040028b85035e288c0148143170d000e0a58b8b02ba01ac06785531c6a05fc005808500e2020c56580250166000c2d840cf81062b2c03580ce829701ac0428005170a020c565814b019a2e2451581e90aa6020c0a98aca83d3002c0418acb000a2e140a580cd171201ac0428071004a27544e98e35000616c40598143098e2e1c5c78a3703d2048429f4003808a010c0018b8f170e39740bf414b83562e44035800b000a2e140428083159606bc1088143029604f45c38ba1171228ac13485531c6a2e641c38ba50c16150412782c7098e276a134c085000a2e1409e8b89145601c404180bd1595084603580e181c202120d7c005170a02140388083159601140218065171e2e1c72e8e28835701ac0058005170a02140388083159602445c4813d1c52093c0a08045008616ca0a0c005170a02140488b89027a03865ce807101062b2c01285b10aa602f61b2803a80d702140368730801700145c2808500e2020c5658b950292002c5c880911712033403580e11719002e0058141010a01c40418acb004a00145c28b95029202f42d88553019f054c5ce40bd80162e540028b85000602f45c58021172e050406785531c6a038c12c817e8283020c565819901c706145c640cf810a01c40418acb04d200cc51580ce817b002c0028b85172a020c56581a500d62e3412c866c80d70614005cb9500162e34071806b172e2e740238b9b00422e2c0218b870002093c0028b8502822e440d585530aee02f41e58b990c4e0ea45d041ab81062b2c0d28153810a01c41b28ac8828300145c2808501062b2c0488b89019a22dc5c981a90cbd01ae0718001049e00145c28149010a01c40418acb00d62e440488b9d17120c7c06687cb006901ae0718043170e011c5cd8045171e00041278005170a05240428083159605045158b89019a02dc0a9857f021201ac15e4141841a0214038806d01062b2c18f80930282156c2ae854f0a8e2e8c0d9839304220d640e88159038e38cc1a7414181062732071c005170a0524042807101062b2c01285b10aa62e7407181410ffe2e420a0c005170a05240418acb010a01c40718b9100422e2c0d283651c95038e0428083159600145c2824f0122190c5c4400b800a2e145ca8149010a01c40418acb001603862678a5e8017093c0028b85172a0524042807101062b2c0668b89145602445c881991732) (q (ReplayFast.packedGroup 6 0x33e067820e871b0e346fe443f8a3a188212ac0390959094e12a82528823032c35180a30d99103e61a8000873b01dc0ea8097021e15d2032c06501f500ce03d80d500650d8e1f786f483c30bb42a1417f85ba07840bf43538e120fd44a243019d5e0dba16ac39b01de0c02149c7fd088d044e250846317ad02de231816909460d4a006c00d016e0abc15b891d11361d4c2e7843e801b172c20789030a7a003451e88e303a2373415b8457087e1efc2d386ea801b172c49385cb081e240c29e85b1125e0034471882f0136214c2d8892f08c607446e6843f1d860d4a006c5b10b9624bc23189370a7a0adc207845703a237340778903016e10fc250893b1e0a003416984750c46171c73282bb0b0e06042f084cd1266137c20885e911e500362508463073e03bc3438689054e026c375835302a2169c08985930b2216f42e185d31bee171c73384750526399413d82d509f20e7415d800d06c6161a2e5c40f055e0adc536843f112e115c3d880f311aa1b742d3c15104fe172a22bc5a70eb9103e21f82b7055e07442fc84570e92180c700840e8c071a4c13f872888af028c6ff85fb0c0a37dc2cc84571b9a028c6ff86050b1203cc44a86d302a21e9413f85b288af03bc70384571d8117e61f28df30bdf0fcc37545eb82a20fcc69e443f856e0acc21f85778d92054439e443f8aee02dc15982b7055e37cc53683e50e7a10fc41545e980b6038629e80e08bc310ec215893a8b6316c42edc57f127516c675f85e90bc216c42ed853d0bd6026c051809d1e361b722f5cecd081e399c2e0856f1c0e054453686dc8bd30abc4518aaf114d178615982af105616c405b82b314da37cc1f286c902a210fa2edc5b1016e0acc157889b106a173e3da85cf0bb309fc37045cf81e6236437081510b9702747338f090b670fd43fb45b1816e0adc3a982b705660abc3a4873d0eba088439e86930e5209fc53385a794da1d3a2bfcaaf126d15de159883e8ae31d3404e86d88a8705d41e3443f906a1b2469e8830881f37646ff4293844203bc149840f1d8e24ea05bc2af056e149c49d82b7055e149c15782b3056e02dc536890510821d7c45380a301e614a413b8e670b82163421f8ebf06e910fe47282d711e902de15b82b3055e03cc53685291be609dc1f2843f120a210447285430ebe02dc453454385a60b6c5588928887f150c21f893909eb174427a4567985e2b940d98c1e8ab330bc6f58c6e8663144c198454387460adc15780ff1169052e110814a8a6b09841f045278a7a141607f8ca889d311040f8423394ba08ca267c4d70e05109607f8424817710d405d44c98622215a05ccd051a9d01f603e80b8892f066424b44ab86fe2b8a039c379095500ee159803a806b01cc01a44c7871a13a2262c10b1d4912d61fb89e2895b10b44d944a980822eea099c3eb0265125e1068a3a8133050c04c44938842375a194c4c103910c8e1918567062e0c3c1848b6e86472ddc194832306362dd2194cd9706522daa243c2c3093d11e637381510eb10cbe2b8832e85ff0fe417f445f886237e2229c4410856386c55a43cf888619521c9c2b70c510e1e16e8ca514a218021c2c4a502f635a21bac0a307650d4e23b8a7d06a50dc6221864c86cb3ac427b42ab88660aaa109c2130a0a2eb21b1c4cd0925082605a820886a708841194331830e09ca181cccd18fe033459f430186820eac25a42ff873e38b44e742fd86f20e4a178c3e719490b8621a813901f60ac4603419f9872331c5f18c7b1a7234ec1ae88168323067c0c842bd9a0e349412c8c76852f0de42ed429187b20312033c09d01421d3a014c46b00ce0b341b881eb005109b617283c684d32dbc1ae8b6c84232a6c6464203840608443e742138092141463981d9190d08463e2820305ae1f1a101c7c30f8907e61b9842f06ae0db20f8c2c3085507a665e8bcf03ae33220f2c2070326080a09bc01d003204da0dac2dd156d03b625b85cb052102ee216843303d202ec07681b50682264c1fc8976836b10cc05d80ed03ca0ee41dd842d03e2260c1fb872312a60e440fc8ddd06a631546ce809d05b221a44cf81b500261fbc5bd41f986aa1c8c0a88cf683e302ec1fc891281db259c1fc8958817707941dd8433085a14f41f283cb089202ec4ae8967087a1bf40a881f1110a141c05a80ed01de0824457884f044e009474184f7127107c637e81510a7a07ec427809d02b230b205dc0bb12760ff447240bb83d2079421683e5017607c40fc891e8413027413d80e71e1229ea0fdc2811c0907e621e8a710c2218741c8815108bd07c61f283cb0e1e23c438d839b14e213241e740bb879607a40f283b9085a07c41c88ab10e1e23c438a82d9017507c61f28ab1072205440f8898708ca0b643f08031094e0cc42b8847483e30d0421e861b1b7107a60f283b9086610b41f28963131a26a41fe83f9129e1c7c224897f0722054421e839b08be187c2e783cf134a2ac44cd815905b233b20f2c7850f1210cc3b4842d0eea0d041dc83e507fa0fe43b1877107220e6c21e8db90176184c16c85cf0ef62ac41e78780836b14f417a89fb049506be28f89eb0a51067e4a0819f10fd06ae25084a50fc506764a886f1133906464a0887f033a064459c415382d2054c11a41a9869a19120c6c1c5055e07d20c1c183031a2b7c0d484551665) (ReplayFast.packedGroup 6 0xf1a3cccc0d17722cac64e42e584da0b9400c81f88f2f10cc171884306e5091e15a80a704990916122801d048d1e2616e88f48eeb012c3ba478588660dba3c0cc0b15762dac18e8b748ef72a5c5b183191b0d1dd604f8000819f0b0406747719bae11fa3b5c74b001e04e2313c2c1030e189a3b4c26508551d8e17783c88eb329bc01c47498a261d223a7c013002a0f1a3a4c9d109011d1649088fb1212248c4768915072e119c77f473f8036003c19e4731873e0f8a391ce7f07161c7e1d0842d08491c6e44380ff15651c56193879889ab1354277470f85ce017c1b646fd803e0cda378c2b302e2092c36bc0170b35191600681f48c4f089456345f99c5a0f0a2d0c5f91ccd104e160862685ff066458541bd80a2254a05bc2230376104a028c8e311c2014405b81bd0582127c53682a984520b04060827f830e09d20dec52d00a202dc47181bd0c8a147421689b10eaa056417f80c31002236c3d6886d0db21d340b3815118bd06f6471805114da02dc028852d037a191413f41bd837a02dc47080510a5a0ab41138645020216846f141bd91c6014453688e1016e0144557818b0a3a26c421981bd12ea031446c88dd0f5a21ac46f886d11a605ec1a08c8084ff21ac378874c816f238447186d7016e3c5c46d8f250dfa225441688dd0f5a0aa446f86d90442128c13f8a008dfb136c24f852904c6127236bc8db016e238402886d709d21d540628487031223743d6886b10da20040bd816718e11b5e2b888e314da01422b8c1f10586219205bc52d00a223844718f1911b62abc2b8842d010a02da2b8c52d1e321b5c55780b7912a20b446e87ad0ae202da378c8d7105a082436c46d78a5a3c6404282b308661b5c0fd83bb143d1b5e243866d11b225d43a688dd0312056443587ad02f6234c46f86d906820544667466d8586060230bc43d07362b0a1d5c0ef07360eaa209c341073603bc30b84128c8b3c6428e84350c890a4e1498abe87570eac5344655888210aa322c2b10ca918ee0e3865e841305441f782088bf303bc39f44e589ca161a2a6c6230a9a3c422d3c1bb117913861a88424890713842414445888a01ba1adc5a70bf20d741ad8bee8bf335fc1b08bf084a7094c56e835b06c22b6a2d3cbf31b1e0d7c6c045a3854e168c2fc42a5856208a416082a51e41168e1cf84048437022c10d42a98baa20b2028c05111a908ce2e884f680a3238402888db11c614647878233105a0aa446981bf155e1d3446e80a30f5a05a42518a1b0c5618b42c6859f10450aa616e85a30e9a0dd430085690f5a05a423d84fd0b4d08ce47088db11c63c3c028852d055a1eb42d1874d055208cc3148aaf085e237446c84a31bfe18042b48a1b02c60534140886b03161b640ac817b02a23352119c8e300a2238446d8f0f0f5a168c3a682a911a608cc40081671e4a0fa446f42a9813e1b62119c8d300a2238446d88e30f5a168c1548aaf11ae08cc46e83970996237a2d1c519037e367c33688d28b43135c119847f0a0b111c0368abd0d1d0aa6156852d0c5210e422083a31c6e10620dec4d7038a06f2119c4d713420714289864505520ea423f41bd8cbe11fa028c05111c208cc1e78505085e16841d18441099e03fc1a881bc8a0b014411985050b4328fc47144cb89461d0a028c8d50a5a2384471823308620e4c44a88db00a218ec6e084cb088210ac0f88ab504ca14a2265c80111ae237c4168aaf072e11940dd822111ba168c29082bb0996161c2b685a08c7714b428c8a3f074611043818ecb085607c45df863b15690146119889511c2238c21888db0a5a0e4c26786c30dae2abc469882d11ae237402882dd04420e5c29084630a050dc626b83710dae174427946d7838e06a2366c4d708fd1b0e28f82b5118d1a1e13280c484672354119889511b21d342f586d88467238c28c86870a5a37046e1889511b62364416880102d6088436c83f30732028411985ac8d7b144c0e38e968d47119c544468791a6235447188e111b619b679288d90c9a237a32fced70c8919361a082dd073237cc1f28e690c0217ec2b68df710123b8c206460b869e107432645a3912a20b446e85a311ad0f7e28982290c1612121b1c8b513860d3414f82a31ba6015472b4353838a1e5c034402985e600a215ec36306a509a622083de84a709a456c4251857a094c1288c788cb3330469584551a4d195646381b88ca7118c762464b8946300a321c0ab1df518de21689e88c672ba46638b2503263352313c2b11c750b5623182d48c4302ac15a8efb0a2a091a0d2c1a516910a8628b82a1038d0c561cd83148c3f187c3108997094e252a310c4a50946252230fc7c90fca12843f444c989922dfc72d8dae8c3b144c6dd461b867e36e2264cde109922de2301c2ef086639522fcc435078117a616081808bc30d747504111822229e22e9c5d3021e043461445d38002042c5ee4111993604440858bb68b9f03ec0dc81068b970c2c5fc45b19b4a36c41838db68b4f0dd405182328aeb01040238bc4883b107476b454399b62fb40868cb489a70df40ff84d289f314a420144ad855e0702247c0450082011c5f44475873623e2108ca9b04222ecc1b08c96873b031c1ce44579a0633d42478cd4827b0be456b4033898a31b4019413b8276050c09e8149194104ee22b813b028a319222bcae118b5))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c220841889d31aec1f787da89c3224411944958a5a14fa243c1f307ff22442e841b5867206d2123cf25126d06d602883ff061106c62a68a74829b23cc0da890281df089c15687f0815723cc49983411239026e04d8289029a0074509409b81561ffc04d40ab8136091c05584310ff902ae123809b104603bc055840310ea0a240d88903124e23cc40987bf05ba059c6c180211a5102ae123809b0156236a1b8c5250a4505564918154848f24dc243809b0ffe03bc1448621114d03be04d8289048d026e04d84e901dd0a66336893681df040c14481b1114a1d740ac831f193e03bc48e4249803e0084125422393161c644b785eb0efd026e04d8487126d02de0138586813721ec05b824905321efc11180b30136141c27088a4813702dc12482990f7e088c159809b102d088e1b882230929132e1cb83e70e85125646288b3119622fc45888ad072e0f9c2654371851220aa14cc0b70ffa10b43f78520849302dc14c863d0ca60dc430b88a510f6088e1248223124e1a8c481850311be0b742a584630946125471145038492240c443892f0446118c24a85028d471fa43ed87d711fe21fc3e9465385321c844678249016e18f414c8617112602cc1118973133a269c4c087350ca518f614c80b71e4a185c28388cf0c7a1e1c44989810492263c21e8ac308c6269a30bc1731321165e0bd8c84853302dc1598efd016e0a64290c5210a0d148e2cb8de88a43229443d84e18eba092448e892f1222118c30b429982e61de2124c2491116148444742498a4614944bd40b784921af405b87cb053102de35e82490d4624dc05b83cf0532145421684e08d7b09240bb8af48d47092435e89368137026c351477985ea0b32124c77905321de4124809b126e23c4351c87b125e244445289030d4624ca3bcc0ad049102de05b89368a0f141c4c288bf01de1de20aac16702aa2212491ca0d14d105562d281548533240c40989270f7e21ec4978911114a088c29184630532169247fc7db07ce1f5a47bc32311c523c626b81c71d3d237e1f38956870b0be41c240b78c7602da172c89105c911d623a824a8493237c14488f1049110961d0842511220d42478c159003203fc3aa840310ea23b63ea875c91bf0a2412488df080621d40d888b7188d237e14489371e4a06c40bb80b711be1014072861f1b29237e00c825291bb136c49b48db93ee18dc175840491ab14942328a88917b1a74388813d0e0d22de3ae86eb013e240a45ac4c900a122be1fb839f05d60afa39ac73512c920ae159882a914f249c375887b125e23cc48188a5123a0b74231852304460e641f985029147014420383228eeb1dd43754895852207c2446cbc1183a0002443c8f305ba240a442c47b1462118c4d1487f88c60e5c54c48199c2e38aa3d1c001159e03245d340b790261d7443d88f31222229448e80b712651dd6409875d11e61dd4481471d90261d74479891d114a03bc0258bca825b1ff409681f68e27101c4f989bc8e1b0b0c2724507930a25e4389850711190f6e1ed87099c3610aa37dc01703191be65758c1f162e032463046f3818e2c0a069c0d30de51b562078c32874b11bc1d244858c821212363c2c30b0d172e26b84cf0b9518ee26b85cb8c7611fa2d8cc0915ed0c7e37581510eb90b8e7278ce9063e3852129c2e31d9d070616481c08423055c12980c90421084e10980c915a915662ac86f915ed13ae49482db12090c8658c86c719b90c6e4b8881911610c3e03684ea86130c6c19083091b460c3c6cd431b8b62172c6d083111b310c2618d83091b5d1b1e1868cde87571c7435287090e1a1b5438986fb07561b1a271c4e30f45109e53284268e6b0b744b945438a861cd46bc486d80260044125486b9afa35ac0c78d3a90d305cc3fd4643873e190a42cc10701f50fb61f68acc90af33f41898cf48ab3156406a8c0083cf2b5c566830d1782000442b810d1825055e0ab81e71895215e612830d184d214e297846d0ca11f461c887d0909f10d421b82f68df337ac58543ed8222064c3cc4317862e214a15ec84f167d03961f682bc81a70e4437c40d181a2356c0698c7e81a303940688c8283af31c463e81d71755122e42b848b091a363242bcd5509123582429cd891b222d92427cd55062635620d2c1a516ba2cd40cc8d1e834b35340d28d108deb0c8c37a484b968a0c445a3484383c607223c0c1d715a513263c084c887db0fd41f68708862f0c5c5b1830f16c10c5e18b8e40849b0044009824c8ef71dec5b38d930626362a40cc1bb103120b61c889648d4728641cb852504461a8a3f0c77b0fc120ae6478173003e0932411c9b909d109a61d1826889f713ec1d8481782e6092c2898ac49003003477e47398a62380a1e0c3c10a7a092a23ac53d0e710f461e884748fdf05cc17a87ee8fe304046ef47cf82d2373a380cdd70071019e70080670db918863e780210c41175610a81cf03dd10462ea84d902ce1fc2065c41101961c023ffc52d1b811ff629680848ff712043fbc5131b7d1fce2968f188fdf0f14289803a8fc70bd41e342978a6623fa03dc07b052d0d4e15783528aeb010c2ba424782ee091a3f0cd851b160c1c6c9472380be007c1b9471f8e3e0d4407f87228f9f0ad44b447cb8a2a02b40b6447588ea23da3e3c39f1e391f163d385168f870fdc4f047ab85d2) (q (ReplayFast.packedGroup 6 0x1abc08986b0881f20ec0b587908763000420781d918810cbe1d886a902d21afa089c2d9065e044a111c3db044510960288938882322941ed8932880720b44a843df885a10921edc229058223221b5c43306d50f062f4863a876305ac35543ab88e210421d2c52d1b850e56231892a86d30b6c16c88e686cf0b0474a4353803e2872158c4370a5e0ac420d835286c70e842218d6286a70d3442a4069869a01a41a9851106c50cf600682b886730b741d8431b800620fa184c2790f9d0a8671082a085f310cc3ce429b85360f7a0b7c16f0df618dc43b851302022722172c5170c160a3a16ac51101523bea122c3a1085a0912166c08f03ed091607f8426836b244c47282f9126105be00d818c829b064c57641378202342204dc93b000715fc04d8003056a05bc0da8137108a06e40f184f7044504de09b80a7000504de0b78171000604dc21a8431048a026c0b781b5056a0894124814d104e228a0a6c00f0e96173a09bc2450136000c0b781b5056a0894296851f026e1d5432d82490ed60e8c0a642458136000c1128dbe8487132419b8050836b05bc04d80030486189c01081770c86004c0da424382de000c49b87ff0d86135c218847f148228cc32f4137820e04da111c2c109c906c6782806e82df000c15a809b044a0572041c979130a2664538895e8007026c0018083055a0b04428842b08820402041c57f030e026c112808302de090c120824482df020c0b781b10022007c0dac337114506c60ab808282df02b4041415583221efa041c09b044a0c24041809b00060894296851f126e05540b181b1036a05bc792865b072a249c11182cd0bde240a166c93314ea18ac481858d116e0eb2138c93d07b609d20d8c09b126e05540b1800301060894296851f02de3c9432d83a307aa11fc2668271124e24cc45281b104e706ec409416f82ee05560018a0b0a4e24dc78281551e4a2ae40704155810605bc0018a0b0a4e24dc2e5815484e3249c111c8a50f7e128c1114155924e24cc45287bf11e6204c0aa891c82df000c04d89371416149c08189cb010611c4138815904e609b44f9816f0302135c16689c504ca00541b3852082df026c0018a0b0a4e3c1412781cb01c2003c740816e84e7282c0018527126e172c1aa8083038e09c413986eb1266056418f8c2b19b233e418d82d5013e06ec39d427384d227ca138c083080e09a617683c6836b149c22082690ed238120d2c0150a4905be0d2816e8107020c04d803b844a00ea041c003073e026c112852d0a3e020c0da81770cb605b42e541b581360e7c11289cb141614f44e7850304ca0f8c085c54109dd020e001808302ee004c01089e107ee22d2041c09b0432000c0ac839f044a272c505853d139e0a9c281801504ca1cc41a4854115da020c62e855908ae1ada041c003141614f41cf82f5054d000e04d80830006089431382c1018202b413882410216007c008814d880606d2001c083003a24dc00180e5955e061a001c937155e000a05bc42f0929000e0a6809b126e0894296851f000602dc05980e51e4a0e92072c003126e020c0a680b70566100c13680e50022166c00d88f6816f1ff404d822508720f3c37885d11481000e041814d013624dc112852d0a3e02dc139826d1e4a0e9400f8017000509ce04d81590806020c112851f00220304139823f092a10bc28285d703061f2205bc14d05ca020c00f8403002202da172c15701050b5645683411175055e00f83c6829b02b4041410b88d2007c1e240e5803e0b3205bc33d05a9020e04d80b701060ab44224083867224dc2f189370106224407b84f68107020c060815710ea05644de86ea81070b9419c814d02ae05641d08ca30106040c00a80e50c3e33fc62c8cbb1702042c06a86a485cb026c19c8511016e24dc74b814d02ae0564112851f05ca180c4f98483030e004c4b6823d092a10bc08180c10e260eac1b487d50bae1a521d5c7130de905360a689370bc60ce20a6c09b044a0534184c2b302e2092a0a6c30907560ce428880b702ae24dc74b8395029a187c39f8774829b249c49988b702990eae18481570672144405b83a1126e3a5c1e0801909120eac1f7891087830ce428880b7126e3a5c1d081050612026c0ac8157044a0f0400d852309d2206c1d5892702ce0fbc088876e8a47055c04d82250782006c19c83a1091304140ac88ec86130ce40bb851109010b5617b830900a1055e19c85110a96148c0b8833908060edc1d084050a4614446f7854d0f2e04140ac801906aa1c7449388f305aa055c3ae892f09122f0a2a6c0b70672144474b89368a97237424c45258a7a003c1b9452394160acc19c8403126e0edc29183370809148e76484f685ab2294488875d125e23cc49982d5123914864de87d50d49141e10b868e8a0709d4742842a86730ce42bf852d0136147c11282470cb511d60c187be8673026c28f852d044a145c23a848308fa004c19c88f68907120c1e3416f82b208ac5768cc519a205bc66c4483802a11d419d85d711c505be100816e88eb026c1128403080a0ba44138474816f120c159809b0a06214416080b70f4e10aa05bc09b044a140c16080c104ea189c296851f016d140e0e7848301360894159824b03c6290449b448381360894296851f0a060ab431382c110a2072423687c50905140e12381ca8833) (ReplayFast.packedGroup 6 0x2c820a1c06d00fa0b2c66688c31a8a2cfc5f282bd0b5a0d64048807d17ca35641ae8d57093632c4537841d00da35541658ccd118635141bc802b0286113452081970a521fb20a1ca6114c60f6428b8c7f097a050c6078d60859711746ac408180e2013c255853680fb024415e80870116022459f8d450a16020403e8d5e810335640488d55010e2cfc0448ccd00f6022c6a2806d0aa6156c2d7854f1abe065c0408d51089a15046b0848b09a501ee1e583d900f631fa0afc2bd1ab201c451384e6812335540368d591aba11546668ead17ca023459f80911a8a0af41658d570652057c6b081ff068e125c2da43479ab20d846a98d45068b07642d843298596355c0368d5908aa33347568be5011a2cfc0488d4506f60d140e881d51a820ca40e48d61096207fc2f385450bed0d160368d5908aa33347568be5011a2cfc0488d4505a30af475085ad0ac50b2e6ac8455199a02446a2806d1d5a2f940468b3f06f60af4168835d059617842b1855f1c8e16a417d843d06890b2e6ac835d057a01c40e881d51a82072425883470b520b2a0afc0911a8a02346ac806d06b20d842bf8d531a820d44258815f0b56155c010820482bf057c2d8c0211a0d16b62ab84e68aff0d641c64205967e23ac10244e7892e139a29bc5371aad0af66ac82bd1aaa0c1c00a8d528a6f04240868e5f1961142e7428302826304c473042b1856206e227dc1af0dd1137623d84d98b1a13ea24dc4211dad0d4e1cd83528427084c1d8c3b10da90b16162849b06320c4458f449b99e60cac58e44498812112224cc10d17e911b677b846d10c621843fc446d8fca218c40f40f19cae03c2117c5bb0bfa08ba1efc281000d0eae2948002870b02740a88d6c845f08bc27f85ac85fb06ec5d88e66858b215c592427f8a2609fa107c2b915f2083a12fc25f058a2de40cd8b44858b06cc0cc8d6884bf35ec5ad81a11a91091650a8245036606846a3424596ae066c5a041fb830e009c12f861c829b004c0a64139802204e20e9c3ab09b220dc0b2880a839b14f474581f6836b05443ab41af82a21d6a0c0c181155e1ba20c0c02503020acc55781af1c5e0ad400780ff124a1ef40ac881102ce04443ad41af83020acc10c8003056a00946f98159112a156437c87bd0366069c5888afb018e2b9a0c0c61d0495051e1a486ac820b1b7437186d10db61b7c37382f1072e2352069c0210036166a042c0850187004c0108336810b02140e381b91e4a24ea042c085038e2ed40dc408582f2006400e801300420ad40fd80850392071c061809101f60a7c0c084c911c9030e11386c3056a024c52081211d79021670584f680d70c1c17e403f853a041a003c085007e14cc296850b058a001c4668498807f051c144803f010a185c03580211df61444061406b8c3a01aa01fc03f00420a24042803f018611a408240c39b7a06ba01fc147010a185c01f8f29018500fe0128085007e0054525806d0c6e061422381f1093a13dc24d40c38c2e182c0a380850c3a034c1db824b0a3e145c31d81b5056611b40608025043207340ac81d301861ae20e9c219030a0d220dacaaf030a127426e844d0f8205640c141478c1602b4200413d8f621edc3d787bb0c9a1ed2042c0850a1e14dc436852d036a051a042c0850bc60084082c01301a7132431d40858512185c04282b5086a18a2061c5590df21e2c061881919ae074c66140c386560c445a881d31661021630b863d010a0044007803f002a009404686370586040c790862a810b182c0ac86170c7a034c2f1851f084e009426482d307720edc042818901861f2c27b84ef0a2e13340e38e81018a1e1419f84bd01fe1534122813d117a1a842e58a108187132401281590036030c0828f2507be040c0e7854d048a0e1409e424582b215642bf872d09421cba082c4c9003609140ac81050a9a1d7a213c01f099110962328ee881a7189c01080d30bc6189c4278289084a030c04282b5002a007c1258e8f035608641a48df308021f2c3e88b7f193216c406484270d69053615a8011001e00fc3018025011a10c442c40d38c4e00842f1863d0356189c00a801f01a6062406181590ab21ae437784011601034e0d581590cbe0acc12587cb1d1e030c2ac80d316fe34ec6b5814d19f9197e10c815903160314329c3490c871564356463d8bc618ee02888e48c4f182c3138400835718ec0d584a7132918ee0d587e68c4f178c3138013116a24e2315c5250ebd189e3138637004a15c449c46278bc624e400888b4859b003c166803e870b0e1434846178802182e6f982888bc70a242f18df28c07003c786803e827b1abc35986b7027a1a321c2c69f070a1a6a2f5c7a1016a1eca2f1c5e30bd517be37c85590af62cf40d9819b018e2bf22f5c177078d178e17a84008bb330a458f80c918d5174e0a8874c8b971294372457f82b200c42ac884b094a06544068b288a9b2b34291831315ad152e78b80028a4f0ba416a83c88a4b223456b83070a47174c65385d31486305a290c1750fc51416160893a874b14641d24353887a3bfa030c35300c112d63d5801d096913a655880211c5d12160e3848485c30b8477d44e59d9a026c244431584420c5224ac5c7099a2a8431a44899d9a09f2241c7b50bb220d222bc05b0125103e41d8169081d0c9e38a832702ce1fd2213c6b30d6e))) (q (ReplayFast.packedGroup 6 0x338c024836104a623ca055c3fd000602ac1fb852700161fcc0a184e502be1d540e3828b1a2e03040bf8e97155e0cc20bfc93304e622920afc3fd017e000c143817905860614128887a82871fcc29383fd000611b2055c3fd126d020e1fe89370156020a085cee11bd102ae1fe893b1e4a1e3c2048eab0ee1020e1fe80ab010624cc1fe83f7028624ec20484d7122221ec21e83c10b0e1fcc20882bb062a1d72041c3fd01060c6c1fe893a81070ff449d813f04f610241fb83fd021625f421e8de9041218243c185bb0c22149c3f98dcf010605ac410410b881204fc1fb83fd02160a4c497815f073624420afc4d7043e057c4bc864b0fb5057e6f483710c121184308861b051d02ae1fb83fd12220ff40558143813620fa055c143096210241fe80ab12761d746dc87f30a4e002c30a8813124e22942b685a6828710f41cd8409027e0fdc1fe809d0412139449d887b0b422014452413f87fa1baa09bc0270e01042e2358dee81f30a2c1b340b39c6e0b0411480979d0a09d203acea7058208a41388ac680d301a41c083891b5501a66d483831b65018e0638b0480ab1e0c3b983410ecd013e65b849919cd00e611481368067119c54e88a48053119c54e402780d210bc2988143004e05e4014803300720c02019c42f004e00cc00c836e806710bc298802700d2050c15881791d4600a41a584930dee05e457c81c9041e042c6498824804f3aa4298842f028604fc02a80b30072124c37b815f006606141148187004e13ba019c42f0a62050c03481d302fe10bc09f8055016614c40a18039092601a40dc828d08120d641b982e7003e00541b28dd5022201c40318075006630dc618804f15cd01d66568cab161e013e19581a10e5500ce04b80f90b1e15940278be1179a2b440d0803280c730e46638caf17c61314031807482ff02cc1a58a8d00dd0246197809081e30304742876480ab10bc1a681a908520a8c288864108160154078415f8a7614246ef415d851609ba0a1c51f1c1d04fe03480b3069a0722059c42f060101a62178531055e01a429f804d016604fc0fb40b3816610bc15785310a7e01a40a181eb1cad050e02682af03e604fe02d8dd309e502ce157842f0a620d2c29f804d00de016c09f406980d210bc29882af0836102a034c069016600e209fc2af13f9046e3b182ef05a9043676a817f035a0fa206ec51108fa0a9a068c89f07b90266557818a81231b1436581650d69023615a815c80fb01f4044c2ed066d021e001828281030b1c13a407d802609a203dc38f182100ae165802a807f0de41b08307007d01e648584a3121101ce23982ce80d7101c21a85a280573334015815a807f01e4367804e806b160c075402b812200ac1658ccc805700fc0468b3f0056354c01a80c118fe03440648c3d077a13e201ac02b1aa601b44618d451d5a2f940468b3f057a356401a835906ba355c24d8cb1068a177c0878346806b0af401a85550ac22c842d8402b80da230c6a28ead17ca023459f82bd1ab20d840158cb100d6179432b810f03b201cc61e406b80da3ab45f2808d167e230c6a2803f018231fc0648c3d00d60764039c01d1a0d01ae6ac836105a100ae0368ead17ca35641b088c31a8a023459f803f00563a842af85a911120ea42048080805700ac289851514c207440ea807a807f35641e5803f1aa601ac03e8b3f1e4e154c71880731aa9020673d8d5680d701ac03ecd55007e354c0438be51ab20d841e580730bba23442b0808080d700fc6a98d591aaa01ac1ec8d5b05be01f45f2406b879600fc6a98d591aaa01cc2ee856100da0c0c7568be506c20ca201fcd5900d600fa03dc2a11a8100fe1e5802b1ab201ec0448d5b07b2355463f80dd002a2cfc6d3857d013232c414e803f08820b1a06ec015167e03241a3408980f60f94015851507c200ac28a826b1e3901ee1e5802b057a35640368d5100fa2f9403d8ccd011a230c59f8d4503fa02246ad810d028a05246588c7f1aaa037401a85531c620bec6ab849b00420d6410240dd81ba02fc61e82290235043659f8d4500820af403884971c9502266a8806d00f633344618d4503fa01f45f2808d167e010415e807107b231fc0a48e4b004223aa03dc07b002a2cfa03dc07b1ab101f66ac808701122cfc666807b821a01ec6aa406b86f23552015c06b17ca00ac6ad808900f901ae0a1806d00d633344618d45027e2cfc0158d5b057a35640ff80350cae15740e881d50a8e35042f881c91ac213040af83771aad07fe0a1806d00d63334461813f167e00ac6ad8d5901ba30f400e82051aa9050e036809100d633344618d45027e2cfc15e8d5906b20d741b08d571aa629bc25881431ac20df40ff837b006a154c2d784d086f704fc59f802b1ab603741a3c01f1879050e1ac80911ab20d746ab841d14c2298c5e3406b805601ac6ad413f9ab20234666802b021b116c6ad4081810e2f940468ccd00e2013c0408109021a10240808cb080fb3334035c45b1ab100ae0488d5900e23554015837900fa2f940a1808d199a0d1c6a98361027e35446af806b0bea17cc72388d10ac201cc30680810796122c204844e827f0234666808f1a8a010415e8d5900e207f409f8e1e868f00540a1c07d17ca35646aa837900da2cfc1658ccd118635140a1815e865301c42f6804e840b351468382051cfa) (q (ReplayFast.packedGroup 6 0x8ac0ac8103019a003c0088181049606ac15981a5124a071c1b4820e819b0eac2a581eb069203340c5413d8a960464106874f027a1fac0a083c4827b1d3c2a58119041a05cc0c58349027a092c15a8146827b1d3c0538146827700940ab80250022109c0284119823204ec09e802500220724121413d8232152c00481c900a204f430e81ab099203bc6be8d79060e35ea0e4c13b02320f1a0a0c18b06921fdc0a3413d80060eac061854b112a001c6f6813b023205140048051027a003c3a5801101de05340c0824b020606ac15981a50a86071c002413d8232090a09dc1190026090c1d58013027608e412081190a9600240a08649043204f40dc80bf02b21be435681b589f62cf209ec3ab001208e406181190c92152c003813d08d21c3209ec51f0a5a04f428b41198042046209ec3d503e10466061854b02e6062c00a8119003e04f20c7c4fb0c65051e0ac81d6827b0024012824b112a0ad4159815904321be40a341198006030c2a583ab02e6062c00a81450012144c11d80bf0902014417b81ab023204f410c82c5074a13ea08cc34902321ab20b9c021003e060209ec0091b9104ee0018281030903be0048e8a819b000c14084270301032602880210991030e6f9800280ff1ba4004caaf09ee0eac0778003031e03cc4488173060a37cc14082ad112a138479281cb047e14f40c580c902b2002406182c303e213bc07b84cd1e020cdc16980cd06b20dbc19f83a9095204ec03f813d0c661ca209ec6a708f2082c50840cd831e000c27083ab01de224407b81731be60a0415688951e4a072c11f818b028a03240ac8009018603fc09e83ed019a094209ec003075603246f98159050203bc156889509c20b0c0048145031e03cc44880f701fe04ec79281cb02e607c4537848f08760c1411f818b07ca030c3c58aed027a1ca40f482531556044429181e513dd063e0018df307560a040778f250a7a0514004800700a2114c782835709ee292c264830105ed03be077817389c22ae2077c51f0a5a03bc29f416182e61b02096c12d02c2332c0d38cd482c306540c78cda825b32fc65e819b198d03be00183ab09c23c9414081c901de03cc0da857109c2000c79280c901860eac6f98145039203bc0da828101e60314448818b02b20f94004842f02c2092c10e80ff09ee03dc096863307da11e410585590411058679284e10392058407741b5818600940b0c0110df903be064800307560a040038161083203ba0b0c00900a2000c1d582811be603240ac889503e22d3c27b8a4b09920b1400f8aed0d4e15342538204828b0a0470483f9000d002627b83ff00060eac6f980c3078e00541408e2f0316120423080c902b226440e484f7041a13bc26f84cd0116051444a8157001218cc23c80cd0da61b040dd84b70c7e16740ed8a77032a064c5a940cd8c6606d42ac80cd032a12340d08b308013056423886ad15da15643d182c5095e15243188b1516262c7471a820102c200220ebc7ad15da0b12066c0cd02e7054439940cd83ae033459d8781164d051600f80248193030c3fd80c8827b1ab43db85eb0f5e1ecc3d087b105ba0eba096c7b70f761ebc3d987b90f620b7421241059046041a064c10509ee0ad4061802500063b6406481071cd63a0407d4105856a000c1d582811db2032400f8f25002206e416181051e41032606180c907fe04b2082c0f31169032600180c3056a1fec29683ab050202645578ed90ffe3c64012824b0cda1b1c10e85d5099a166c05f815b001e03240798105027a1564319881908aa1d1425188ef1256245c32688fc820b03cc08240c980060eac0ad82810186001c02884450192060c35640c985ee15640a280c90c66080a0a2c81906560c743798aee8187000c10f83ab0502030c00388230472004c01082410ffe132400c86d900a237cc0b981451e3e06e444a821111a5087e010821e84a7094c1bb861884a733cc1bf8cf680ff148c56b8acd0f3227bc1bc807f153d087e00c8827043d094607986e70d5a1a7434f84a30411087e00183ab050202fc11e852d000e3c146f68a6d1e4a0d5c1b684390c51083e6778c91189e32e46b98bf7073a35e2105caed0d4e128c3ab40c998ce2c6c0648c2484131a6c34e869909961a5a102c5590d2507fe231830902d2128c53f41fd85de04dc1b54153814605a411a815309b217020ecc7bd03fa076427281ff040a1f0403387b1155e39e43d28187016508160ff84e507961f0435687b1054a376c3d241ff9e2e1e520ecc1d90a520a0c0bb87fa83b307f4576872907ca14a413b87b107961ab42f581d883fb0ff43a787ad05ea0f1c1e4851103d6007477d41eb82b22bb417141d99546027c7684137826e1d62089c4a1022504b615b812c83ab0fdc3e341a9813a096a0bfc28114da001a0afc43306c60be403741458a3614b423584d705c9043e2358803069e01b4242407782d6119411081bb1cc223041d385bf0b7204bc2b685c71d36076c25b84bb0c6a01dc087835f04160e0c0a28e50828706ec2728e6705fa12542dc413f94e63c2c5e4406b80d6056208ccc8916be032462140ab801e00541b9408380ce1cf2024c3fd010624741fe893b01560ff4001883f0092058c3d58ec3124d01261fe800305160ff409f831f02b21394001883f0eba027411a8c210b820ef42b78cdd0232) (ReplayFast.packedGroup 6 0x17405d8107095102ee0568d77017611fc34540cf89d6239205dc07d015a017405d8ed7020e15d205dc3a508960e2c54340ad9e4601f4056868b09220d3a056c05d008202b4000853300fa011c0228be90aea0a7c0e2868b0aea0adc28c8043008e01040228f210856161c21d84cd0a7e04845ed80bb0cce199425c86688177011c02080c701b22ecc1ec8bfa815b02b4299805d017615d2056c07d00ba02b41aa40bb824a0e4a056c01d031901f629884310725017e05083f3136d014e40c85d8804701540298023053214b478c802308320404006802300a602fc0e289c903860a6c398405587f2372c00180230505014e011805307f2000c43340538fe6014c0068efd0201014e18f815900460a2427280530076007400b805f00fa003478285d103ed014e76f831f02b2008c14484e500760e7c0b685c500fa338478280550ba21a3c029853880fb100c671403b8046075201cc27d050a24bc1ad87d3109a02e4441402380720084290803900760074009824313c2008c05d403b80720e7c3a3403980720fdc1cf85f9007222bc1df83f700220cd201cc52114da003401c84e5073e00ec77d89e100d60c7c4938f0319ba339c2398cc08077003401c8a6d09ca00ec21a83b902b20c7c00a8f0300e733944718ce7065a2c6201dc01b001a008c28e853f0a1a191201cc00d002e39cc01c839f0a3a38941f04039803e008c00680390a661b5a01cc023001a1b5c054800d14da008c27280390022005c0fb8343007610cc2168355063e337458c8cc119ce2f4c6708321035a01ca01dc00d150100e601d86510a42008c1338e1b007212b4216817d01e211bc0568137093a0e340af84c680bf10cc391404f80fa238a01dc2290046017c01d83f7009d017e114802307f2013a01dc05f0076143c78c403b819e089401182290026043c38f803b0275033e27282250452008c087871f019e00ec006859b001e040a02fc2290046017a087c22900460034069405f801a0e7c02f816d003a166a027c00d01a6278400e86d68077143c78c8158804729b4011801f002200ec1fb83348077139401d804f0452008c00f80a91002004400680cf0a5e147429f83bb0645008e0278513148a043c011802100261f0c26481bc8047013c289839f02da20040878229023200ec272802300a6003c00d87c3019e04f414784e50fc209846e983e2827b139476b8e3904c21f82011c04f02322004087803b001a07dc09e81410f86292c0114141845213941cf82eb002a0ee406783e104c20c5a09ec11902b20e7c153801509ca00ec02782290232043c400882f019e0c7c16241198a5e3c62087c39f07f214d42954103851601f618f8320809f0e7c03e8119009e272406ac0210eaa3bec080404f8232043c1fc83f700fa14bc328846b10a600ec272813d086610d421683b902b2040c00c80130516187c0278c491b0a2d9c67380d50d4e1b6416c8696827b003428e88c68233043c1fc83f700fa00ec006839f02da046431b8efb00d605bc166813b89ca033c18f82e28233003428e83b9118d043e03e852f0ca2214c01d800d073e1bfc4f089f70c5e04044e4802105d6006c0fb810f0ba2061c27182c714da0572087c15908d637cc18f819d023101f6297865110a600ec272810f07ee0fe4235801d002202a40ac807c8233100c67e410f807614bc328885309ca0e7c00e8187003e004400b80a9055619142618df302b20a2c18f802b19ba330458c8ce117a6064c1af87d2819f251c36c884711520e143b0407d8516061c30f819115da339a03dc1191e0a01f41a8807b088238dc38d407b9e0a08cc03d84f680671efc41f89330066204a03dc1b101163c14461811900f6008403e84ef0902144c25f82f5000614b400f85cf08723a8c06782b880fb3c14267834f1b8901ee1e38aaf023201f46f6810f09de0f244ee827f00f60f8a087c46b0bd23a5c52081e3021d01f6557818700fa14a46f9826504c2140a03ec3c70026000c145807d09ca1f8447141199e0a13dc79281b101160bcc0fc41058122054439240ef87460402064c1510b65030e0b482dd046216fc2e0856909b902e60bd82790055023604f86c880ff028472140098582219471b4005803618da001c0090006152c00280f3018a1ef403f80c901de062c0468869124a243c43c892d0946165a046c54b01de062c00487bd011a0eac13b8219069202e400a83c7018503be08280c980121ef4046854b02b2061427d863301de0322082c54b011a029c0c040cd9a3a352c0ca886a81930d243a5812c811b004c04640c3925a249443c81b7102102361d58239047a092419b8005800a004c0648177000b023428984810006152c1d5808d047606040c58237018604ec44a8119041a0514004822b00a206ac066810502b203fc329800f0a4a07dc0e38925041e001416d8736820b03342a583ab011a08ec0c0800900a206ac001818b046e04ec08c820d000e030c0a2814d020a1df41a4843704061f446d140cd8a960eac046823b0302002402881ab031608dc061813b112a04641068007002a0d2422986ad020e15640ac884f0ef90236061854b0276225408c820d001204f402880cd002a05cc00f818b035602341a481590c85033609e80cd029a090a066c13d00a2000c1d580c30a9604ec44a80071bda046410681450012)))) (q (q (ReplayFast.packedGroup 6 0x13c48a8057123d00660318018809b04ac040804d09ed020606f80f513762a540268a8303661ef2026c04d0a3224da026c04d0a36147c0bc81d3023901ee471863b009e2382039c4050bad01ae35680510f59013e274804e80a70904294404f89ee013c277802b176a13b2027c04f13b211ac0e78175078e01ac029801b0c8901ae1e382b701a5014e4ec846b0a5207841ef80530e9e05d423481871be605640c181d900d5013e5da804e80d71384489406389c224ea029c06300a6018c3a4806b08d239d42258531015501ae031804f0e9201ac6f98529030e0f64040828280d7018c49d402985060b0c294849f0051018e02781cf00c601ac1ff81ee80d701ac0f684f680d7013c0e7848700c700342708052809f138402784e909ea0e3c2774053817613ba027c175055e2764234818709c2014c10a874f02b6013a029c3c7003607da027c1830f8101061e78232805324bc13e8189050a00a201cc1e3010900ce4808905006602b448140338f6200cc47d890509c20072019c905000620c40b484e5006623f401c84a30f6100e601c886f006623f4231890508ee000c3168a05106100e648184e5006623f478b87b11062010c316859f1cc2225c482822900660b0471b8df3030e025a019caaf120900ae00e8003050614a40728aaf125e1224014c02b0f7e05ec43d401d8a0e13dc047807b003200740448a3e803b000c07280f909de3c940018aaf125e13942668032803300641cf807b005200745368039182a3c7201cc0290032000c03d8039073e1bfc4f0828504fa00540ac831f00e500e6001801900f60a1479280e1155e0624014801d1e0a0d44375803900820a4421582c30372056418f86330f7d01060638df5017a23ac5aa4039801e005401c401d803201ec1cf801d002600844f08efb07f201ac2728289009d00a625a801989ee006417488270f550066014801911c6101400885d6805300a417a86368053038427784db00323c94014892f099a0104272889101ee1dea014c0030516006600c80290fc501460298559058a0cac188806315e100a617a843501ba0f2200ccdf3155e3824792852d016618a477e83b907760ed41e381870032014427884cd0a523c843438e090026056413b80031dda036400480d505c6079c0f5816108f215dc3ab85ef00521b4a028c01302b22af422384c911ae1b6402887ad0ba610f459140b39be62abc00182b9030e02cc77640dd803a0372070cf25000614b421f811b03fa0ae2020c8d7129a119c02040d98f5a17bc36c40d7900e0f6c44c40778042007415f4001800201da064c0010b6d031e06b86ea81373c5c04d40c385ba05a427280c309fa13fc23d8eb3067102ee1c7844c81570e8c649407592521e24482405b80060b2202bc003106a14a413b891b1e4a02ac05d84a100ea015c001832700b618b42cf8e61113606e411a8753013a1b8205dc91700eb14a4280891a80b729d44c4881d0b4a1f7a02bc91b00ae224403a85d100de115c279805b0026038a03ac5d11d5a290407081f7004207e202bc0571e42246c05580030a520a0c1318e130176246c00182830012120c055807502d2032479280c6819318b42cf8e61113502ee42d885f0226212203ac7d90f9a044c3ee40578a5a008c00686290872246c0068f05123611c4557806f0ba2015c520818703e6073c23780750175031e77c80c705b2256a063ca311df2262205dc91f015b000c77640ab9236247c792805080fb0f4c1784051923e01f4028891d1c1214a413b891901e613bc26d8003106a245c48386e111f20f442338db51bb617ec44d8829001221ca03ec8d9123a000c41a86e11c1223e4294827701e6241c2598ddb10e6226c160807b08562244223405f814208ba02ec4371b8202ac09a40559ca608d2023c0030911011600182828087128c75c4041927e251c1a9894c8003017c3318001013a02b43394001808e19f4337866300be000433886890086010402281170b2616542c2812f00aa077c0d18e09019219e202ac0010ce2010402281dc808f198c02f86890086010404f81170b2617fc5518681008e03cc33c404780be010c0208663013e045c2c885c7008a164c2ff80471bee22e434183f3075a13fc14a867707660b5c33d80270d090006000866b00ba1a0c345868900fa015402180410d0210f41cd811502a2198a03ec68b000619cc02e805f0cfa1a0c02180470082183a02ec68b00ba000c339405d80ba010c020805f00fa19dc1578efd0cfa26ac05185930b7a29ec13c866e80fb1a2c02e86770d12146415789b10cea214420b8e3680bf0004335405d8002010c335868b000619cc74e85cd0ade06a433140018d12000428c805d052e1a0a02ec05f0cea0174338800100fa02b6001868a80fb010c0238673001619f445c86130b7a162c337405f8a52000414086630ce601f4341805f001619f203ec4130d150006345800100ba071c2548ab90d09000602e81c700fa02ec02e80010842041a000c0030a5a14640208045085611fc26682c3084613945f38e1b04ba2eb428b8461097a041c39c8123023e00045e880c70cc21b4c33486c9153a1ab203ec52d00ba146403e80ad008e010c0228cb300ba071a05dc52d0a3202b609381290a7d01f60208047008a071c5f4405d80ba02ec056857500fa041a05dc0ad00fa) (q (ReplayFast.packedGroup 6 0x61407b80f1043103de0ac81b481eb0bfc644405380a60072071c09b030a000c012801101c503c604d81e3004d03b6294801c81cb0044009802481c70564772863281a7036406940e1886e02aa025c04b07e239a206fce631e0e112206ec46505ba043206cca6d003903460688924818303046798cfd013a2c7a060c0d90176030459240d9963a02b467a40d79be6007206ac09d1619002e68d800b00e5034e003862081a300144944099813201041e1407b860e01ea060c31100f502f6186807a81770c4c03d40ad865601ea04ec31900f500c6018807a8123129403d408b894e01ea043c31d00f501fe185807a80ef102422540738812041a02bc44300ad01a620a805680a3107c02b404d81fa015a023c43100ad0106216805680570e8c02b4029800a088a013c0030c49007649d8005126d00661ea842a800b13dc0158029000a0ffc00e40059e4a001402b802b09ca2abc001801907fe009c0bc8df5042e023c020804700661b8c53382211139011e0018047081e1eec4508e610b7e15a440785a500a21c5a023c04d02d2014436980470d810146019807f1101013635687a50442011c533878c808337cc1f28f250006001402b8aaf107620dc020807b01e6061c44481830f29010601983990e8212843cd402787fe249c0158f251266000c272804c8047132403d401987fe006449380231d92006401380490675009e039807a803300145578df30a5238241fc8abd00f6111c0344005805600a4272824f155e000c29683cf004e10b47928041003213dc10688c301ee0854055808b0eaa061c15c8077015a37cc70483f9018201ec12183bd000a01ac028806901220ea40cf84a7094a1c4200cc04f003101364528813008e20fa020c3cf00dd009e5578187000600ac0148f2509ee010400e83cf004e03dc22084ef009a0f942a088c3155e100406086fd04ea087412182d3013a074c043409d8d9215643ca8839094620da043c441003a139411685c10b1a021c0198de518c61c1a043c4e5045a16fc2b48aaf14620e5423d4027805600a41e784f71186000c020801d09ca10ac0438263004d021e0bc852908da1962013c4f7005600a41e7842b01ee010400e800302f2230c792820d09ca01dc32380871bda37cc20086fd030605e435680270f2a02840194087805600a400e800302f211d203bc1790a5206443d4893308da1e7c09887928057138427b8003005605e403b8aaf0316085c04782830a52055203bc2c11e0e38dc27b806f011e08a4557818704ea3a14026c33b0bae01ea014c0030051011e0b58e610b7e16e42b685c7044204fa01dc44100ad009e0e98c3708ba306a011c93b126e000c41f802302d613844094023927624dc79289331276000c13e8937004e20fc011807b0f7e129c78a8a0110f60874282815d093e061a013c93b126e009c7928932804f229449d8003107e24dc013892f093e0aec01d85c90b7a035201dc93b000620fc45282211792034c40940279276000c41f8221004601ec250827d1401008e06e89371276000c41f85db125e118c01d8057099e1c0c22086551266133415d8027114a088407681bb1026008c0068903009a02f447987270eb9009e499893b000620fc05d802704aa02743ae403b8bb624bc49d8003107e00ec31c85c301ad00ee49b893b09de133403b89330bb624bc001883f01ba202419f803b114a09f406c403b808e24dc49d84ef09ee01dc499803b1206000c41f80dd01021d7412b82d306da022c26f4077848e24ea023c03b1206176c49784631276000c41f80dd110e11ec06f8eba807724ec49b8f0501ba01241cf879700ee23cc01d86cd01a224cc1a08d3508a234da01dc93b073e00ec02480770f2e102449b80dd01c20f0404380471a4e116469440e1927610ec3cb88f30006176c497883f01ba24cc1a080e11436188c3168df70b3e09f475a840c81c3176c42e40df81421baa06ec93b00063b0c41f40d99cc216fc2b480d780861efa06ac27d1cc1034e49d84e1126d02e61c8807a816f39ac27b40ad80060a2a04ec88704ae240a04cc3a100ad025e2998229012d01e631b805680d302b4215825d1e4a0c14027852d09ee292c12183b701a5012e16b807a802f19741bf80688013027c55183eb1da5001600280fa8003139448880d91212243c00087b3009621c478b8833002e01e44898099121a052c44c8027001102664878f251225005e00b890e809703543d9890f122608ac1278aaf0132242c14180b880031ecc487804b121a135448580b71066000406c890902d207fc02188710c5a167c73080d71225012e05b883301b22424487801712161ecc03c81ff029621c444c82a91225005e55789128003035411580d9121220cc48780dd09aa243423281d10cfe05e400b81b9113200040a18912802f1b7c06c890902d623a43a881591dce012c04e8c1b002e2f3206ec1d101b22424488890b01ba21c478b88330f66074c2d2862d0b3e398411a891311320a943a8809d0dbd037606c89091216118c06e80790f65037606c8909016e20cc0b58a7f1de50366488804f121d035641980b78006244a026c04d016d034e026865a818f01340fd40bd809a1ce205dc04d08bd02ce02689ae8157013429f4097809a145a044c3f500f5001e04d8006810301340df406385b601ea02bc91b123a) (ReplayFast.packedGroup 6 0x167c00f40378f7a00143e040359d260382015c01d003500a6749807a8037003449c40158066002e006803901b200640208449001600540148ee5003500a621e8000803733ec680808719d9005600a801900163b94060400b81220064020800b003500360068044804f139401a400989ca0022011c4e502a5008627280e8803f139411a401b866e008a00cc019000602dc49c4019816e03b4141800d1271005e2728ef0801b035c076801700360034131801900bd006e076801707b21da2006c01701b2003403f802707c6008400f80150052056400d806a8053005c06c800d00fe00a417b803b0102008400f8015000a00fc1a487bc804f003400b80d900fe00a401082f7002a00141eb8e59004e10dc02987bc804f005c06c800d00420054002801b0f790036076801700fe001404d8023001e334c0088a4b0026003401585110a26017c28182c104ca0f8c013803a8057005c03f802300260034525801119a6003c002809b005600dc21583d5012e017c013403781da005c015807f0046004c0068a4b0022334c007800501360b04131802780e603ec19e81f7004d00ae076803b00560212014c021001b005c0028991006e086410d800d1c5e00a42cd4037802e001401e842b07aa017c01b87bc807b03b4131804f006f1d3c1a44017809e00dc00a803d002e014400f804880a303b40028dc90692098c02a4049809e00dc00a803d0092005c00d82a500aa03b4002826300a60d2429e821b00c9006e04d8159015e006a00bc037009200f400a804f002e00146e482190a5a007c03d801b800a026c065808d185e2b940d68c1a802f03b40278037002a00f41a4826300be3c1c215801f00a201a400b806f00ae056400d809280af0adc3be401781da013c01e8037002a0d24024801f04ce001400b82a5038e006c37482131021012601e8037002a013c002852d076e0ee402f804880a703b4002852d04c601261a482191b9201e40c7403f800a372410d80fa807b008401bc053104e03b40278053009201c40028219002e0a9419b8089078e00f4384808300da1d2c0028219025a0f1c041800f0212015c487803f1a6600dc63d405788aa348201fc19b1a1a2f8401f8d0a807b013c029800500e2086419b874b0092005c152800f002203ec0398057007a01ba044c0ed0e96003c02f826308562f7c00880fa8107026c0e9401781360564057801702c20c946178c1f0106069c60d407180e2209c02940838026159a038c0530092026c03880af02b2013c19b80830112023460f8c1b034e30ba046c00509f502260028e8a8107026c00280ca80e3014c19b82b7000a003c3a5813900260732029c02301da1004027800519a6014c52580130122015413184fb0259017e076852d04c6031c2c3405581be10aa00bc0830066005c34984e50d921ab40b28055000201dc2728165046a17042c683f1011a1b8c00e86e8802f13940198083015e01c400b8165046a17042a8858d1b6a000403b8031011203ac3b680630d4e00740d7401789ca05640578083006601c40e8864f0e52005c03b80011b6a0154302816303a616641368c190f5d005e272803307e6017c2c180e7016230bc06a801680e30744272879502b215dc1f98c2f00e201dc0008a6b0c0a21042c4800501d608640168566810301cc0408afe8123003c00a8cd300220b82046c06306e9020e0338083011a00ca042c42b04ba02ca027c0050f790076027801c80ff0fec00e4045808a03b203dc04700f30adc055407781e60072038c01d107a022c027883680db033469d819b1a1d016e75f801c8083010401c80531dca05640604041803a0104054809907fa034c0368079002a1f04376803100b501b6036801c808300747498041072501b6027893880b721043e0881502ca05e4494808b1671014e00a801100f1013641e8005108100e6704801c806f0f3469f4035813e054406e40278f7a04b40828111004e022c3bb40279a5e34ec03d8d32802f028402f8034800f009c0078003002e001c009814d0022292c06c803903ee00da01cc017029a001c06c8a4b0022004c0078003056600de0e386ed120a1d7c40a809f0761009e0078003002e09340088cd3056a03fc3af84e50a71005e013801701ca051a013c0db014e039400b809b017e01ac6fa84f70f79005e00b8025009a007c0138037032634cc05e8d2e806f009c00b8025003e03945bc8b7300f62dfa013c04d002e03940ca81a1166201fc02940178136005c013803701e200e410c405381ca009400f8b2e809b039404d818500a6016c5a2804d00fe009400f8b4280b7026c0c2809d015a359a029cb4d00a635a200bc0e5013606141a4825f002e01345a68053817635aa026c09d00fe00845a14017806e039404d81850692065c120857b000e0f2c12f80bf0456005c0ad8b3d0bde01340cd81a100fe00845ac404d821203d404a8b090af215cc0524017806e039404d82ad030a0d240cb82410af6001c1e58227000602fc03680710592070475e8245009a081c040807707c636f444f817702e20214187801700a603d40a4809504b20322029c0910116248201bc01d01c6026c0c28053142602fc072800702fe056407b804f004200dc59e80330d4e022c0318d7916e606646b24037803a026c02d80271156210c077803707c503de07180e50136))) (q (ReplayFast.packedGroup 4 0x53c77282b5003a10f42248133170610dc2518042803b00ac00682b5002a0014749804700520384361881511ea24d40b3807c803300ac002800d013621f405a8015001200843af85830b020ad42fe8607194a37a401a88f48017006c00286ec800f006c00e8033000e000c00c87c112521bb4005808b00622c945b98151004601743af403380560032005c00b019d008e00582f6803f002c3824017801625aa006c00b009a00cc068803702d2006c06b800507ca003400b80630116008c3af4017801600cc03b800100ce0e5c1d6801f0c090036068800d0036001400c84f700c2085c00b82d300b1009e49680051261003600d803f01a2003401e80d709aa0f9400580330ebe23d449a86ed004e1f0201fc03f001a00e402080290087010c498800b00ee000401980d709aa0f946f285fb1bee36e447a83411269010e005800d00e9010600580d1001a01d400bc0d707ca005a01fc00d003600fc05c88f4807f002c068803300c600341f888f5002e002c019804d007e028c06187c0807f002c0198063007a135401f80290ebd00fe0058033009618042b58ef51269005e0058033009a2054376816b002d00f64988039807200ee01580d08073005401d804d1dde00e201dc04d0072028400286e88073013401b8043009a00dc0b4862d003f) (q (ReplayFast.packedGroup 3 0x2c06b8037018a21f400786ed11ea0ccc05a801915363b94085801c8017000c003800f09ee13bc008808f0026085c012870f056635dc0fa4009805a000e015800d000e000c00d84d5000a01dc005802f013600dc00a86ed10fa000449a801711ea370477280090ebd005e01d800b099606b403e40038076001c01380390006026c00b80150dda21f43af807700023b940044017804e00e40108007000601dc00b801f07ce1c2a00bc3f307de005a010c007004e00e415a80030f82128c231800b005e005403b80e100020e1c47a400b80b600ac068802b000e002c01b80d70036001403f8015001a000404d887d0032) (ReplayFast.packedGroup 0 0x6c01580070006002400280770076016c00680010136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22882 : (runProg 6 (evenMask 217) (s22882,get4 s22882 0) p22882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h48 h64 h66 h76 h79 h84 h87 h96 h99 h104 h112 h116 h118 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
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
  have u63 := (R u64 (R u62 (R u48 Z3267 48) 62) 64)
  have u60 := (R u64 (R u62 (R u48 Z3276 48) 62) 64)
  have u56 := (R u64 (R u62 (R u48 Z3278 48) 62) 64)
  have u32 := (R u64 (R u62 (R u48 Z3280 48) 62) 64)
  have good : Claims4 f s22882 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5235 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z6124,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7042,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3712⟩,⟨⟨(R u7 Z342 7),(R Z5452 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1424,Z6492,Z1424,Z1424⟩,⟨(R (R Z2608 u116 116) u118 118),Z7221,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z5614 u32 32) u56 56) u96 96),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1790,Z6754,Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7486 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4865 u56 56) u76 76)⟩,⟨⟨Z940,(R (R Z5814 u56 56) u60 60),Z940,Z940⟩,⟨(R u7 Z1992 7),(R Z6879 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3432,(R Z7743 u104 104),Z3432,Z3432⟩,(R Z5050 u63 63)⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z5308 u60 60),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u57 Z1242 57),Z6260,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z7072,Z2336,Z2336⟩,Z3763⟩,⟨⟨Z456,(R (R Z5517 u32 32) u96 96),Z456,Z456⟩,⟨Z1490,(R Z6596 u116 116),Z1490,Z1490⟩,⟨Z2669,Z7298,Z2669,Z2669⟩,(R Z4747 u76 76)⟩,⟨⟨Z682,(R (R Z5638 u32 32) u96 96),Z682,Z682⟩,⟨Z1832,Z6789,Z1832,Z1832⟩,⟨(R u57 Z3032 57),Z7519,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4901 u56 56) u60 60) u76 76)⟩,⟨⟨Z980,(R Z5863 u56 56),Z980,Z980⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3500,(R Z7808 u104 104),Z3500,Z3500⟩,(R (R (R Z5089 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5351 u32 32) u63 63) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1328,(R Z6332 u104 104),Z1328,Z1328⟩,⟨Z2439,Z7107,Z2439,Z2439⟩,Z3818⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z5577,(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1592,(R (R Z6682 u104 104) u116 116),Z1592,Z1592⟩,⟨Z2761,Z7401,Z2761,Z2761⟩,(R (R (R Z4771 u32 32) u76 76) u96 96)⟩,⟨⟨(R u7 Z714 7),Z5663,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z6809,Z1879,Z1879⟩,⟨Z3257,Z7568,Z3257,Z3257⟩,Z4947⟩,⟨⟨Z1047,(R Z6002 u99 99),Z1047,Z1047⟩,⟨Z2183,Z6924,Z2183,Z2183⟩,Z3569,(R (R (R (R Z5126 u32 32) u63 63) u84 84) u96 96)⟩⟩,⟨⟨⟨Z293,Z5404,Z293,Z293⟩,⟨Z1370,Z6410,Z1370,Z1370⟩,⟨Z2507,Z7191,Z2507,Z2507⟩,(R Z3983 u76 76)⟩,⟨⟨Z563,(R (R (R Z5595 u32 32) u56 56) u96 96),Z563,Z563⟩,⟨(R Z1735 u2 2),Z6731,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2862,Z7447,Z2862,Z2862⟩,(R (R (R Z4830 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5745 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,(R Z6841 u99 99),Z1937,Z1937⟩,⟨Z3373,Z7596,Z3373,Z3373⟩,(R Z5000 u60 60)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6048,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2239 u99 99) u123 123),Z6946,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3649,(R (R Z5171 u63 63) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5239 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),(R Z6150 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z7051 u116 116),Z2295,Z2295⟩,Z3718⟩,⟨⟨(R u71 Z362 71),Z5468,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6524,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2619,(R Z7246 u116 116),Z2619,Z2619⟩,(R (R (R Z4463 u32 32) u60 60) u96 96)⟩,⟨⟨Z652,(R (R Z5619 u32 32) u96 96),Z652,Z652⟩,⟨Z1820,Z6760,Z1820,Z1820⟩,⟨(R u121 Z2953 121),Z7492,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4874 u60 60) u76 76)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5828,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3439,(R Z7750 u99 99),Z3439,Z3439⟩,(R (R Z5056 u60 60) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),Z6284,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2346,(R Z7077 u104 104),Z2346,Z2346⟩,Z3780⟩,⟨⟨(R u66 Z484 66),(R Z5530 u60 60),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨Z1498,(R Z6622 u116 116),Z1498,Z1498⟩,⟨(R (R Z2687 u56 56) u60 60),Z7303,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z687,(R (R (R Z5642 u32 32) u63 63) u96 96),Z687,Z687⟩,⟨Z1836,Z6794,Z1836,Z1836⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7527,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z984,(R (R Z5871 u60 60) u63 63),Z984,Z984⟩,⟨Z2151,Z6903,Z2151,Z2151⟩,⟨Z3519,(R Z7820 u99 99),Z3519,Z3519⟩,(R (R Z5113 u60 60) u84 84)⟩⟩,⟨⟨⟨Z247,Z5365,Z247,Z247⟩,⟨Z1338,Z6354,Z1338,Z1338⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7135 u116 116),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3833⟩,⟨⟨Z548,(R Z5581 u56 56),Z548,Z548⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6708,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R Z2769 u118 118),Z7411,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R (R (R Z4786 u32 32) u76 76) u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5696 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z6814,Z1897,Z1897⟩,⟨(R Z3261 u128 128),(R Z7581 u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R Z6012 u104 104),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z2188,Z6928,Z2188,Z2188⟩,Z3593,(R (R Z5136 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5417 u60 60) u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1378,Z6428,Z1378,Z1378⟩,⟨(R u121 Z2535 121),(R Z7195 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4035 u76 76)⟩,⟨⟨Z571,(R (R Z5599 u32 32) u96 96),Z571,Z571⟩,⟨Z1752,Z6735,Z1752,Z1752⟩,⟨(R Z2875 u87 87),(R Z7461 u99 99),(R Z2875 u87 87),(R Z2875 u87 87)⟩,(R (R (R (R Z4835 u32 32) u56 56) u76 76) u96 96)⟩,⟨⟨Z879,(R Z5759 u60 60),Z879,Z879⟩,⟨Z1968,(R Z6854 u116 116),Z1968,Z1968⟩,⟨Z3382,(R (R Z7616 u99 99) u116 116),Z3382,Z3382⟩,(R Z5011 u63 63)⟩,⟨⟨Z1107,Z6068,Z1107,Z1107⟩,⟨Z2244,Z6976,Z2244,Z2244⟩,Z3663,(R (R Z5185 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R Z5244 u32 32) u56 56) u96 96),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R Z1205 u56 56),Z6212,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7059,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3735⟩,⟨⟨(R u71 Z368 71),(R Z5504 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6554,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2634,(R Z7270 u116 116),Z2634,Z2634⟩,(R Z4736 u76 76)⟩,⟨⟨Z663,(R (R (R Z5623 u32 32) u60 60) u96 96),Z663,Z663⟩,⟨Z1824,Z6779,Z1824,Z1824⟩,⟨(R u121 Z2961 121),Z7497,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4889 u76 76)⟩,⟨⟨Z972,(R (R Z5836 u56 56) u63 63),Z972,Z972⟩,⟨(R u48 Z2041 48),Z6890,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3451,(R Z7759 u104 104),Z3451,Z3451⟩,(R Z5069 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5342 u32 32) u96 96),Z161,Z161⟩,⟨(R Z1312 u58 58),Z6304,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2384 126),Z7082,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3793⟩,⟨⟨Z493,(R Z5549 u60 60),Z493,Z493⟩,⟨(R u126 Z1536 126),(R Z6644 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2719,Z7322,Z2719,Z2719⟩,(R (R Z4757 u76 76) u84 84)⟩,⟨⟨Z700,(R (R (R Z5646 u32 32) u63 63) u96 96),Z700,Z700⟩,⟨Z1844,(R Z6799 u99 99),Z1844,Z1844⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7547 u99 99) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4921⟩,⟨⟨Z988,Z5972,Z988,Z988⟩,⟨(R (R Z2161 u46 46) u58 58),Z6909,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3534,(R (R Z7828 u99 99) u116 116),Z3534,Z3534⟩,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5373,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1346,Z6368,Z1346,Z1346⟩,⟨(R u64 (R u48 Z2460 48) 64),(R (R Z7153 u99 99) u104 104),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3841⟩,⟨⟨Z554,(R (R Z5585 u56 56) u63 63),Z554,Z554⟩,⟨(R u1 Z1672 1),Z6717,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7419,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R (R Z4800 u32 32) u76 76) u96 96)⟩,⟨⟨(R u48 Z771 48),(R (R Z5705 u56 56) u60 60),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6822 u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z3337,Z7588,Z3337,Z3337⟩,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z1076,Z6028,Z1076,Z1076⟩,⟨Z2212,Z6934,Z2212,Z2212⟩,Z3610,(R (R Z5145 u56 56) u84 84)⟩⟩,⟨⟨⟨Z334,(R (R Z5434 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1390 u123 123),Z6452,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2560,Z7202,Z2560,Z2560⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z615,(R (R Z5604 u32 32) u96 96),Z615,Z615⟩,⟨(R u66 Z1756 66),(R Z6741 u99 99),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7468 u99 99),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4845 u76 76)⟩,⟨⟨(R u66 Z907 66),(R Z5784 u60 60),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R Z1975 u118 118),Z6859,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3388,(R Z7641 u116 116),Z3388,Z3388⟩,(R Z5028 u63 63)⟩,⟨⟨(R Z1125 u118 118),(R Z6082 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u48 Z2253 48),Z6995,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3689,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5275 u60 60),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6240,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2326,Z7064,Z2326,Z2326⟩,Z3756⟩,⟨⟨(R u1 Z398 1),(R (R Z5512 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,(R Z6576 u99 99),Z1476,Z1476⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R Z7285 u104 104) u116 116),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,(R Z4741 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5628 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1828,Z6783,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7510 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4896 u60 60) u76 76)⟩,⟨⟨Z976,(R Z5858 u60 60),Z976,Z976⟩,⟨(R u57 Z2089 57),(R Z6894 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3458,(R Z7799 u99 99),Z3458,Z3458⟩,(R Z5080 u84 84)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z5347 u32 32) u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1316,Z6318,Z1316,Z1316⟩,⟨(R Z2396 u112 112),(R Z7093 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3805⟩,⟨⟨Z515,Z5562,Z515,Z515⟩,⟨(R Z1547 u96 96),Z6664,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7375 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4765 u56 56) u76 76) u84 84)⟩,⟨⟨Z704,(R (R (R (R Z5651 u32 32) u56 56) u63 63) u96 96),Z704,Z704⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6804 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u126 Z3205 126),(R Z7555 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4931⟩,⟨⟨Z1023,Z5988,Z1023,Z1023⟩,⟨Z2173,Z6919,Z2173,Z2173⟩,Z3563,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z288,(R Z5379 u56 56),Z288,Z288⟩,⟨Z1358,(R Z6382 u104 104),Z1358,Z1358⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z7168 u116 116),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3868⟩,⟨⟨Z559,(R (R Z5590 u32 32) u96 96),Z559,Z559⟩,⟨Z1724,Z6723,Z1724,Z1724⟩,⟨Z2854,Z7430,Z2854,Z2854⟩,(R (R (R Z4826 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5724 u63 63),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1924,Z6831,Z1924,Z1924⟩,⟨Z3355,(R Z7592 u104 104),Z3355,Z3355⟩,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨Z1088,Z6040,Z1088,Z1088⟩,⟨Z2222,(R Z6939 u99 99),Z2222,Z2222⟩,Z3633,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5440 u32 32) u56 56) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1396,Z6472,Z1396,Z1396⟩,⟨(R Z2584 u58 58),Z7206,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R Z4423 u32 32) u96 96)⟩,⟨⟨Z624,(R (R Z5609 u32 32) u96 96),Z624,Z624⟩,⟨Z1773,Z6749,Z1773,Z1773⟩,⟨(R u57 Z2940 57),Z7475,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4856 u56 56) u76 76)⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R Z5805 u60 60),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z6867 u99 99) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3424,(R Z7710 u116 116),Z3424,Z3424⟩,(R Z5045 u60 60)⟩,⟨⟨(R u7 Z1132 7),Z6098,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2271,(R (R Z7017 u99 99) u104 104),Z2271,Z2271⟩,Z3696,(R Z5206 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5236 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),Z6130,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7043,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3713⟩,⟨⟨(R u7 Z343 7),(R Z5462 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6494,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2611 u118 118),Z7223,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5615 u32 32) u60 60) u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1791,Z6756,Z1791,Z1791⟩,⟨(R u121 Z2950 121),(R Z7488 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4866 u60 60) u76 76)⟩,⟨⟨Z941,(R (R Z5816 u60 60) u63 63),Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z6881 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3433,Z7744,Z3433,Z3433⟩,(R Z5052 u60 60)⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z5312 u60 60) u63 63),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u57 Z1248 57),(R Z6268 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z7073,Z2339,Z2339⟩,Z3775⟩,⟨⟨Z459,(R (R (R Z5518 u32 32) u56 56) u96 96),Z459,Z459⟩,⟨Z1495,Z6600,Z1495,Z1495⟩,⟨Z2670,Z7299,Z2670,Z2670⟩,(R (R Z4748 u56 56) u76 76)⟩,⟨⟨Z684,(R (R Z5639 u32 32) u96 96),Z684,Z684⟩,⟨Z1833,Z6790,Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R Z7520 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4903 u60 60) u63 63) u76 76)⟩,⟨⟨Z981,(R Z5864 u60 60),Z981,Z981⟩,⟨(R u121 Z2121 121),(R Z6899 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3505,(R (R Z7810 u104 104) u116 116),Z3505,Z3505⟩,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5353,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1331,Z6340,Z1331,Z1331⟩,⟨Z2441,(R Z7126 u116 116),Z2441,Z2441⟩,Z3823⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R Z5578 u56 56),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6688 u104 104),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2764,(R Z7406 u104 104),Z2764,Z2764⟩,(R Z4774 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5670 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6810,Z1888,Z1888⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7576 u116 116),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩,Z4948⟩,⟨⟨Z1049,(R Z6004 u99 99),Z1049,Z1049⟩,⟨Z2185,(R Z6925 u99 99),Z2185,Z2185⟩,Z3570,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5406 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1372,Z6412,Z1372,Z1372⟩,⟨(R u57 Z2509 57),Z7192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z3999 u32 32) u76 76) u96 96)⟩,⟨⟨Z564,(R (R (R Z5596 u32 32) u60 60) u96 96),Z564,Z564⟩,⟨Z1749,Z6732,Z1749,Z1749⟩,⟨Z2865,(R Z7448 u104 104),Z2865,Z2865⟩,(R (R (R Z4832 u32 32) u76 76) u96 96)⟩,⟨⟨Z864,(R Z5749 u63 63),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6843 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3375,(R Z7603 u116 116),Z3375,Z3375⟩,(R Z5001 u63 63)⟩,⟨⟨Z1103,Z6056,Z1103,Z1103⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6957 u116 116),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3653,(R (R Z5180 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5241 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z6158,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z7054,Z2310,Z2310⟩,Z3719⟩,⟨⟨(R u71 Z363 71),(R Z5479 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6538,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2620,(R Z7252 u104 104),Z2620,Z2620⟩,(R (R (R Z4467 u32 32) u63 63) u96 96)⟩,⟨⟨Z653,(R (R Z5620 u32 32) u96 96),Z653,Z653⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R u121 Z2958 121),Z7493,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4875 u63 63) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5830 u60 60),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,(R (R Z7752 u99 99) u116 116),Z3441,Z3441⟩,(R (R (R Z5060 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5327 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1288,(R Z6288 u116 116),Z1288,Z1288⟩,⟨Z2347,Z7078,Z2347,Z2347⟩,Z3782⟩,⟨⟨Z485,Z5534,Z485,Z485⟩,⟨Z1499,(R Z6632 u99 99),Z1499,Z1499⟩,⟨(R Z2689 u56 56),Z7307,(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R (R Z4752 u76 76) u84 84)⟩,⟨⟨Z689,(R (R Z5643 u32 32) u96 96),Z689,Z689⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨(R (R Z3120 u123 123) u128 128),Z7528,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩,(R Z4909 u84 84)⟩,⟨⟨Z985,Z5956,Z985,Z985⟩,⟨(R (R Z2157 u46 46) u58 58),Z6904,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3521,(R Z7822 u99 99),Z3521,Z3521⟩,(R (R Z5114 u63 63) u84 84)⟩⟩,⟨⟨⟨Z267,Z5367,Z267,Z267⟩,⟨Z1339,Z6356,Z1339,Z1339⟩,⟨(R (R Z2451 u79 79) u112 112),Z7146,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3837⟩,⟨⟨Z549,(R Z5582 u60 60),Z549,Z549⟩,⟨(R (R Z1605 u79 79) u87 87),Z6713,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2770 u118 118),Z7412,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4793 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5700 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,Z6815,Z1899,Z1899⟩,⟨Z3318,(R Z7583 u104 104),Z3318,Z3318⟩,Z4971⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6020,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2189,(R Z6930 u116 116),Z2189,Z2189⟩,Z3594,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5431 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,(R Z6432 u104 104),Z1379,Z1379⟩,⟨(R u121 Z2538 121),(R Z7197 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z572,(R (R Z5600 u32 32) u96 96),Z572,Z572⟩,⟨(R u66 Z1753 66),Z6737,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R Z2876 u87 87),(R Z7463 u104 104),(R Z2876 u87 87),(R Z2876 u87 87)⟩,(R (R (R (R Z4836 u32 32) u60 60) u76 76) u96 96)⟩,⟨⟨Z882,(R Z5760 u63 63),Z882,Z882⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6856 u99 99),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3384,(R (R Z7625 u104 104) u116 116),Z3384,Z3384⟩,(R Z5018 u56 56)⟩,⟨⟨Z1108,Z6070,Z1108,Z1108⟩,⟨Z2246,(R Z6980 u116 116),Z2246,Z2246⟩,Z3671,(R (R Z5188 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R Z5245 u32 32) u60 60) u96 96),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6224,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R Z386 u104 104),(R (R Z5506 u56 56) u60 60),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6558,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2635,(R (R Z7273 u99 99) u104 104),Z2635,Z2635⟩,(R (R (R Z4738 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5624 u32 32) u63 63) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1825,Z6780,Z1825,Z1825⟩,⟨(R u121 Z2962 121),Z7498,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4892 u60 60) u76 76)⟩,⟨⟨Z973,(R (R Z5837 u60 60) u63 63),Z973,Z973⟩,⟨(R Z2053 u56 56),Z6891,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3454,(R (R Z7761 u104 104) u116 116),Z3454,Z3454⟩,(R (R Z5071 u60 60) u84 84)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z5343 u32 32) u96 96),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6308,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7083,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3799⟩,⟨⟨Z499,(R Z5557 u60 60),Z499,Z499⟩,⟨(R u126 Z1544 126),(R (R Z6646 u99 99) u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,Z7337,Z2735,Z2735⟩,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨Z701,(R (R (R Z5648 u32 32) u60 60) u96 96),Z701,Z701⟩,⟨Z1859,(R Z6801 u104 104),Z1859,Z1859⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7550 u99 99) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z989,Z5976,Z989,Z989⟩,⟨(R (R Z2162 u46 46) u58 58),Z6911,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3545,(R Z7831 u99 99),Z3545,Z3545⟩,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5376,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1347,Z6370,Z1347,Z1347⟩,⟨(R u64 (R u48 Z2462 48) 64),(R (R Z7156 u99 99) u116 116),(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3854⟩,⟨⟨Z555,(R (R Z5587 u32 32) u96 96),Z555,Z555⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,⟨(R (R Z2850 u56 56) u63 63),Z7420,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R (R Z4813 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z779 u32 32),(R (R Z5707 u60 60) u63 63),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1921 u69 69),(R Z6827 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3351,Z7589,Z3351,Z3351⟩,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z1077,Z6030,Z1077,Z1077⟩,⟨Z2213,Z6936,Z2213,Z2213⟩,Z3611,(R (R Z5146 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5435 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u123 123),Z6460,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2576,Z7203,Z2576,Z2576⟩,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z620,(R (R (R Z5606 u32 32) u60 60) u96 96),Z620,Z620⟩,⟨(R u66 Z1757 66),(R Z6743 u104 104),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7469 u99 99) u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R (R Z4846 u56 56) u76 76)⟩,⟨⟨Z908,(R (R Z5786 u56 56) u60 60),Z908,Z908⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6861 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3413,(R Z7665 u116 116),Z3413,Z3413⟩,(R Z5034 u60 60)⟩,⟨⟨(R Z1126 u118 118),(R Z6084 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u48 Z2255 48),(R Z6996 u104 104),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3690,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5283 u60 60),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6244,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2330,Z7068,Z2330,Z2330⟩,Z3758⟩,⟨⟨Z440,(R (R Z5513 u32 32) u96 96),Z440,Z440⟩,⟨Z1484,Z6580,Z1484,Z1484⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z7293,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,(R Z4742 u76 76)⟩,⟨⟨Z679,(R (R (R Z5629 u32 32) u56 56) u96 96),Z679,Z679⟩,⟨Z1829,Z6785,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4897 u63 63) u76 76)⟩,⟨⟨Z977,(R Z5859 u63 63),Z977,Z977⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,(R (R Z7801 u99 99) u116 116),Z3471,Z3471⟩,(R Z5083 u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5348 u32 32) u96 96),Z166,Z166⟩,⟨Z1317,(R Z6324 u99 99),Z1317,Z1317⟩,⟨Z2401,Z7096,Z2401,Z2401⟩,Z3806⟩,⟨⟨Z518,(R Z5564 u60 60),Z518,Z518⟩,⟨Z1553,(R Z6668 u116 116),Z1553,Z1553⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7393 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4766 u60 60) u76 76) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6806,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u126 Z3206 126),(R (R Z7559 u104 104) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4935 u60 60)⟩,⟨⟨Z1032,Z5990,Z1032,Z1032⟩,⟨Z2175,Z6920,Z2175,Z2175⟩,Z3564,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z289,Z5382,Z289,Z289⟩,⟨Z1363,Z6390,Z1363,Z1363⟩,⟨(R u48 Z2472 48),Z7173,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3875⟩,⟨⟨Z560,(R (R Z5592 u32 32) u96 96),Z560,Z560⟩,⟨Z1726,Z6725,Z1726,Z1726⟩,⟨Z2856,(R Z7442 u116 116),Z2856,Z2856⟩,(R (R (R Z4827 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5727,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1925,(R Z6832 u99 99),Z1925,Z1925⟩,⟨Z3357,Z7593,Z3357,Z3357⟩,(R (R (R Z4988 u32 32) u56 56) u96 96)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6042,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2228,Z6940,Z2228,Z2228⟩,Z3642,(R (R Z5163 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z5441 u32 32) u60 60) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1397,(R Z6476 u104 104),Z1397,Z1397⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7213 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z625,(R (R Z5611 u32 32) u96 96),Z625,Z625⟩,⟨Z1787,Z6750,Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R Z7480 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4857 u60 60) u76 76)⟩,⟨⟨Z926,(R Z5809 u60 60),Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z6869 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3425,(R (R Z7716 u99 99) u116 116),Z3425,Z3425⟩,(R Z5046 u63 63)⟩,⟨⟨(R u7 Z1135 7),Z6100,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2276,Z7023,Z2276,Z2276⟩,Z3707,(R (R Z5222 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5237 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),Z6136,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7048 u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3715⟩,⟨⟨(R u7 Z344 7),(R Z5463 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6500,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7225 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R (R (R Z4459 u32 32) u56 56) u96 96)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R (R Z5616 u32 32) u63 63) u96 96),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1818,(R Z6757 u99 99),Z1818,Z1818⟩,⟨(R u121 Z2951 121),Z7490,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4867 u63 63) u76 76)⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z5826 u60 60),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3434,(R Z7746 u116 116),Z3434,Z3434⟩,(R Z5053 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5314 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z6272,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2342,Z7074,Z2342,Z2342⟩,Z3776⟩,⟨⟨(R Z461 u2 2),(R (R (R Z5519 u32 32) u60 60) u96 96),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨Z1496,(R Z6610 u104 104),Z1496,Z1496⟩,⟨Z2676,(R Z7300 u99 99),Z2676,Z2676⟩,(R (R Z4749 u60 60) u76 76)⟩,⟨⟨Z685,(R (R (R Z5640 u32 32) u56 56) u96 96),Z685,Z685⟩,⟨Z1834,(R Z6791 u116 116),Z1834,Z1834⟩,⟨(R u57 Z3034 57),Z7522,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4904 u84 84)⟩,⟨⟨Z982,(R Z5865 u63 63),Z982,Z982⟩,⟨(R (R Z2131 u73 73) u97 97),Z6900,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3509,(R Z7813 u116 116),Z3509,Z3509⟩,(R (R (R Z5102 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5359,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1336,(R Z6342 u116 116),Z1336,Z1336⟩,⟨Z2444,(R Z7132 u104 104),Z2444,Z2444⟩,Z3824⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5579 u60 60),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6702 u116 116),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2766 u118 118),Z7407,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5678 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,(R Z6811 u99 99),Z1893,Z1893⟩,⟨(R (R Z3259 u123 123) u128 128),Z7578,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩,(R Z4949 u56 56)⟩,⟨⟨Z1058,Z6008,Z1058,Z1058⟩,⟨Z2186,Z6926,Z2186,Z2186⟩,Z3572,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5408,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,Z6416,Z1373,Z1373⟩,⟨(R u57 Z2512 57),Z7193,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4007 u76 76)⟩,⟨⟨Z566,(R (R (R Z5597 u32 32) u63 63) u96 96),Z566,Z566⟩,⟨Z1750,Z6733,Z1750,Z1750⟩,⟨(R Z2873 u87 87),Z7449,(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R (R Z4833 u32 32) u76 76) u96 96)⟩,⟨⟨Z875,(R (R Z5750 u56 56) u60 60),Z875,Z875⟩,⟨(R (R Z1949 u46 46) u54 54),Z6844,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3376,(R Z7610 u116 116),Z3376,Z3376⟩,Z5006⟩,⟨⟨Z1104,Z6060,Z1104,Z1104⟩,⟨Z2242,Z6961,Z2242,Z2242⟩,Z3658,(R (R Z5181 u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5242 u32 32) u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1182,Z6168,Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z7055,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3722⟩,⟨⟨(R u71 Z365 71),(R Z5497 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z6548,Z1447,Z1447⟩,⟨Z2623,Z7266,Z2623,Z2623⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z654,(R (R Z5621 u32 32) u96 96),Z654,Z654⟩,⟨Z1822,Z6764,Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R Z7494 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4881 u60 60) u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5834 u63 63),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,(R Z7753 u99 99),Z3443,Z3443⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5340 u32 32) u96 96),Z141,Z141⟩,⟨(R (R Z1310 u30 30) u58 58),Z6292,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z7079,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3783⟩,⟨⟨(R u66 Z486 66),(R Z5540 u60 60),(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u126 Z1533 126),(R (R Z6634 u99 99) u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7315 u104 104),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,(R (R (R (R Z4755 u32 32) u76 76) u84 84) u96 96)⟩,⟨⟨Z696,(R (R (R Z5644 u32 32) u56 56) u96 96),Z696,Z696⟩,⟨Z1838,Z6796,Z1838,Z1838⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7529 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4915 u84 84)⟩,⟨⟨Z986,Z5968,Z986,Z986⟩,⟨(R (R Z2159 u46 46) u58 58),Z6905,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3527,(R (R Z7823 u99 99) u104 104),Z3527,Z3527⟩,(R (R (R Z5115 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5371 u60 60),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1340,Z6362,Z1340,Z1340⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7147 u104 104),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3839⟩,⟨⟨Z551,(R Z5583 u63 63),Z551,Z551⟩,⟨(R u1 Z1663 1),Z6715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z7413,Z2825,Z2825⟩,(R (R Z4796 u56 56) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5703 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1905,(R Z6816 u116 116),Z1905,Z1905⟩,⟨Z3325,Z7584,Z3325,Z3325⟩,(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z6022 u116 116),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2207,Z6932,Z2207,Z2207⟩,Z3595,(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5432 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z6440,Z1384,Z1384⟩,⟨(R u121 Z2544 121),Z7198,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4131 u84 84)⟩,⟨⟨Z599,(R (R Z5602 u32 32) u96 96),Z599,Z599⟩,⟨(R u66 Z1754 66),Z6738,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R Z2877 u87 87),Z7465,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96)⟩,⟨⟨(R Z885 u2 2),(R Z5766 u60 60),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6857,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3385,(R Z7628 u116 116),Z3385,Z3385⟩,(R Z5019 u60 60)⟩,⟨⟨Z1114,Z6078,Z1114,Z1114⟩,⟨(R u48 Z2247 48),(R Z6990 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3675,(R (R (R Z5190 u56 56) u60 60) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R Z5246 u32 32) u63 63) u96 96),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1224,Z6236,Z1224,Z1224⟩,⟨Z2322,(R Z7061 u99 99),Z2322,Z2322⟩,Z3738⟩,⟨⟨(R u1 Z389 1),(R (R Z5509 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6562 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2639,(R (R Z7276 u99 99) u116 116),Z2639,Z2639⟩,(R Z4739 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5626 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1826,Z6781,Z1826,Z1826⟩,⟨(R u121 Z2963 121),(R Z7499 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4893 u63 63) u76 76)⟩,⟨⟨Z974,(R Z5854 u56 56),Z974,Z974⟩,⟨Z2083,Z6892,Z2083,Z2083⟩,⟨Z3455,(R Z7764 u116 116),Z3455,Z3455⟩,(R (R (R Z5075 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z5344 u32 32) u96 96),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6310,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z7084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3800⟩,⟨⟨Z503,(R Z5558 u63 63),Z503,Z503⟩,⟨(R u126 Z1545 126),(R Z6652 u99 99),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7351 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z702,(R (R (R Z5649 u32 32) u63 63) u96 96),Z702,Z702⟩,⟨(R (R Z1866 u99 99) u104 104),Z6802,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u126 Z3198 126),Z7553,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4926⟩,⟨⟨Z990,Z5980,Z990,Z990⟩,⟨Z2163,(R Z6912 u104 104),Z2163,Z2163⟩,⟨Z3547,(R Z7834 u104 104),Z3547,Z3547⟩,(R (R (R Z5119 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5377,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1349,(R Z6374 u99 99),Z1349,Z1349⟩,⟨(R u48 Z2463 48),(R Z7158 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3861⟩,⟨⟨Z557,(R (R Z5588 u32 32) u96 96),Z557,Z557⟩,⟨Z1715,Z6719,Z1715,Z1715⟩,⟨Z2852,(R Z7421 u116 116),Z2852,Z2852⟩,(R (R Z4824 u60 60) u76 76)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5711,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6829,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z3352,(R Z7590 u99 99),Z3352,Z3352⟩,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z1079,Z6032,Z1079,Z1079⟩,⟨Z2216,Z6937,Z2216,Z2216⟩,Z3613,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5437 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1393 u123 123),Z6464,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7204,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z621,(R (R (R Z5607 u32 32) u63 63) u96 96),Z621,Z621⟩,⟨(R u66 Z1758 66),Z6744,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7472 u99 99) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4847 u60 60) u76 76)⟩,⟨⟨(R u66 Z909 66),(R Z5794 u60 60),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1977,(R (R Z6864 u99 99) u104 104),Z1977,Z1977⟩,⟨Z3415,(R Z7695 u116 116),Z3415,Z3415⟩,(R Z5035 u63 63)⟩,⟨⟨(R Z1127 u118 118),Z6090,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u48 Z2260 48),(R Z6999 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3691,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5288,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1235,Z6248,Z1235,Z1235⟩,⟨Z2332,Z7069,Z2332,Z2332⟩,Z3759⟩,⟨⟨Z452,(R (R Z5515 u32 32) u96 96),Z452,Z452⟩,⟨Z1485,(R Z6584 u104 104),Z1485,Z1485⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z7294,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,(R Z4745 u76 76)⟩,⟨⟨Z680,(R (R (R Z5630 u32 32) u60 60) u96 96),Z680,Z680⟩,⟨Z1830,(R Z6786 u99 99),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7517 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4899 u60 60) u76 76)⟩,⟨⟨Z978,(R (R Z5860 u56 56) u60 60),Z978,Z978⟩,⟨(R u57 Z2102 57),(R Z6896 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3489,(R Z7803 u104 104),Z3489,Z3489⟩,(R Z5084 u84 84)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R Z5349 u32 32) u56 56) u96 96),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1325,Z6328,Z1325,Z1325⟩,⟨(R u48 Z2402 48),Z7097,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3808⟩,⟨⟨Z519,(R Z5565 u63 63),Z519,Z519⟩,⟨(R Z1574 u32 32),Z6672,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2757,Z7398,Z2757,Z2757⟩,(R (R (R Z4767 u63 63) u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),Z5659,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6807,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z3209 126),(R Z7562 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z1044,Z5996,Z1044,Z1044⟩,⟨Z2177,Z6922,Z2177,Z2177⟩,Z3566,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5386,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1368,Z6404,Z1368,Z1368⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7179,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3881⟩,⟨⟨Z561,(R (R Z5593 u32 32) u96 96),Z561,Z561⟩,⟨Z1729,(R Z6726 u104 104),Z1729,Z1729⟩,⟨Z2857,Z7445,Z2857,Z2857⟩,(R (R (R Z4828 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5731 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z6835,Z1928,Z1928⟩,⟨Z3359,Z7594,Z3359,Z3359⟩,(R (R (R Z4989 u32 32) u60 60) u96 96)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z6044,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6941 u104 104),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3644,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z5442 u32 32) u63 63) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1402,Z6484,Z1402,Z1402⟩,⟨Z2596,Z7215,Z2596,Z2596⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z635,(R (R Z5612 u32 32) u96 96),Z635,Z635⟩,⟨Z1788,Z6751,Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R (R Z7481 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4858 u63 63) u76 76)⟩,⟨⟨Z935,(R Z5812 u60 60),Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z6874 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3427,(R (R Z7725 u104 104) u116 116),Z3427,Z3427⟩,Z5047⟩,⟨⟨(R u7 Z1137 7),Z6110,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2282,(R (R Z7029 u104 104) u116 116),Z2282,Z2282⟩,Z3708,Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5238 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z6138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7049,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3716⟩,⟨⟨(R u71 Z361 71),Z5464,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6516 u104 104),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2613,Z7227,Z2613,Z2613⟩,(R (R (R Z4461 u32 32) u60 60) u96 96)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R Z5617 u32 32) u96 96),(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1819,(R Z6759 u104 104),Z1819,Z1819⟩,⟨(R u121 Z2952 121),Z7491,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4870 u76 76)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z5827 u63 63),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3437,(R (R Z7749 u99 99) u104 104),Z3437,Z3437⟩,(R (R Z5054 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),(R Z6276 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2344,(R Z7075 u99 99),Z2344,Z2344⟩,Z3778⟩,⟨⟨(R u66 Z483 66),(R (R (R Z5520 u32 32) u63 63) u96 96),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨Z1497,Z6620,Z1497,Z1497⟩,⟨Z2682,(R Z7302 u104 104),Z2682,Z2682⟩,(R (R Z4750 u63 63) u76 76)⟩,⟨⟨Z686,(R (R (R Z5641 u32 32) u60 60) u96 96),Z686,Z686⟩,⟨Z1835,Z6793,Z1835,Z1835⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7526 u104 104),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,(R Z4905 u84 84)⟩,⟨⟨Z983,(R (R Z5866 u56 56) u60 60),Z983,Z983⟩,⟨Z2136,Z6902,Z2136,Z2136⟩,⟨Z3517,(R (R Z7818 u99 99) u104 104),Z3517,Z3517⟩,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5361 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1337,Z6348,Z1337,Z1337⟩,⟨(R (R Z2449 u79 79) u112 112),Z7133,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3830⟩,⟨⟨Z547,(R Z5580 u63 63),Z547,Z547⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6704 u116 116),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2767 u118 118),(R Z7409 u116 116),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5685 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,(R Z6813 u104 104),Z1894,Z1894⟩,⟨(R (R Z3260 u123 123) u128 128),Z7579,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R Z6010 u104 104),(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z2187,(R Z6927 u104 104),Z2187,Z2187⟩,Z3589,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5415 u56 56) u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1375,(R Z6424 u99 99),Z1375,Z1375⟩,⟨(R u57 Z2518 57),Z7194,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4019 u76 76)⟩,⟨⟨Z569,(R (R Z5598 u32 32) u96 96),Z569,Z569⟩,⟨(R u66 Z1751 66),Z6734,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2874 u87 87),(R Z7451 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R (R Z4834 u32 32) u76 76) u96 96)⟩,⟨⟨Z877,(R (R Z5752 u60 60) u63 63),Z877,Z877⟩,⟨Z1957,(R Z6846 u116 116),Z1957,Z1957⟩,⟨Z3380,(R (R Z7613 u99 99) u104 104),Z3380,Z3380⟩,(R Z5010 u60 60)⟩,⟨⟨Z1105,Z6062,Z1105,Z1105⟩,⟨(R u48 Z2243 48),Z6972,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3661,(R (R Z5184 u56 56) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z5243 u32 32) u96 96),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1203 u32 32),Z6194,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7058,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3733⟩,⟨⟨(R u71 Z366 71),(R Z5501 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z6550 u104 104),Z1461,Z1461⟩,⟨Z2632,(R Z7267 u104 104),Z2632,Z2632⟩,(R Z4734 u76 76)⟩,⟨⟨Z657,(R (R (R Z5622 u32 32) u56 56) u96 96),Z657,Z657⟩,⟨Z1823,Z6765,Z1823,Z1823⟩,⟨(R u121 Z2960 121),(R Z7496 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4882 u63 63) u76 76)⟩,⟨⟨Z971,(R (R Z5835 u56 56) u60 60),Z971,Z971⟩,⟨(R u71 Z2023 71),Z6889,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3446,(R Z7754 u104 104),Z3446,Z3446⟩,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5341 u32 32) u96 96),Z158,Z158⟩,⟨(R (R Z1311 u30 30) u58 58),Z6294,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2382 126),(R Z7080 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3787⟩,⟨⟨(R (R Z489 u73 73) u76 76),(R Z5541 u63 63),(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z6636 u99 99) u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7318 u116 116),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨Z699,(R (R (R Z5645 u32 32) u60 60) u96 96),Z699,Z699⟩,⟨Z1839,Z6798,Z1839,Z1839⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7544 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4916 u84 84)⟩,⟨⟨Z987,Z5970,Z987,Z987⟩,⟨(R Z2160 u58 58),Z6906,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3531,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3531,Z3531⟩,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5372 u63 63),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1341,Z6366,Z1341,Z1341⟩,⟨(R Z2453 u79 79),(R Z7150 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3840⟩,⟨⟨Z552,(R (R Z5584 u56 56) u60 60),Z552,Z552⟩,⟨(R u1 Z1666 1),Z6716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2846 u56 56) u63 63),Z7417,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩,(R (R Z4797 u60 60) u76 76)⟩,⟨⟨Z758,(R Z5704 u63 63),Z758,Z758⟩,⟨(R (R Z1919 u69 69) u97 97),Z6818,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3326,(R Z7586 u116 116),Z3326,Z3326⟩,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R Z6024 u116 116),(R (R (R Z1075 u69 69) u81 81) u87 87),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨Z2210,Z6933,Z2210,Z2210⟩,Z3596,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R Z5433 u32 32) u96 96),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R Z1389 u123 123),Z6448,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7200 u116 116),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨Z609,(R (R Z5603 u32 32) u96 96),Z609,Z609⟩,⟨Z1755,Z6740,Z1755,Z1755⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7466 u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4839 u76 76)⟩,⟨⟨(R Z888 u2 2),(R Z5781 u60 60),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6858 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3386,(R Z7630 u116 116),Z3386,Z3386⟩,(R Z5027 u60 60)⟩,⟨⟨(R Z1124 u118 118),Z6080,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u48 Z2249 48),Z6993,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3677,(R (R (R Z5192 u60 60) u63 63) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5260,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6238,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2325,(R Z7063 u104 104),Z2325,Z2325⟩,Z3739⟩,⟨⟨(R u1 Z392 1),(R (R Z5511 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,Z6572,Z1475,Z1475⟩,⟨Z2652,(R Z7278 u104 104),Z2652,Z2652⟩,(R Z4740 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5627 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1827,Z6782,Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u123 123),Z7502,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R Z4894 u76 76)⟩,⟨⟨Z975,(R Z5855 u60 60),Z975,Z975⟩,⟨(R u57 Z2086 57),Z6893,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3456,(R (R Z7798 u99 99) u104 104),Z3456,Z3456⟩,(R Z5078 u84 84)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z5346 u32 32) u96 96),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1315,Z6316,Z1315,Z1315⟩,⟨(R u126 Z2394 126),(R Z7090 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3801⟩,⟨⟨Z514,Z5560,Z514,Z514⟩,⟨(R u126 Z1546 126),(R Z6656 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7360 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z703,(R (R (R (R Z5650 u32 32) u56 56) u60 60) u96 96),Z703,Z703⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6803,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u126 Z3199 126),Z7554,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4927⟩,⟨⟨Z994,Z5984,Z994,Z994⟩,⟨Z2164,Z6918,Z2164,Z2164⟩,⟨Z3550,(R (R Z7844 u104 104) u116 116),Z3550,Z3550⟩,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z287,Z5378,Z287,Z287⟩,⟨Z1355,Z6378,Z1355,Z1355⟩,⟨(R u64 (R u48 Z2464 48) 64),(R (R Z7165 u104 104) u116 116),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3866⟩,⟨⟨Z558,(R (R Z5589 u32 32) u96 96),Z558,Z558⟩,⟨Z1723,Z6720,Z1723,Z1723⟩,⟨Z2853,(R Z7429 u104 104),Z2853,Z2853⟩,(R (R Z4825 u63 63) u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5723 u60 60),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6830,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z3353,Z7591,Z3353,Z3353⟩,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z1082,Z6038,Z1082,Z1082⟩,⟨Z2219,Z6938,Z2219,Z2219⟩,Z3620,(R (R Z5155 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5439 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1394,(R Z6468 u99 99),Z1394,Z1394⟩,⟨(R (R Z2582 u54 54) u58 58),Z7205,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z623,(R (R Z5608 u32 32) u96 96),Z623,Z623⟩,⟨(R Z1759 u97 97),(R Z6746 u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7474 u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4853 u76 76)⟩,⟨⟨(R u66 Z910 66),(R Z5795 u63 63),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R u7 Z1981 7),(R Z6865 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,(R Z7703 u116 116),Z3422,Z3422⟩,(R Z5044 u56 56)⟩,⟨⟨(R Z1128 u118 118),Z6092,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2270,(R Z7014 u116 116),Z2270,Z2270⟩,Z3694,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5301 u60 60),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u57 Z1239 57),Z6252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,Z7071,Z2334,Z2334⟩,Z3760⟩,⟨⟨Z453,(R (R Z5516 u32 32) u96 96),Z453,Z453⟩,⟨Z1487,Z6592,Z1487,Z1487⟩,⟨(R (R Z2665 u99 99) u123 123),Z7297,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,(R Z4746 u76 76)⟩,⟨⟨Z681,(R (R (R Z5631 u32 32) u63 63) u96 96),Z681,Z681⟩,⟨Z1831,(R Z6788 u104 104),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7518,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4900 u63 63) u76 76)⟩,⟨⟨Z979,(R (R Z5862 u60 60) u63 63),Z979,Z979⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3498,(R Z7806 u116 116),Z3498,Z3498⟩,(R (R Z5086 u60 60) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z5350 u32 32) u60 60) u96 96),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1326,(R Z6330 u104 104),Z1326,Z1326⟩,⟨Z2438,(R Z7105 u116 116),Z2438,Z2438⟩,Z3809⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R Z5575 u60 60),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z6680 u104 104),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2758,Z7400,Z2758,Z2758⟩,(R Z4768 u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5661 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,Z6808,Z1871,Z1871⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7564 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4946⟩,⟨⟨Z1046,Z5998,Z1046,Z1046⟩,⟨Z2180,Z6923,Z2180,Z2180⟩,Z3568,(R (R (R (R Z5125 u32 32) u60 60) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5392,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1369,Z6408,Z1369,Z1369⟩,⟨(R u48 (R Z2476 u46 46) 48),Z7188,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z562,(R (R Z5594 u32 32) u96 96),Z562,Z562⟩,⟨(R Z1734 u2 2),(R Z6729 u116 116),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2859,(R Z7446 u99 99),Z2859,Z2859⟩,(R (R (R Z4829 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5741 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R Z6837 u116 116),Z1931,Z1931⟩,⟨Z3372,(R Z7595 u116 116),Z3372,Z3372⟩,(R (R (R Z4990 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6046,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2238 u123 123),Z6942,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3645,(R Z5168 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5444,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1408,(R Z6488 u116 116),Z1408,Z1408⟩,⟨(R (R Z2607 u116 116) u118 118),Z7217,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z5613 u32 32) u96 96),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z1789,Z6753,Z1789,Z1789⟩,⟨(R u57 Z2947 57),(R Z7484 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4859 u76 76)⟩,⟨⟨Z938,(R Z5813 u63 63),Z938,Z938⟩,⟨(R u7 Z1990 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,Z7742,Z3428,Z3428⟩,(R Z5049 u60 60)⟩,⟨⟨(R u7 Z1139 7),Z6114,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2289 u112 112),Z7038,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3710,Z5227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22882 ok22882)
