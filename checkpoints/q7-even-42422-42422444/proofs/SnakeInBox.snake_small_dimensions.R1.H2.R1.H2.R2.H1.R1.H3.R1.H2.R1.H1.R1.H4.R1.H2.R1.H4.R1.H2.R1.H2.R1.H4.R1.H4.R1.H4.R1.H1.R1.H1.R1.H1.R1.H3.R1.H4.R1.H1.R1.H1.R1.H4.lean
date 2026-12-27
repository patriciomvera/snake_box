import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 87971265249306) (lf 155653)) (node (lf 3422871587) (lf 1080987064931844192) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 954863182198292534) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 9150666044325327929434) (lf 1859683) (lf 1859683))) (node (node (lf 13490069641) (lf 3539321) (lf 93469628776486) (lf 13490069641)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1035933474257109050) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973761194) (lf 1103503965234642976) (lf 15973761194) (lf 15973761194))) (node (node (lf 12013707411) (lf 116557561364532) (lf 107764890763326) (lf 12013707411)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 8412616123096857378880) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 6051252706886319079432) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404224882845061103626) (lf 123154362794042) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117039) (lf 1008911876090232884) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245066955) (lf 9150593976835685220424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 122055186694156) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3359063) (lf 8191093047033168429088) (lf 1597575)) (node (lf 29140078370853) (lf 918828887084204072) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8486367065097252634678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 55531981545509) (lf 1103472077786349576) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11611021453) (lf 117656804573195) (lf 8191246172719034187814) (lf 11611021453)) (node (lf 1433647) (lf 1144030862041055272) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 981896874993221690) (lf 6375989323) (lf 6375989323)) (node (lf 16175194319) (lf 1103492970520854566) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220741) (lf 131950455947316) (lf 118760544075846) (lf 1220741)) (node (lf 105015777091763) (lf 8855392013067104190508) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 8265096213702441074752) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8191102041038283653128) (lf 2039929) (lf 2039929))) (node (node (lf 120957017735308) (lf 139647037456442) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115691323553) (lf 954875276826345524) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 9372062994310682837068) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 122056528871456) (lf 2483200005)) (node (lf 56627600613411) (lf 119852807651368) (lf 56627600613411) (lf 56627600613411)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 1103466581033435156) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 136348502523944) (lf 1071957878195994672) (lf 1433745)) (node (lf 12819226795) (lf 864785690750517292) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1008923970718318650) (lf 6107619411) (lf 6107619411)) (node (lf 202317723713584) (lf 134702926594110) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14429905047) (lf 954863185621057590) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9372026947921477763116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 9371927879724791709760) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884026638398) (lf 104462731952136) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819112095) (lf 963880280480464968) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1144030862041055284) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 9371954912317672259668) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408169) (lf 84672461881366) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3408241) (lf 882806693040783396) (lf 319495)) (node (lf 8486322024707295297670) (lf 117653516009512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 8412724203990356328502) (lf 13490495625) (lf 13490495625)) (node (lf 16712081639) (lf 1103490770423824406) (lf 16712081639) (lf 16712081639))) (node (node (lf 2214731785) (lf 9060171828) (lf 13154844740) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 8855256905078282829868) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522515988) (lf 1144037459110920250) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 1103500669249847366) (lf 2023651) (lf 2023651))) (node (node (lf 12416458901) (lf 109960491499578) (lf 12416458901) (lf 12416458901)) (node (lf 483373) (lf 109955995090996) (lf 483373) (lf 483373)) (node (lf 15101272277) (lf 7896161336625625464904) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 1117009264881107028) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021381) (lf 1080987063388209204) (lf 55531042021381) (lf 55531042021381)) (node (lf 9371954918371161129118) (lf 9371954913417183887446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 12349259798) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3490121) (lf 972878684917268506) (lf 548875)) (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1026920777309962294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024067) (lf 9150612004428334268512) (lf 6913024067) (lf 6913024067))) (node (node (lf 221195) (lf 3359103) (lf 7969786164642314584102) (lf 221195)) (node (lf 3288703013) (lf 954875276826345512) (lf 3288703013) (lf 3288703013)) (node (lf 182524098150412) (lf 918844280247222330) (lf 182524098150412) (lf 182524098150412)) (node (lf 1957999) (lf 1103486373316771876) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 119855827861556) (lf 8191246185913173721150) (lf 14161207443)) (node (lf 100067571941522) (lf 8043681230626878980140) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232641372183) (lf 9371846814931498893376) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 87970057289736) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 125353386082362) (lf 14698111123) (lf 14698111123)) (node (lf 864796144030826654) (lf 1116998268757737524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 9372062992111659581512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 82473304375316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3342681) (lf 7969741125347505913888) (lf 1335443)) (node (lf 55528894341157) (lf 1008900880973791272) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497987) (lf 8043681236124437119030) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603336999258325028) (lf 1103486371437723656) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13758472325) (lf 9060122664) (lf 130853024677926) (lf 13758472325)) (node (lf 7449485359) (lf 1117010363385823272) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1080976068271767610) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 134702523826218) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 136347495333899) (lf 8781623065464292442182) (lf 1237015)) (node (lf 105015777091735) (lf 8412679162496524402732) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9371900858127027437632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25233924184) (lf 7305703361494888349704) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214846491) (lf 963875882433953856) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 1026932871938015284) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690034775) (lf 8855401042256591503444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 972878684514615316) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 56628540137507) (lf 131948911951912) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007367) (lf 1103475377126588436) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695883) (lf 94561490010123) (lf 7969849220534656024624) (lf 1695883)) (node (lf 16040583343) (lf 963864884029063212) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1117010363385823290) (lf 14295916691) (lf 14295916691)) (node (lf 16175186096) (lf 134704671424600) (lf 16175186096) (lf 16175186096))) (node (node (lf 7896026205551422750854) (lf 1008906381149601846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 900819985864507444) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 9150593972437638709312) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773386943) (lf 108860778528776) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966579355) (lf 1080973870792310856) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1035945568885194804) (lf 15235375299) (lf 15235375299)) (node (lf 140202833862863) (lf 9371972926716181774420) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 7231862349700968775702) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3506545) (lf 999900283352629284) (lf 1368199)) (node (lf 26940786647049) (lf 126450682773544) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 8855464076158700388406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175112393) (lf 1103469879971020826) (lf 16175112393) (lf 16175112393))) (node (node (lf 10805715085) (lf 105562176487476) (lf 13289062470) (lf 10805715085)) (node (lf 106114751766673) (lf 918828887084318764) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1144039658134208570) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 16443490398) (lf 1859763) (lf 1859763))) (node (node (lf 14564139157) (lf 116557292929082) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 119852807700532) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 9150539933640156676168) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795))) (node (node (lf 1843361) (lf 1008923973335646294) (lf 1843361) (lf 1843361)) (node (lf 117111747289283) (lf 1080989262411497524) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 9371972927815693402198) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473719) (lf 104463671476246) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 108861986488346) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 43435608825923) (lf 1144014369366425654) (lf 43435608825923) (lf 43435608825923)) (node (lf 15369789635) (lf 9372026976508780085344) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3473791) (lf 999900283486847014) (lf 1269899)) (node (lf 97318390292621) (lf 1117004865827602472) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1008916274136809530) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 16443015204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 123154631229492) (lf 130854635290686) (lf 1220629)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 8265060184905422045248) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130743) (lf 90169080578056) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094669) (lf 126450682773515) (lf 10403094669) (lf 10403094669)) (node (lf 9371810785588483047582) (lf 963880277192015924) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 999919527894007962) (lf 8265123241897275113548) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 6493992585651732906004) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3473755) (lf 12349341728) (lf 1089541)) (node (lf 125905692565637) (lf 1144008871808172072) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 9371846809433940754486) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 1103500665089097736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 9060171816) (lf 12349423658) (lf 253969)) (node (lf 4228243495) (lf 1035951066443415592) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 981901273039798330) (lf 14966972615) (lf 14966972615)) (node (lf 16040911023) (lf 1103512761998884906) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 139646432870411) (lf 130856380121176) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 8855401031261475225664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 882806691161735176) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595991) (lf 1026926277217255488) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1144026463994478644) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 8412697198885266473044) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 8191246162823429537812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 6494019616045590200356) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061188648968) (lf 8412679167994082541622) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16040911015) (lf 1103490770289606676) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433759) (lf 900814492534374444) (lf 118759067680816) (lf 1433759)) (node (lf 35737416605737) (lf 1035922479140732972) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1035947767908483130) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 16443228222) (lf 811091) (lf 811091))) (node (node (lf 14563860629) (lf 1080963975456096310) (lf 14563860629) (lf 14563860629)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 9371972915721065496640) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203706269886) (lf 118756383326216) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8191210140627843104918) (lf 1117004866834595916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734143692867) (lf 1008926169741606964) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610245099679) (lf 9372062998708729348180) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 107763145932836) (lf 40134926016521)) (node (lf 1333091880732491784) (lf 918839882200645672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893214411) (lf 9372062982216054931510) (lf 13893214411) (lf 13893214411)) (node (lf 136355549855972) (lf 1103500666297057306) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11879587985) (lf 109955995041803) (lf 13557497930) (lf 11879587985)) (node (lf 864788446912544912) (lf 1026915279751823404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 1117024657037197370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 6051198663690790535176) (lf 2007269) (lf 2007269))) (node (node (lf 14564139145) (lf 117656804573242) (lf 14564139145) (lf 14564139145)) (node (lf 69823216705591) (lf 131948912001076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 9150548940839411433544) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 855785093665898508) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 1080981567373705302) (lf 12953329809) (lf 12953329809)) (node (lf 125907840344261) (lf 1117019159478976564) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556769312) (lf 9372062999808240975958) (lf 193520556769312) (lf 193520556769312)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 6493992592248802672672) (lf 1335429)) (node (lf 15235113123) (lf 94561490010152) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 7896071254737473241142) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 9372063008604333998182) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652990688889487364) (lf 9060122635) (lf 8191210143922015158310) (lf 9887652990688889487364)) (node (lf 96768634470564) (lf 1008922871206674472) (lf 96768634470564) (lf 96768634470564)) (node (lf 990904631520952460) (lf 1117002666804314170) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143398363182) (lf 134702523793446) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1243039678052057092) (lf 125353654517812) (lf 118760409858116) (lf 1243039678052057092)) (node (lf 11437512784544503578662) (lf 7896161321232462676012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653084887) (lf 9150503900445091135552) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832377997) (lf 136348502523962) (lf 14832377997) (lf 14832377997)) (node (lf 4362477601) (lf 1035937872303685684) (lf 4362477601) (lf 4362477601)) (node (lf 1810651) (lf 8412724216084984234060) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 108862389141536) (lf 4630585349)) (node (lf 125355399856260) (lf 109955995041832) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 8855355989767643299894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 1103492968776024076) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 81605370723245044590002182) (lf 117656804573224) (lf 855785096081817648) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1144039658134208552) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1080980466318344250) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1103490772168654896) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159251) (lf 864791188308672519) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 8855464070661142249516) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 8412697187890150195264) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826438225983) (lf 999900281473581064) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 1144019867529101376) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1026937269984591924) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 8412724220483030745172) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 122055723565076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 7010555471708161441828) (lf 13221798021)) (node (lf 819750800901554310) (lf 105557411708968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 8265123229802647207990) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 1103472078725873686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 100064618266676) (lf 972881985465417790) (lf 1187857)) (node (lf 62125695639569) (lf 819749694074175532) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972369429) (lf 1026943867054456890) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 1103500669115629636) (lf 2023669) (lf 2023669))) (node (node (lf 12416376969) (lf 105562444922938) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 1080963973643681844) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 9372026958916594040896) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195139) (lf 81373255860236) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225552) (lf 981901276059746388) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181701) (lf 1117012562409111604) (lf 42336097181701) (lf 42336097181701)) (node (lf 140202699579551) (lf 9150566962934502342742) (lf 140202699579551) (lf 140202699579551)) (node (lf 3375413) (lf 7305703369191469744150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 118758262374436) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 1026926274868150312) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 963875879145439290) (lf 14698537163) (lf 14698537163)) (node (lf 136355549839560) (lf 1103489671583268896) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1812111379) (lf 112159514787892) (lf 15973417070) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1144008871808286764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834291348) (lf 7822320312737077985344) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 7305586267904576503816) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684649324680) (lf 119855827861562) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96114251527134608856825886) (lf 918839882200645684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224209946) (lf 9150566955237920948296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178765) (lf 104463000387596) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1117012563415990362) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1144050653250650164) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714764448) (lf 9371954915616207143002) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 122055857782806) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 96767358402586) (lf 286725)) (node (lf 6644097059) (lf 1117015861950873696) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 963870381587251254) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 9372063002007264231514) (lf 6913040483) (lf 6913040483))) (node (node (lf 900799099506311300) (lf 3187075) (lf 828759099599880230) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098199620) (lf 1080969471201902650) (lf 182524098199620) (lf 182524098199620)) (node (lf 15973564586) (lf 1103473179177041956) (lf 15973564586) (lf 15973564586))) (node (node (lf 14161191059) (lf 117656804573236) (lf 7969876249829001691198) (lf 14161191059)) (node (lf 3691405347) (lf 8855301941074556616748) (lf 3691405347) (lf 3691405347)) (node (lf 52232641470535) (lf 8486403099391829803072) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800631) (lf 6125039683181291503624) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 123151745237003) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117023) (lf 1026926274868150324) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245066907) (lf 9371954905720602493000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 130851279847436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3424599) (lf 6494001599448057430048) (lf 1204363)) (node (lf 55528357437477) (lf 954857684640038952) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 8855301946572114755638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 195719848542276) (lf 1103473177297993736) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 13758505101) (lf 126452897726475) (lf 111061815083046) (lf 13758505101)) (node (lf 3288719403) (lf 981902372551442472) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1008918473160097850) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 16443031590) (lf 16175194287) (lf 16175194287))) (node (node (lf 1745045) (lf 131950724382772) (lf 122059079008326) (lf 1745045)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 8486457142587358347328) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161176) (lf 8781397851398063046664) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120956615032972) (lf 139646432919563) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115288670369) (lf 963882476215304244) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810645) (lf 8043744303011894837332) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 96766955749396) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 130852622024736) (lf 4630683653)) (node (lf 56628540153895) (lf 123151745187880) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 8412670160794827784246) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400238163494748198) (lf 1103469879568367636) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 136348770959400) (lf 7231979457584931782704) (lf 1695889)) (node (lf 16040452267) (lf 900814488306352172) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1026938369496236090) (lf 14430150867) (lf 14430150867)) (node (lf 202317723713584) (lf 134703329247300) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 100615985488019) (lf 954863185889493046) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 8412724209487914467392) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388959) (lf 7969849198544423469064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966595743) (lf 1008916276754251848) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 981902372551442484) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 8486529211176512684116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424553) (lf 8191048005539336503318) (lf 3424553) (lf 3424553)))) (node (node (node (lf 581639) (lf 3441009) (lf 891813892295540772) (lf 581639)) (node (lf 26940786663461) (lf 119852807700520) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 8855446061760190873654) (lf 14564270217) (lf 14564270217)) (node (lf 16175128777) (lf 16442900502) (lf 16175128777) (lf 16175128777))) (node (node (lf 3288473609) (lf 3892740107) (lf 972885284000301124) (lf 3288473609)) (node (lf 106114751783085) (lf 9371765739143089799212) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1035953265466703930) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 1103503967784779846) (lf 2023635) (lf 2023635))) (node (node (lf 14563942549) (lf 112155286781959) (lf 14563942549) (lf 14563942549)) (node (lf 532533) (lf 112155286782004) (lf 532533) (lf 532533)) (node (lf 136903762026697) (lf 8265096218100487585864) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326211) (lf 90169349013516) (lf 3326211) (lf 3326211))) (node (node (lf 15100813471) (lf 1144030862041055239) (lf 15100813471) (lf 15100813471)) (node (lf 112713432342723) (lf 1117015860944044084) (lf 112713432342723) (lf 112713432342723)) (node (lf 9371954918370892693662) (lf 8486529212276024311894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3359031) (lf 999900282413105174) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 999900282681540634) (lf 286739)) (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1035927976698921014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 9371972933313251541088) (lf 6913024035) (lf 6913024035))) (node (node (lf 352267) (lf 3383707) (lf 855785095410728998) (lf 352267)) (node (lf 26941055082509) (lf 963882476215304232) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 954873077803057210) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574823) (lf 1103489671851704356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 119852807651339) (lf 111063425695806) (lf 12013756563)) (node (lf 3557187605) (lf 8265042159511796252716) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 7822338327135587500096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 6125057697579801018376) (lf 17114800375) (lf 17114800375))) (node (node (lf 981871590588432522) (lf 125351036928011) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287656622) (lf 1144019866924613684) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 999920078253867162) (lf 8043735291414593568844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 8191029990041315360788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3359067) (lf 7010555469509138186272) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1026915279751708712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520195) (lf 8265042165009354391606) (lf 127007083520195) (lf 127007083520195)) (node (lf 195719848296484) (lf 1103489669972656136) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 112711552835717) (lf 9328558120) (lf 8191327237512327004198) (lf 112711552835717)) (node (lf 3154468903) (lf 1008926169741606952) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1117004865827602490) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735727) (lf 1103489672254357546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832446984211) (lf 136348770959412) (lf 118760812511306) (lf 47832446984211)) (node (lf 135802505339063) (lf 8855401020266358947884) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 8043744292016778559552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 96766150443016) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846487) (lf 981890281211904064) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 1035940071326974004) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825498701915) (lf 9150548947436481200212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 104463537258516) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 3506533) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 136347495333928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061188665412) (lf 9371900852629469298742) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15504007335) (lf 134702523645972) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302663) (lf 94567328546860) (lf 107763951239216) (lf 1302663)) (node (lf 8781505959783715651750) (lf 981879282806980652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1144031961552699450) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 134705074077790) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 1008906381418037302) (lf 10805764245) (lf 10805764245)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601495457864) (lf 9371954901322555981888) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204243271902) (lf 7969885227341442498568) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095703) (lf 1117002667811340360) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1080981565829988404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862815) (lf 9371981933915436531796) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 7305649325995941199894) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1071957877390688292) (lf 1630343)) (node (lf 1333091880732508196) (lf 131948912001064) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175202411205714526218) (lf 9371972910223507357750) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711983305) (lf 1103472078994309146) (lf 16711983305) (lf 16711983305))) (node (node (lf 11879456909) (lf 105557411659787) (lf 972886383511928902) (lf 11879456909)) (node (lf 132504104607917) (lf 954857684640153644) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 1080990361923141690) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 16443621486) (lf 1728691) (lf 1728691))) (node (node (lf 12416458889) (lf 116553870163979) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244535) (lf 123151745237044) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 9371900862525073948744) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 7305703363693911605260) (lf 3547567) (lf 3547567))) (node (node (lf 12953329809) (lf 1008923970718318603) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556818520) (lf 9150621006130030886998) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522871) (lf 7969849206241004863510) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 118757591285786) (lf 1106053)) (node (lf 12013854883) (lf 1144040758250029158) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 7379562420672666271798) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789603) (lf 9372063005305799114848) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3506559) (lf 1071957877524906022) (lf 1400971)) (node (lf 95119232770189) (lf 1144026463994478632) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960038027460) (lf 1026930672914726970) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826572574767) (lf 1103500666968145956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801122323) (lf 125351036878855) (lf 8191327250706466537534) (lf 46732801122323)) (node (lf 34638307680279) (lf 8412634126500250615852) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 8412634137495366893632) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 7969732104954111623176) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328853) (lf 126453166161978) (lf 14832328853) (lf 14832328853)) (node (lf 1144019320927797406) (lf 981894675969933364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305051) (lf 8486484170782192386124) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7305649324896429572116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3490139) (lf 972878685319921696) (lf 872488965)) (node (lf 94569074278532) (lf 100059182432296) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023044291) (lf 7822338321638029361206) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 1103503963624030216) (lf 15369543845) (lf 15369543845))) (node (node (lf 385055) (lf 105562176487464) (lf 972878685991010346) (lf 385055)) (node (lf 7449468967) (lf 1117015860944044072) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1008922871206674490) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 134702523875376) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777044238822162438) (lf 100064618299446) (lf 130856782774366) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 8486511174787770613804) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 9150548936441364922432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007261) (lf 891813890416492552) (lf 2007261) (lf 2007261))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 963886874261880884) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 8486484175180238897236) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 8781541973183208931348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 7010528450110397169700) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 963870381587218472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 8486466144289054965814) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 16442884116) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695903) (lf 1026915282100977708) (lf 122057602613296) (lf 1695903)) (node (lf 62125695672361) (lf 1080958476085526572) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1080983764853276730) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 1103500668712976446) (lf 811059) (lf 811059))) (node (node (lf 10805764233) (lf 1116992772206690358) (lf 10805764233) (lf 10805764233)) (node (lf 4228341803) (lf 1008906378532012084) (lf 4228341803) (lf 4228341803)) (node (lf 14564384981) (lf 8855473088855513284672) (lf 14564384981) (lf 14564384981)) (node (lf 1148553160883421374) (lf 122054918258696) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1318945) (lf 963886874261880839) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 1026940568519524404) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 8265123247394833252438) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 91269531746326) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 7969876235535350530084) (lf 9740061023700435124228)) (node (lf 1400875) (lf 954868679756480552) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 900825483422728250) (lf 13758980291) (lf 13758980291)) (node (lf 131956832239816) (lf 1103472079396962336) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 792721505079361672) (lf 109960491499572) (lf 972888582535184458) (lf 792721505079361672)) (node (lf 1080969475564880044) (lf 1035922479140782124) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834406036) (lf 1144046255204073530) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007253) (lf 6124985639985762959368) (lf 2007253) (lf 2007253))) (node (node (lf 828750302433935496) (lf 117653516009483) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705567) (lf 136347495383092) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 9371909869724328706120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 12349177868) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 1117010364392734806) (lf 15100813457) (lf 15100813457)) (node (lf 112713432342661) (lf 1144040757645852724) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212121) (lf 8412724223781565628506) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522881) (lf 8191246163922941165590) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 7305649331493499338784) (lf 1597573)) (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 8043645207327418089526) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859779) (lf 1103463281693196296) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 9060171787) (lf 107763280150566) (lf 9887797105876965343236)) (node (lf 96768634470540) (lf 1026937269984591912) (lf 96768634470540) (lf 96768634470540)) (node (lf 120960037978252) (lf 1144024264971190330) (lf 120960037978252) (lf 120960037978252)) (node (lf 110621361578709332299202606) (lf 1103486373450989606) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220755) (lf 126452897726516) (lf 122058944790596) (lf 1220755)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881943) (lf 9371864829330008408128) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7305658325498614562824) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 136347495383051) (lf 14832279693) (lf 14832279693)) (node (lf 1441187619047604256) (lf 1080973869248479284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 9371954907919625748556) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 91269397528596) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 8781541979780278698016) (lf 1409392645)) (node (lf 125355869642884) (lf 112155286732840) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486466154191170060422) (lf 9150503894947532996662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 56631493189671) (lf 16442818572) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 123154362794024) (lf 12349472816) (lf 1187979)) (node (lf 12819243183) (lf 1144050653250650152) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1117009263874179130) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 1103492971191943216) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 864791193073483830) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 8486484164185122619456) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 1071957875511640072) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 918844284475113544) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1035944469373550644) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 8486511196778003169364) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309863) (lf 130851816718356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3285391) (lf 7305703376888051138596) (lf 1105927)) (node (lf 1035923583015338118) (lf 109955995090984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 8412697182392592056374) (lf 13490512009) (lf 13490512009)) (node (lf 16175128805) (lf 134702523662358) (lf 16175128805) (lf 16175128805))) (node (node (lf 1140957193) (lf 100059182432267) (lf 999903583229689918) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 7084369473998944649260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 1035951066443415610) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 1103503967650562116) (lf 2007267) (lf 2007267))) (node (node (lf 14563860617) (lf 109955995090951) (lf 14563860617) (lf 14563860617)) (node (lf 11584834533905444192282) (lf 1116992771199516724) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564384969) (lf 9372062987713613070400) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 6493929530858903093260) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 1008922873824018516) (lf 1319071) (lf 1319071)) (node (lf 55531042054213) (lf 1144034160575987764) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161194702) (lf 8412724221582542372950) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391797) (lf 7969786155846221561878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205152083120300038) (lf 3449251) (lf 122056797306916) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 1035933474257109032) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 981890277923356730) (lf 14698504387) (lf 14698504387)) (node (lf 16040878251) (lf 1103490771094913056) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812127763) (lf 116553870114823) (lf 999917876880851032) (lf 1812127763)) (node (lf 1466419) (lf 8043645201829859950636) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7896107289032050409536) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 82472499068936) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429704) (lf 119852807700491) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691372719) (lf 954868679756480564) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 9371927884122838220872) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195149) (lf 108861046964236) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 864791188308705334) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095008) (lf 8486529214475047567450) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227975) (lf 130851950936086) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3424585) (lf 855785094605422618) (lf 548869)) (node (lf 6644129827) (lf 1117015860944044043) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 981884780365168694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806339) (lf 8486529217773582450784) (lf 6778806339) (lf 6778806339))) (node (node (lf 1138699) (lf 3219847) (lf 7305703377987562766374) (lf 1138699)) (node (lf 26941055131661) (lf 1035937872303685672) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 1116998268757737530) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15168258218) (lf 1103478676735262756) (lf 15168258218) (lf 15168258218))) (node (node (lf 10403111059) (lf 117653515960331) (lf 108864402407486) (lf 10403111059)) (node (lf 12282388643) (lf 9371810775139363586092) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 8855337980866691924032) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 6493974564656153624584) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579283) (lf 123154631229498) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833775) (lf 1035933474257109044) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245001371) (lf 9371981927318366765128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8191327223218675843084) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3178841) (lf 7305658338692754096160) (lf 1335435)) (node (lf 55528894308389) (lf 963864884028997672) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 9150449851752004452406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848542244) (lf 1103478674856214536) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112711552868493) (lf 131950455947275) (lf 118758396592166) (lf 112711552868493)) (node (lf 3288719399) (lf 1008923970718318632) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1026932871938015290) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 1103500667102363686) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408773) (lf 136347495333895) (lf 130855172161606) (lf 14295408773)) (node (lf 101717107957911) (lf 9371900847131911159852) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 8855392024062220468288) (lf 135804653068487) (lf 135804653068487)) (node (lf 25233924214) (lf 93467615510536) (lf 25233924214) (lf 25233924214))) (node (node (lf 120957017686156) (lf 900825487650652224) (lf 120957017686156) (lf 120957017686156)) (node (lf 869299194036617376) (lf 981896874993221684) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810637) (lf 8265105231896812109908) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 7969786154746709934100) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 8191327234213792120864) (lf 4630814725)) (node (lf 30239724199971) (lf 125351036878888) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 8486457137089800208438) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400242012120989734) (lf 1103472078591655956) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302667) (lf 139647037456424) (lf 7305766433879904206896) (lf 1302667)) (node (lf 12819226791) (lf 918828887084269612) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1035945568885194810) (lf 14698586323) (lf 14698586323)) (node (lf 24696987696) (lf 134703463465030) (lf 24696987696) (lf 24696987696))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 100059450884148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 8486511185782886891584) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388927) (lf 7305793433487435923464) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671579287) (lf 1026930675263766600) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1008923970718318644) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862871) (lf 8855464092651374805076) (lf 140202833862871) (lf 140202833862871)) (node (lf 3457321) (lf 6493974572352735019030) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3457393) (lf 12349374500) (lf 1122439)) (node (lf 22542605918217) (lf 123151745237032) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 9150593966940080570422) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16711999689) (lf 1103500666028621846) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288604689) (lf 9328607284) (lf 999906881764573252) (lf 3288604689)) (node (lf 132503030849709) (lf 864785690750566444) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1080989262411497530) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 16443326538) (lf 2023603) (lf 2023603))) (node (node (lf 12416360585) (lf 112155286781963) (lf 12416360585) (lf 12416360585)) (node (lf 532525) (lf 116553870164020) (lf 532525) (lf 532525)) (node (lf 14564368585) (lf 8486457146985404858440) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251))) (node (node (lf 1319057) (lf 1144030862645379156) (lf 1319057) (lf 1319057)) (node (lf 117111478853827) (lf 1144037459110920244) (lf 117111478853827) (lf 117111478853827)) (node (lf 9371950412022486253726) (lf 8855464093750886432854) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408183) (lf 1071957876451164182) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 104463939911706) (lf 548883)) (node (lf 12013838499) (lf 1117018060974129252) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 1080963973643714614) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 9371981940512506298464) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3408255) (lf 12349390886) (lf 614411)) (node (lf 3020201997) (lf 1008918473160097832) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 963880277192015930) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 1103490771363348516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 119856096297012) (lf 118760007204926) (lf 14161240211)) (node (lf 3557072917) (lf 8486403088396713525292) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 7896125303430559924288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 828752500516749320) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797013) (lf 125353654517818) (lf 10805797013) (lf 10805797013)) (node (lf 1144019871287656606) (lf 918844280247222324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 999920078253801626) (lf 8855392030659290234956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 87970862596116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3391835) (lf 7305703374689027883040) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1080958476085461032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 8486403093894271664182) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789637) (lf 1103490769484300296) (lf 15369789637) (lf 15369789637))) (node (node (lf 13758734477) (lf 100064618266664) (lf 8781650069469870669862) (lf 13758734477)) (node (lf 4228243499) (lf 1026940568519524392) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1144026463994478650) (lf 14966972619) (lf 14966972619)) (node (lf 17114718439) (lf 16443064362) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 139646432870407) (lf 122059347443786) (lf 47832447049751)) (node (lf 101717107859607) (lf 9371909854331165917228) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 8265105220901695832128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 7969786148149640167432) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228128799) (lf 1008911878707740736) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 1080976068271767604) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690001999) (lf 9371909876321398472788) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359011) (lf 107762072190996) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 91270471270436) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 139646432870440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460469257547055112) (lf 8043744286519220420662) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577847527) (lf 1103486372243030036) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433735) (lf 94561892663307) (lf 108863462883376) (lf 1433735)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1008926169741606970) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 134706147819630) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 1035927978913873974) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 954863182198259764) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498056) (lf 8486529200181396406336) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204243271870) (lf 8191246156226359771144) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579351) (lf 1144024265575612488) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1117010363385823284) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 9150666041026793046100) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 90170020102166) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3391859) (lf 7305766427282834440228) (lf 1122313)) (node (lf 1333088032240467976) (lf 136347495383080) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12175256455500754599946) (lf 9150620988537844842550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712081609) (lf 1103489671180615706) (lf 16712081609) (lf 16712081609))) (node (node (lf 10805715081) (lf 105562444922932) (lf 999907981276201030) (lf 10805715081)) (node (lf 132503030833297) (lf 981879282807029804) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1117019159478976570) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019663920054450) (lf 1103503968992739416) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563942537) (lf 116557561364538) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956091) (lf 125351036928052) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885001) (lf 8043744296414825070664) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 96766418878476) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1026938371845161046) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 1144039658134208564) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315872) (lf 9371981935014948159574) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 8191210135125922136086) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 122056126218266) (lf 1138821)) (node (lf 15235080355) (lf 1144046255808168048) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 7527136373262611120182) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 9371981942711529554020) (lf 1892579) (lf 1892579))) (node (node (lf 1663115) (lf 3539327) (lf 104464745218086) (lf 1663115)) (node (lf 97318390243469) (lf 963886874261880872) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 1035937872303685690) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438291535) (lf 1103503965503078436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122309) (lf 125353386082356) (lf 108864805060676) (lf 46732801122309)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 8486421113790339317824) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 828753600028393480) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832328845) (lf 131948912001031) (lf 14832328845) (lf 14832328845)) (node (lf 1581121) (lf 1008916274136809524) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 9150566957436944203852) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 90169885884436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 104464342564896) (lf 1409359877)) (node (lf 125355869642914) (lf 3892740136) (lf 125355869642914) (lf 125355869642914)) (node (lf 127008023109831) (lf 8043699250522946633782) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099004218327990436) (lf 1103463281961631756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647199) (lf 109960223064104) (lf 107763548586026) (lf 647199)) (node (lf 7449600047) (lf 1080989262411497512) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1026937269984591930) (lf 16040845519) (lf 16040845519)) (node (lf 17114718383) (lf 1103486374122078256) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044239291965446) (lf 100059450884107) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9371909865326282195008) (lf 1777753) (lf 1777753)) (node (lf 1999068) (lf 12349145096) (lf 1999068) (lf 1999068))) (node (node (lf 6375596059) (lf 1080969472745799744) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 981901273039798324) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 8855419056655101018196) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 111060607123476) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 7305676355290286866468) (lf 11074183301)) (node (lf 100617059360931) (lf 1026920777309929512) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514274869385) (lf 9150548930943806783542) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1103500665894404116) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695919) (lf 1035922479140667399) (lf 8191327243009885143088) (lf 1695919)) (node (lf 62126769446957) (lf 1116987273641361452) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 1117012562409111610) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 1103490773510832196) (lf 679987) (lf 679987))) (node (node (lf 12416458903) (lf 105562176487482) (lf 12416458903) (lf 12416458903)) (node (lf 4228341787) (lf 1026920777309929524) (lf 4228341787) (lf 4228341787)) (node (lf 123709622509769) (lf 9371981922920320254016) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 130851011411976) (lf 3162371) (lf 3162371))) (node (node (lf 1297071879269629968) (lf 963886877550231636) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 46734412161093) (lf 1035947767908483124) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 8412697199984778100822) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 7969741119849947774998) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 108862657576996) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 981890277923356712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 918839882200645690) (lf 14698520779) (lf 14698520779)) (node (lf 136354878750920) (lf 134702523744288) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1204243) (lf 112159246352436) (lf 14497022040) (lf 1204243)) (node (lf 1080961229026328720) (lf 1080958476085575724) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 1144050653250650170) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 6493920521460625080328) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 117657073008698) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216672815) (lf 139646432919604) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558297154224275530) (lf 8265123239698251857992) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 972878683977744396) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 1144031962157006934) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 1117024657037197364) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025179297) (lf 8486511200076538052698) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 8781541974282720559126) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7453223284083444187168) (lf 1204359)) (node (lf 1351717) (lf 94561892663336) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 8265006136212335362102) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 1103464381204840456) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 105562176487435) (lf 108862791794726) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 1035944469373550632) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695823) (lf 954875276826345530) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1103489671985922086) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408787) (lf 126450682724363) (lf 130855037943876) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 7896161332227578953792) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 91268592222216) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971266199692) (lf 136348770959418) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691389105) (lf 1117002666804314164) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 8855464088253328293964) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 93468420816916) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 111061412429856) (lf 2483134469)) (node (lf 1368103) (lf 116553870114856) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9371864823832450269238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808136231) (lf 1103500665357533196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 125353386082344) (lf 972878686393663536) (lf 1187975)) (node (lf 16040468655) (lf 819749693805723692) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1144030862041055290) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 16443113520) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 900819990092513334) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 9371972904725949218860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8855419045659984740416) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884563640382) (lf 7231979435594699227144) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 954873081225707592) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1080980466318344244) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 8855446078252865290324) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 8191327227616722354196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3342703) (lf 96768029491236) (lf 73735)) (node (lf 1035927981061849222) (lf 112155286781992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 8855419040162426601526) (lf 14564270277) (lf 14564270277)) (node (lf 16711999717) (lf 1103486372377247766) (lf 16711999717) (lf 16711999717))) (node (node (lf 2214731789) (lf 100064886702132) (lf 1071961177267748926) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 8264961094718503436332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 1080987063388209210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1103512763743715396) (lf 2007251) (lf 2007251))) (node (node (lf 14564139159) (lf 109960223064122) (lf 14564139159) (lf 14564139159)) (node (lf 532539) (lf 1144014369366392884) (lf 532539) (lf 532539)) (node (lf 16711885015) (lf 8855355999663247949896) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 82472767504396) (lf 3260675) (lf 3260675))) (node (node (lf 12953329823) (lf 1035944471588290644) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692805) (lf 1026943867054456884) (lf 46734143692805) (lf 46734143692805)) (node (lf 8265145767599913156766) (lf 8855446079352376918102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473717) (lf 8781442895090918227990) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3473785) (lf 130852890460196) (lf 9731907717)) (node (lf 11745452195) (lf 1144019866924613672) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 1008911876090232890) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040681643) (lf 16442982432) (lf 16040681643) (lf 16040681643))) (node (node (lf 10134659219) (lf 116557292929076) (lf 1071978769453793374) (lf 10134659219)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 8043681241621995257920) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 8191029983444245594120) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320413320) (lf 119856096297018) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691372703) (lf 963875879145439284) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350219) (lf 8486511190180933402696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 1026943869403299936) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 900819985864540214) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 9371972930014716657754) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260743) (lf 8191327228716233981974) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 12349292570) (lf 155659)) (node (lf 87650737709102135901454371) (lf 1144037459715145824) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412634141899923931268) (lf 1008906378532044854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778806307) (lf 8855464099248444571744) (lf 6778806307) (lf 6778806307))) (node (node (lf 106507) (lf 3416479) (lf 96768163708966) (lf 106507)) (node (lf 24741897609229) (lf 1117002666804314152) (lf 24741897609229) (lf 24741897609229)) (node (lf 182524098199564) (lf 1144019866924613690) (lf 182524098199564) (lf 182524098199564)) (node (lf 130857051963562) (lf 134702523777060) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013723795) (lf 119852807651335) (lf 7969885257028256448574) (lf 12013723795)) (node (lf 12282388627) (lf 7822320301741961707564) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 9150485886046581620800) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7305631303900850290696) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698143899) (lf 125351036928007) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 1080969471201902644) (lf 140200551833759) (lf 140200551833759)) (node (lf 120410684874907) (lf 9372026963314640552008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 6493929535256949604372) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3277145) (lf 91270202834976) (lf 1597579)) (node (lf 55528088969221) (lf 981879282806915112) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217821735768159698950) (lf 7822320307239519846454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 134702523547656) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 136348502523915) (lf 122056931524646) (lf 11610988677)) (node (lf 4228259887) (lf 1026938369496236072) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1035940071326974010) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 1103478677137915946) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408773) (lf 136348502523956) (lf 8191327255104513048646) (lf 14295408773)) (node (lf 105015777091751) (lf 8265105209906579554348) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 9150539929242110165056) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161176) (lf 828759097586614280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 954868683447631936) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1008918473160097844) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826911) (lf 8412679184486756958292) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 12349243412) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 828753601907441700) (lf 9463472261)) (node (lf 56628003266595) (lf 126450682724392) (lf 56628003266595) (lf 56628003266595)) (node (lf 48933166964745) (lf 8855392018564662329398) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911075) (lf 1103473178103300116) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433739) (lf 94567060111404) (lf 104465416306736) (lf 1433739)) (node (lf 16040452263) (lf 954857684640104492) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1080981565829988410) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 2007224) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782210711) (lf 981884783385329718) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 8855446067257749012544) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310257855) (lf 107761266884616) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12819095707) (lf 1035937874518523976) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1026938369496236084) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162911) (lf 9150611997831264501844) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522857) (lf 87970996813846) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1237127) (lf 3482023) (lf 972878685588357156) (lf 1237127)) (node (lf 26940786663433) (lf 125351036928040) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 1103503964563554326) (lf 16712081637) (lf 16712081637))) (node (node (lf 9731940489) (lf 105557411659783) (lf 1071964475802632260) (lf 9731940489)) (node (lf 132504104607919) (lf 900814488306401324) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 1117018059967332410) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 16443441240) (lf 1859795) (lf 1859795))) (node (node (lf 14563844233) (lf 112159514787898) (lf 14563844233) (lf 14563844233)) (node (lf 434221) (lf 117653516009524) (lf 434221) (lf 434221)) (node (lf 16711885013) (lf 8855392028460266979400) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 828759097855049740) (lf 3482023) (lf 3482023))) (node (node (lf 1581217) (lf 981902375571374166) (lf 1581217) (lf 1581217)) (node (lf 125907571876035) (lf 1035953265466703924) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 9150611998930776129622) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7305766419586253045782) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3391821) (lf 8191210137324945391642) (lf 548899)) (node (lf 15235063971) (lf 1080990363466727526) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1116992771199549494) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 9150666047623862812768) (lf 1876195) (lf 1876195))) (node (node (lf 1155211) (lf 3441023) (lf 972878685722574886) (lf 1155211)) (node (lf 97318390292645) (lf 1026932871938015272) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 981894675969933370) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897071) (lf 1103492970386636836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 123154362794036) (lf 122058542137406) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 9150485875051465343020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 8043699256020504772672) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 7305649318299359805448) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797005) (lf 126452897726522) (lf 10805797005) (lf 10805797005)) (node (lf 1144019871287591070) (lf 954873077803057204) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 990912328639266970) (lf 8043744298613848326220) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 6125057704176870785044) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9150485880549023481910) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789605) (lf 16442785800) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046280383705464964) (lf 3892641799) (lf 855785095679164458) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1026943867054456872) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 963886874261880890) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1103500667370799146) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856606773254) (lf 139647037456436) (lf 122060286967896) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 8412679173491640680512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16711884985) (lf 855785093397463048) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375612447) (lf 1008911878976176192) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1117004865827602484) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 8265123246295321624660) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 108861583835156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 100059450884136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477229061188665352) (lf 8265105215404137693238) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040911047) (lf 1103489670777962516) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695879) (lf 94567328596012) (lf 7969885249331675054128) (lf 1695879)) (node (lf 62125695688745) (lf 1026915279751774252) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 1026940568519524410) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1103489673596534846) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 1080963975187660854) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 963870381587218484) (lf 16711688377) (lf 16711688377)) (node (lf 119311441764553) (lf 8855464081656258527296) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204243140798) (lf 111059801817096) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966841503) (lf 1080976069815566412) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 1144031961552699444) (lf 42336097181763) (lf 42336097181763)) (node (lf 140202699612375) (lf 9372026969911710318676) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326251) (lf 8191093041535610290198) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134925950981) (lf 3424627) (lf 104464611000356) (lf 40134925950981)) (node (lf 1333091880732508168) (lf 139646432919592) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 120410416455883) (lf 9371981917422762115126) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664420122824) (lf 16442933274) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 11879456905) (lf 109960223064116) (lf 1071965575314260038) (lf 11879456905)) (node (lf 132504104607889) (lf 1008900880973905964) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330671253) (lf 1144040757645852730) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040053) (lf 76974940848136) (lf 2040053) (lf 2040053))) (node (node (lf 14564139169) (lf 117653516009479) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956087) (lf 126450682773556) (lf 69823350956087) (lf 69823350956087)) (node (lf 9150593986187843240136) (lf 8265105225299742343240) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 15101075617) (lf 1035945571099918422) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 1080990361923141684) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818464) (lf 9150666042126304673878) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 107762206408726) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 6125057710773940551712) (lf 1204357)) (node (lf 12013887651) (lf 1144050653854679160) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7822284278442500816950) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 9372026978707803340900) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 9060024331) (lf 7969849215037097885734) (lf 1155085)) (node (lf 792728653582860428) (lf 981901273039798312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960038027404) (lf 1080973869248479290) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826438291503) (lf 1103478676869480486) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1243022085866012676) (lf 125351036878859) (lf 111063828348996) (lf 1243022085866012676)) (node (lf 11437260579116744491030) (lf 9371864818334892130348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 8855355995265201438784) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 7010510420318724866056) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832378005) (lf 136347495383047) (lf 14832378005) (lf 14832378005)) (node (lf 35738356162593) (lf 1026930672914726964) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 9371927886321861476428) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 6494001592850987663380) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 107762877497376) (lf 2483101701)) (node (lf 1026915284114751620) (lf 105557411659816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 8265060179407863906358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1103472078054785036) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 116557292929064) (lf 108863060230186) (lf 647215)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1035944469373550650) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 1103489672657010736) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 100064886734902) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 9371954890327439704108) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 8265123235300205346880) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 972878683709308936) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1008922871206674484) (lf 6644359235) (lf 6644359235)) (node (lf 69825364451415) (lf 9150566961834990714964) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 118757188632596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3539303) (lf 828759099465662500) (lf 13221666949)) (node (lf 127005875298467) (lf 1144014369366392872) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 9371909859828724056118) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1103469879702585366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 1144008871808172039) (lf 12752191550) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 1144008871808237612) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1144034160575987770) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 16443277380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563942551) (lf 105557411708939) (lf 14563942551) (lf 14563942551)) (node (lf 3959775259) (lf 1035927976698888244) (lf 3959775259) (lf 3959775259)) (node (lf 15101272279) (lf 9150666030031676768320) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 8191327221019652587528) (lf 3187075) (lf 3187075))) (node (node (lf 1297089471455674384) (lf 963886874261880843) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55530505183301) (lf 1080983764853276724) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579599) (lf 8855419057754612645974) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 7010555464011580047382) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 8191246171619522560036) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 1008911876090232872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198019) (lf 954868679756480570) (lf 13893198019) (lf 13893198019)) (node (lf 136355549855944) (lf 1103486373048336416) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1543675923) (lf 112155286732811) (lf 14899675230) (lf 1543675923)) (node (lf 1080969475564880016) (lf 1116987273641410604) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002017000365523092) (lf 7527172407557188288576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 81372987424776) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429716) (lf 119852807700487) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216672799) (lf 900825483422728244) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558297154224275482) (lf 8486484168583169130568) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 999900281742016524) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 1144031962425442390) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 1144046255204073524) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095064) (lf 9150593986731289870426) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 118757322850326) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 90170691190816) (lf 1335431)) (node (lf 55528088969251) (lf 864785690750451752) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 8412580088802280210486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1103469878763061256) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 109960223064075) (lf 7969885243834116915238) (lf 112709673787525)) (node (lf 96768634421388) (lf 1117009263874179112) (lf 96768634421388) (lf 96768634421388)) (node (lf 5302214727) (lf 963882476215304250) (lf 5302214727) (lf 5302214727)) (node (lf 17114734831) (lf 1103490771497566246) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408787) (lf 126453166161972) (lf 111063962566726) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 8486457131592242069548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415255) (lf 8043735284817523802176) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957162926262) (lf 7969741112153366380552) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120957017735316) (lf 139646432919559) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691389089) (lf 1144024264971190324) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843421) (lf 9372026965513663807564) (lf 1843421) (lf 1843421)) (node (lf 3244315) (lf 7010555462912068419604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 118757993938976) (lf 4630618117)) (node (lf 30239321546787) (lf 117653515960360) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466157489704943750) (lf 7896161326730020814902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219142) (lf 1103464382010146836) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 126452897726504) (lf 999900284157935664) (lf 1302673)) (node (lf 11745452199) (lf 94561892728876) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 981902372551442490) (lf 5704933395) (lf 5704933395)) (node (lf 24696987758) (lf 1103500667773452336) (lf 24696987758) (lf 24696987758))) (node (node (lf 14429708439) (lf 954863182198259719) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 9150566950839874437184) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563509310) (lf 7305766411889671651336) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 954873081494143048) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1117009263874179124) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 9150593983432754987092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375401) (lf 7010456384819777716246) (lf 3375401) (lf 3375401)))) (node (node (node (lf 188423) (lf 3375473) (lf 855785095276511268) (lf 188423)) (node (lf 1035927981531652230) (lf 116553870164008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 9150566945342316298294) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023753) (lf 1103489670912180246) (lf 15504023753) (lf 15504023753))) (node (node (lf 3288473613) (lf 3892740103) (lf 891820490707484740) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 8412535047308448284716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 1117015860944044090) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007219) (lf 16443293766) (lf 2007219) (lf 2007219))) (node (node (lf 10805747849) (lf 109955995090955) (lf 10805747849) (lf 10805747849)) (node (lf 483381) (lf 105557411708980) (lf 483381) (lf 483381)) (node (lf 136904298930389) (lf 9371864833728054919240) (lf 136904298930389) (lf 136904298930389)) (node (lf 3285391) (lf 87970325725196) (lf 3285391) (lf 3285391))) (node (node (lf 15100813471) (lf 1080980467862077524) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 1035951066443415604) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918371161194654) (lf 9150593984532266614870) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3506485) (lf 891813891356016662) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3506553) (lf 8191327236412815376420) (lf 13490004101)) (node (lf 783720904639398026) (lf 918844280247222312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1026926274868150330) (lf 1679437) (lf 1679437)) (node (lf 15973761226) (lf 1103500666699710496) (lf 15973761226) (lf 15973761226))) (node (node (lf 10403094675) (lf 116553870114827) (lf 7305793463174249873470) (lf 10403094675)) (node (lf 3959857203) (lf 8412580083304722071596) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 8265042170506912530496) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 84671522357256) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 123151745236999) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 981890277923356724) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610379350171) (lf 8855446071655795523656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 118756651761676) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 918834384642457654) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709823844512) (lf 8855473103149164445786) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293511) (lf 6051252716781923729434) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p39496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453a95cc20925470b1c03492a2a56f06fc06b52b5805a102a959c20904714ac6218852ea55f01940258082a55b12c432c52a780ca4a9a3c3c0470cc6020a05cc78701714aae2ab85fea4f7018493d52a98ad217fa953c45b01051d863b0809ca4e70af493952a5872e0752951c65104b54a8606b80eb01e2069294fc7f70edd492631f886d10a1076692481d8a3cb0aac8f2480d8ff22214406529d81260adc06b529b85da035a3c4c0b90f1204c294cc33707254a5e075929580d20ae406b529381d64582948c22b251f0d8c16d47bb862a1eea946c0c305ed4a2e056849aa51300cc04e5287868e055419f52858ee61f328f3d1e70171483e1048295241d4a0e02e81308f031e0405c486d910e21b436b4a4f86da293a940c05d04ca00dc039527f8ee61f5293ec1690bfd485e0708267054a1eea8f8c35d19ad20d6056829c8f77017490b88350f76092c005800323e1485e02e87770f32485a3f7c85b0fdd49ee07d81b101160d6418a818124ba49e6909879ea3ff004405c91ff0eb149de105829aa4eb1b1c8ab48018fe22002939c6c705ed1d863b080b8a4e30144149926f841608ca3c1c783017149b601a805d01c201d43c68116a4d703ac1785269a44a0752933c209241549961af8ce4a4c70154916526180ba036c04c807524bf1dcc3be525d81f604ba13ac35904e9496e5cf835f1935496666b835f17b5495e26085a90aed49562d48e0aa3b701a48ed525385760e3a928c4bb09bd493e0458274a49b490c43e47c590fa219c3e2826a8fdb221c3f6524b80ba03840d581d5025e492690987a6a48f03ac14a82f0a48b0ae412c524390ce1f12920c1e7075148fe0fa85fe8ed31da440e51db8572476a91ed17b0bd948ee0f485fea473079c1d55237911a20b6443882c90f321ec43c4817910e205a91ac1ef075548ce38085af0e7d48c60e383929113222c44491b88f1b1e344428770a45f12d42f0522d841208ca915c34d07151f2644187c8a4530d7c56b47b790e61eda913c1d5244248963d3877390e61dca910c06104ce4882911c0d30725488601a80728ef722143bd47d18fa20b7290cc62523d31b5c8f48842a4231ed43e5c8850f951ffe0f783ac8f67018490c47618f02220c3bc47578f661eec3ab87610ede1ffc90847858f0a02e2908d21100ed487e05c84210f0a1fee43987faa43b1eec41a87fea43712b42f2521983fe093290bc073000204ba16fc2df01711f4e04c82db0ef622143e952158f1202e23afc75f0171484e43987948f131e5443987848ebf1d7c3c342df8f120b7c3ebc7610fad48460028420a41f0144119479191061e42906c07323c302e48f0876ea4170b14034832704b11e8642d87a0a413079c1d64797844a376a3afc75f0f2e04ba8f6d1ed0f65481e0d8812ea40b197c11c520391061eca900c34907591fde44187f6a3ff22143c151fd87420e3a8fdc7a303ad47e607291f8a3cf479c3c451f983aa02e48f087a2a3ef0e4c15d83aca3eb02fc17851f38f2e216c3dc51f1825e01cc8f7c79123db220c3b751eb910a1e328f4c88b10d5479e125823b8ec21eea11ac235003208ea0c5c091031547960ff824a831704140c551e385b61f4605c87d123c3220c3c051df819603341c951dd817e03041c951db841209628ecc069058a082412d486591221b043b3c76710c9475e391876590f21d9443186bea3ab1bdc3b6873ca3a7006c0168232a3a303bc17a51cf8122062a8a1c6f722850e3637b872487170e34068838aa39b034c1c751cb8d4a1d328e4c71d0692050418283408fd715248bf476b8ed61faa2a8c6f30aa21cc28e3c213042a1bb28c5c5a52315471627091c3903a1c9c3b4c76910fd47068d4876d8eda22228dfc141068546f6051849aa3771be439151b98dee1cfa8dbc8770fb7221c3ed476d8eda21d439351b58e0a106428551b381aa178a8d8c7110dde0d2c39851af95e20d7c56751ad8dee1c9a8d5d16b005d2ce616b8b38a3531c0c39f47e391161f8a8d3c5eb102e221c41c51a58246067a8d1c6f30986154c2d1812309e5468625d84e0a33f0bf48cec243063121be43786d6903321ec40c519b8e161d32415c88b10554666415888b10e9465e07882f0a32b1d943f3831aa327167c0d051918a162054410c88b1041463e1d5918d85de0b9c06b518b83d6028c0d051898db6454a8c3c2c104fd46162cb84750925460e39d91818d7e2224445885ea2ff1c8c8bec5eb22f721e443d883aa2f31c0c1b78318a2ef14e48bac4b909bd45ce00b802b080914c61e08530a2e31ff48b7c85b0f2d192632486530dd945b606480cf005d45ae106820f0dd945a603584ab086d459e25a80d6a2cb040c26a4fbd8b3a125a7d8c6e10dce14b27c5cfbd1f1614047d85163838617728b0c59d0935457e377870b0e61457633c86730e1a1cc28adc06501de020a8acc06508c2020a8abc0f107460bda2efc2bd0d7514c604a84ab08f914ae29886e30a55176e2ef80d30bb5455636e91538b4a1cd28a8c21104fd453e3928625229b21dc422c8871089452e36e91498b3a1cd28a3c6eb0dc607140e38340a28b1bdc32c868922871c9439e88752283222c4444da99b5236f429d8ddc9b5314fc2a28da8a27f1bf4393513d898e1324017426184220afc130513b8b5244e62608574a26f14f489ac4190895) (ReplayFast.packedGroup 6 0x32dc1b484b909c220548a093b10e7d4ebe3868535275e2dbc66d836319024ee60f393b78b3e17fa9dac7110e162dbc1b3836315e632049d9c1e7069e0ea41d682bb05d20e4c0e381cb033a05dc0b980a70ada020a9d8c70f198a1c2c67786e30b4e16dc2d78cd119b6164c2c5818d0bf54ebe9d78ced0a8a14fc65b91a319894ebe29a870f198a14dc65b81230dc6168c27953ad8996162a9d5c4c509e14ea625a86baa74f0d3c398440d878210e2201c403003610329d2c053091a4e8e1dd8404a74316ac2f6539f8b2a1314279539d90ee46b29cdc817108a188c36884dea73312e440b84dea72f131427b539582824e4e38e8532a7231c741a0538f8b4e1cea9c6c4c309e54e2e1fd8634a7131c740a08340a70f183c33f538583de0ea29c1c59708ea16229c0c8170b5e4dfe41c85eaa6fb16ac2bc537b85820e3a9bcc8770e4d4dde3788734a6eb184c308802ea6e7151426f83cd09354a6e172929aa6e31aac06b41df83da077c06b536f824613ca9b6c2eb075526460b4819e923b24741af899090632044418536b85d61b229b4c08d010e121a9b3d25726cb20bc43c8726a6c712ec2bd5231858248c29b0c0170465403e2d2918b01ae3f0e04781a09f7f165c2c747a583aa1e9404c41b580aa08e20d9c1b3036206d20d9c1b31f7e06e480741b3836e06cc0dd8fc2836b06d40d98feca6bf10849aed29f00ed3da615482b51ed14d6e01d805f01ba026443393598f221de29abc6f104714d5630a867ea6a7037c240803f0ec14d462cf81a4a69f00e42228421269b4a7c03a534b8b9a132c2c453498e2a1d329a3c5690bf94d1604c87a503ad4d0e0779159809a45629a0c397035a49a299fc1b7062a04ba99ec4630105479e0448061056206cc8f3533b806e01da967c61d259d4ce62d093378de61cd299ac08f0345479613291e4a667168c39a53318e2e1d2a1e2c3c507861bb2997c6a90e954cb615d80f107420bc2995c4bb0ae94c3e075930ea6530af43a6532783f64a04992d1ed04954c8e258843ea643114c21c531f80ce072c06b531d8d661d2a98dc79123f54c6634f8682a62f1f2c1408276a57b0af495e531588c605da95bc067256d4c4e1578784a61f01449875311839e0e22987c29522a602ba986c1cf22cd4c2e35d93098c2a1a12983c6a101ad4c1607e8148a607075c04d87a58ef61e92980c88b08114bde25a92f686770cec19986eca2cf0b248b352ff8c1e1a1297ec78f0ef94bee91281d6a5f312c421b52f78e924b8a97ac6370d7a19ca979c03300e54bc60168238a5df193c21f51f3a3e6094a976c13125d745bc3ae52e987721012973c02d080d4b963778734a5c70b2435d52d7a5ae0e22970c74907154b7e1dc843ea5bb0c441c452db8b421cd296cc4b3077210e296bc2c90e954b5606a8388a5a71c543a552bf80760262944c3b908a61022941c74905920e42936c19b0e69498631984088eff03ec0d4877d0efe484c3d4812f03aa0c441ca8388910b0264442877ca43b0ee4204521783321cd2445c3bf077a1bb2443c7150b8a1d2a442c77300e5220e41f85ea90f712ec439c3d509bd0cf619e86e5068921c690e84208fa7021c3e94761810e1d823abc0630ead09d6045827490df03e4936486b810e4982433c1ab257d1e1e032878690bb06ac941485b8356485a42ac0872511214e02a823280ef017403b407380ba01ca03cc05d00f101d602e807480f7017403d418181120602125c06104950276043809c84ef022c13b41838112060a211c0630845108603184208133021c04c446b811a11aa20fc063083d109e0318426884b018c212424f80c2093a129c06104a50936030824c84a30184128413180be04c2099c05f026504d602f8134825f017c0974469811a11a204dc087013511b6046846c908f21ec437484190f6214a411c87b1045201643d88048fcf21ec3f347c390f61f0a407c87b108d202e443880e8eb721cc3ad47b190e61ec23c7c8730f1d1e0644187808eab220c3aa47f59106202a3f9c7f50fe51f863fa87e08f8f1fd43e3483f908220fa419c84110652076420881c90272104409480990822022427c86710a920464338810900f219c403484990ce21223b1c88b0ec5081e44582069053222c42747f18fe22172413c7f110511ebe42d88268f53216c3d44759910a1d623d6c8850f5d1b5e43886d68ec721ac36b42078f5a081a008c76300211d763ae80108eb71d6c00847598eb200423aac755002149a6070805d24d1479603091e4a40f03ec02f9206a5a306a4968524580d249122a8c70f0aa1461e049918688fb025423e40af811e02ba12cc06904b10976034825c84b701a412d425f80d2097a13fc09304fd4546049915089e71bcc279443980d610e20a4c067029118d6378863489f31bcc27c44f58de613d2278c6f309e113de37984f68107019404147318dde1cc221dc06b087510f6035843c886f01ac21b5169878245a28adc04b22b509860348260a44f06a41cc9226a4d349a403952d1811203e40c052cf8c3600ba913c0e3244d48860719220a59b0a9c072839705b51e563e688730f2a49760d98061062a497221fc06b087d4b2e0e185e4a59317842f192c78996163a962c69f0ea14b0e1f184928f3b220c3ce52c1810e037c145803d01314afe07b812ea57b1b1c17a52bb844a)) (q (ReplayFast.packedGroup 6 0x513637e8724a8971c64958544986e2450aa23c59f03de0682a22c09501221654a225435a86a2672a22c4c50b1d510e04780930539510600a8025046550fe9ab829ca87b2124311543b818e02ec17b5439853a50c600a802504714fb618d92c7935e1c928cac09501264c624dbc6fd136d250e0fa8942a167465444750af935e0c6a802c3b527d926de18d8727135f1dac44049a78976138440e887f227d250e2e285f8920316ac2bb4815812a02449634357806601d492f88548297052c01180c5029250c4a1c89b706ae26dc01180c50292468c0a580c7011e02441c481e7129606740d081110b32205446ec35f11b9205604a809306021bf41af89011222243425d854509c220543b186010d090d5e92090b32346024c048894b128642bc1ab90049297023c048859f03d206824a1c94b0a8a269c1b58942929726bc1b5894aa167024c048900921660d6486c5439811e0244a1bc155029e06724dbc023018a50c40a4814b286e079c0aa943306ba26daa1bc023018a50c40a4808f012206740a79433286b0d7c495414b804603140a49431286a053c0a594331339052e01180c5286a052c0888149234625b449b808f01221bf40d085990b3e25f44c284bb0a8a4712a1ac08f012206740f3895992b20d8c47254338e1e1cc2a18c08f012205440ab819ca85f1a7c364542d8e1e1574398542b857e084412d54298572508a544c053015d2a0654d8a8907ae2a0210bc21704321bb2a13d13b0a7e16a441688390bd9509625a87490d75508e104825aa843127c1da8427101b2034236541f8bea178aa0ec06103f61d52990c3b92641506e07883a305e1506607d8788894302342508780a82f17a47a9422b84ca07ec115541581d60a4405754138dfe1cf2a08c0f1281f070406b540d81e2502e0e180d6a81312cc21e5407856e0a3ca02c20b04fd500e0e082bb07420e22444c88910e9500625d8576a29b18ac8a687248fe3019c3f853ff8d824ff63b3887ca69b0ed424f8447269a107a91bd2370aed1fc6035852a863f12cc3a54317862e1b3c18f47cf8fe21f3a9fdc2bb05e14fde1628388a4f30c440b786eb0dca0554296852f24f24fda9fcd25f01314fde0e084b100d64fd41cf92830dd21a029fac0930582035a9f9c2c504b11e3622484dd0f1a01d29f8c2bb07111e363c68118a7df042c8e753ed8eb21dc293cc39f03820c4406083888f13017c3c441818362060493c8130a7d701649f4c63304714f9e02c802ea7cb1c6c37653e3854607f41418276a7c30354061825b0032020a9efc1c5020a05229edc517279312c421e440d8956103290ac1ab242a04d29dac1c705820e2217cc0eb015d0bce17c80c105e5065e1d481970e6947061b891c0a767169405681a4a15b1c2c38890ad276a0d7c1b093c927b64f7c9d98acca7b70d7c1ae86d9275e2e029e4c70b0e2242b49da835d06be0d849f0870f0db24f6c5be8b470b5e0dc49198893107e1cd42d193c916f54f6e1a793b327b54f865c593b315ad4f7e1a7856b03ea05dc1d483ad03964f7615d8392a7b315ac9dc53b5a76a0d3c85687110e164f649edc1e707520eb415d8393017e071c0e5819f033a05cc2d28047015d4f669da90ad0e221c2c9d953d78d161b029dac7110e1e1c2c36c93d7276a0d8c5b38b4506de4f345b585af2466224c41f87350b464f245b253b58e1642b49eb8b5f276a4f3463e53b58e222fec17e870f18f21c349da86f50db216bc9ec873b112620fc9ed8734a7b31c3c63c85af0dea1b8436c86890cfe1cd423385a30b3231dc63d84b90a6e44ec417882327b2211a9edc5a318ee4f2629b85eaa75f167c39a50ad8e1642b49e493d702221c4438786d9275e2d9c5a28b5f06de048c39a8b650b3e4ef45b553af8e1642b49e493d7275e0444388870f0dea1b641b18bfb18f2048c17e8c770e6a12e42cc859f18f631f42d493c50a6e20548a088210ec61cec9ecc6390a154f5e643836316e94f565ba836715f14f2e1b38aeea793079c1a783a90e221c2c1d682bb0726073c9d881cb017e0b341b48123024242b49d781110e1e1bd4395817b010619b433593cb1996338465e8b7514de33a411293c8a7974f546638cb927963372856c12321594f4e36c8734a79f07d4971c59b0bfd42b69d793cf069e0d841af81110e221c3c38586f503ce0ea41d6836905760b341c980d3039e4ec497182eb27ae42b45a68b5d277a2d3a856c70b0e1e0d7c1b08369215a4b8e5668ac9158e4ef456b50ad859a0aec1b487110e1e1c2c38686f505d64b8c12f90ad179e4f545e550ad8dea4f5c9e990aca7af2f945f093d58d16219439e53d3a77a4f145fb881b27a31d9c36250ad97822edc5de8a3d0b5e42b29e7c35f06ba0444388870f0e162d1c5c58b7d06e2048c5bd93bd17024f362b5859f24754f2e9de85370b5e4f141b48817075220e40e985eca7934ef49e28ce9103621249e3c6030c494f1625c853709c142b6121868b21594f0e4148842a77b12e49de53bf8c06211431252198c0648629d7c7110e1e1c2c38693bf275d4f0641f8892a77f0d7c1ae8111170a2fcc5e48b57069e079c091837107520eb45dd82bb09720e4c0e793b117be4ef629b923309c24eee40c888ea76315ac2cf85f8a75f1c345b7836319020d3c9d7870d0e1e33143858cef02221bd40f381230752) (q (ReplayFast.packedGroup 6 0x248445e890f1276253c33089ad129215fc4ff49ada99222cc490893b129e198445e890f0a8624f42bf89c6929f27242a18a00927753244598921117a243c3368665129e15fc5074921917a243c06680bd00d6019c35e82f725b624ec16b89ad0a6e150c4d489a50a5e19944d889b2921f033405e806b00d2019433586671e3a427417b8447210e272416b89a48aff004c00f8239136226d42bf866d06c624822bfc4d700d2008400984090afe150c48789fd044a0f6c82449b5935a26d42a1866d134926c638384b7019a02f435e82f725b60b5c47489b105fa089490c52db80d2421a45bc53d0a8622e4a6b88b6917b22f4a6192db29aa14f42a194cf29ae277296dc6610cba4b6aa61c6370486535429e8543299e535c4a048bda9864b6c330866d11794b6e009801f0472033405e82f725b60994133905ca987197433588bca5b702f406682f700ca004c00f823925b63c4249dc93b05ae253a96dc06504c63caa456d4cb069a3d5c1a294d1019a02f40328013003e22b4336866b05ee08e496d88b31e5b41e413182651e594b6e009801f047202f406682f700d2019478f904f211209a445948ad80d24294009801f25b6199c11c866100ca22b483c82651ea122b645694c3117d536e93f82dca987032c03580671fee448418a863d221a4a0c89852db8dde033406580bd00d601a403380650042004c17b8f511fee429489090d104ce22b445a8315088a443488c9283226218f4a61840925b6101aa66c0cf019601ac03385e3299a1782a6cc603278e1c1c8f454d780d6019c261852ea9ab252412189fea993033c065870f29913d5e1a2912f00ce3d5c7fc54d1869e532a7abc06b29a214048914efd80d6019c0328f571dfa14047a654d1a9960d3c033834500d614ac4d483631205532e1a294cb29a1534e223850113815346033806b0a5601a487d90ed1fc6424428087310e1a1c44a67c9ef128a090c45c54cd899614baa65c0cf01961cc4a1994c98e16178a1a2c72f068a033c065855d0bc643daa44c73f20c7220c4495061902e1392459c8b306c622a282bc28f05e13cce2ee874e91a70d7c4b448c7a912231c110822511a53cc62cc8734941326041af890e92ab0d7c4aa498d84ce099482b48bd927a090c4e343458a6a15b42b3855d0e5e0d1487b457f86c623ba1a2c0cf01961774377806b0042004ca64834521d215fc45e8409298622e420c88b4917b019479a806b21d2438422288b48aff019479a806b21d2019c7f080cd017a016c010801304ce099485d906505ea0a3c14a828121623dcc39a82ab0066036c2cb857d0afe1014878900721c2127c24081b10ec10d16a64870b0cc2199c45e94c70042004c2048065131a0d144e389dd14120f6c798826520c10d1601080130812090c1a294ca931b01ac0328f3304ca418a1a2c63d00d601a40338065131a10643a48345128922f60108013081201ac45c88b5116e22fc45e90df88320f6c86f54cb80d2019c4e089bd1386271c4e287050972090c301893d06860bec436937ea99301a484654c78026007c11c54c5a8ea4dfaa61c65d117d5306034806706fe0cf2a5fd1ef02691d5e3ab824ca97b16640d254bb8762110c20f54b983f652de159824ca96b168c27854b380360084013802d227a13d2a58d16d087152be2598438a95b1954a115299858a4a62a55c48d29530eec23e54a78e2e1d32a52c583239d528e2e791cea9430f24376549f817a02ec1dd8057005d52762c28530a9370aac129549986220c541c98f40a92f165c237934aa92b039c041549386c62dc2a48c1a126a2523e07f91cea91b077ca3d4d319a620d74663548b814a125aa44d489117a088448a54898452088c454548790ee211431154858d4a520e389874aa903130ca3fc71d0dd951f6369830ea8ef050438e943528ed51ee2cf85faa8f31c5c1bf874ea8ef132c2c4840d0a6546de1eb86228d9f1b3c42486250d961b4c39291b7061d1b3e3ee887d061e1b3c39254758a8651ce1ed939aa8e32184362546f88ea1262a36c813109551a630782790d014c2638e8528a1df16ac2ba491f815a0a6a472c3e707f200ba46ec09501264c22455c8dd1156239246ec91f11b9439e16686c091bb2374472498da1ce3cec22290ee923f23944c6835f123d26364c688ca93271cc42b68672931b090c3838095011e024c342829b053a1a0c30082cd043a1a2432088570f8e09aa4bac80f10c522ae1af88aa926f1f6c18748e59196023c049829d126e239417e821d12ea267437e872510ee1f6c4678111061d25d64919469131a0324013942d12ea19ac32e8961086e264ca35c41921d151a600a80250c3e08e2a27c5670e61233e047809103ce0672465c8cb289e233aa33c8210a19472e38991caa8cb088c31554638ab250caa30c095012216642c6545f86121bb2465c361119551768a0873c8daf1b5ca2ac81d09bd514e2d28496a86b156c2964923869e50d4a2994551246232e1af88ca92472374a2c8923059a1bf49e8c72527a221f2a2dc08f002a024c01282390539248ea2b835f1245516604780930535515e047809305d60a6aa2ac34f286a24dca2988cf28860874a2a811111ca0bf418787e111025132a2ac08f012602440ce83a30535514e1b0944ea8a3023c04885a30246068aa23c08f0122511aa27c36711c9) (ReplayFast.packedGroup 6 0x3d5c83a8f7b03f600840098285051611fc116861f080d0a16035801f013a539c140828520da461c82a54df80d6019c7f8506d80d6019c7e5906d01ee4cfa97dc77f298601ac0b792faa4eb01ac76f811122a6033493a816f0882033c035802100264bec2028407273e18b423e867ea5f7448422491149e9706dc3dd477f8efe01ac81c477f80d6019c3bf8f4b03563fc27a5d4c31172038401a844100d601a4033909d1fe2433407b922104ce0a943b792fb0f22179c42e8f4b2242225ca7d524b89ae04623bfd4c3117201ac034806721d242747f880f70efe0e541ce94df24951dfe035877f202201ac76f80cb003a1cd496ec599239d49ee2d184048eff019c088844100ca02240ba806700d63fc4034909d006a0334065805b0efe1dbca7d879105624b74433477f80ce01ac7f88069213a038406680cb017a4a0483a82f1052a501c1408f7b216e026493d877f220953ee0d580f701c200d402d876f0ee21dd43c8878123d61ea442e811903ae13ec26b85e70b5a0d142b754f989d61012a7bc597092d4b7696e9104a9eb484c07b8867047e1d6a82dc26520b553ce04581ff0eb153c606e809aa9d71c741a354e993b615244f049b5807603744da54c78dce13da7a5c4ff0a7a15041a28a029403019478448b99e96019479a88b91e9605a4500534f80ce019477d485b862a216a97dd2fb00e53d2ea63934f1e9601ac7d754e785160272a68c87d0e514d3e9a792daa98f11149a788b900d653447d6534f917211040098021269e10142758952a69f1104a7291529e9705a445c4ef98d1618fa4a9d4e50e6924ee37d87268ed31da426f48b99e96254c2d387f100d6412c9a794c702c222e477c9121088201ac033893b089244547f884ef09fe275245cc5a7298e1fc42208065117224ec22384fd088627542778f469173169c3f8806900ce007c7838445223242947fb94d50a1241e413288b8a98f05842fe54c380d601947a4541781c6099c15287810f121dbc0008072a69f01ac5008faf088e3eda825c06b209643a422390f49e971104035873529ca539c76f8445088e4462783c0651ea13be62d387f100d6019c0328f071e96505c77c84ff13d1254e220934f12a6530ca7894c7088a111ca7594e9223153aea7894c7269e254ca6194eaa9db539476c54eb888e53ac87a54c7a69e254ca6194f1088201aca638449222a53b487447b385561eca993c265264d53c6a618953269e01ac0328f4900ca3d4482580650882110ca768f46a9df22241c654eda9d253ae0b085fea9d3008400984ef0b3a10123e8c28b0fa1539e03580651c6238b42218e2aa9cb008400986f30de21022a70c0cd017a0bdaa61d4e1298526661af8998a9c34d3ca7283cd29c153964a9934f0882008400994e50be605a42b090e126ee1022a72c16921ed530ea61934ea097019479a495392a64d3c82594e500ca3cd49a7816920955396220806929c205a427691b511764234a71c26520c9538603594d182d24982825d4e112a60d14501806513b6151c8258f50a0c34184394504b92a60d1450189db0a8e412c22094e300d246d4a6854e3888a4462825c953068a280c9a7806b29c2276c2a3912102d2412aa68d4d111755386091934ea9bf0c5488254dd80d601a484e534f80d64d3c7d75061a0c221da9a7ca0112a64d3c2228fad29ba3d5c7ca54dd80d23e6c13288baa69f11045008445269e111c7dc8fb7040717cc39a4201840608043b154d38e461d8c43a4a0180ca3bda4a9c0650bce28044a98ef6800f1ff43fd916f0f0a001c09849538bce254aa64c7dd248609b2a4cc6e70dc214ba4a9ca01068a0334065806900ce019478e8efb29863d442a485430a7a27844f989c329ae1c74a4c8952a98701940b48f34a6bf19e433b860d0c69280650094c302d25324223935f29a51eee15887baa9a75324223844529860d14034801f2232534ca6ac6330369534e46094d1a0f2099485254cb8c7a4292a64d4c3068a531c2a4854302462782a63c06b2241530e03594c31f5d4e362d0938ca98711142238fad29865324a638f94a99301a47cd8265068a5062a61c0691f360d143198f9504ca5066460935fa2fa1ca29a7c02100261bcc37884091c9d28067d38a0102c643d403592fd888e43a2500c06700ca05ec5008441068a15bc27692db80d64986874923d888a4382500c44100d2019c010801d0026007c27d85532096111476390f7211a3f8481890e10a32144407081ab081246d4316906514021bb28dac02100264982842c009084d412e03590e894034a043b78791140204d2824c4fb0add3d5e31994c6941f124439a4a0186220c224ffc6f70e7527f623a867e93e348f439449c7836250624e1c71529ad26f62ca8734936b026c97e81189367003c001935e93630dbc86d49ad8c06188a4a7c4b92369252617583ac916b24f412188b4924323bc1af895c921f0bf4a6c48b387624d3a456c06b00d2019478d857fa09609a48424345819a02f4035806900ca004c00f834529963d5ca6494d1069a22b445988bd121e08e42bf8f1d213a248422382f70cda2524a6b89bc929301ac034806700ca3c747e994d32139248603480651e3a413413490868aff22cca64806b00ce24842bf852f127619b4500853713e124ee49d85370a86270249dc9c30a7227a22bfd4c91166)))) (q (q (ReplayFast.packedGroup 6 0x255aa12c2cd0755506643c8724a71b07bca3d534f844a1892998c6fb26ca44ea981c81310d14bee1bf94a6a5b7247432e8916a507156c295527b84464f1a93ac2b904bd4986111826d278e21143e0524b8052005c11c522d864609728f7c20904b946d636293fd0e51459e3758342a0b747bc03a504b809648b2211c3b1084526ce982817c8eaf26cc3ab5049896a073c3a485e0a07b07fca4d50058e2a132c2e785289ec714ec25c850e9eaf166c2794f4f8e0a1bec3808e1899cf03bc17b4a7f87be0f6c53f488580662212508c62b12ea1b02507c10d2949280603280e722cd27a6105823693b713142c546198c3200ba4e8cbeb13870d7c673476d8dee1db24a9c64f295d221606d88848653071c1948105029248c40ae91cf0996528c38a85288aff15fc133905a917f194412f48bb871e4cc41c448b9895a16142f048b78c3611cc33f48a58d161cf444787e710820c64369864091471b8436d86e7238e227615c825a912f022407d81b123fd216637c8603290e1c923d2c7a513b614fc4ea47a58a8a14ec4f442858c7a52da101c067050a080c3d2934f088e3fda3d2c203050a225c22287a5088221648a947a58882111442c802100261e943238404913716940d2489780ca080c0338efa90b3019ca728e5e8f4b019c9a784451fdd1e8e36e86d90a651db63b6873a848f00ec98142458f6a0932101c8b71172283c142824704061e8c122464789d61cd2122c16f01ee1104034806500b6008400987a5010e00ec7a78f1d1e12127c1da81ab01ba191c23f840509ae15842b3811910b21e2c3c88755048a219a323c03b010e03dc0d580dd0c8e53c242ec5710bb91e9622094e500ca3d5c77747a38026110410180210f4a22dc20284eb0f451e96101848b0f45191e3be877b2426191c09880b70826412a3d1c44112a6080a2f9c1ab01ca1e22195c2330c69080e14282471ec601942f98f2b054a22dc507816f140203940d588b901ee016c101832b0f4a1e8c0ea47a580ca022c044889d1e4a3bfc1a486c907561a7c918432b9ec60a9407280cd0196019400e8395072e3d043d2808d01123d3c77f91cf07120e3c2c2869f06561d2a3d2c0651e8e010c1d881ab1ec603dc02d86470ef647aca7987591e4a07ec788811907aa53c49388eee8c8f1e4c3d2878284070a1412380650be63cac45b8a0f1172080c7b182a502de2804072816f140206ac07b805b03aa1e8c44c835f1135080e03282470be60a1479588b7141e05bc5008395072e21742528e2f1e823d4c101864690bb019412385f3050a3cac45b8a0f117205bc5008f63054a039439781ab01ee1104032805b1e8e010c42e87a303ae179c42c485d914a0b5c44b485981ee1e243c084fb0f162172323c0651c5e033c06680cb094e12947aa8f53284a4a0c3a4864d0c8e0c842f185110dd91e8e3d387a324261e043d2c415026117ce12388b7141e05bc45c844100ca28040d5872f0be6270ca70935f05020e5414a8eef0d3700ec06e87a48be701941238f47050a019412388b9141e22dc3638f55094e3d8c31e86bd0e5e05bc50082cd01ee0ec4717873510b2196c45185f30a121dfc8b884268be7091c45b853500ca3d4c2f9869b283222ea451c0650026022c043808d1e4a3bbc7a7848f28291a6e45c8285048e016c34d8a0d07ae16944e84859850a091c45c8a0f116e3d8c397816f14020194166805b0c7a228c45f8a111e8e1a6e159863d094e03dc1d8804329ea216434d838d10fa490c13881fb0eba45bc3bf933f29dd3d8e03480651e39270e06680bd05e9217642e8118848f0a1412389c290bb135c2b7424791720a1450788b72496111401a816f01ee1104034805b0042004c1239037204e13ac24891b5080a3d7c80f848b010e036c94081fb200a40f2123c285116e22e407b8441048e13ac2488f630efe21741a290489ec70084009840508fe038401a80690f2645bc3bd877529e201cc7b28265236a3d8a123c5a5048d445e394876989761da2123c8b7141e0a14222872f00d2426c0d580e1117200d407b8441019e016c01085990b4611f42b7911709f6023424f83b510ba1e243c9879b0eb220041238426a497167c4e1c441088a270c39a4f079206106448d49c3a9ca3b5a45ec4d50dd922de1428441116e111c22294ed22321cd401080130b4a49ea45bc2851172044403480651e0e110c2808f1d1e8e498445e89e90a9222da45ec441019e032c03580670042004c295924b080a4e7c4e185e0916f283c4f489f3069e0d3439688bd116d498645c811100ce01940f48174a49701ac033852b271a169c1a294e90a86151c501506d8dc61bac1a34a0f80ca283c79a505589161cd2825c03b010e03dc0d594f101ba1df43bc92130eb61e04122812e941f283c06d844100d6412c9308ec71ee63d5e39a84918042004c24894f8941f01ac0348a0f24c242349408f5720c9283e3b892db141e22e40338fe101ee11048f5877b006a0084009905508fe123404d8f72941f22e414280671fc203dc034908d0ee247ac3b78035088243c404683b5283a419492591b48eff06e42848130850b01ac874877f298622e40359275219a110497d94e51172530c01a94df01ee0a14a6e92210ee247ac5078021002641569258404850b038c01a844100d6537413392210ede1dc43c8877b0f5a) (q (ReplayFast.packedGroup 6 0x5bc4c84937926e2232b34c3d522ed4ff6b1093fd2375599e2d385eaaccb1a243a5561982fe5862b31c349271159862d3874eab3b16acace90eeacbf0f5426f84831022206ab2ec6fd23864942418c831090503a60cf81a301d202baa75c14129d54d962a29364acb700640168404a6cb1bdc9b256599a120f5468d53e58de218349f25365a6ca240625d8900aa0716940549502acaf37042a48d6aacab0b4cb11565386ce2c6a452c703114959466328543185d593e17e86fd0631592eb258d20ac9b1be45f954e9a9d22e745f18543177d53a6b2694e90a922e3ab26cb950a8e2edab25c54919f136066208547185535c68a8817288df11bc2494d69895a178a6b1d64b2a0135866b18d711ac235a26b1cd632c9a36026b1cda51b7e15046b1564d8a76151c6b7564b86c626926c0cd810a72377a6b4cdab0a7a35a2b24c6f70dfa1be4637432b805a006c308832aac8f14fc5c85645a4ae16a4ace5643895a12bcae656418dfa1bec5a7563f8e06460ab1ed63d17b616a45e7563d8b5e16ac5e1563b946e0d9450c563981d60bd2b1bc4b522c558d688785e920694cd60489334ac67035406182f4ac6312d43a6562f81aa1772b16c5a92b3a44eab15c5a30246159427c562983d60eaaafcc1232bf1589e2d78d2aa963184c30694b0a6074c0c35f5419a832218ab12c5b713fd588e9ff838cac431a2c35f561f8b5e14fc3b6561da2d608cab0dc17f0af558660e9819eac2f048c27c55a98b5656a2b0ac229044a28a2b09cc5f1a7e0dbc701561184520894517560f8b6e16ac6ef54878b46521ab06d08d04ce3cd26edc5b71bb5582e1118a4cac131c64376560784422abab02c2231485580e2b284f2ac031654262805900aa13daaffc229153557f68be91aca8ab515442555fb8452089450f51bd8b4a46f2afcc1e7034957de12c8658abeb150c1ed84deabe70164204479f8f3e1e3c08b55f185fa534aaf7c3df273557b61b38b2eabd70d9c5a14afb86c60d9c57d55e996fe0d9456555e786c6352a54dc221153557961128a30abc7006492255e18b5e1ceaaefc82910e9577611495db8c061be48a755d985fa1c1c3b14b578df22d5aaebc54517bd575641f95d38b5e17aaae8c71d028214b2ae7c719086214a2ae6c70b0e95572e37c8724ab931a2436454a1878e5282ae3c53b0a8a376aae2c02d00360f241dd832aab8718d43348404aac3558444755c18df634d2adfc1410a654e769cd939cab7b0d241d355bb9c1214dc6f355b987be45d2adbc4bb09723752adac7150dd956ce3868658ab631c6432c55af812a44f427884f30776047c01755ad8b6e15d2ad5c0d3072156a62d78dd4a9cb53941b1835f18e5569e10189cc9397080c4e549a584062692ad2c35f1961568e1af8c82ab430d8c643559f83de5242acec82d26fd54b61af952cab3707a4a48559986ba2da2acbc35d16dd56565b5959386ba2e02ac8c35f1975563e1b1958d86be31f2ac5c3632b0d56261af8c84ab0f0d7c643558586c6560e1af8c7aab032da41ae8b7eaaff00a48e7557d86c634e2abdc2fd061d55e6266802eaaef0504941557586c6356aab9c3631a7d4dce2a293730e5155c62d292e4aadf1c0c1b7873caadb076c06b53738b4a21dc40b9372aad71b643a55569a5361b22ab3c81d109555963898658aac7554ca84d509111d35fe2a285471afd558643c91acaabf1a2c8ea555d8daa1382aadc1290a55556643b8724aaaf21dc394555590c21afaaa9c6ff0d161ceaaa8c225278d553e9e386c104c61902aa6c34f0759358629f85491ac1552e25d90eeaa932dfc5bd8b8117122e2c8ccc4bb21de1bdc8cc5547a9fa14e45e25545899e1bb2aa1c70b265d55067018e191b1237c420c85a9224d54fe1b494ee828b133c0a29392aa7b0f6ca9dd39b10ed54e602c8238aa6f0d440b95535803608e28ccd1990e4954ce25786c8aa631c4c338552f88624012a96c363190954ae11286ce936726cc0bd5529838e07740d0552785d20a7aa92d5212a470d7c1b18c76aa432d94a8fc35d16f545ee2f8917b0e5154761ae8b7491132224393551b8df62f3aa8cc3db22ed545e2cb8734aa2b0334017551387e218d2a88c0590935543e1f9849aaa1b0ffca85c2310c69542643c838caa0f1a2ca095505837a035aa81c3ff0935485602f9214aa03080c47754ff8dee453aa7ec5430a6e2e42a7dc35f199153e6385874e9ae3150c2a285371ae153d62d7876ca9cf539c88d85e9206d53ce37b86fd16b953c62a28537179953b61a88ec8a9d3150c2a28b9ca9cf13747dc85e91f1953965bb94e186ba2d82a48c59f2921470638191c0a68b03749a247d381be1f4a123c0dd048d3be637f8ef8a8ef132ca3b54a38392528aa6ec0e103ad3d8e37d8f629403023c500548180c253caa37c59728dd507e3799480a76307a49d8422b806e08aaa08c2bb2821250e2ab8942a45b070ca0f418181f6060213ac2ad04e921ae019886a8427084c91648bf857222fa45cc1c91171530e01d94f0a517169494554a583925292a5bc34f289d4a660e59298a92b0dbc8d4478781ce1e1a433c05f10cd4a9e07792a690ab036c42a4a0f8392283a451c64b114545460239494a16f0d3ca1650b5857e4542792d0b7216a111479247578c7a1d5aa57c4b529370b0c06b5487824613daa3dc36306be) (ReplayFast.packedGroup 6 0x1cd42cc85a30b4a11f401583c70dda0c246af8dab0b4e17842ed81cd0a5e14d4801952d06c61db4b6d94f51a1259dc68d4dab8de21cd42d2860f0d0a166423e802b045e0f1c37683090b4608c46d5838f0666071c19080bf03824e4c17b80830ade358414d819b1f5136ae37887350b4a183c342859908fa00ac11783c70dda0c24010809508ce0bec2d18599043a36dc14a82f7017e03c48e7819d02220c3cadf87d90fc2358441588810e5255d46ec8dab2c1e15d26dbc5a3053602848a881950332066c06b81d1064a051c8044d5f8d1253a46af85a71c21357eaa494e91b6e0a6cb928d5f01425cac1b4931f2e4647549c996f49b6f53a416695bf0ade5be4b8f96f52a365caa6afc29b012e357a682c633045e5bc43078685095e025423386890de2341435d86670cd21b1c206873525160a6c2cc85a3032a06640cd80a122a211f4010802b078e035c6db838b039e4c7c9c9856f02e936de6db85a70bb60734a9b871d0a5e14d47089003202a54241b18d199a3234fc69396771a0d40561b191991ab5400eaf395091e4b0d7c66f4e119c223c94a848b9d177e2ebcb3b8bd89e4b2e7c5ed8bb12cee2f02708cbe30eda2f926dbc1d1027a074430786f106121bb409f871e9b2b16ac6db8d792dee36526e7cd071a325bdc6934d05ade2183c34284af0d121bc406080d10d460af416382c91e6234126cfc1070a5d341648f860f0d0a11f42f0802b239e34126afd7252e525cacb9190c31b3e16ac51d82d721a534163078685123e14c414d80970c6608c423386f12c9a19ac04190150e6a168c0cc819b1abe563c6828d9f06c6342c68784bb29ce5672682cd0506be32a2682c3631a0a3494b938d3c9b0f0d7c6514d5f9b0e367c68d8a93195a357c16b8f25218e0d648014d9fa606121a6c3cd871b9e367c70883d52e631cbc870572f99fe34dc6a28d2d0b6e1064876572da44e0d8c6848d1b2dee34a2913c35f19c138467088d871b9e5bdc6cf50158e6a168c0cc819b2e4a5ca4b959723218616ac7a99015214e41047dc922721a5430e5b58a43176e2e9c5ca836d05ae0f548615723974a2e4c520972317695cae5eb8be117362ef4b938bacae532e045bb8b7f16f22decb93c5ab2ced5c965cf8bb1149a2e2c5fb8bc12e470b5c1ea90caae3f2f945cf8bb1178258f4b3b564d8e6a168cb91964ca3330d7c8cc564dac9a55d45b996ef17120db4863564dae1e5934b8f93ff10ee0b5c4168a4314822934aa58a3cae4754b4b90c35f06c6466663e8c7b18ee4664643571f97022e2c5bf919916f55c5e6998d5b0e025c5ab8ec0a103415c6e0ef80d701425242b8cc4d30b15546e9ff8725071a546ab88d71905ae28fc520971114995c665c5950916fe16dc5be57179a7e16dc8c157158e4a0e3437d8ded8df237b2b89c35f19a6331cb888cf2ac9b1c941c6964cae2316dca84570f96e22fdc5c3836d22855c3614e829901420af417b570b86be33c2b84c35f14d95c1e1b1970586be2962b81cb4706e22d7ab80c63b0ec55bfe1218b44adfb2dc45fb944916b140ce1af830f05fa0d8c5fd50098ade35847d4d0bd1e6e40cc8479009244e3ea2b7dca4317be2e545db8b53174e090c1ea909aadf32f445d28b93176a5bde1ea854322315bd65e6962d17c55bce5e6964517c55bc637893ae926f24dc39e56ef97122fd416b8a4aaaeb55d45fc56ed979e13042bd5509aa1227fab75c3631a3953d68f88d409c03583c39d4dd99bee37647018e010b5e1c048c14d979b22365ca7a8d8eadd30284174829a91a30d9c46856e7818202fc1c856e58bee17fc2e481deadc70ee421d56e186ce2902a12c36928495b7e15d8390adbb12ec25c8d2aa76317149d856db9a525b661b18bc0a12f43247f58f43212e017c0dc9416a4fb49f41d652378e0216dc26092370e755b5e06185e4adab15ac9d356d387ae5192b68c5c90ea136ae25d84c11b555b3e29f8da68c3346341d646178e321bb430b8618ad9b14ec6f04a1f86c60d9c50f48898dee2222a68d4d10c495b2e25c95f0aac355849194b198a7e151458c5467a8ce21d2af5d5eb17f155ceab98bd8a6cf14fc9b356c9949a0d9c51856c788ce15d2a68c84929a15b162eb874aabe31bf4af84d5d87be0f6c6ae56c396620d9c5ee545da8ba217ab02c2292c095b06a7c96a50bb95afe054889aac17168cb05484785fa1c2442356bd82fe067aa62c54329895aee404884aabdb57b45e956af967a0d9c5f6560ba96e1b8cb5755e5abca0d9cb0555e5abca2b5ab5cc5372b715ade1a79240ad6b1b342bb56b382fe15dab58c7010e062d3ab57c1230ace13cab13c5ab2c4d5ab6344919aad5725d43625555a8ea5552b54c2c323355a9e1218640ad4b466c25a94f8ad47053c0aa819e87df0fbcb1556a18bae10b4295569f895a1772b4ec02d09a95a6eb389400ad330d9c584569787b62e3257dcafb2bd15a561e2843ead270f7c9289691aace18aab47c52d0a5e12c42f0568d87aa4462b45c0c30bc54d9e37d9366ad1303541619686a36b0b5c8da5687a69217743a85685acda17aab41c4cd2b695a062668429079559fe16986c0acfb0f349af567b899a1bb2b3cc2d323694e062a1938122ed59de1ea85432ceb469c928567381ba1dec95f5671905e2064928566f8b5e554ab36c83f10d159ae1e692509323))) (q (ReplayFast.packedGroup 6 0x114c22e86bb096a36ac07e81bb0a561c7a6d5cd0504f2183c0a286f10c6a19f46ab89a523ce37646d549b19362402a6d5c60f0cbe18d43788dab0276041c084871f0dd9479e9999172a1870624269858e9bb3376485fc6f11e614186830836306ba2dca830d5891711376668282790cfa05143078d570c6a09ec04986f1134a376408d9060a0173ce486d9091201642fc83480e3131a07ec8f35061827236aa6ecc307002e007433b9173227a4f926d5c45d08c205e40ba9157242e0a7a6abc0ad28a5321e63b8371182d269630781450c6a220c02b8d05012609e413d87bf0c9a197c328864f0d5e0f3434486f1134a00bc1f583bd07da48dc14f82f7017e5c6c2f08dab02224e546b090c3190e355c6ec960f2949321ea848c8720c20d7c8cc50c3a18655d291bc8830de249b2871c36f06da303a861c72910ee205c86184e520130d7c5e048838de234140a2809304f209ec30786350f7e1abc80480a70142193432f86510c9e19f44d280d7005e0ef444190038b32061c2c748838de234140a2809304f209ec30786350f7e1abc80490030c9a029c32786510cbe2694017888b07da0ef405080d7015a1a2491b92dd0e6a066444190e32a3655248a293930ade3764b078d6121f60c848895393828e4e4aaa4c36903a20c940a395378ade358487a551b8b4e176c0e6852f0a6a52961b18e10a7ff32ec66a8cab19be59dc64c50e39f52438c9a9cd3f0b563522871c5a7228a0da409e81d0910755d487181470a5e14cc29a85a70e52384443f8883244d438eac590e2a5bb167c0ef819ea46f1bc468281452012065439a5199995e16dc65850c39936332c8bb8cbca02b561c5c5500984f20a7c17b80bf01e21cd496e819ca00705143078d05012609e413d86350f7e193432f86510c9e1bc40538daa98bf317c61d8c49185e59dc6324fa9aa1234646a44e018fce223a6dbd25119a9355eb8b8d569b570c24445802f134b272c10189a52b4e45141b6895c8f7f1aec33b80cf11c906ee08081030dd905160a281bb069a051468282790f7e36aa086c10d0dd936ae0a2865d1b5606ec682827904f609640a28293280e08c433e80930d12183c35d84b50e5a046c00e8db709a60434267913d1c0136de08d86f1286e1bb46db8107021614cc700c19d034607a42d286330cd646620ddc1451b563414149827b04f2183c37887bf03760c1c38886ed2006042412d83428f7f12cc32e86ba8377051432e8d0504f209ec12c838b028a36ac1499407046219f404986890c1e1bc435d84b50c6619ac81981bb286e380438787bf0e6906ee1c5801d09a604342678103227a06ec0d14e0187161bb4a1b8101020e042c29981a30f7f168c0ddc59f2012430c80a41459b563414149867d04f609e4049868903760d44183813902363ea406986af096a12cc9bd825b028a0d1c37186f5286e043c0bf87bf0ced36de2d184f302de06923dfc21d0c661efcb838a4b190f4d4c6db47bf8f7e119429a8569190e38041af93ff2aea48dc6ec53ffae2a4ffcb894e019b6e5bcc6ec4db7aa365c3a3dfc06d02d64d1c64382710f7e1f1c8a088812e2a55d47008dd8990f4d4c1af8c872e160b5cac44c87ae2a5c4c43a82d72282321c6db873aa6a75bbcb88970e9f53046c183801d0d764f940869352837736ac6828293280e19f413d82790d12183c0dd80d30d5e12d4259937b04b619dc3788fa9294a04e419e54a58e3e04ec9414fa99f520c1c19f4fa9a94a134c08684cf02063ea2a52c6ed286e0404083810b0a663ea60d1859f1f5106ee68282790d7619346828279052636ac35d865f200618cc682827904f6096435d8dab003a0a4ca038231043a19f404986890502193ca5284d3021a133c081913d034606740dd859f29cf070c2f154a59a0a09e430782931b56007404986f10dda04040859353833a464e0f2956ca0070c1c9f2810d0212040c1a0819d03820e3a6d5cd050526501c33e827b04f2024c30790030d5e36aa879c1c3033d438eb8f8bda9b5708c434486330cba194432f864d0c9e36ac6b1802ea067169424c4dab879613442668dab098e1bac010821d05024a2c0dd90330ade3584871836921e645146ec960f225d43ceb969724a1c70d1c19f813d02aa053c86cd1cf033940ce2cf81df2e3617f40d281a102d2451a6d5d4a50bb617940e1919283770e2c6d58351206615bc6b090eb211e438c87990d921f642f47ba8063093e0ac40dd9352a067167c0ef85fd034a068429a811102fe40cc1af87e111021ca4aba9573246f48dc66450039a0a0a4ca0382310cfa09ec13c86890c1e1aec12d80d322da12cc9bd9002a86f16642c4500381a618cc1e5928b0dc61bac26384d1099a566c801866b23320d3419f5199a01240541b1958d2c4e0d7c85c50c386c6430a869c2ff05fa301a861d58d2c4e42e4861837121b5430e6098c15182e59dc60d50b998e631ec63a967718ed405691383631a6a342468d8d411a5216a4b3b5009ae4a5becb58972b2c7a460a801d1cf1f520d1ca1b833e9f5336aca96835f2b4254241b18db7ac4e31f26d5c3511b5655d45b996ef17120db485c4dabadfa5c44a8d48b186be22c26afc35f131d26064c085af12e1341668282990d8e5c32682d6f10c1e1a14257809508ce1a24378822f0c66341432e865b0d62194432f864d0c9e) (q (ReplayFast.packedGroup 6 0x423aa0bc0bf2dad4ffe19f815d068d4f96162825a9ad335a42c75395831e06440be5365896210e29a9c34706a1051685f8144a5bb14244e3506b99ea0dac638432b8a6a14ac6b04145865641ac0a286f10c1e18d402890f322a646ee05780c308f943ce30793870d0a082c59a432ba0d6051419550e388f64e1a86dd3ff06da444a4d2d395134941ae307906aa15f061c2c544918bb61242849d5c9228541ae0a2863505263212823d04722860d8c96e5047a2861db41b1836d0b562da2617cc2718561514617500b8dee42bc8d641458cb605127f2c71b161e1bb2276d0e309d93f8e1b68bfc9e1b337c2d78cc894af295c537836b14f929665e0925117b5293e52c8a4f14a1263659a938690f321e4786898d208d2dee5bd835f18ed3d362a48c8a9e772edc78ac35f196537c608d81789bb304243764d89818202fc1c74d638b4a4dda612c71d2a892cd634286a304fd2c8e5858545160d0516378814526664e92587c3051849147e5878b350a862c8a28ac51f0a2a1bb26a0c35f15dd34fe1a88d05827205d2503c4cb286d051631681450de24e1c34286a322a609fc0168053140d21e643c8dd8828b18cc0a24c859a0a1a02612c307005d29661b7837114b126c6163825a91070184a0b480599560d7c5d747bb8d9a137a276cc8506e230920d9c3632c79051602980ad028a0f34378860f270e1a04a3493af08ce10349d283bb052250ac13d85a309da033c0698479095a45b4ad7937b100a047c2d191a3093a454469f87bb033e06cc0ab88831fc6424486d831520151eee0c7810502e506ce24e819f1362055c0d98d41212641ac79d8fe52182437413180e30f75350639c90d69a7f14d44c8817f1a8234fc6a28d2d14ee34dc6b18cfe9a7f589c8be838d1a7e59146994d419a820d745328cdb192233346608d63883216dc2bf8f4c9a830d746a0838d19aa59146644d4190ee21f4416880726fa32fc647913719a1201608f880490f309a41318f14900b14d42d191a310f205fc0cf81d3100a356c6a08d4b284e34d2402cd63100a20ec2f8487990f2356c6a08d4b26ce34d26b1c35d19c121e6402882f06c65bb45ed480590f220143948d891be244d470c44eda74a0284029808f2956358c26285a301ae56bc0c384ed21e6162a0edc18703b6067a503d333080905163788f31027b0514334813c93f7281c4fd85a913e946664f2853713e906160c2811b03b60672861c71d099e0c1c376413d828a199c09e5083a9fa2ecc29e8b8e827b1bc4999813ca013168c89e802f023e13ca709ce1306ba0d8c51a4e13ae0a28da6a4c3631a4d346668c8d489b9f32646cbc35f17391da60d281a303cb076c8e7413d828a1a8434e8d0504f609e430786f10d8e096c39a859f03ca04f414f86330a321da2602c5a72a111da688c8e130ed21a246028dcf2232384cb9497211eea0d7c2408c74980b30141ae9364980b1db48d691d510ea0da41b691411b2e48dc602476986a2402428c86890ed238441b18dcf9b9e35223b4c76d23aa169c3b48d9706da52926cbc76d23764664b468d970b56328a804ce131f53430c84196569c27402488c47698282574429584cd087104f604980a1014e0a4c8a8819b0332570c01080d7027a05f228ccd2706c653a2248d5411c2504f61a8813d02e9079637881450e6a167c682827904f61b1c350867d01261a24307856f09220a7c11886330a321da429a81e51c220d8c9a98fa8a6cb517c65d4e1197c62f642d58e1083cb15bc29a91d506d2358c9b281e4980b55bc1b68c070b5630129b2c17f27ca4d94a2994f528bf32ac1ea8c98a6cb4d941b1835d16ca2d8c1ea8b60a7cb4f94a29945f29eb0d74a52c35f2e51517e66f8cd50b565a6aa29d591177d4f969f29365ae520d7c63e8c7b26ca31da9f2d1ad10ee205c1b1835d16ca49445b44769a0121da26e8cd8907aa37429cacd091a360f5469441e583ca035c0ed813f03a107960f280f32727059c0ce51bf8e3a46fa804d6db2cb240241b196db07aa2e7a804c36317611da629a87691bf1380e8048cbc9bf333d41af8bf88ed31ca4a7a87692db514662f085170a22032c0ed81c90796067408d802e89231bc40a287350b3e15bc29a86a10d3a341413c80930d12183c05080a7052606640ca86352b860f349908491077a035c70185a70a3237e4a8d8fa89c0715bc09f81d123ce0e2a6fccdf90e5236247018dd11b4259dc7094df990ee21fc40b883f1bf249442f58dc09bf317ac6fc52dd86da2daa91bc141067947c6375833ea3cf4e542b751bb991e16dc6464c0386da0dbc6014c49aca23122693d1bb1a0e349c2a18d48a377592c2a3854519fd430e6c48dd10a86384a841c5470a8a360a793c81723e24944b6c4d19a6a634624d2cd5b1aaa34a46a0876923751efe2a38c8c828b341433e827b04f2183c37881450c6a355c3df865d0cd61aec12d80c301a60bdc9bd829f014e479c33591510de245b493680d30de226946d5872d0e1e1cac0a48178934b0c441a689a49bb3420c4c68f26934b419486b908d21763cd415380e3264d220eb13972e8f7f341433e89a50b32430c37889a51a0a09e413d8dd90cfa05143078d570c6a024c3df88830cbe193491b84c528bd48de02b86f1080a36ae184888a934b376468282790cfa05143078d570c6a1bc44d291e70cbe) (ReplayFast.packedGroup 6 0x59de32b89b0a06702b48194a01839e280295fc0dd257d51fe2cc947ea75716549d555418e220d34aa0475f80be1d7a003c05f000d21c631e8871050959c60d58db68f731ee43ba8073000609324e3c089138d597e02591aaa4db0ba417180d68b27164c9365651908a18aa35cc7130d721d32b07d151052d55062b58730aa6f015c20255278b9617ea7abc5611ead4dc63549370aa2b4dec3a6874f07520e9ca7ec2bd28194dee1c1838101ad4d460fb83aaa4db17042fd512f8282156c0bc50db8b5646a285cc28f0755422e0509526a0d71a0485a86589ee32cd417a4f2f811e025424c4f278a5e4d942964c25961e30926fbc13906853466051849698bf039c0574c4982da0692195c599065530be0639514931b07a40ce817d02e6155c9ef493783de4d42248c4bb09c50e6e0e7838e865750dc2c7934b0392035a0d9cc2f1891051626284c9239d04f6a2f865b1ac61bc439a898d028a24dc2cc813d0d91051649b8145073626320a2d19d0c664ddc49b859f0b3226340a2829d28560cac140862d26865944206926d077611f406984ad225e4dec62f856f1ac2124468c90db2c1e06cc6fb4c5f9e4e48dc7978c5f1ab741ac6ad4f2fa0be3dc479789a511093c9e0b781550a5532160e0819c934b422c1328f2e8657358c195488186be2e4a195c32b26ed0e6e14794a48657167c1959537073624dc2cc898d0c1e32121cdc599131a24dc1cd96508fe7184ca7e439b931a051414e942b233a0cac2cf8599126e0eec23e840501a644bc9bd92370a325924392887703a60f3414f82cd07363c9c4d2439bac921c9444087f321720e6c1b1904786ba0dbc5a24f4f899a0f2a195c59f2cae24dc2cc859f131a0cac8ce8f4f2a82411c85c4c85990a04f4b2f50478c22167c2cc90470d123214b2fd4070d91550649b898d065646743179540acaf592ca745541aa824672b13c091239e032c01755418b323214b2894072a8142e6b94835f18fa31ec2d590b8aa371c74b3d432b8b3e16641958f4f9f52546caab432b926e16644c696572c4e24dc2cf8599131a05142029651081a11f406984ad071a44bc43f81d302de055441f835d065614ac1b18b6b036617b26f6cf4f1bd959665db925117a1589e49b859f0b3226340a28d27134a46b443b887f102e20fcb1396578776594609e9386ac4f0f34202813d270e103423e80d3095a44bc0e9816f02aa14acb138d212dba137ab13d6270bd95936b38954aac970d7c7a656178d462cd4364561386ba2afaaf3c123273d56fe51e8a3907aa28eaad3c35f1959568634e8680aa8b1c64aa2557faafe09faacec63500ae49b2aa4c0952a9149b693695c2ab370dbc1b68ad8ab1b2c3c984558b86be31e2ac4c0bb018e0bc2ac3c36b16b951fe0c49718a613132ca3f4f25a59216326cac0d51b29335e8f39308966b0adc15e8680931b26349bb4abb856e09fa4c6c5a50b46166449b8f2519ae263455d8b34aaeb0da48a153fb85a209c28fac0d123e93c96aba8f24a37736249fd512f802e048486c4f258c1e18d436393870d020eec15b847d1b2b030c17849378de24ebc37893330de21cd40f3893699af43cc55d898d8d4254cc9c34937a376051466b82eb053608bc1d582c106d2252411894570b4a166410e86f1069248c41c9819d019606140e781cb022205a401783090cb618cc9b58689131a3ea4a74832b22860f1462486f505fa24da4c6c6892232561c792898d1b2a44baac3d64922861c8ca8d8876aaeb501cab9c60f0d8e1a02ab6c1c7239d335e2d28599237655b4090926f19ad55b62cc85a5237605140ce9361239e071c1d5940719ad4d860149360a3771bc48dd8734aa930eec0175541aa6611f27a6cf4d1922151c6594f4d8a8a3d32936c3bb0c692cd659a93869a830d9c6a0522986c248a28ddc14514b216642d291bb24da2cd63078b3529fb006401695c2a4db051452c85990b4a46ec9c351df97b20d7c66a51bbab8a183c66b95c308fa006406a827e9c232a641218dba9ba309949344db781ee04c266bc60f0d021a143508abbab8a11f252cc2eb053d26366e88da0900b03840ea4145a8be051404786f1100a196c9bb85990b3e16940cc919d079a014c9d2840522e600b4010861107720ef44c680a105d60a641d582c1270e0da434486a120924fd498f837d06560c2437686f51b6e2aec40b8cd706be29626dbd1430e7a3844446881706be36dc65d519d8c1e18d270cc349072531c61b08acc900b1bc49d786f124da196c938814522a2477c9bb85990b4a06648dd82eb075653f41b4894906920e4c0e781cb02ea4dac29a856f0d124bfc233840d0a661bd4402951b15771f9443b872319ea2fe455d8e1918e20bfc8ce551b902e335c1af8a5917822e7c1ea8bb099af32f466b8c9b10f632b2402d1d51c2220141af8cbb1932335425d965e9e4b3c945f154fd85924daa8ddc0510466184c8dd51df828a1bc437391550e6a16640cc91bb129245448ef54f5878e11f28ddd27100a208cc01691bb0d09477e028808f069253d405782eb045e0eaca7e81750ade133426791df005d53f603381cb021255e40a454f5818202fc07583930755405680a83632a3952963078c84a8bf168c9bb4d818b46585a617cd810a9230ba62fcd192c260dbc63285ab18bd2e7668383631739509e79b90bd04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0328013003e11941fa8a0d118208e411290770a023f3a066c001120616b44f9405b8fde216c06780cb0bc60004504805b13e60d142d98203138219b445080cd019602f4034806700ca4e9c1a682f7072216c484b45ada74e16b202dca0900d601a4033806500b616bc38083451dfa449c8558ffd1f16229c01a850701ee05d40e9889f13c24e7c4fc85ed107220dc4169141040244ec92b9233076a4bac92e489f8a0e1c042d785ed107220dc40b9141040245d491983b125d64cfa3f7c20310b6000450480cd017a01ac033806513ea27340ba81d30fde285c1a293a70cda227c4dc82f7118a28549cf82d723323f6c28490ce8fdf080c4e689f5141201ac032853f127621dc43f8817107e17b444f939f0fde279242dc85b1133143c497485b8222033c06585e3141201a40338013003e048c28185af1dfa0d1450190ab1ffa43ec0b08203208a038444c83790562216c99390d520fe08cc140829510d63e1244cc5af11124ef44f045038a06240a000c0010c7718ec4aa88e88c770d8c31d47efacf645d231dc35d11c116c64d4836f128916b61b189a88aa7129c0fd88708607119c33f4001860600042a986e3083714d43d283b78b464dba1bcc06900ce42ac18a8ffc86070c0c50485530dea45fa181c3031412154c000837908360edc3898d5f0dea1c5c29f872710ee14240dc85b10b5a234c36c89bc8b5b0d7c2d646398b46048cb0145b1902e14fc9e285b106be24ca2d8c203072a01ac03485b11162090c49e909e8b630444033806503ce05ca1dbc7170e261bd44f7894505fa18e4393887710fa21d440b884f0fc616c44ea8203128a27bc0dc85a7299e0c641b487510d12191432084a50da20edc270841f22e236da2d8c203138216c4b1546398406270403580650a6a1e9423285b1840627041e683f510b227b22d6c9710b5225e2281c35f12e1106e18180010836140c4fa441b941216bc287830286f30c0c5048379083616bc287c35f1341106e000855306060de420d89450e3627bc4fa834900d2019c7ef8fd08a070d7c4c0441b93ea0bf420d89b706e2260220dc89f0a6a579c3d243798606154c00086f50e261c5c1bc894505fa533c963831c86f31c5c3898737060628242a986f50a7e16c42d68503129a0bf449d89b710ea1f8c18e841b072a0ac441082030a1e1d8c1db84210ffa1fbc1af83788a0728242a9853f06061bd420d872710ea1f8c410850f0a060bf418e863b2be1140e37a853f0e4e21d4410850f0a0618e437a97008c7301a40338fd28a071c5c17f89328837140ca6f43038002240c5048303131e154c2d3853f0dea1c9c43e8875109e1f8c20d89c90e2e2364389891b0dea0c7418b86d306d21d44344864088371bd4389891b0e2e23642d38509138a14fc39388750fc621f4427841b06d22384285c3010631106e3a886890c890c0e4c7855314120004481853f0dea01ac03489c90606427ca80893b0aca21d447e8821062712e42854303941200042a9898f13921c5c46c87131236240c29f86f500d2019439388750fc6208420d850d06063c843a187471e463c5c31c83130ec5106e36a850706390c0e37a855314120004481853f131e1c4c48d871711b23c1c477872710ea208420d889900b6143409588b5060623f245ac0011206154c504853f131e1c4c48d89c9019e032c0348565215617749d583cd11690c0e29f887710ea21fc40b883f22ea17b401c80e100ea1dbc3aa83030c161d8a4e4c71711b21c4c48d89c5848622a24c7c55314120004481853f019e032c2f1892f0b5e263c034806b2142019c7f9888921da0c541a488d8931f28240008903125e16bc06780cb0bc6154c29f898f00d2429a4c7c6f51366246c38d88d9131e12e428388fd00ce3ff42b29500936718f43b6498f91120c544aed4671275154e0008a090aa6249c48183450e1616bc497493d80d601940348f1b02d205bc7cc9025022a234607081d5244a01d22a9c99900021cac2a9489f941227ec2d785ab13cd153e101854e8aa71c440658065069e079c4d9454f938216bc4e64375942e16bc4f940018e1e00047ea89268003000438a871912ba357c00087190e2a257437183750b46154c278437584061c542a7871d127a282438c870f131e234410189cd113e0e5406780cd00d2019402d8281138a1aec4e4868b2286588ca8490a91eaa0ddc1ba826701c616cc8f149c58042004c09e8406931f0f3410183fb10b227122a7c715019e032c2a787f10bc24eac1e683f510b226261af898892bb033c065891b0aa61fc42f093ab079a540445ac3f510b22452000c7150e3a1c3c504895d0fe2169c00088d9124e24bc47e854511120dc447040018e2a25743f885a70e321c745048fd50002284c4a689dd0a8a22241b8898e8003080c0f3871d09f60e5437a806b00ce01940ba811111a61514393800110ee205c27283cd08ca22d27eac70f13310006034806700ca3f5478f902901c206ac0ea87a70ee6484c03a8001026125764ae855b2a012576101835f0ab62572a0cc4cb2831535e2a794d6a833173c2995179a8321b02700d56f1c0245e2abad3c30c853f7e035806900ce3f7c19e863d2ae95a3634f9386a73346b49cc8876aa9f180c446888f1122211442087672a9d531ea638634acf70f342324a0389f61e944f085371405) (q (ReplayFast.packedGroup 6 0x8f629a8111023205d40be823d06363694379835f1801369637981412e490c6e3798bb302822d3211ec535022204640be81751b4a019c09486d90dde1bcc36e831106a2052c11e8bb3177e04fc29486fd0b4e1c9443a91410fc60c6caff8bc123720dc45b255ff87561bcc3788bb9147a1b642eb874d24da5c64aff431b8de61bbc5df86fd06d20c6c1808b64847b08f437786f32b2157fe37884b524da384611a8e90847b0bf429a8111023205d46d281290dfa1c9443a87e3063a0c6c1b4823c9b7736ec37886f32e3e288a6ddc6f10de657fa11ec31102fa05d439986d90dba0d9c11e85292e5508f6377817d06220d441d5823d02ea052c03381cd1b7636fc379936d1446090c58f4dbf8de21bbc3384dbb8db61b6432c84b5057a4a826d2d7210a6a044408c817500ce04a40be86f10dde1bcc20797291b4a04fc0a083510296209c6df8db9176e310437e82fd1b7610d4963831b06d20eac93696529b7736ec70886030c860c74b96c76b10ad369637988271b495ca629a8111023205d40be87330a4e5ca4b95d3df2d455ca63798bb32e4b0d24b7551eb86be32ba4e9c0e100e9046608c84dd13a6118476b49d382221ccc8a881a4823339f44e990a11cc6010407b96710f2647ac08c49d39cfa3a4497586f1009608e410581f9046a5c8c4e952eb8de2012c11c820b046a45448ad829a93a711844e990a182b23b1a4e9c5350db21bcc36e852f13a6275c76b8edf1cc6010c1d880f725d64282b91c45b254e454414d57218a6a5bd2b8fc22516395c661118ac6ae2f1bc43798db9153208945db571586aa15dab89c6f7127a55628f4d1e90c455c462248ed6ae1f07ec126c2a504995c3694f8078904f5c3473e47ab904e1eaab86c5e91dd15c1e246840aae0b114c7155701836e36dab7ecbc52dbb0d8c69645c7804e5b720f1c73303c6171c2fc56fb8bae4cbab7cc7a513e5487637886f3243906fe36c86dd038606fc29656f58e6617fab79c9b31c155bbe36c86dd027e14b40e18174addb1b6436e806700d614bab6ec7330de21bcc00a8095092e102a950c73325415b6e30186f925755b6639981f30bfd3b8e28084ff1dc55b5e38d8346ad6b56c42188678ad63185434056a78e0e5a9ab4dc6150d5a1a02b4ac0a1053d59ee0e785dcacc3119c9aa56238de64ccab01c2bf0cb157c60dd802eabcf5cc488c55a1a7364de2ab0c6ed0cb254ce8e39532a5cf00649735533858a0cc412c5501805a0962a7ec6ad25f50fee2d083fb09e13096612802ea9bf12d4a7e54db8d5a5732a67d6ab0c55520638a85d90e9d519e1b886fd0a1626bc1c6539d87aa4e729dec4b5095a4d529ccc4cb29e9142e121850a9b2316942cf85991b214dbe83a84a720f94a4610481b4a4bb1c740a0852ea4af1bcc4de51fd8b5627fa8f9c6fb0b5245fa62fc04718bd47c65788abf044a28728c8d175097246428ccc6152b41449e3da87b70f5a1f5494850fb8b4613da86ac68b0dfe460a859c69d26a942ae399819e9aab1b8c8f84c219aaa32041b88c20a153082419b93f28eaf129c3ab50a18a0259c284fc0db00ed425e2d5914110565ad439d507fa6f61d3a438c4a70762110c4385077956e292c1148a2ea0b708841118bea95bf416c5aa822115bd416e112822315793e2e01b8f8aa08b00dc03a5029804e101a812c0fb02613ff68b581b49fe71ac413e86809fbf085c13f4fd5895a52a27e8c1ab11a13f3e10b91869f331c8433c4f8b84d201ca7c2c3b5093e1082791c03300e93c8608481489dfb005c77e4f1b86be2bd2783c337065a0e92122c2ab04893bf601584069b5700b40158daa83b306ac0ec812e9abf58d488642bf84220afc12c4a1781de0ae417b4a1589560f0421f48658d16541c16b886494270af494685de941b12a42f549fb80be018418e4245a90209124fcc31d13aa017c97549f588ea3efa348c6910b661cea4f7c2c704bd27b616686c493cb07d42e285fc93c305040bd49dd81c6536c03b49db8a7e55824eac319063a06dc09849cd8b324b924e5c7150e96173c4e4c4ad08f92716345944893830f5c4dcc6bf12ea188a4d9ccd906e23182350d5330d4219fa4d4c1e106fa0e924d0c47b0b11263e267852e9303079c1d24979871a255643e87672c41253629d9398927b211440b862b061a138a497c703216646a248dc1c123f923be8e3825c865f084c21f9695005a0cbc12e48e9837213fc6db48e1894a52ea462c49f076a107a460c0f90352060a10cc27f043219fa45ac5e9035e53723c6c0350f19229e0d881309143530c9ac8866913f183c340485b869253023f7c69f0d0116c62ca89da8b5b159c8af454f83a60e84b3085ec8a1f090c3224391902e200a1bcc1ad11a10806071807680b7282402d82010a060e44497853506f224ea283c0e110ce00d482d439180b608042818535141224ec28783798b5e14d48be434586920d0a100c201068a0dd64cc89268403016c50483750ada153a02dc06700ca216c0bc885b019e032c2f18a0900d601a403387ef00b61bdc2d691ad10ea45041c885af2466449c8558ffd1f160de41588507136603dc0db812f040247ca1c8c85b1206019c03283908b5b016c504885b00ce019429f8903072305d4066c36303ce26a202dca090fde033c06585e300b603342d783451396249c29b89e100d6) (ReplayFast.packedGroup 6 0x3a32150c6ef0de60a8470485370a7e2efa704c2a10dde594cb8b42a18de21bbc15097170a7638241128ab285431bc437786f30a6e14fc1504e678232394a2a9c6d90dba14bc3788e871d863b347648e5b1d8a3a641d885010c7a154c5e482251bc5398628084fd1ccd39467308ee11ca23b8c08c56dd8dde0d4471356538a762f8ab0ad42b28520a7290ec0532439581e3c48007001a107ab01d275057e466239dc4df22821b3439d55ff86da0dbc6034edb8bc23b6c06b4fe386de3f8aa85cc4b197a0dac69454c99996315c1b58d34a94728dcafd8a78a87f340c1b18b98a6a74eec92852f1869a0cf294cc0ef252f01340414fd5891615f47ea5295803200b420448ed86ba0d7c4765221898658228dcc59f03d24aa28b1c0c70176023c04982f705353c9625c853b09c13b6e06480c5012a02447924ecf855a1d7a4d5c36313553ade98586829d57025404986849d3b53241874e79805a00ac1844da58c1a580a6a4c1e702464eca699c093012a4bfa4f9c4012a15250e2e792d2914750ac451868089b31bc426c48a78e664aaa437d25f10a906fe0df8bbe8a3311c433f442d8a5a12c4297441b8de21bbc33c43798126023c14d88ca8637515c465423dad2e2ea20dfc3df175d052e0128093002a023ca1f88ca8233052c08c8ec6829708f429a86ef0dba5bb420d89f28233250c0a581190a6a044436c86dd06f20c6c0df852f085a21ba18dc11906f20e8c11e86f306365bac11e831b02320de41d186ef237208f408c837907465bf218dc6ef0de60c6a1bcc23d0dde1bcc28c837906370c6c5d945199286052c29a86d90dba1464453892f885a14ba453c11903ce046445386ef1a6608f42a296fc914f1bcc0f396ea8a330de408c816b128614640a586f31c5e00d470880750ede1e444538453125e47aa453c519006a384403a876f0f221fdc28c814b047a046476f8e63118a03dc3bf88a71dca3ba4737858522c524be08c86ef09ba044c72f81332e020c444978ece86f304640b58e2f0dde1bc44a1853502961b7436c852f086219c435e86c90a3200d470880750ede1e446a4831106f2398a6a4c1190dde0d444f78395073e36946a44e1181c63af26d2c76f0f225c047314d499d6a3a6c071826724420a9493f82e0928708f408c86f30dde53a40f38d4890df1ccc078933510dd24be1cf835090df1b6436f86ef28220e8c94a93528a3304640f384410dde08f4379851886f303dc09942a19b8e089454f423d83d204620a5c11902aa3b1a08cc5350e6617fc150823d0a6a044408c81750dde052c0a0831ba9e22f120a5c535022204640ba814b0dde05f41a8823d05420c6c6d286f329d2137403387330de221bcb828379034a42ac9d980a714862f140e28269085a10a4936840b1d6d21be29a8111023205d40a586ef02fa0d4411e82a10636369410e80670db21b744378545178a04fc2948943125e2f849b6904926d524be37886ef0d7a19c49de926d125e0eaa437c5350dde0a8437994e9023204440ba814b02fa08f418d8da50882019c5e68a4b1c5e04ec09f82690dde0d4473e8ebd10de4a647374da58de21bbc6d2854517d6292c1118ad49b4b1bc4544ca4317ba088c566431b854208f40888535023205d43788a8906363842544c5350e661bbc0a094f10bfe2f1218dc5350e6617fc18d432980b24bc4204431b8a6a044408c817502fa08f418d83289287169c3778be30b9a173c9368be52a7e0eaa194c4dd02961bbc1a881110e661bc437981a521564ecc05080a727be0ca401a8e2b1c424bc4205431b8dde0a8437994e9022214d408c817d06a20e5411e84dd02ea1cccb828035063606921bcc6ef104e149ca78431b8de21bcc85593b3014e4f7c293842908160de2150c23d09ba14d4088811902ea05f439986f10dde1bcc08a8da506a2052c18d8395034a42ac9ef96f505422a249d980a1014e0ca429383790772102a1bcc6f11d163b6c73c8e2b052a08e40d78eb7041249a41338e9c8653019c29a86f10db21b7429483291d1639e47158ed524e20a5411c80e11d560eac75b8209088e0a8c9868e9d12863b72194c3950de21bcc2058403005a110411c8379073a0ca414c4a898de23842150c53502ea42ac9ef81c5020a1ccc0d2814b0dde05f41a880670de21b6c36c86dd05420eac94c8a890a52528c8c692a1252e0af4ad88670a94717348e74a898a4e2a2294cc7330db21b7493691cf0b9a16242558528854308749ef81c505fa1bbc1a880670a6a1b6436e839d054214a45448299125e0c7c9184a898de2209c3ab492fa1164fd414c4757ac2a581c59842a1873a0da410e93df038a04140a5806702521b6c36f86ef0de6169c29394a306520a641c9929901820a84164821b0eae014c544802f07c624bc7d447579cf23a7476e8e2b1daa038422382650ead51b62de956c9b4b044429a811902fa0d240ba8141047a1bbc6d291b98a8a34ce1b18d329b4b044429a811902fa0d240ba81411b491e5e3cb8aa49b4b1ccc29a85ff2db93196244946d0c550c6e11e8535022204640ba817d0e660c6cb9544d9852a08d21bcce211ce60de4744431b8dde0c6c2a2835f181d0c6e088853502fa1bbc1a8817502760c6c39985ff09b1250e133875689b3136426e86f10dde3184632971318cd0c6e39989432156528c413835f180d))) (q (ReplayFast.packedGroup 6 0x4144153905281630a8c1569058808302c402081531c3e11640b0816f02aa386c7188e1d0232140427f8e2d1c6601ac08244598162389c0a9c0410dde0bac3c383511cea054c0b68d3e82a70bac377878706a2010473a81531cb6116472580650232140427f8ec51d9604160e181048f0f116403280410db21b7c3c3816b02e205647218e7f1cae1e6408c850109fe0d1c73d8e81039e04123c3c0411cea1e1c0b68ec88f0f116472580411cea019408c8153008239d436c86df1cb60d0428084ff03823b14765810589620412108ce931cb23a341088e4488b301040b2815f1ce9010617586ef00820c44023c3511d8d01060588e2f1142059c023891b114205c43c38a69057e491472d8e871c960a7475481f900be03dc433804122a2022c3c9845908be1d6476283b11d8529a602388a102e21e1c03481d30db21b7c17682e506824cf400c825b0caa118c53481cf277a0412534c7330dde1bcc36e85fb23cd246e02586568f0f2284058815b0f0d228676380b11c5e0594729804703a63b9c3ccc16505d61bbc1a8832d023213ec39986ef0de617fc6b0807f0cae116c704435989660d6232bc6f125650d66b3b8657005a10fa023c04706b11e1e0ae8e26808f011c0a681591c96074c02382eb029a056cb7a815905ca3b240e987331cce3a1c92381a48eff06ac280813486b302c47174047816238bc0238ec702ca0d622a9c01b08710d661408e3b1ca64d6c731404786b21b1c14a829101621b6436f82eb06865b748a8878708c64d0c02384410aa50d6614886c7052a02c4717934306b2011e023972286b3074c39986f10db61b6437786590cea4aa407e8e2f08c63a6207ec16502d21192058c6ef05d61dfc07e82911d8e0d441888359064e02c407086c71d464c9c15582b31d6102c60588e7c86b302c473e8ec70f3205747318ec70f3205a472981ab01c21dfc45086df0db20bac3778ec706a21e640ae8347062200dc37880f710ce45bc3ba8075088219d436386551da23bac76f84a706b1228607e82911d591e6607e82911d5a03f403686ef05d63b1c058877f05220d443cc891b02ea0644188828103fa29a473b8e57114239a2534c0fd0dde0bac76380b10efe0a441a8879912363b443bf81fd01fa01b437782eb1d8e02c40ba819106a20c441408a691cca39c4450c8a1240d29a673181ad01fa01b437782eb1d8e02c40ba819106a20c443bf873314d253743d39213026a38fe2ff82a094d306b43bf81fd05d61bbc763835106220a042f382a1026a1e4c3e582751cdd246e188814f065a390c7248e4d1c8e038415693268f3302c417586ef1d8e0d4418880fd05221dfc0368733022205d419687990bfe399a3ccce7f1d5e3a9407082ab264d02c60f480b086b3022c767423b8b924cba058cec70dde0bac0aa816f02c20d4418880fd05221dfc0588e551c9238fc150818f1c82481c0c0879906b208ec726832723ca391a450c7930f9609d2058cec70dde0bac0aa816f06a20c4407e82910efe399c7578e6503fa03dc058812f0f261f2c1488eaf0db60b94140818f1ce209d476987ef123503f607e8a688423140408c40fd8efe087414e80fd0e661bc437786f308821b1c33a86371c763bac8228ea300d2195410882bf1dbe0c4422284471dae3b9c201847f092e552402b8e531d8e0cb40b78e63114239f2822c0db04ca4a048f694b89dc30164205435781b60d5a3bfc77f1d220a3c37886ef088238d68cc86748eff1dfc534ce3b050221aa216c0530de21bcc216477f852a3a42216c3bb2e0d06f6523835f14d104ce37886f300324ad2082c6f105da4a6c94e808f287103f6378924b1d22041476381611dc21dfc37986f1085a005c01584090e66041437782eb1d8e05a40b085ff08820d4418880fd1dc203d40de904505421dbc3c88132885b3b8417586ef1d8e0d44188810502c203fc07e877f037a10b47368e5f240e45bc3ba971120891dfe0708e7c885b0bac3778ec706a20c44082816902c203f477080f50e6606f422490450ede1e442ff82a1026704cc73141bd9d8e041409bc1691dcd04161728029020a1b7c36e8137021e071c36c82eb0dde3b8403681bd02e60d441a3825b039210b439986f30bf619548f382e50052041436f86dd026e043c0e386d905d61bbc770806d037a05cc1a883470cc6096a082c42d0efe055c08290aa8eff1bc49258e911dc200dc07a842d05ca0074011929b1c6a00ac00b80291cc653b43b787912ca6115c76f877f1dd212b43318ee504b602341da941d1d45594e24e805d0de21bbc37984091dae1b1c33a8eeb0c6e22cc76f84ab096219547728ee91d4606e415984a0a9db3b8401580170de21bbc37990452502110475184090cea1954a06ced71dc7111476f4e3581c239f40b78ec6885b10b477340b1862202cc05881b7264e3b4c1938ea49a7f1bbca76442d9dc201b400e80230db21b7429a8d3f2dde04ec216929a9a7f3b8417282eb0a6a00740118733050234fc2ff85f7281a12c476381551ca6046476f85011cc534fe03686ef0de635842208d3f0de2492c36f86dd1c6a043c0aa8e871cce392a71ac18f10d638d471b8e678542046269fc5350de2492c3778e67054234fc7434ee1802e0bb47178083254e118c76386f124961ccc0b2816b02b24aa474ccee71c13399c1508e590a02) (q (ReplayFast.packedGroup 6 0xe7493690b5237d4bdea5586f10dde1bcc1a2838f209250e40d282c90e92068425a840328da363445c930b25ee48c2a36c749039e0b2425a94170b0a4c2c1c992f786920eb4a03935e9b1b03fca364d5d9aba359c1eb8d8c94d70d7c535527d86be299a64bd70b17e9226664b835f17350d1616481cf0e920da425a947d068a178c1c9871d299a14d4344889923aa0dd21a2d049287206941a292f70d8e49f21a2c2c9039e1d24a1c806900ce1934a5586df068a0e4aa55d0490e69525625c86fb238951f682492e4a8730b243a4839a83af06ac0eb50498b32167c824438f8e92073c164930d01220e3c0d094470b3248ba934c1ab24d1503e9bd948126e1502e32889eea7ef1c4c2e48a8f8d6e1d2a540c3a9074e537c3a64a7f94fe2a0454753e7878a10da9aecb9726832e34541c3df171d2a065408a7f07aa2a0a980c057260129fe53f8a80a6630d2492053078d3e4bea96bd2d70e9d4b762988464a563072c9fb4d0986d60dc4684524d84d24d02912c449116a48944e9478d81f21e32027c1a1009e067a923c05500a2068a913d35d1189483602e8267054a48323cac1ff0f2a09d2081c1032af1408e285972d2d4d40661e2843aa02f156c9584c1998063062805c685053a12bca554ff38b861e1a782c02d04fe0b0c45b4f038a7e4cc2780c61d23c938ce7198f011e0a09948114f0184d2098c7814e33a0323c041339016846f00a400b82369b5f176c0e791ca985721143ed947d0c492b762d092e493732f4c5208acb24f62f524dbc69f0e992536392924d04d921b635193068fdb0f7c311479d899a10cc29745b980aa012c0bc45b18d9a1382282c095095a502a242c1c92d3d0d0637186eb06810d6e4d88680855f0bac1d342738c0626e20c1c0691c6504ae38c812b025b503c660412b825a04ac2d18add244e1b8c1db81230a6a060c13985a728fe16243c386e3025618e4a4383bb024626142d18a09248e11e4157840700a658045b5836715de069414f829d056e464a157cca308ce489c371812b076e14d48d6887d0ece201c43b880b0e1a18e4a4383cd1922261450487130dc204f42008cdd2a923fcc3628451090a035c8c982cd00da025c0794273a44e2b7409585a3025a048c37183b70a6a060c8d68875228221dc4058639290e0f34370876d292a1a2463e81e7034a025c0299247194609cc9c38467090909ce203820588f619fa0c1d1ad10ea450443b882d199a13042db949518fa079cb59819e825b04ac56e92270dc60dc409683b70a6a22242db835f17a104b656e922706e204ac371812d03062222096c12b0dc6060c09585a70b6205fc37192270b722b74096837106021bd431b91ad136e475443b85050fda21b41b0835b040a0abc35e86390e1a19e2096c37106021b8c0c191ad23aa222443b86890b4e1fb42d8817f0259060e29a83b6825b0d6c139889e8257489c1c68877102e04b40958add03060dc4a7785b70f3a0d7c5ee479d8db2197c39a85991b2236bcb348d748307489c1c68877102e04b40958cb319b2197c648966925ba328a096c71928723302095c6f52ab22b7491386f50fda205c6158f3b27ce0c041b894dd0a7612e48d6900b111247544368875025a04ac2db86070fc60c64159835f1e4a25341f081170f161f243ce827703060d6aa6ed3e728731c64a07c35f17894f9e38c8c2b1e76330440b93e715de14ec40b92b5105a489c25c8ccd194616dc9288575079a119c81953e78e32330495a924719454cf61b894ee98570d9c9404add8e3630ac56e52b58a7656e2615c71b18563184913838d10ee20b440b8719189e588c620853b2b724ad461b5327879a4a2a95ac71b1882491c95a966b18b14ad638d8719189e310425c9247256a40ca873d6b105321a248734c2bac46197c38d8c2b0e32489c1c68877102e313c36c8c412cd2454c61b52dd8b4a4f4a56ecadd06ce2d4a95acc5908ce56b2923c7190e261b8c4fa9383030e491a940c36116d5491e9de85e2a44f1c4c5f28713244d481e0e785e2a3cb11d434251db8592503a642c1c7190945c635d84af0d0911c62389354a15f0d443978174a0b30a3c179505781820962719c2091c65414e1a6915e9a3b14fc2a28d1ca0a30ee421b504584124faa141c2a3050539a615b8e689f170adc82b4ecf857e476c14e4ecba38e096a141c28305b9154e04193e10aa53ac6253844307623a6270ec3b91c3912860d784a09d5f129496e47bd84ce0802002c7bd240620043b78421000a01e2754ca0f2ac13a66003841e9d03038c7c54e7b8caa096a212c79b10021092738d171026939be28484249cd30a3c17a4e57896610fa724c1cb0291391e10493e89c87116c32a93e10871390603280ef01ad38ce44593e68f9f002c1254699abc6020a157c2af04ee1f3c34c4e1f86be493a70ec45312a5386e05081a49c134dc43644d5ba23211147a84cef88b20d841b28b5e98df572caef88a098433084677836b18dd34fe6358d5106d633a2582cae5183e0dc463f4ae586de0db46044ae398420dbc1b68c0a95b72b8c56d8ae506e22c12571d59b15c60dac57c4b438a4214948e344ed89da356a534d13f18d5246e60e837118f92286301864290cf2d0c59b854516491e661af8ae88f0f1664857445986c60d9c1af8ae482a7169424941059f6a12047ac40b18162) (ReplayFast.packedGroup 6 0x43047b74f698096481404180bb04120194060942320ae192c38d86572ac244f41988c252f46030c8a882390c6619742b7916129ea19fa7adc2a9056a3da481590c926b6059c7cf4e99a40a0a04059915b1d320ad41548fdd1eb642a40ad90c89eb7012c90280830182508c03280bb0412415c325871b22b65dc48a886571fb63f5c7e28f5b02ce0cc4ab082391f0e309489e865d007615bc2f393449fbb3a6415482b50096481404180c12846082482b864b0e36456cbb886570a6a3f747eb9267066205dc860c3c70cfd3f7615482b5240a456c85490c69d3348148ad8e991fba05648604e99854e3fec854815921b939c62fe8d609cdf06e42848e711cdd0026b0380091d3157c60d581b720690f1e04a86ed078e57c2bd2c6ed0b03160425694f4aa3720044704423a24a108c88e549986be2eca889c71d0a5e52643758c2498af1bec62b44f7a27a13da817c37119053e961d8921e984b546c6124f6f9ede40bc9ad8fa49d5f02247575109a212142427f9106a21344242809112a43f018c253921ea40b082490289b12856012c44f8238a40b012c90257a38dda134626984d1005d481610492049f434d6c7d0579f8e9a1792097d79f025d5e8629d854515491096253842502695e7e2808424af3b0a04825579b809608e2a27c60f2ec256b2966c4e922c91136301881b1092201c4278627089a09943214e07869a1c44a2745b1902e16c26f7c051047137366d48e0f1bde14dc6e647d59c0e37942d78e168f9f0c5496682a70f9e1f52bccc1ff055609da84fc61d04f61a02721c077213e00d47ac47f18a6a1fc43d2455388b6390c32a802d0aa6030412d54af812652babcbc3a7075a07c48ed57958c060894313579397ca16dc5e24ddb9bb6382abb1c5ab0b5235ca7d8d7631f615e462a385451615415e82b8082abe3019402495f0af1f046c0ce578d899614b2bc5c4a711655e263a694df0e9d5e16bc2819caf0f06740d285992ad95e16a5e818aaf07022c15187849fcf13f427f8fe6af0314e48bb839108955dfe30191b6843709ec10d577d88ea4d521fdc3fb0dce4e2abbdc3f10ced5de60ba808301de4342bbbc71507725d5c21c57759fc6326abb9c54523415dc607692aeaedf529c4d894eaa0530054814576da0ce42f4131908eaed70f3410e8634aed30fc48ce576786a205dabb2c4af08f95d8e9b29498aec31ac49aa528980b218cc944575f81ee0762979c0db25e55d762208076ab0f561c5ba4c6f8df231ba04ec0dd01390a5e17b82969a7f34fc5b6575b993a15146514d3f86ba2e0a582cb051a7d5d6634f8942aeaf175c18f4107820e3922baac37124655d4e1b891a8aea32f1c1af8cc2ae9f0d7c6554c578dfa1bdc62b574d99920d7c5e641258b5657f208ec11d024a00baaeac5392ba9405e38c9016a44b00e49124e6f894a39baaf0c7012bc148863799220900b06ac402554781a2551aba4c6db2e914ac619b92b08d3303bc34c4cef850233ba791c0db1e455bee1758298a13f00cc84f56d98ad25b62470c4fd11c15a261a489a89bdb1c846f6565f8e2a5bea2e3c08f0b8d062e0e2818aab5f0194b2f489780be225aaa3c3812d11543e2209546a963168cad74ded8dee37b26bdc59d2551076e2cc81da9aeb1844a58409f813e543a6b6cd6d1af616bc6ba574ba2d2125aa4dc67f0d0a12cca4d44858b0a12128d5c055235540960d89024a67f16742ff47cfa4261edc3e7933ea2cf014c1dd848d080d1f4606f87d0a22b1b8c8b34d5ba22a356c22384431e8d4456890911508923d22ba4c6e10dd24062ba3c46125155bbe162825ead77180c29d96eeab430f7c2a295a082a715d42338152a2f70e648bd553baa761ca289bd6bb226d5d1630196b92ace1fb2a44c5af29115d0e3f38318ae831c2420c86030486190a8d2c5a323495cfe1669178ae7b07ac1d6555f86e2557ab9dc7070a155ce635292faae6f0d3c4a457358ba64cbab99c5ab29115cc61758d8d14b15cbe345945caddf5bbc8ba572d825214cab95c6fb2e5315148bf5725810202840795723898a18e2b90c13d0ce9143e38484190a1d5c7e1a59384aa9f1bfc345954f2aa55c66aa08148a60b3c8498284f287cb0f9427857178ac20edab5ec4bb234215dc08896bcae27180ca36d46d0d7d21ee2a3887aae171c349d357078c065a9ab82c1f50bf95bf62ab852aadeb0f7cadc96efaace188a2fdc59d0bf548ee2ce923aa73b151c9ce56eb841e18bc0da4fbd880610240298fbca24f098c0fd828b01be00f489356b38e3214bab4fc1af035a2222b35c5d326390cae195847901ae594e2e88786ac131ab49aa55e3820e0c22aefc669027956b6342867f2b370b0c35d545da8ba1afaabcc68b04e555663069608a9db39e41e254dd95860d7c573424583fe0912a5bc6030fd952ae38594b695032a043a74af786be2bdaa3ec4cb270551b6431943990825a9a3f0c7e1061d4c2e1af8aeaa5ef103c297520181be121a824c34d285938662d181a49b1b08d493b823888bf4b3c342438f88be100a1a2c4b505921d2482481cf034250e41a2838f0122386430c438fa9560d141c78749209206846c69201114e22e424b5201a82e1614a7b4d8d8e92412425a92f71b1a4aa49034d8da9561b7c1a282c9039e1d2482481a12872069404884b51b1a22e498592312402)))) (q (q (ReplayFast.packedGroup 6 0x20fc43e8767003f17ac35f801d8b4e5992009c0130b323f047bd805b0c760d2400080131412007c00e892711fa23644848545227e21dc40b9251079a1e942ad89030b525caa00fc06b00ca535c2b280cb09de119200ec9991f82004c399805b0c760d24034800100d6019c010801d003e169c94187f109aa0332034c63b1f82016c1a48a0900d2251c4ec86fd2e5101a631d80131f82079c02d834900021ccc5048021003a007c03484d5017a033618486ed0c020d7c4b489332d9625c2034c06700ca156c0ba811106be25a44998545134d016e02d863b03ce3daa02dc0131f820dd431d805b298200045048945019a1c9c43f883f00d215942a7863b00b653044a2872710ee205c033806502e6166408889e711a5153e0e985f080d318ec034806700ca05ec2a79426819b282403380650a6a14fc0bd80cd1205004e99b8012819f14fc8f940cb8c76033c065806700ca05d49cf839f1e651e96035806508c9140e1318e22817b280cb7c40138c76079c00940b584862292009c3750026156cb768734802718ec7e08f7b1e52140c000885b128a1e94393887710fa1d9c4a08169034a02f4056937700260e743a68689139d004e0098021081601a40328e331de23e7c7e08a09088219c431b80b5115a23f447a95a1122922b61128988816b019405a88ac817b18ec7948fc1000202f41ce88c70e6902d6788863b072a019c070803511a23f4405a88b31f91231e03480650de2231c7108e8304ce3a1205ec63b017a1d3495e83aa939f0b3431d82eb015a1cd437886c113be282caf789ce92831cd403480650026007c9ab8e311d4a099474945039f82216c504806700ca3dac0bd81730a6a04441ba87291f1e21dc4a088170a053e3e89f8877102e140c469c8d311f9140e9e285029deb16acb5e4ef38486426242dcfc10c76216c7bd4ef180d201947788f8f1de6098c77a4f8f84ca09a47cb4f298026007c9ab87349de301a40328f8f1de2099c7c848ad80d601a4032857f115a3ca41318f0e9f4307d47d04fc18ad24ee431d4fb3888a40e27d2c56b0c76019c03281f502f53e862b493b69f3f18ec7c3c69f26d5279e8d089e69f0716549cb4f81a2123fb27bec0ad053d3dee000806b00ce016c2ad94cd25053dbe40d860328793dae03380650ab605ea4f3cf2513cd3da610189209eb71c343984f1f8ada457a754c6fd22f13a6625c94d29ce31ab4ab24e6f93fa1b9c9c14e4784d23c7a707d1091fd536f60f5971c928b1bec37e8944964f19fc34282c31fbd2c66233913a9513168c27c49eb870e52024d7d40f26f64d22285c36b0a1626bcae549c796322c9c29d8b1a9003151456347578eae2a223cdc0912a09192e9ae8bb907aa2ea2212d63d2f262f42211cf7301be42ea1e3c4ab273245a20ecce0f1afe36f205bc4a9094644b2059c553240a012c04180b301821944a1140b38412012c902905701060304a11977122a2195c032864b0166391c05b842503b21c6c31b831101b20f1c7e390371ebe410c28083b10886021c2538e6f243e271c7ad43c7817614d4889871b0c6e0c4406c80c3017e0f1c4f58e710a021dfc3cd88010846129c84292148847447422184229ce318dc7fd8f5d1fde021c2218fa5035a06a47f48ea91f8127ae29a85fd1ce213f42528d6f13d6110c90a8fee878f0c442f385e9078e39c67fc91331f021404253808724290f1e29a83c683b3019402582090cae481482b8083017602dc29a80c128461094889871b0c96391c06180bf2ee240e40ec85e70bd2448c1e3c5dd0bc64eacbd18d610646457a0ecc04b240a020c89297712072456c86680650182508c05d820920ae02dc2128ff10cae14d4889864b0e360c4406c80c3017e39c425484a32246447c1e391052f3e0e5c2c281d901f64042738c04b240a020c05b84251fe25dc481c81ab22a23dec043805f016603643c091fa884b14d402592050412415c04180c128461c6c3258e47018602fc05d97710cae0194854814d066a04e40a082392f4600bc32e979f296639c205bc0b7084a012c902820920ae0c44bb891511ef6448481c81671f5e5e749ad40b7884a012c90291510412415c18897711d3202dc0b8903f1efe3edc119828126b502de90291511ee6012c90280830182508c10490570cae5dc406c83110e36192c05984251d32021c05b8f8d208603dc253875f036206e47add5f120023aa482040b7810e4814bb882090096415c188808301b245447ad84a72f3a02da7adc1ab0ebe03dc7d34e9982ca059c87a44259d3205c42128fe09d333fdc212c15902b643d2059c04b240a082482b831122b65dc48a880b320960a0474c8f5b084a42a40ad9107054e433a7adcf5b05523df4894903b26b6059c7d94f5ba19e40b47b581671f413a66902915b0166012c04180c12846192c29a867f078e449415a82a9218910967fa82a91fb10f1e104804b240a415c04180c128461c6cbb886572152499c19883c702ed02ce825804b240a082482b83112ee245441408e99084a02cc05bd13120863e0c0b3935b1f7502ce05b80b30622140409a879b100252ec9f4911c884b3a64025920501060304a11820920ae02cc31b831122b60aa47ad8501084a110c82290ca9eb70aa474c804b240a020c06094230412415c140864b0e360c448ad977122a2195c7ad83311ed2) (q (ReplayFast.packedGroup 6 0x13da2dfc5bf27193f661bf8fd89adf0df406b4d09899a185a64dc4bb1a1131ce3f1964e91fb16f4bc646218ffe4e149ee81cf27190f26b1188fd2cae1884a728fdb17fa0f241b891d50d120d841af936b15850f2631094e511fa3f6c5fe91ad10ea45040978c93191632440f38c9b06d222244ed90db0b4e32346478599275a061c91893dd121e322448f83c891fb283ca7286211fb62ff46398371115a23f429a805a91fb1bf40f791c10b4e17ec47e835f11ea2e32639c1ef025e31cc1b48c9ba6da0f22639cc731112169c9c64bfd825e496a5cbcd6d0b5616dc6b74b498b324eb23b1c0ad0b4a0682310d6231b9e04bca7288810c420d7c5cf8b8f172e2e6c5a486f706e22ff447a955f23aa1d8c5c68b990d125df45c94bfd8a6a016ca74476389761bdc47a8889238a2e342d58111015a24dc5ca4621910253940978c9319162ff45b08c9b0e060bf41c6887710ea188464787630a6a14ec7a68c8d0b7a5c123b1c8f5273632241e680ad28dd188641684bb0ec624f431083cd07be30ac644811111a134262d5815298e714d47a68c9b00b7016ca7748d18b4a2342618c6af0d62035a609cc31182630c46848c7298635dd41b58fe3186124ce49993548cdf1a7c33789b69fbf177496b48b18e161a7c4db95cd039e1a7c8ca88b0961b0d9c5864fdd8e2a173c3a74fdb96920d7c5fe466f8cde0dd27ecc71706922a027ebc98909e51d4e38986ad0ea53f462eb80d69f93168c9cf84f309921da27e2c3a11de13f060798cfe9f4b3dcc878848121c13e7e4658cfe9f2f172c3a74a8f8e2a175c5474f918e9e58dc3a64f8faada0eaa097d623025d282e1c08a0a94b711d4b0448b39166296a7bdc299053a3dae07582f6941f168cb8b81230ac207a42fc8a0f033d3da62e5896126a233f24b0c2ef12c126beb2f89ae92c3266467e96d089ef167c4b04001800213da7a2c001295d1e6e000879a9e670004bd144d180021342612c00118493ca600097969e3300048d54ef180025e2208ec00102393b76000949a865700041954a8180022a0222fc00108bd14160008504820700040814edb8002523230bc0010c2d3b56000918e90db000443649af800226ba736c00123b538260008e089cbf00047f24e3380024dd2711c0011db5365e00092a09a0f000483f4d01800249b267fc00126f533f6000937099f70004a6f4c998002464a587c0012a912b9e000958c950b00048044a3980022c3a505c0012e351866000861894130004a5848e580022392501c0012539279e00093f493bf0004a0849d980024a6a0efc00103bd273e000900e934f000498649998002463206bc00101ad00be000802e9313000489e497185ae1b124b4c61b2d05258600096e4926745a432c412fa9ca24cc09789478002166434f91950e6a1b64b9a89b726f6251617786c892830004069948c926719e44e6812e924f1b443f6490f87be568436586cd28aa188a47ad5ef26f123ce112890e91b3119c85948d3a2a60104a1748d1815a40cc0d184672c35231e30a906a910322041e448b386be28e2440c36106be2b0a1e4cae706ce2d82097c3c90dde454c09743c99206539409788811b2e04bca72888106be2e4c1af8361025e12ec4798ac3015a454c36c83c926e62e521e4c0010791220664c8001191e12ec4b08b6106ce2b9c056915326e61b6464883c983de524405f80d30b9641fa097c12f0792220438586ef0d3e26dcae6837526d619ba440c88111a122c6000823b2ad119be16082190cde3f3a440c8d9025e0f2444088d2915303ac0d0488187be1c2c34f86a5136e57340e7837505820e2445888b311522202459c3df135a18ac5428225173122c66478c95135a22a6425881d24a214d48294375a6320dd43f7412f825e22c2352c001290a472c0e786a50e2618548599199277a14c49fa906b05da1b22097c3c9025e1a7c98386750e261854a4290b3239627242988381005a57da097c8a911ea22a446383c90d3e22cc20183df0976249c31b87130c2a521485991cb2332169c4e484670a6219bc0e782c10aea00acab29561239e0e2441792b11dba397c76a8e6d0622206425380fb036204bc928492791660f7c1e4869f124e341c68186f92d7633ecad0888719fd249e1ae88a8916722cc454c3c91926322c6478c9907be5394645869f260e22a4b2e8bfc9243000454083831242545235bc0010e162a041c195cd0d6e41fc490d26d2e790f261e4866f2c1219ca48ac0292d392426af795569153322c7a6853b110e3232337c6e329ea160498e43c9879219cc30a96090a6224221e4c3c90e6619bc38986150d5a58243a685312ac10f2645485310cf2590c23e83c90ce62426377870b0dda1ab4ad995332335240e64588fd86be2e3a468c8d1191123d61ae8cfc91b3231c64548d39166324a468c35d19ed231e1ae8cf891670d7468048b199120d7c5c648ad86be2e5a454d2e50e6a1b6c33f86ad0cdd22961ef827290b7000426889a1005d1fc637687a580024b3a31dc5c10e9513be1ef8cf886eb186c4e442038a7e45fa066d66d0d7d032e8aa9382817b0dfc920406b8b9e14b2034c6ad2905004e19382be800318ec009834f0001019e78c863d1e8900060098fa50002080c398856d1241019601b92688027004c45480131161016e2d397048027004c7b4402190fe) (ReplayFast.packedGroup 6 0x49546fe568384fe56ca343c4ab0d0d59b637f972e9ad311cc342458b9ad2162a9a5c47926955996256874aacbb592439249bb812a023c7d289baaa8b2374aa256538c6619d2b1dcfe121ae0c548465639805a2aeaaa2c6151a135514684802eac6f52a4ad6562f9f5a11147d7561b820a3eb2b09c02b0811581ebc383aaabf7168cafbc5a50805575e34e88c6ab8f184c31a52fda5fa43d2ab4c2bf2816227a518cfef2ad23bea517d19d161e4bfa514ca2f14522894b0f8a3093d327a49f95091a0d23ce41329090ab6745c434055a9a2d2193c9c34f7181e23dc2161c2c304fd4fce3408683012a1e92796d24527e60eaa723cf2d2112391c82755978e8a1c7aac6c0570811562e2018d5a9adb0a94071826705c249fc0394b97972e35b4bb18d82ab0700d40198f58aad311147f855618962414291ed0e9247a3cd297ed2fd1e69557637483caaaaf4f24a0495cca44703549115555ad0a1b12a63c3db2d22546200ed555003a531288fc3ad07524f7415d911e9aff0f54bc04d6787aa1064bc041d99afe076247ec557028223f20ecc1d91acd3e0e20081271f05348668883df1a41000600094c6aa932d1ca99c35f17f530266008c071812243c5ff5515969a2d4c4878b4aaa0b0d745a254df86e2541a035c169029e132c38a806a927b1b442714927924e24f28fcc6bf0be217ac3628a0d055206bc8fc54d78a7623d2000c231000123468d09251022223425cfc65f173d13be1eb84eea9a72e842a28ba6a99b2de41af8c74a983560c5bf54bba8862764b4a80d6a96752cc2a38541176552ce5c8853b171d52c66458541195d52be5d98b8f08322eeaa4dd15126860a7a9bdd37b176614fc5db5493ac563e62637c24318dd486e2c281c9243552461a890f482a716a40a9548d879a0444544545586c628caa1ed27513de1b22a13c24317094dc61339370a8232edc47a8ba6a81f57eca51822315813f462ec8fd0a7eb028406b53e988760f0c278490f8a8a243a285c6f90a154b36bbb96e2a49b0ef496643338e2a5d5a083c333020d449e1529126a017402c34050238e0e408a906c0e324190cae265832a964700dc9264b1b828a0eda4f2c55713c9147e58d851e87931c841e44b1b96465e442a48b1a9e9f10cc7a74dad9116015c2054d6b8dda222c27495368fa3021c3e841d98e42076240acdad1ae614ec6b54617902a132c30b4dad8a82151c6d653d5977a0d7c65c53cf86c20d9c5b84a1f943e58ea9dbd3490bae33fa9d0d3a1158e0d845b253a186ce4c2a697cbc706c634ba468c3cd11a14b468d093a125a224029d6d3ab2b462e1a9d5c35d2925350e6a1836317b938167028c7f06be2e0a6ead1a11ba94e7e15d9638a72f025c24442f9852a0be2529c6fd14a535ee0fa8d7aa6f3132c9bc4d2d9486151451e4c41a72e34b462053978a8a14fc61f4c6398c61514623538596a615145a6537b8a8a14ec5e253798ab6573a9bacbe10a8a2ef29b9c6fb0dfa314294fd29f1f094dc615289dc87cb0fdc02a84f8823b13cc2b283e50239376ead48ddaa6bb1764969535197ba15145dc5337ab2e2e1298ec35f06c63202986c35f06c631fa696c53b189d308669685452d992b8e5718c209b73571c6dc4b578dfa2d5a7b4c7491ed1314e37c8c52a59f5e140ba4e0d86ce0d845b64dcb9b96151470652b1abae2eea914d22927a92b6656c836106be2af256ccad906ce2d12950c13f202d4a76633854518954a6e0e781cb0a5549b65788b6d06c22b3a933c0c1017e030c0f583931da9116622c8cef2c262b02629c6fb0dfa314a902d12d2409487e5ac835f18194816569836116e147ee5708361181947d69288bd695e30d7c1b38af0a3e728ac1b38a4482c7058c0b483a8a3b70344b174a8587da2a128e5c5c901ad471672b93230e9546ae44f92ff0d6611f2860d42b2181464e6809350a31f014402a81a4a31b32640d251618dd2184cbb7513f82825bf289ec3850d56529a889c3ed222544ce568836116dd44b61b38f1aa2531c9c43b88170fb655741874183a9d6430c0c1512586be297a891c0d1223f02fc17a4a6b94d62922860d0c104b52a66bd08a9886470c8c19a8178a2271834200900e83b315240ec4f57931204747ab51098de2183c86150dd839e17821add42b06b5433e0e994bca19b0fd4b1550c994ee0d8c521492f8ab624ba862cb7d06ba2d9a860c2b9053142ce1af8bbaa15332bc29f8cb29a0b046c6825099ab162df2696cdc10a7e36b268ecd1d1a5a14ec69050858b52383283fc1792ee205da7cbc717070e3e5a702c35d06c62db253dca7b06c6291a6f1c1f52551370e6f18e05278a370a835c3411d95376e6ed8df2a0a7132cb29504b83ba0ea2822c2190d05410e0bb817b0242020a820c561279d2876820835f06ce2872820ca3506c2286281dc0bf01861782819c0bf2d1540b602981a4a0571bcc26286eca02316bc101500f8de6262472f50099932035c4ec97249b735b3c6dc4a99952a14fc54c500186c628fa53eca4d06c629f219bc5a1066e13cc27883e902390cde2d084c7131204741fe84f8864f0c9c19b81789ff7178c0e4858e9bdf0a646f7829a9ff316bc5944ff5808247d27f6c017014e5e1a7f5d479096a4bea7f2c5af2e5502f61a480bc83e707cc7364fe397da33a61af8ce89bef0c1c6fb44f78ad2))) (q (ReplayFast.packedGroup 6 0x6ce8d196468277588c09d86f10e4234cc8ce860f079a5bc485f8c3d20165c5c13c88bb0f3230cc61a853503665e446204c358e525a546d44c33988e318c88b8c5c8f33487c3cc838d10ee205cba18c33186a30dc2a29250987b04ec56c4a5d8c1e5cbc7384799a53a30f4ba18728827746741e687990c1e04ec37e8721217e402c13c88bb14ba1c92542d6592b3922ee8ce90051176577a52eca8514d60d7c52e4da990ee205cb3e974318912a16524974314752976ba18a5c93d327cc5424799943a04eeb11813a8a175ca4618909e83b32a3cb76413ba17e1e644f4850b0e4234cc8ce860f2e2e5bc4ae1976d06a25e2429a81d91b522394230813b1be15db6307919d2e2e34cc84591592f125db2bc8c8e508a6367abc4c35f0dfa1c948ce83cd2e865d6abb6c53503b236a40f388e50276046c0ba55c38dfa1c8c85f89e9233a0f3428595c32d2b0d7cb2cc877102e5d0c6509251193957a666692511965570e37e872310ee205c1e6835f2b3b334c9288cb8a9230d7c48d535fa0a6422c2cc934b0656340413c8298a3eb0d7c5764f1b8e26007a3ccc9e9233a142c1e683670f321bf439283672e863c6a833c6772c6e117423096331c8d27a6a2f872113d2196c3f9825d233a183c33490052936577c1a88879217e2cd445d49e98e4227a4aef4c49a3ea2ef25c0c53527712716562836116c52696565836116d126365db8ba7172a0f54b2c450bac46263439089c5233a0f3437e96f12d2a1c9443b8817134a1514a748b810cbe2f7c2858b6a934b1c841a8919d079a183cab486f124a2137c8ba84b71892524433b91732cb6526c184935f0dda0e2c38c8c03134931263908c490b3257a2624c3512ad20bccbb6887902ce31224c6c721138a0d44b1187210c1e577c34f919d0cfe0eec4e586690cb656749d295c329660134833898d0add27168ce83cd0dfa1c844e290052c465a565de8ba12e861c92802d6232d29271637893af233a183c699872109ae5a54bc485350a8a14eca748be1178a197c2298bdf138a2f948028d9f11ca5c5c940d2811599271637893af138a2daabc4c72109ae5a54378919d079a1bf43918877102e49447988bd72cfa5d0e43e876710ee202cba156958de2577c3348f310d3e4dacb4a53f786be327231dd3f70d5a1c4cb04863b295159f65d0925117494f46b3e82cd27a159f6390967c8c8f1bc4323919cacfb0a7c04b967d09115e0634f889e92c3549c4b0576f896a4e1ab23d76f0a92591abbdc1e103e24c62bbbd319270d21be43792f2aeeb09ec84f92ff0d5e11f2609cc03182610645714d9f899e367aa48d19d08ba524245dc69f11760eec9c3576f978a15045ca4d9f8e2a367cada48bb8d3e22ec9c357638b9e01a2babc45d0add5a568ce860f2cb645ccb8d86b52d2a09fc517574389061afc85ec46721795cf6a1582551ef55cbe3278531270d5ca605080a718620812b92c5a70afa542485ec689270d423ea338b3ea0cf3cdc833826504d2423c85e86c7114555ce2a39250a0bf2aecab949a5934a417ab8ec0290d02585c13f571b913e4e1c13f80d52951050e38b8142ae2f09ec805495d8df62572b82c6150d5a5ad23a9c6152c125e943a942978126023c05d80c7052d4c666998a6682870e1c0a18346a2731a7c89c9318a4234844bcc56fd8d3e1c4c33196f98c2a24ca9afc6150d5a1924ab243eb87d64d7a539ccdf197614dc6644a5394a6297a533c6b50d66035a529ca5306c229ca52fca5f14ce29944878a5caddb3f44683567b9072218400f42f980a20be26e3c7130d5a01a43a68dc72cf529ce5158a211446535c5124a7194f229c453b890f14e555d638382432aea49ea35cc3810d715b960f88fd0a7db1bf418093ecada333746548ce5121e32e2addc7130d5a56ecb0456cf8e261ab4b0480690e9a12b41c185dcab7744e439a55a9995e242464f4a538df6294a6f5c65f2b51371e256960898db56ec6e34c55aef64672384c70918aa1c1463647098e0e1c246f54ab395322acc5548537153d27a634f860f113e585ca0287f304fd08de11b89e8ad9b0b4c8bc4fc19f820eaa066c0cd0be1551eaa39404ad97528424c5683ad060354b1b55ff8d3e57fc4db56c5895e1d2a9f9d3f3005d5af60e0874ead7727243a5569daada473c0e48750ad2b006c00c86b50d6609fc23e8684ad231a04341861b08f91e1e2ea878688ef11dcb45c6b30cfd57fe988874a917b222c45e4b2780ae183c699965b22e6040c59355ab8e86272433f550b90da1a029f9c4d12a15319e3d28c67005d08169f980930f4a081401751398afa1d2a337c69f0cde1b243708abb0fdd37567928dd49177272423e875101a622ea854c6030c8140de25a95ac9b4f15d489c84bb1b4d246e854853b0a8a3302337c69f0cde1d2a1b5c36b2bfe246a68cc5a508ea34641954fb39e123ecc81b4e6f8b4e1a24737555d9fe6035a96cc40d25b219fa2f2c4b50bc92ffe5ff837106de31d25ffcbff06da3052074c14902e502be0748769015e02fc8e754c981aa56aa782c6eb2ab935a630d8c679e0a35a21b5cce11a960dac6334c5f8182030c35d4c4998be3122601cc0329913066381873d2e86223a601cc1906e2300c63c550b88f60f2a643d50b190e0db41b78c00ad0b1a14161867e964f46745878b26a4ab1c5435996c49bfb) (q (ReplayFast.packedGroup 6 0x360c34489ed05320a7c15f80971ad5360e3b2838c9ad735ac48784872cc22eea6b5c721176e2f7c95a86152d6a2f12682cc37027628ee3908a3a986f2884175923906d2424a5a4d5c923f9244e5f0890f1779016e510805b2c46244a58dd3551233025c2338486922704ec48c8bb912262f749a88fe5178e04949af8bd295070bac3ff491382761c844898a3b9f4219e2489c2eb02f9016e02d838d10ea450409d8b5517ba244c8d18b6d2eaa2f1a489c13b00b62f74510891712260e3443f883f10fa1d9c1ca9351147647e45f44a3b96aa0e3443a914105d65bec91c8369246253bc86d92330b4e2f4c5a48bc680b704ec5d48a2102760e3443b880b0dee016c9dc856927a22fa202dc59f03de5bec9b6894906d248c44c8805a9443288491447bb87be1eec47a4a21ac462882511d77f1a0928861c688771ad604ec511836714420d9c1c68877108a0d7c112862b15d60f7c5744a23871a21dc42286f71636288c5418a3b186e28f2541c38d10ee0d84422946516ca0f7c4e24a2396360e3443b8a2304463e845414d7397560f7c5dd4b1b871a21dc42286f7158a2b1c50c8b1b1f4230da6b5c13b235e04ec7064d0986ce0d845ba4d058a9217ac1eb85ab0b5e120ca10844a98c708945694c3d85a61b1261bd5a107be1d5c3154a23871a21dc8f98a2106ce28f451d8b812bdd28864228a211432288c493c3df124d2a0e42283670c562a0cb4b8ba095075b4c5414b2787be18aa58dc3df273a18ac1128ac2880f36ac61e8406926715242f5480192661d5c40085451a5a0d9c51149338c564f1c9588dcb071a21dc1b38c2b09ba2c7a400c75704460894400451f8e42147a47ec2150d011d4e12f82c5074d18ee16483aa864f39e4a5043238e4219c210dc091012a163209dd623043630dc057813b0e4223f432f860d0c6a596c8b9865b0de218ec356960928d20eec9d28b0f2a6e01341919763053e4a34a5443238d5a1c6c2b789330e360c8c193875291fb086c61b865f0c1a18d4057813b163614d463188fd20165cbc13c814124ba14ac3758581164e342247ec65f18c61c6c47e4c63a9661efe1af94b10a761efa47ec5350e42050447e978d1f525c949bb4b1b815e086c32d872910fa1d9c3068635217e318c59a82f7018652a458d4c63815e086c61b865b0e52183443e87670c6a197c14f93a516374e1c34486bf275926ee91e89ba950b51142628e5e8a3f53a41b3851e8b8b1714443864f227d26f62cc89bc8437517c8ce8b1b07f20f9c54280af2de2318c61b813b0de234cc3078a391882086c6128d04950b467463183cd150934260a0852b073653aa542d0bf150a1ca2682cd1d06ba246a631c669163704ec58d8721233a19dc30787170d3e19fc3a58fd526ed3106b9e90c0987b04848164c37815e116258dc7212bbe19da55dc35f06ba2de2517c6bf09060c0e3448302937b173ca3b48e581aa47323ffc34924111e66a8492288c8f191c29f85491ae5191e3cc8d82824f168c00b81270ed1162e2d195f889cf342401786eb086614ca200c5e3096a1b220bec3490ffd050e0a08176815f04ec3788d33233a183c0a183f507da100451c86470a6a0d240579343137a239432d871b201e35acbba8f7102f902be09d919d02860fd4b78860f07da34cc2008a390c8e14d437896890b16239438d900f1cbe35ac014977509ce02ba472c143233a0fd439090050ced1e662a08de08b17507c262902b0b2a1c5c58d858a8c8f050c323813b069243d213fc1e72c0d050eb78860f233a34cc09d8721028614d4802827f166a4d0c3cc865f217e02f40f38d052c6e56cc472827b2c6526a648d8361138d1e6629a81971ac109fe3909005028614d4307919d1a6604ec13f865f08c226a43cc971711ca079c68247998a6a183c3788799145e24540f383492b7a0cec0bd4a2f8a6a065e0f3819693534674390813b2de2050c802827f07f234cc1f38a3908c214d430786f126122a640f3834902f63c1c43c427f8a6a4674b2d91730cee0d244d48c3704fd065e1a489e08287183c8ce8d330276065c32f83f907ce28e4517908b217e5c5c472835b15764bec0a18a66957728bc8ce860f032e19a432f90bf07f234cc09d83e714721bc4b8b8c25079a37b43918a8590ee36a440b835f150928be0cb813b0cbe19a485f80bd233a183c390963701aa56cca15906714391e661fc8d3307ce28e430788e506b65a0cb8d837f028658a4533425584aa56ca0cbd6f1233a04ec37887210f3228bca4d90050cee3cc40f3972f22e6596c3078d330de2065cbab8141017a05cc02b8103161e479c9c393bd21ba194491b419782fa05ec4f0924d0676065a4d4d08b233a34cc14f93a5270e26a46184a2fa33a45ccb2d860f0e4240145178b351ee20bd455d827e964f19449c34abb81d652f455d949f0d0928be3909005233a09fc09d8721200a19dc38d8799233a45ccb2d96f10de2166461e9757164e079c5174c3d82761e6439090050cee46748b9965b186d28be8ce81a5074a014c8c38a2e986f56f461b9187024228ba61bc60f0e3646746999689186e07c48ac8c3102f219fc87188c7028211e421b4c37a33a0e940be9187009a28ba61ac86d0d9130ce1bf92fb1fd63e5c8c98a6691770dfc38b8a8084ff183c33b965b2e361abc35894a904fe1a123ccc3490275) (ReplayFast.packedGroup 6 0xa4c3428681095e53d2351ca3b00b6087430f8edb0e5221dc47c94d10da21804aed8c2b02220d7c43a9141105a492c3518ca314420c0c2854941805a54d2285c8cf03ce3284653859903b652f470d850a8d4723e42c58a3b0e5221dc40b83950f7625049ea887f107e21f43b386bf0bd61a8c350873913c525063948877102e1eec6b58dc091f3016c10e858b0e5221dc422861f0c560f34a49858b1476016c10e94d10da61b44300861f0e5221dc422862b2bb653cc43a87e3228220b41ca89412a2a244ca088d73060627ec3508ba1174a3f947cc8ba30e32132c21888f916c528ee30f858b147527b630f835f2da124fe4a089ed17c91a8e43a87e310ee57bc350805f00c20c5c49f46a190fe20fc43e876710ee202c9b491f88b17187c2c58f871db5162e30f86a100b63b6c925943105d6495c91c858b244655b49b58e6d23491a8630f8f1505d6016c91c83690d424dac344914314422502350d24b28b60bac2cf81ef275e463c36e86db26ae5cc4350802d213e09ec05086a308be36a423e4f158c3e3b6e11a805a9d53299c28c4e6f96d615145b24889a3aa39bc4444e99938e5ad2738c1c92505040608083089c1b2f4461b8bb69bab02ac2044dc78b2e11d4a8b86dd0db616247df89fd0392522c4364dc38c2a1ab4b4d8431057e5592639c61f18e5361e05583f328dd35065c9947317690c0e8fe830321dd341630f8f9898e735ec7cc4c0593fa4e0c3448c049887453ca6886fd253930de1ed95728e8f0da463946b98d7201a435695bb0e8e5b3a4edcc5113b63182574c24317cd221e34f8886957f1beca6b44e387be138a55ec6151cbd294e8cc82bf2df9271e15f96b0928f28fc564927b1791250e06882c12a1525065f28bc1121e2ec249bd55309fa3be248ccbbb1ae654ea42dcd4125011e86301957488ef186c23b47018dce1a02337c0bb2325136699a918c8437086c42d440781aa513a1bac7012911086626c930e80b7016c05e805b04321ab4337421980b6101c1c18375043219bca4188dd277a3402352c91903410866203805b06ea1a9410c872128b2422c67f813b24aa1e84b6786709233069446fc0ff2ad91e869d785c92ad51a9602d840706ea086409d87210b321a9417494030ce2520c2e98cff01223f0a352c05b080e0dd4a2c866f2906174c8458cfe8b1702842c544f78dc650da203c3750e42016c09d923905c60ba416682192c462c6c34486ad1156299ca408c53080e45e4b68835f12262fa2203c5cb12810dd610c813b00b60dd434484f70e924e3450e962315b2481493686fd2d9a101c55e45c1a772058c49b44f78d1248e41668ad91d5248121bac72100b604ec10c83750b8213dc3528dc70ce11a96390805b027608641ba85c10d4a0e0433887478c2a5824b5a950113911a9602d80690cdf1c8410c8abe89ef232c1c084f70cf1170691c874d26921d4489196330db24ebc2ee43758276016c10c85c10cde49b44a1839503ce1a943a383750f420d9c52989c7044a0d7ca6895a915d62ba436594d68f435904392887d10fe1d9c41f8913157a0d8447188df123647e45b543758b320dd2352c74b0db23cc2337c72100b604ec10c8b1a8b83511c2e08751070216fc76d421980b602f402d821905d6515c84592390706382210cc05b0d3e0862203c36706be3504574890f15d50dd637984c52e46101ca4342198f4204ec02d9195128e588c48c836907060e04352942f05de0e74a018999135e0864337811120ca28746298375044a088c3ae437598a636e4391887710ea205c3f18c3684330dd425682188cdf251c3a586d90dc219bc3f7971d00325054bc34c379b7237546e18c432e7632d248cc94724721d3496286e12b5658e41ba47a180b61e84a238f6927191e86a2387a1070607bc9c685c91232186258dd5310e99244e4898bac95a3151400f4abf827619c255ecacd158a243c5634a5f93321b2248cc39d0d911e863a885c90b96266491a475d957a2afc5688ac9158e0c04301853b1d31016e3ae87a100b62464b118a21ab4e0d7c670890f197924663d0875d00b6283c9d7835f195a29bc65e8225121214ec08c86ce8f431d7402d813b19d11d76b118a211a0a30dc1c6887f107e21f43b38877105a205c37b805b02762c6c48c93f71b0e15149cd835f07a60f8452f96d112ce25944b182252576576c615860703ce329c088811321ce1d7413d87a125a232842cc94bd03b65ca40c4819e923304ec1c6887d0ece21dc40586f7124e0d7c9ea8a5f0d7e1b1495d8689059a180414f89190cfd2c6e5108c3700b604ec58d835f19492c6e1c6887d0ece21dc40592650d7e1b14344868b059a0d7c6718b1b053d37c629f85ea9b53511c2df955c9b070d7c6504d6b871a21dc4938f1497b738c475f82691d25249e422892692031bf4625405b80b604ec5f68bb112022f944878bc113db079c8d291a302fe2f3c9b3925717b5240602d813b17622fb45078bc107be2e04a9d48f986e247049f685a72e59016e6828a2100b6588c5d388f9071a21dc4168ba116c63f945d1935f174a24042d5835529dd016e5108d05186e016cb11838d10fa1d9c09d89131b0627b41c6887710fa1d9c4899621102e202c14c829f012e121c2338d6b0d12450c1b495bc9ad735ac9aa942a9b070e3443b887d0ece244cb1088171016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30921abc50b06ae187c3f880ad1efa15a46c647f18082454a3ddc04d08111e66204958d2d7d15a62d280a92a210d5e1ab923b06ae15a4682475d8dce1e940c489f48d7340dc33f4621a63a4cda1abc7210c3e1d74310850b0e4201941a8861f015a0a0423f86790d721104ba38f7506ae3cda3aec3ef0cf1188603285198a32147e2a2958f2b2639ba28cd5232a3e39ba285c06508b1086e2cc947f04350f8e23983e30c365a02282c4cb1809115622b8658874b169444d88df0341068e8fb83a880cb068c99c8064868b26243f841c78a0a5b12032c1a3038e01940f385a52312455405693b3034203fc1d2956d13fa1d249c1406583ce0192035c0e31e6901960e381a30b4a1cd428f83ad0c3e08d428c88cb07060e041a2845500ca142c7cf80a31136046c03591ce8a17175ca4b833303161e8a032c1a3068a071c28c83810706232c30f82350a3e169439a8455231226a49ef80651136028c7548f9e80cb0eb40b4806488ab0eb42d2819f2316273c4c896a30222019422a8fd106661e8a032c3ad02ca0e542858064885f19e4338842f08c9147e28c81a30b4a1cd41ce8ec68a33071c0d185a50756146405193d3257a1d3228cc1a3038e169444d81a102360e969e9874f0392473c2c28496838f079c0e342c192823c620e3c1a3058202b42d281a1074a071c91893dd123d115654c952b26f50e960d185a5058202b439083450a324ecc0d080ff0122187c31085350d46147c1d282e905c60cac0c591cf02f6410c0e4928308aa4a2a28fd3b3015a16940d080ff0122053c28f82e905c61cd419586dd0db2473c0e4852c8c4302b49d982810cf25d1c22086210d723cdc4358f748d7311749454621815a0a042d281690e6a162e718886b1c79147e48f8f7d04f606d228cc0ad0b4a0684175936d2462247a237c46f01ad142e1d6816917b501967328e311d26019473f42c183ce068c8c482c087930484b5f42c19196068c1e483450a16146431085fb24460b042c5450b8a16232c0d183450a6a147c35184310e32231c34486b9027e14ac2d387988d731abc3588c31139e028c2fd91cf0236226a351d49126f5188628588cb0346187c11a83c9068a169428c847513fa4794bb086890d5e0afc2fd82f51862162c0e481db0b4e5424b6483a51322059472345fb88ea028ca7b450b868a187cb24872510ee211440083450792068c28c9185079a142c1b3835f15ea2be49fe8af28b1711d44fe85fb186256b228cc5a50e5221dc40b882d0c421ca443b882d102e169428c83610b1514665b5851916e917ee2d28475030e16322c5cacd15ae2b1c77a8aca8a332d9477a8b688a17216489943c983464624755926707920b0491c82e70a16141467d867e8a17068c1a2872123120f2416092392c063aac933861f046a169439a86d922aa0e541d48519034e07240e689f5033e26442ed811102ca142c297851f081e198c2c5836710ce0e341af887723e230aa2c5cd2d270a31bc95843c98346169439a8ec70792068c8c48eab24ce250c1c981c70b4a488c98f83450e6a1b648aa89910a5a26a477343c9834646247559267247217ec0d1858b068a02a430f82350b4a1cd48aa83a90792209c3ab8e9087934e0c2d28ee707921ca443b8817105a18861b3835f15da2bbc57c8ef515d50f263948877108a53cc9c18d690c3e08d436c85a5132205740bf83c90cc650d44dc89470eba10949b396051d290f2641688170b4a187c1e484091c1a124c233922926fa350228cd1891d5621b428c8ed48b17068c8c48eab24ce16942c589432a520e4a2c5c1a322aa4e0c8c48eab24ce169439a92392c06162c2fdc1dd10da14644cc458b8c3e08d436c8345034616941ca889b03420ea407f81650316473c0b181a70a5a26a4285ce931d4a39fc71880371ba10d161a28c7303450b060e7839305820b243404345a88e07bc0d185a50bf60d1428595270b923da452f4345815a4db41a2936a8a17068c0f7933f22aa46242fd85a52c2e511c93386211b5226440e4957f2a15068eb11861f00b608744a086a31476068c285835f2eb6162c30f805b043a25043518a3b0346142c02d821d06be576c390861f1812246c36786fd09f604648a686b907be32da285c5350e4253a49bd95db256254bc547847d2c11068e51d86a30c3e016c925821d1db6162c390872910ee21140d18c2b06be04449e387bb03ce329c28586b90d5a15c4b4e90aa8f771a8c2c5872910ee016c10e81a3108a4f1c1af887f107e21f43b3881714761eec4f68cb71e3632ca0d1c6a30b161ca443b884500b6087451d861f1db61c8447c93c7057e09ec149891904721ae403497052c1201543998485034523e631593c72d3635ca351c05b043a1a8c29a88f9122624fc8a791a318ad24fe365872510ee30aca469650922723e4351891306be5d6c47c805b043a162c489861f24963b6c49f86010d961c9443b887d1856249c3b3811103ce4f5436286bf059a1a2434082932c0d24fea7f8c4292272e0435148f98d4614d402d821d29e61c9443b88450c560f346c0805b043a162ca79872510ee2114315914f10ea450443e8767105a1b4430086a30a6a187c76d93b9127e244c0f394d30c3e0f7c5db83030d7e2ed43448599213e463c11c46a380b608742c5872910ee211431586a3079a187ca4944af8ed2) (ReplayFast.packedGroup 6 0x15862b093ac92771c8462a813a8ac3158437893af0ac2358cb1193750ac224ec5de8bad02760874524872910ee21f443a881724861f8c62483d51132197c5f78a5b16e202f40f38b5904865ceca12826a94b72fdc2b086f1275e1584307893b17ae588c5de8be126ea319c8d64a3baed204ea49dc59926ee15823aec5a7043515869d685611796588c5de875d17c224ec51d972a9277588c5de8561179614ec5f4893b10ee205cadc85fb17591d765f485611796588c5de853b127621dc40b875d2a322e6a3aec5611796588c5de853b17d224ec43b88172b7235ec5d645618ac22f842ab93ac8ac315845f49623177a243c5d68bef2b9621dc416881716e20d845699623177a15143ae83cd13ea31223aed623177a151468c45618eba588c5de854517d2243c3948bad10ee205c30a90e7079a31242658a5b0ac1439eb118bbd0a8a2fa43948877105a205c4878bad08b2346646880ad28de2f5a3aed623177a15145f48065121e1ca45d6875d079a588c5de94fd0c2a2fdc633918517ad319e25d83028ebb588c5de85452a762fa22b0cc0517ed09f611785608313090c84640a9831211d4a7b8d571a3202a43d28c6704fa4792282d63321cd0fce1f9875d0a09234625d88d0a0d74e648355133869e4232790ccfd26d5148e2918f20a24f0b541698a36a22f0b5c50f50ef947e088c56450e785ea33fc9945093a76e4b4a605c35f1815001606281c9000a00ba006c4470a0201d4006876e936b08341844481890226d24e9c05d089203848f089d29ff73fec2ed4fd59faa19e22cdc59b080541de07292a493a700e44e9506b8a6214a24d4d37b135100363fb8791083e00340985067851621ba160d4310581418e98d9670a0b7145c1ad50038e165734988874c840b006c015802d116e5ac433f8205191a0afc29895b08f3707ac3cd4ab588ea101a2fdc4750bf6032c8c491550cfe1a148018f4493eb11d46ab44d389962ad20c4c18909a627d2825d3270c4524de14f8299014e24da821c0a7053d28461e68a10929f14e44a7503793ce3d14bcf4ceda6321aea5f8cbf119d924f6314881d127940b69a990da97e30d7c5f8500bab1604ba737c667025d383e40b84908ffb429486882671ea110863198402850b39bc707400f89fa003a087c5af20c65782007c44311c21ff43d7854c800b1b9c374810e8007129c31e8005050a003c001970d0841022e0459312a00b15c42ed4feb83d6035a59dcb3b20ed3f9e8c7823296772cec82d961115a92cee55b905b16750fae39083eb027506ce39081b29b4b227c9c385311b4906ce0d994e89fb7073c4f34fd58e621c343394fc9869622ea7e1c21d00b53236b5882bf2df12e465c8835f19193efe32e812e9a9f159c7e44a799456353c53c82d315fd03b60769158986311f406a80c301a630c27d8c4591f0308c4117802e9eeb0834af14c9597320d7c64a4f7184863f6a125c1fb04c6449c152824a9ed307ec893826304993d5e4a194a31706088457f4f378a5e14ac265903a963b0adc6734a9b963a2a6c5dc4dfd846a016c22c4ddb9bfa376c6f44c57846a19a410591871e6e315c34f869d2e41315e62b85991ead315e79b8f69046a04f49c38c570ea13da62d28f57a6ee08d279bc66704693cbe25c92188af3119c2bc497587ae1afc4ba862a880f4bfc20394049e37303c1af8b5a8a4b1494290916a9e330a3c11a4f15818202fc1c4430390ee21d4416914106050d6e327940884ab50ac12a835a9dbb149c9ef4ed5922a45aa6b8c56d1ae137f66ed8dfc838307040e194f89ccb03447324ea9878a4712737cfe71f0139b69f882bb1ccb02fc17b4a5784f20a72527ca4f14ad38c635696f89c1b03549464dd1802e584a078c0f105ed370615d919a9b535bbc4f7919a9b031c443984d73a79250243a54b39896a4ab255ac43102825aca515ca2b05a22ce2515ca2b05aa2ad26b5c6af113d35a625685e09a83184c000c5a302460002682c563236133ee98a817287ff08c41ff919c8c27184c1178634996716ac8d391a098e7169c8c14c6f87aa44d22b0c59b0ac23d5c4c483ed09e1318e19d817298af57144e445578aae4ee2621c60f2b6530c6a02950a97b7131437996012c392ede8ec9423058e466a5c0c5ab15ed2dd62d78af78bd64f04aa944ab89563b72579c20906b52bb68d883a902ae4bc248cc20912312bae23d86b904352b3604b94bc828b451c0a24acba516355c1e684672c992a6611294c6889b10642269518945b0b5c1688ad286fb0df46318a2c86fb088c1148a48867b1c44377906b0679051e1be814706791a1e30a8c3101ae1a1c32c4a8fac5e3bda52fcfeb0bba51e21f9c3f3015251ba2afc55f23610fa61be904a87971854219847307d20f2a51dc5a917ad28861ed8ba093db0f5c89b977e93c7273c56a836116e5273e1b38af68793079c1e449b989721c1436b49b18c363ec24d4cbe329e22efa4ccd38313fa47944fa903303923d124c8c14125f60dfc8e49237068259dc92e49478dee57024a1c61f281d24fe6188680926f09ec10d491fa2a2020c026849a895f046c26c43f78b46048cb1597230c720fdc37384c9131212bcb8b4127814e049a48cc9b128521b22489c86d26d523e6b5886850d5e53d246fc3db07ae342a400c015004e102479747f190a2223449b45698dd6)) (q (ReplayFast.packedGroup 6 0x1a241aa8579270d0c9609d8231045e1c6c30686f10b4e1094884954509ce3e0419a83250866451432c8c4906a619f485841c38e4a21d48a08be117be070c5f295070d1612a20e1d2fb0d1251e41bf86f1028e1be4638930717c245e416683ab2c52485c0e18f450535134e5ef95db0e4222241e6873f2516187c3ab43cba5020e3443a914110ee20b440b8721122218542698bd11236049c1e58bc52c4a1a2445b909f201d0f2e37984c307962af248dc7211e76234429a89a929d25d1c0cb473f97c62e9c48d8be1017a2f941c68877105a216c39f897917be468c269895d17a1246e5d3861f12362f7c44483df11751cfe5f1873f17be3f0caed473f97c62f1437d872510ea45045d394d71e7653f40a38be524ae2f4421284c12e2a1cfa4aec81717c63cec61b95ef07be12445ca89a902220d240f3814289a72f8c1c6887724ae3cec4fa8ba72bde14d44d484d329d1246e5f194fd17ca0e3443b8bdd10b62f8c4888663172a246c5e88dc724ae2e9c79d94e92bdd246e40b8c371177588c79d488990b22f8a410c60f21e65714618474781aa11f231cce7912d10f7639488812a7a4e821e8c50f07a1051e0a383d1a29a337a0a3c3d119ba051c5b5850f07ba3362287c14721d90f460a38b6b055e19b43318aef19b5051e5b582af028a19b466f86630cd2336c53296db19b105168c28b6b1302051c15785a3069218e409181e7028a067a0a3ccdd055e261479d8147069222ec0f38ce107a2143c3458cdb19f6185438d8689055e079c0a18cc10972261445d8ce1071a21d441081292f0a3d8c4ae840f0b6e333439c88890cb2016c9078f068a1f1bdc8a184a986d25cfcade41438ab6050a1e8c5350286246a0a3c3490222051c79d8cc1123652520a3c11116d60abc0a38a3b19b242a436741478e3a04445b582af130a087402a86cf19b2183c32f8af3028e02f42ad8141237e4454b47830515d628e2157c2af229a337c1e88c0716d60d8c42d8c7d1ac604ec1a48d4087a32dac188914d19be0f4466e82af07bb2b3453243d194ca453466f8c6f1e9a32447078cdb0df21c8c43a882110fa213c403924310ee205c6318f3b12fe260c3a38cc10ade3c9420c894f22ee3d8c1e883dd01ee06e4254844f180e04a4088806d02f20d2454c44a98832090c287826d04d6190c15484a900e2182c8ff4747a29a383c66d8747229a337c6378f4d1c1e336c37c872310ee205c1578985027a27acb2f913d01ae328c4de95e8994731bc79d8c91079a0f548de8ca29c1f196c1574c6398c608741578d630276199c66f4c63843a0abc66e8c6319b619746b1813b19bd318e5b5821d18de3cec15786f11922358c651813b07aa337c1b18c7d1e6233346318ce12c420c34707886098c71c2c6314fb79f4e1cbc7db4c6fa8be0aba3a3c74716d52bbe3a38a64855f33645b582af0786337c8768aef022226040f393b327952bbe1b18c7d017a33841c68877215230aa1e1c2af15322bbc37783c3069e4572577ccd921a61c4463142af94ca2dac8c68c6f19c22bbc66f8c9119b2328c1eb82250c56594442588611026462c1578cdca31b2bbc8c2ccdf16d61c448c2518bac42336c30a8a2e98df2bbc66f870b18dd46161b18c6318f92bbe66c90ed15de2dac4c28fd913012bbe66c8c9119460f5c5b58ce1071a21dc42290a90c552b364c087210e8e336c603944d10ee205c1b38aef0cbe183443e87671016261456689f3227e08bc4c494871ac60f345178ca2959b324479d8f4d03ce358c65183d509ca57a42448111159935066518985192218cc6a090e107aa3cea3a3ccdf130201943a38cd9230a33723a3ccdf180e090c42d95cb05d621d43a39238a30b337c60382430c6e1af4a26893b10fa21d4ab4821d24861f8c846826b2c9e0d44166914f86d248e28a6ca99215a318a876cb6b00ca2602869cb6b14ca0d5c66f82af855e198466d50a9844a2992637ca9918c70f0c9d34a9996d626061b18c7c855f301c383824321a60894aed8cdf13021f94428831921520da4b5682ae930308949df42af86d20dac42d834f055d0f0e85b8cc10a6a15b42b38c911e7626041e18cdb1036201cab88c6f19450f0e29a8f3b0972138408883c293032dac6488f3b153229921e1ca65069e42dc8a68981198215b42b38c911e762dac54c8cdb0786301cb778188878742dc660914d0ada3244532834f0ace3cec5b58a9919b61064382853513020dfc1e185a720664f6c8c883cd07aa0f6c91e8ca319b2540c04143c393020dfc67090b7198245342b68c9114ca0d3c2b38f3b16d62a6466d84190dde079c1e190ed0b6e3cc466643c3887a10ecba480c300360f0c0418c62930342dc660914d0ada324453285671e762dac54c933113012a6632e8a9919b126065328c07069e336c121908d24ea26028a6c34f14ca46c4b858c0719b6451e121908d0ea749d43a9459383d2164a721c0db27f2390a89fd38b02750c7e258831ea26f5464873d5672efd1fc61ef8603135a5bd442287f09e0b5c1c9e189ac9a3307a49a34c498c663c147c045e58bca1b225cdc63d21d12b7e33395de950f5d2431a4a5597e22aa420c8a8694671bc4aac4a1b95be28cc50d822914a92b4eaf28ab9167a08845f64a5b96763a1a524ce4502323a4a19cc3391d9510765ac824314910c4e382841d0625) (q (ReplayFast.packedGroup 6 0x2d9a1eec3dd05020d9c42d93a1121e27121eec28118de0d9c1c6885b10ee0d849d088cb0a8a20b49cd83dd079a0fcc64d8b6898df342467780bd00c926461a4899098c718f47b4437b86f635ba629cbc71772359c5d44c4987063c82063c093012a031c0648eb69473208411c4429a9da10e20f2d25705d6079200ac0150851109e1da849f084d060eb2f818293d749dc14f41e583ca3e3a410c02d104110a60128d330851208630e882092b3024c1f348ed8472083c410c27b07cd1fbe1758678885308e4a2143e78d025d9434243859b062e92081cd630206597cbac94a92d19040e0818717028250646b18d33070a183c3f7942f051e20821c2cd630cce0e1409d837f20c10e1631a86e9227a196ca75825b2846571a081cd330cb6040cb2f8439005a006c96686110c6a08cc4f589d9285d060e4ec829e8207060c08188ed12b1060e08180c9018e031405d92fb0cbe19a46764103830646741f3837f0306040c3098458828b0d7c0a2410382060f9c1c383850282156cb5080d7010232640ba41038e2e1bc402a81030ab649742148a390c5e1bb21f3c3e70c1a45821f3c3e7009601546248349225d3126118845887cf0f9c21484cd07f3156c92e43e78de2430c51c802f041253aa0c1c7170de20f9c1fc8a3918a631243188182989319ac1f88c4907f20f9c51c966318a71bc431690c307ce0dfc3358fb107e2312609d9060986301640258464980f25e438a8d0721261ad47e84bf583ba0eaa0ccc19907592f962f4907a97c32f8497c432f84be03541974be3857e49d414c4be18cca4c8a5efccfd233529861af8a6096d70d3c5b547ed8fda1b442714b13844a0884589493dadfe2dba20ec41d17dd1f7e1b880b48fbb08941ef830f0fba1f7c424893c97bb0d7c6624a99953243bc5e34a99844a2a62320c4cd099e3e04821802e856b0bf438387e31052576418e8643096e04a497b400984860bf43838603044a4d3c421884d0fc620a43e38319063a1904450826b036e0ad434682d900112f4614f804b1b192f161b890228047008c77e4ba7a242532c8984b958a7a0dd25b5d0ad0e612d4e00b90d89653277c7784aef9c6a19e2576c9a707552b76a4889a8959b0d8c68e4a9984422ca21fdc4c9098e3e041fd4a8586be0d8c63c4a81a85e11749494a658b965af4a934a4399fa035c3a682bb0d9128bea5484649393193c97c95cc937b09a483349b1857a37024c6d4e31e6926163858fde93070b9435586c893031cbc43c497f8a7a2dd219bc0df1ddd008e0148023066e37424bcc0c301921acc8494969a8ea51c21fdc3fb027525762d2819f113645449ca8d710aba4f7a488c1ad20ed22b61ea93808fe318544d847e99d56542a39fc66d1cdd1c2662987088cdf15845fa4523839a148a238c6af08e115e6230949a89531bcc542444d817e19ba21ac8ad19250d4e1af81c2866b0d8c6a24325838608161af8146838704ac5f19595015e2f840e1832500ca15e20e1c12b17c656540578be1038619a410241c3838604ac5f18bdf0df20c94aca806517ba04ac5f193770b4642fc0d991c313190c9642d9595015e2a0c5f04205866a2f720e1c32502562f8c19a9594825756540578be11486070c5f28205172a0d4c5ef86ff216e2f14333812b17b90f2e275840286a702bc3308be0840b02bc3368be0838702bc5f0866d2b2a42dc0578be12b2a24443308bdf14862e547e48b530cce2f743838bc5025711342548add174d02beaca891103862f7c30a812b0dde1c340578fc90d5a5824add94db0cca0814ab889c8815f070c5ef812b0cca2f941a98b530e06070c5ef812b0e1a1bbc30a80af1122051c1b8873d0d121a0433f8205191a0afcad884352ae23cc423e4353ab2a070c5ef812b0dde02bc40d91b10cca14d4ab88968838702bc448959512220d4c5ee81c325ca0f2c39f834b1f923414a318be51e762f14aa987f10b6e364239fc0af0fd22d4c52181470e7e22ee1b4973a8e7f0d4c5ee89112b2a070c5a9873f0e160d3c540473f815e22445f294df028d070eaca8be303860192269c6370ce50f2e97a83538c6e02bc44886bd2b2a244430783cb17c60d4c1a58fc917ca0954345941306d22bb21a9c3cb17c6290caca8b532ad20d4a1e5c0af10fa572a057d595248622ec5f181c316a601945ee812b17be051c1e580af043a290c12195cb04d621d416687e3229e5cea1e5c8bb038656545f18065064b358c5ee412b97c6070c5a9944d10ea4504aca806517ba1bc40958be50e261ab4add8d631b4904ae0a3959500ca2f7442d8b5328925d4c34485a7213e358c09580af1b4a08c410d41c397c61af4aca885b03862f7ca7e8be5064a2f741e5873e8387565431b86f909a6070c5ee48bbaae22e9c45d8bdd0cd62e5430795950ece204451783d50cba3cec5ef962112b922ee5d388490c022e544bc87ed117525e6301866517bd18063b38811109246dc1eb8601145d25a6b118f3113192576a558be49237205c41688d091131ab4b4d8279200515e632d8bdc89cf0d740a3444d9e760f6c5e2950f089912a630191b7108620a489b97411e76381c5a94353848644ca19ac4d300c90c966b1813b046208bc5f2838d10ea45043788911064a086c26885a7157a27fc34490e2864b2f941c68875228221dc416814712222f4419289ff29de) (ReplayFast.packedGroup 6 0x7069a080bb87ae288200ec01d070e116200ec737003a02ec0e0838323361b1c1d540bb8e6e00741c380bb10f203543549643208902ee1a781f70e6e007406180bb0c3121e67cf831b17bd07de5b583870e6e007443c81f70bea245a43cc70b11760e1c30f823516d622c46d4834f02da22ac7e288792dc2289a45dc7370cc20072458d0b714bd16b61c1936c870f55c439b801d11621cdc00e838703825cdc39b8009003a22ec1c389072b0a2f0caca8bd513da2e921c3c8bb0e6e0074b6083870b5a2434a2b89aa870f0d341bf83868b5b1cdc45d801d2d8216b406a80c30d52312480145ad917624c439785ac92632dac4c24929a2a22f4245dc737003a0024220870b0c3e1bbcb2f945b0cc2260c2ae9049193210a452189d901422f440794429acbe5204214929a870f1cdc00e870b0b5a03444db83872bfd16b639b801d232a50bc4ec965f2c8616b439b80090882187c201801d0cc2555c91e91511f4a363c6c590df1b251cfeabe8bd2803b00741b19599003b1cfc004801d17ae36d469e8a6b044a42dca638dd6803b22ec53a873f152e49643858009003a5b54555491d8806438245dc0090e7e187c22092591176569411294c7123a34acab893b10aba343c20196f71a6d247692c870b00120074b6a90b71ba522ee92c870b00122ed45bf801d2daa070a39fc6ef2665002600488ff24b2002445d873f025e19b48ef4917aa863e7ca7c49079b5e521239fc6690e7e35e245dc8f711fe22ec4838b930cb635dc37c891705d622ccae588750fc64c1c61482fd0486453c18c4917ad322e4a483c8ff11ee19a445d490591fa269245dc12f017a079c0328aad18b651345e988750fc60d9c597866326da37ec45d8cce91ff2f5c1af8cd291ef5614ac04009a4b223fc004890711ee24141b18c7a920f23dc483835f12fa333c7ec8064920f241c4828147121725dc1ca96231ac632c465085450d421ca2483c8f72de20d7c4be8ccf18660192004d25900123354482c35f11ed23fe92c88f711fb0d9c8fa48f780122e4c5ec8a4111ee23f48dc81c291fb2dfc8da85450a7e2ed48d18bc291c7090c47148f797b223dc4868fd900ca43345e948f7921a2f645da88f71fb22d4247bc085072a241ca26887d10fe1d9c41f88f7178614ec7d091f9038523de38a88f713ca070a47bc87f107e21f43b38ad0801323dc004959902fa2dfa004c36311ee05f4b1188f714ea347c2b6866b22be199469c834d1a76089460d82fd0e0e3cbc00448f7972623c61af8c8e91d710349c348e385a61f14a2648db8232392a466d27f00f500561c182e9002a33fc53386810d061b84b3248c98ce2544c33b471f86be29ca2dfd12d0cdd074638589e282fb15b45b5408da85623f412e40898e3e299cacb81d0810f16cc34a9508810b02141b18929010b23ac04280890dfa236c1af8934810b23ac042838d010e0234498408791d602140438904811b23ac042838d11e1021ea7e80868113021439288ea810f572c48e408590ee20b4405890511d60224046808500ca245c49b9623217e0d7c47f936312150216042836706c2238a042c905119221dc4a780852c460d7c475882d10160224046808712d64d8c4bd859902fa143c2438545119a25920bec35f011a0224416936312f623ac9d785930dba1b6c4d18c05124e2592042c877129e20b40428089011a588c47f9363121623dc9d786dd0b7e3fcc680817c91ef0234044882d11fe4d8c4858599101623ac04381c3090e151447b88cda73602b423a83cd09312326466835f1191253e48b894f10ee202c0468087090e358c47b494f90ee245c1af880b126f358c9b4896491e30d7c4d148eb91e223aa30dc01b0c363d3c57548eba8f623ac494c35d11c5245e4c5835f122d24164ab835f11d523c647893d9125123c649b899b125223c4485835f12f523c65b585670ada42dc478835f12bd23c64eb882f1046206448288f111fe13042d495f5129e4b6a4afc9d7105e208c40c896b12e6257c25d85a92bea253c4c5865d1239275e044808d26c644ec4eb499b940a08140954937939a24a6494835f13352366a2b80c690b3588c1ab44ef899213142638821024e00ba1abc9370a160d5c03287211a4e29c45ff8d0b182e33e427786fd10b21c9c691887710fa202c300848311b234925ffc35700ca243c67b88df2a7529c628580650e42349c1ab8d212a763cea285c50b2c4629c41ab8065299a019455f8b7a94e3019419a90990a1724dc1ab850b28a20fda49bc35d06c60d5c0e18c6f16c50cd60328937066a468c1b19525121e070a19ad1a3126e0cd40328a711a96243c6944a7180ca549449b8065066a0f7c42c890f183a3514287836b08622424a7793ed0a6a169caad493780ca0cd41ab861f126e346c6888c152346342c2a291ad10ea450463a8bff2ea6436c2d38d0f26f23454a338a7098e3427c3f5493786ae0d8c46547eb8b3224dc8c7821a866b0d5c0328dc323461fac0e1833506c6348219ac85906691fae8d187eb18df31bc1af8c71121e019463b4c7186c631be032890f2a411fae03283570fd627165bc88cb86ba2d8a3f5c06506ae0fce1af836318e90f766378cef07ba016c140861f04690f761b383dd0502216c1f9836116d216ac37b87eb07de2d821f9d25707bb0f741408c6f06ce216c1b093a11fca)))) (q (q (ReplayFast.packedGroup 6 0x4d8c36884c1187e2a54b53887289d701f44c2896f0dc21c4c31988c883df13ac2b740fda47203f437087450d0103f603e898512de1b8438987150dea02f406587210e6e07bc33f84671186110400480fd02fe12143a883692c460c943928f0310ee21d441687e326c647ac4b340fd81961c8403e8715130a25bc05e86e10e262324461863303de19fc50a8293115613346b19239131e18ec67f81eb075a03f40ce498f83ce5e3a464c721119204ea4c2c07d1ac626124c5cf751bb126164c296f100f92616065807d0276551c8e991aa92c303dc2f94387870e05ca45ed26f07cd07be3a288bd00fb02f4032807d070607740f7926d0ec6454c0e486d90e9d07be03e81dd070652040f780cb1db64db4b6788ba80fb02f4032807d24d925160d0948f03491e1e6f9891b1e7501f60f3807c8d4b0e8c920407d80fa1c84a2d83ab26da3404a9885c9ac621d3a03ec1e70b92029c056945b00fa032c2e0863b904218ea2e4c0cb0d4a16942e4819d00b6250402a88ec8c7711dc01745c981961a942d2956d0b83492c02d407d9a0233fc05080f301960e9403e8d8d00b507be065944703de170431d938d0b92340450583aa8c7707bc2cf95268b83511c0658edb0c7617041c0959f271a028c8e545c18e423b6c31d85c103de167ca23923512c22c6a31dc1ef0b3e511c1c18bf512c2448a2e0c1ef0c76511c9c685c90e92035c05185c08c770af431d45d391165b2a27bc74d128a33fa065c0cb0baa174c85f80bd00ca13dc936945b1a0113de06590bf017a01940f385990ba60eac1d6892319fe49b470d80a102ca03ca065c0cb217e13dc3c38edb130707ac05f94611a0202844f587ea8f0f13dca308cff1a0e1d44371878714cd13de23c84f72cd5230eab486770e2638c245ed77b0755040e0818adf2f020a3ca1747f3832e59723dfd58f03850c8640a8a3683072d6c1218a4a8207358c33486670cb625bcb78813b0306040ca2f813d217e1fcc3df8d610ade1c5c89e8d7304b6230c72382ed24e6529c5ce86f11ab64bf43169173064222f2461c5792339040e0c1810315bd060e333896f06a2196ca1e919d0af204ec33486670cb625bc4c189851186517c09e829f0f7e0bb4939935d030526164c6908c93074674334866728be04f49d2968c92df3e1c56f496790e62d9c51f973b169d25566b1813b045e1ca443e887f0ece20fc5f786c50be217ac16681d30b4e1faa4a3d211207921ce5ee8bc886831cdc4aa8340902b509c5a340b9835a0a9c48887a901711efe4598a9f15522a4452a8d7e8df7588cbc0860f0df6315c31a46fb8cce5a34334865b0de2594ca17905f20aa1fca366c0d101aa0e0435596868c8f0d8c5678ac715922afc56243f78ade356a1b2d1ed04a5000632f800128be1efc6b1945f0cbe0004378819710fe0d7c1b28c8912ce327464f836318ea3f6465695d50c8d0d96000819710ee0d7ca2f865f102e0d8c1fb865b06c90fde0cb8877102e0d7c1fb86f110fe20fc43e87670d9a32bca9291d7275e1a2415792fb0bd616bc65e46cd8de21becb34895b0d991bee378896f0d9b25ec323d3af055d0fde36686fb195e21cc5c843659972331cb34889884fb0d2422c40018cbe196c2b0864700020d945be8b770a8259e451b40018002196c2b0864715822b2456185411029000669983f70002183489f89f304f9191e1fb90410003000430683f7227e1c6c0cb887f107e070cb2386470386591c0cb887f107e17ac30683f713e6070c00085a72c7a165426289a10951191e5ed963d0bd500060cb887d0ece000497d97390d121afc2b040018c8e18341fb913f032e21f43b38cef00022b044b88a18800308bca289113000120568da8a1887ef358c1fb46e58bd6070a1fbc65b07ed171651a897116bd0fde2b096f107ee1c6c0e1937b0042065a1fbd6f103864dec0cb8877102e0fdc2e286478cb615822e2c87f107e574c5d98ba32e860f5432f8b9087ef2f3c5e08bb12cd22e7a0cbc3f70e4a1bec0cb83410df22f24a7e90c487ef0d040cb87250df60fdca7e8a8487ef065c39286f90df62f721a0c1970e4a1bec1c68bcf0e520e340cb8341102a30843928fa10b890d06392838d0df6065c4fb8bcf06ce2cb41a083631a6a35241fb45c586c6251a1a0c197071a1ca45078646832f468c3948341032e14622abc5452a490d062ab85c50681155e0cb87250df218822a4c5491e751336118950d02750d06372819782820d242ab87290a6a1c9437c86f5071a1c844c88fa91b9610c4a259577131e132c2668341222a437412b916d00fe065a372c38d20291ab636f87350dca582435694fd191a56ec92a848b2951021604292ec92fb02144e9497b810a47e24b9c085241925ae04289f892cb02148ff45f3810a17ca441c08511051d7e042875e92bf0214a0e4957810a48523c4c0850f11004604280108eb302143ac4755810a1d5205cc08501711e0e04287828f0302143c04785810a1e123adc0850eb50b7e04282de929f02148f148db91b63b2249bc4b50e92481a49ad0e10c664192493cc89124e322a498d6f10ce90ff61fe89888fbb30bc12d462987be08943ee86d30daa18a4ab384e2922f47bc5f14907aaaa0b341d648bb8ce205f433948b18e1e13342974879a05e356230cc55b1a022ce4ae7438783ce5e120fbc9930ce1) (q (ReplayFast.packedGroup 6 0x1d9c3df823b0cde17141ae832084771bf4393887f107e21f43b3836312f64eb2044c0890e4e21f490f8e130ece25c4aa440898df2302c5ab4021802a1ad422c80d5213e09e4a349691251654e441a401f80fa007c06588d3011200540e3401f8042005403e87bf0a8a00140cb887f107e21f43b38015003e4eb20f6c1df0206032a0efc0cb00fa00540c141d18a8e15220c1d5250a3e060a0e3ce05038e0d4c28741c79c0a549448781008307549470289092a760f34945810187e6271203ed1b90b3e4ddc03e8721025e11042cf93770cf101f6002807d019644f47cb800504765bc42cf94bb275e516c02081df01ae463c0508d8c80fb08ec2cf8593002a1c84443869f136e465403e874b2d22172c9da903703da22a436440cb802a116203ec59d110e1a7c3648a6514862ca499f8a53150224c2002c0050db24eba010c0152a49001603e800501962dec1b1802100fa001438580cb0dea1c9c38b8b7b06ae2ee4044866f10fa1d9c4b88a3c81971c5c03e8357000a008438987150dea1cdc06581010e4e21f443f8767107e060c0e381c317ce2f1c5c186bf0d8a17ac2f88c530d120b3416a85a70b52074c0048c71159d071e03e80050e2e0d5c0c18d4300fa1c5c1ab818302021bd401087270196071c1af8c0910ea1f8c17e89fb06c61a820e3c00506c6344a0c1c6f5004201f400281010e4e032c38a81830386271443f883f0bd617c40d7887d0ece21dc40b880b0d7e1b143448a0d055203948bd938711ce2df42338783278a121c89396728307032c03e86f500420014080872710ea1f8c43b88170e2e1c540c184e106c60d7c1858c75038e27ec35087be838f0d8c49c86a11839060e09d821d097244a426d83632e863432080c71700fa0d5c08080050ac2022469f415386ba2db2080c07d0e2e0d5c1b18005261a001404495a281971c5c03e800501960d5c01087150dea04043938877102e20b46b195b709be0f340c181531a5d060e38b807d06ae001439f410180fa00143df40cb8dc21b8c4fe8743270501f6385807d019619bc0e8870b0e2e1c4c5f88183287a42347c3835081971c2c38b871317e201f40c18a4b177e1c545e681c300421b840658ad505a604045d781c7105e218c360868913fa19fc58c8bd8838f292c1698bf10d7a203c3e1927b04d62fac10e8c5482030b4cba28c3d17d6218443188170f8645d413583cd043a4672065c70b00fa292c3898bf103862efc38a8bcd0e2e2d6c01086f516e6032c5f590bf17b216a407ed6450bd60d5441d87e72e75032e5b983010972180cba286d7264e2eba03ec20500fa040406580fd004242fc385974f0e161c4c5f887150e6e53ec0e38d670011071e38586e10b5258b4aaa952d08ce0b3433f8745247104066b1807c81fb1c2cac840cb81961c2c64b40cb80fa1c2c08189ce8113040c37d407d80fa1c2c4e1407d811201f4385871317e223cc06584b92b21032e385871529f5022638587171e3501f6385970880431c5438580210e2a1c2c4d480051599008638f89a8802b01f4b78800580fa261437880bd000a0084044865f1156118c22d860f002a18e46cf8f80811301f44c28005017a008407e80890de2183c69980150c72456cbb88f81075a262c2678171064a1a942964021804203f403e898512de032c394887d10fe1d9c41f835f028e0404067890b19a504060a380fd011201f44c2896f003e331a010c07d130a070c4b78561011203f405e964100421c9a07ec089017a01f44c285350c1e34cc00a822f01fa071c35186f107f60fd4376810109e9071e39096231ac103f603e8d33000a1c848d18c070102595a00ac98500fa183c266896f0de2032c49d919d14765c5cb6786ad2a89001603e898512de001407e82e9038e39a400a4219af0a05ca0f7cc9d06be2e820e3c63100f903f603e89851ac603f400294590112032c30781c719fe02847e0410daf1e4fbc08641c78d6611dcb5d968a81fb01f44c29459000a0e0c1c08089073e07ac49081c72eed001691c80890e9e172403e937701961c842758f910bba03f41d481c902d200140f783f102760be40ce400580fa261404480cb1f220ea40b4874f0b9217740e68613043204ec31a83ff0c22001210cc08901963e441d481690e9e17242ee81c904320672275c98505d20b8c044874d0e9e172403e80bd12de52047e88ced004e023c04a89232886197c4a98633092a26ea07ec98501121d3c2e480bd00fa1bc40658f910bba03140e6817501fa36ac27586319ac604ea275c6f10c6206ec7c040fd8112032c7c8807d130a1d3c2e485dd039a05d40628613130a0ba404480bd00fa25bc37880cb0c1e5b3c49d84cd037639a4017832725fd022603e898512de1c8437186e10e2a1c4c46480fd05d239a42758677011214d400a8751248211942bdc5350e42059427a8adc811301f44c2871301fa0ba44b786e1119239a439084eb0cee022438a857b073a1ca443e92430ece18ec2328751942a4bfa352c72910fe20fcb33463b8dc21c4c4648e69059a0874036827114d618ec3a186808c770b343a886890d8115ee87a8089817a03f404494030d49022603e898512de1c8438986e10cee159406587370882002407e82e9119239a405e88ab0e2a1a0400a92ff0d121d0c92084670e52057443b887d011220b4427817f0af6) (ReplayFast.packedGroup 6 0x1b741a483f91d0e456c713423b8dbe04dc09983a103da195437886ef0dba01b411d834907f205cc74387ef24c508ee36f813702660e8411d839e87430e8c1d09390873f04cc09b83491ce908ee099813704760d2472d423b81c200dc0f686550f46169c09981370ca24bec18884fb0de21b7c37781ab026a45bc3ba807508821fbc59d8ad32a7e598a0ecc6f10dde08d452d41338de204cc11a81d9073e04dc0f686ef0de61b7411d83fb16763b6c0328a9b0836573c6bd85a70eae1514afe43fb87fe3a1a11dc6f10dde156c33c413383da0fec09984fb0dba405c2ad823a82670fec0a5839f0de21bbc215855b086a4914767842f015a04ca215c3fb026e052c0f686dd254234021fdc1370de21bbc3f742e38e66247a0ecc13702960fec0f682e305d2076421580650de23f8a0ecc6d903b110d609b81ed0db61b6436e92a10c3110ae3778df887ff13ec37886ef0dba19e480b855b029e29221fdc137073e1bc4377823507f62cec743839d074657ac891813702961ccc36c8fdd0a0a03ac4a243fb8de21bcc00f80652d5d0e7e09b86f10dde010411a8e91073e2cea1fac7330de21bcc3ab8a9b1dea1bc4af643f389da21645824137826e1bbc02343d18dde0d4476083f1008238348b183d10db62cd47208f6b149e5b74767826521190fc61e886ef06a21bc437982351d0e2cec7ab8a1b003e5b7c569836f1d8104de09b83d19fea399209bc6df026e0aec15c94ea826f0f4402081411d8e1bc411a8e910dba07b480b80af232e229cac48d950de21bbc3798b3b03a204dc6cb43d183da1b7420d843107f107b637886ef03da19c21e3c6db16690f063788f1886af07ec1329325267507b60f684fb0de21b6437786dd0cea118c22d852f047705340ac88da83db1bc402081ed046a0d5c377823b00820e7e03286f124d907b61ab81ed00821bc4377823506a25b748468e8704ca287a1abc1ed00821bc436f86ef0de646fca758235069246ec00f823b96763a420f6c041047607b42ad82d58de21bbc33a423b85721b6436e889d01de0064012808304be0bc40a091c9125e0dea0f6c2b9008207b412f41f79cb2141c72241ed84fa1b7c4f0932d2711077e090811b0572010450b87330de21b6437786f30dba0a048b18f6b1c1a195cb0a8257005e3b1c0b4814f0bfe1e7409780af0b1610ac23286511c5e26a4587874d10d63fec71b882705421e5a097c4410835032e13c8b35053502ee09d862f012a1bc4298916907820f1c3298655146645ac05d8e5f005e3dd40dd907f0a2e086a05dc017246e0c22057c1ed015e07dc70380ba815f02ec11d8435015e04ac1af83d0815f02bc11d8bfc815f240c0ef82d511e216ac16a80af01760d7c065868926aa119ca72954b16d620b429a937e819702bc11d812f03be07dc05d94e501960d2c1f493551ad243f2065c23b086a04bc0ef81f7017653941a592e507d255c4afd922f0196439216ad4e1047610d405d8b7716d614d4ab88352815f08ec0fb80af17322c340578b9906c6340c3ff82eb117508ee16a80af192907de05d86ef1e620d5c05d823b29ca0d3c32e843503ee22ccb058367044a42dc38686ef172e176c83494312496250476a84d52b5e08e479c805110d63dda1abc0bb0476539432e84352c162dac29a83530b4a4b9405d435388060704af342d58cba02ea11dc0af185a07dc11d80af1b0a1c0c05d8b6b0a6a02bc6be8d850dde3cc4b5b8d7706d25cca11dc0af287d07de0578c951f7e02ea0fac1e71291077e4e680ba831318dc8a340af815e062492d40af83be226405d86ef015e53945b5853503ea3cc45c08b9283eb02eca728b6b0a6a02bc0ef86ef1e620d7c44c8b81191d02be0ef81ed1132081405741eda79a02ea0efc881031202ec377866703be539446c82eb24962504798915311da014402a960703ba07ac61a41df9166220431b94e50176199c5b582eb2df624a4a1589808313539405d812f01be02ec45986371b520d3c7b8908c81bf34cc7e440cb99120f7c64540bba9ca02ec2cf88810502373c9bb843500ca037c33c40bba9ca22040ef8dcf03121bdc1ca80bb1132032c21a860f1ac6133402d8725045e21fc41f81ed038606cc5c78c670bd61d745c941ed9b9e0d7c157895b1e9a1a8464440cb9102077c0c480bb1132373c0328341032e032cb2581b2819721dc416881703be2204065835f124e322c46889f5191d032e6e781df1102062437b81c3171e2e6447a8615171a319c4fa8b9281770a040c487371b9e25bc21a8065032e032c43b80bb06be070c5c7890f1719077e0f681df038507b61af814703bf468c5c88dcf03121bdc8084189a9ca373c00a925a81bf0d240fa894929b9032e6e78197231245545418b11160e2c2c6028c67161102ee4938b608113037c14582da80fb022403e835f12d901f6044836726160d3c03e86bd0e1607dc1a78f3b16d614d40f386b70b4e241a044c17d00fa04bc1a78bb92ae202ec48e407d82fa19741a78089116626fc6b28fc900f9022604490b70cba42cca4c90b70e1605f432e8d73069e51aa044d0b70e1605f432e8d73069e322c657946b196d01f66d48189184d00868c390b520d9007e03e801f06ae005470290bf03be007c0658d631042008412c8a5d002a1c841a8908d00fa07b428c80610e42022437e872710fa))) (q (ReplayFast.packedGroup 6 0x213c0ec8a9d1542180c3b685090c7d076600186f10de6007c0b18ded0d921a2437786750306535c379801f00061b2434486ef1a320f745148f7d151a587c54941838de21bbc3798ab7003e2ae4b0f91b9155d058e001869d0d91052e03c80030d921a74377812f00061bc4379814b154e2aa451f8a95003e37b447a8a8b06ce3df4512414b800603c4a1582991d221bc454c412f8e661b6436e85350bee04bc094852d05423a4429a86d90dba04bc094852d0de61ccc2fb86ef00f2000c6b086630de21b2411a89411cae11946188ee1015a3632097c7330a6a17dc03c80030d921bc437786f31cc63ba40978e53023213ec27e8d611dbe198c259843f1cce2504748412f829e3b1a044c53b023101e603c80030de21bbc6df86370296058c0978e251d4e3a5c70880890f6504be3778163029636fc31b807900061bc409782351bde07e47178e111d460934044d2030ede022403d416380f2058c099414b80063af40a5807902c738bc1338ea28297052c938820b26ae016402a80310de208d41408e2f0e66126c37886f31c763b5c53f84411c85052e0018ebd025f38bc03c8ea31b7e01e40788e91006e18dcb8792030ede04bc3de40f181e2052c71082671d05052e134850281e3000c7128e8504ca3a5a03cc6f10dde19c47178655025e03c4099807902950226220867880f319443788459072a08d431b8eeb1dbe3a441548269006e01e43b787770fee1f5c7c280891dca10b471d414b8caa18dc328814b1dbd03c67178edf0ca204cc31b86f10dde19e422080f10297000c7088eeb2f163b5a078c00301e20a7c2168e911dca00dc94f80788267000c75e40f180b2195a03cc2690401010622080788027058c71580451c41000e00980030de21bbc36386788027000c37886ef0cea004c00186f10db61b643778679008203c432c8e2f0de208d400181330dde03bc04182e3003610dc7488d951db62cea078c0030de21bbc33c8041057203c407782e30d320bc476d834903b103c671780138266000c0a580130e661bc437786f30cf2010411a80f12e963a4459d805b0c8e3d5a0a5cedf000602bc09987330de21bbc3798447088a3b9c76b86790ade100c02085e708fe08d4078814b1d22125c59d83bb1d8e007cac6816f15a6394c73e969f048d004e3788281046a004a0b1c039006e3a2a009c0130006058c8a88e3a82c70a040098e2f029738ec078c0030de21bbc33c86c70cea04cc39986f31d223b1c07891690caa48742498ea31dae099453f40f1800602bc37886db0db21bcc76f8659088a0ae476b926b2836100c1ce93310f3200b4796401381e20a0400982b7000604cc39986ef0de6052ca0d85ff1ac20a34749414b83b2000c05781330de63a1c76485471b7652ca078c2810026025c078828d1d0d03c615b8733283605a40d240139d5a0a1c74840038296000c00983491d8d000e00186db057e22fc34040038476058c00984410e661bc445d80410d8e378c11a825708ae03c41a4800281e3004c0b1823b0e661bc445d8de304ae115c02082350d8e110407880039c4e42347628ecd1d0e099400140f18266058c377870901e2004c11d87330de222ec6f182570de65d5c29a8041046a0bbc363818308821b641ce815d02d21d340fb80650e46016c43b8817105a3a4456983f503b611ba0fbc6f1046a1bbc59d81f71d063a2418a8e5884af1bc445d8041046a04cc77382a11d2108ee0b1801302661ccc37884631bc622ec020823504ae0af400987331bc608ea15ec6f10de6076476480651b71095e1a48ec905423a1a0b1cec700261ccc6f18013069204cc37886ef0de6058c22b8ee71352077c1af806514e5058e009839d01e204cc36d86d90cb21a2411d8257057a1104232816302ba39f47178ea31da2394c73183150a0d0af637786f32eae3b9a12bc66302660b3437886ef0de614d41508dcd03be2844232423ba686118c77381330dde1bcc36e89a90af61c7a0efcdb918d9060e00980f102661ccc37886db0db21bbc37980d101aa0b9c15d82b9057a22ec22a874d247e3b9c2f189a9104e081204fc7332551004e07887332552060c15c80f108821ccc37886f3067e0bdc0098e910cae027c0e3823a80271bbc378867108b20ae47b58ecf04ae38346738133043a0a8414e81df00263b1c188920b065a05a47268e771c52141c72e40139da6004c76441df86d20ae439981df09b10cfe02084588307060c379801f0475060e0c184410de21bbc1a1804119ce19c47b58637067e0f0471786ef1d8e3a8c7568e3b06a207fc1558f2306220d9219fce9103060d0c02082f71ed603c46c4833f07a10d0e0c180f107e20bc4935833f8db21b7c6c4833f068e053cbc2418388b20af436c86db01e21ccc37886ef0de6010433884550bfe060c11d40f186ae0d0c15d82b9073e0fc402083c701e10e7e36c86df250d0d5e1d18ec685431bc437786f313522acc15082251b72379a1a1d197008203c20fbc6f10dde08d459d81d91c4239cc0b4815d03ed08ee3779060826f1bc437783f31d8104ce0998141026d07b673f8ea51da63a4c07082b106ad04de11d8133026e07b436c86df06860e74b6b423b826605040f68655026604dc36e96b304760e7c1d083491c4d0e8639986f10dde4d0c23187ef22a22cec24d8eda873f07b432a8133026e) (q (ReplayFast.packedGroup 6 0x59472a85ff03a101e6763801302b201dc76380a31caa011c2d386f3003e1a2400987330db21b74a84845b0bfe14bc610407780ee3b1a023cec70026011c03c8171012a1bcc00986f10db21bbc36e815902ca50d472a82a103be1b3c9bd409580261bcc057807703a202260b28e5480f3004c3998111034a4544763801302e2044402380791dce1bcc26e88271e7501e63798079104e3cec04a80891c9d028e0b28012812b118400940798026118476c407782e2004a023cec700261ccc0b885f8804f59c49ac94c2802701e400186c9025e011c0e7874905920e4c36e8013004e0fe40c14047808e004c0ec86df0dde01dca75813280ef000c0238eb503b23a6c1528e2901c6052c0c1844100f21af41ca88cd05c1011e0098079000601dc9a486ab008e0eac009812f00060de4b7240478026076436f86ef29d6011a03bc0790306004c01380030de21bcc03b855503c61b2423285c7012a08d44a08ee100b23634052886c812b060c03b81d90e6603c46f186df00260764a758a4e80ef004c0ec86df29d6060c009802700061b6436e81f307560e9c0b781550a5d004e009812f00f2000c39986dd0d9202542c78076812b04bc03c80030d9212d404a80a3026e1aac3a485d501ae058c0ec86ef073e07c402341638006060c03c81370d9204bc3a48095096a028c2ea86ab01ae076401386bd0db21b7c37780f3075610b423293ff2dba0d447618eb31d82423473a8039072e35b209bc09500f2000c3648183025e04dc49b96d9134d04de0b1812f00f2000c36484b503b21b6436f86ef29ce10041d581cd068e0d4409b416383065b6409780a30b8601e400186c9012a21b2051c12f00f2000c3648077896a060c39980770bb64b2c954407780f2000ca17401380ee04bc0098585039201e4001942f0bc901de09780130b0a1b6401386dd03ee062c29740139c5e01e40c1820100ee07640518013000607b409781c90d923d14013846502c613ecb6c942f2065058e03c81830de2076407886630dde07dc4398aa9147e577455340a3840201dc09781c924e2009c0c1812f00f2000c3648465096a3d14079942f0ab648b203bc2010e661bc4379823b00f2000c0c186c90d1238bc0ec80f1004e110409785a70d7a01dc75c8e9f1d1a0a9401b89dd0502058a03bc00300f250bc09781c904021b247a28e2f1c2201dc051825680ef07640788183088204bc1438289076a01da144c033006e38da03bc49f00ee489c3b784fb0fea505c2b8846c850f07640788183088201e435e80031d763a847478e39054a00dc14589dc84af000c03c8183285e04bc0e482010d923d1422e84410e661bc43798053031e102c2ff83af206640ec27d85711dca127c40688c48477250493884971dc1080636d8684818b1ccc0488095018a4b220fbc55b030507ce37886ef09da142c58241d9830604bc2d3807900061b2433192b90d1250ac14c8e9102c71bc437786f31676007c0f94027804e38ba099c3511d81009e0c184571dce058c0c1800300f2114c22b86c9025e1bc409980270062004c6c681f70469009e099816309f604640c1800300f2114c22b8e110d9204bc37881d90ede1e4401382351ca607dc02a8d8c83ef025405680a125ba174443640278266009c03c80030d921a2409785a70de21bbc34f867d05322cec0f9d50915a5009e099816309f604640c18453004e04bc3998e451cb24094735949d0322126a0ecc18300eb110403a41338306114c099818300f2198c36d942b0d0904ce0c1807908821af437881d9046a0a0409980391dad07b60c1844100f21af4099c13326e23a8a0b1c183000601e422986c90de2058c1ac894103b3004c0c1844100f21af40998ea31d220a249b84027825e12c40c1844100f2000c37886ef0de6073429386c908ae058c1ac8941004e00ac07881490622076449b8ab3073e07b20ecc09f03e60e7a0c1c079015e060c71781d9030602bc71784471dbd076600186c91c3a5c420c1ce2f030604bc03c80030d92416c7734183815e060c77186f10de6100c76b4183815e503476f86f10de61ccc400812f00f2000c77381830bea1b240ec8fbd1dca0ebc24f820103ee3a42100c6f1128107de0018ebd08fe3a043b787f508d5076673e80031d7a04bc37886f3077610b4af980f31d22269c5918ed083071bcc3788ee708fe04bc00186ef0ade146c75e8e6303063b941dd842d2be638ec4de8e908307000c75e80790d9213ec37886f30e662004233849f092e0b5432881831d46069c4414183825e12d403c86a70146035a0a5c0031d36099c75a412f8296398c097815d1d8d04be0978ee6829704a403c80030d921bc436c86ef0dba052ca1a87a30c9e19d20a5c07900061b240a5821d03060764377974c83b31bc4ba895db0d3a21ca0c1c00300f21b24378814b1282058c77485091dbd058e25992ee829704bc03c80030d921a2437886ef0de6052c0b180f10ca250ac1ac829903062cec00f8ad30eda142475c82691c59060e74a85091d19058e00186c90d121bc437786f302c619d40c181d9153e2fc430196f515221bbc0b18bf100061bc433a86c90e6607dc7768e9508ba2cec249867d053107de38286f30dde2a7c25c8a4b00061b24344850924920bfc53641d980061b2434481630dde1bc433a81830de6007c6f6872310fa) (ReplayFast.packedGroup 6 0x113c87a815b02ce3e9c08880b3211a456c0bb856f09f640c485d8fe101ca0a9407b81ab0f1212942f5906283c743d40b3815b03b205b42f380b322b6588c00f8fa7255e03641d696e721ae42ec8188fe12c760e5cbaf4183a1ea076409580af030618cc91e418381e2103c39096230306007c0fb81e310fe20fc43e884f10ee1f6c0ec821d02563cec2b7851d0a26080436982fb05fa28cc6238c4b1df23112100c30f0222153c0b941f783b20874394887703e604ac0ec862f2c4603c4394887f107e1c842b781f70be2000c08881d302e63dd428a41f786be0aba0f9c5b1225107b6001873483cb109437241e3803e0e34480872483b318c409541b3830619da0c4c5970011060e09587212c46007c09e4145a2a248f2095c0650233000c9d7885880fb1a7c3a5406580ca381203cd1ad14d101de6f491c11985019603c807700ca2bc203cc07700ca01f405780f102321704390812b03a201e2095c1e7234a079433c4079800602bc07891ad10ea450443b8817023201947cc80791e62366479d887b0011046639080ad07925cc433c40f180064eba03ec01519d101de00a806517da02bc1c68877102e01da03cc00305d62d24798800880ef000c39a96231e6216945dc800910f62ea200ec4792edd004ea0589c6801323dc078811916d614d4004960b216e5adc79d8da306d201dc1ba801d24b1002603e812b023242dc55181192d6e0d3c85b8079001202bc1ea84d701e211fc5b58535002659a440d8817100e20e489a90e1080645cc32e8e491bea5b8c7f085eb026f1424874407d81e201e408c8013001202bc62c90b703ce0d3c62683ad2cd222b4166881b24b21d9c00e86c500f904ae09581370232004c85b834f03121974439413780f2002405783d509ae11fc08c8403069e4382095c079001202bc1ea84d708fe0464b34881b03ce0d3c3b383ad059a247408c80130cce19743a9908d04861b146ff40f1a7b2046203cc079070a358c07881190026002400e81e7069e5adc4ae83a5223e06443b140dfa47a02ba03cc11903ce0d3c4a4957111fa2e92009c119279a04ac08c80130cce051408c80130256187c09b80df030621a4b10807881bf046400988f701be49620c1c83f023223dc5b585350be223dc08c834b03a60ea41b480130256187c09b966d00f30d7c03c412b823223dc0098667026e2dac29a834b121a2f5c7e492592cda58841b488692e3e0ea441f854f0255004e09b8119001223dc057957103062f4c5d283d72efe212c40e81b3176a45dc00941b3801202bc0c18bd3026e046447b9571174a0d2c2af8551064a27b45e14183823255c41af8ccf1942060cb118cb08307046447b8137001202bc89b90b7197d04de08c81830cc204da0c1c8ff0232060c32e8136830703c447b81e70006046400488f702e20d2c5b58535075a0b34b1193af03060d7c1a941718006454a004c11903b219b40b8855916d634f40d98d39088200240f681e303e634ec993957883e7199408c41e3823207642ac8b6b02e219b469e81b31a72343c2208009234654941ef957903c507b608c81d90ab22dac57d41d9823219ac08c93cd03b1078e3328d3a83b30764220800902e204640be866d1a5634dc3328a751a7a16bcaa78d3a83b305c408c817d1a71073e0e1854309bd06ce3358118830702bc30f8119196225a41e1411982e20464a60417186ba0d8c5b441639506052e001814a8233000c0b1915323be0464032861f00b628e402880550096079c1a4838682c7000c8ef81190297187c8a98eda826f2f541af8cd08267474c097c60f07ce577ca028747080d046607889050232477c6b18281002a496437b96f1071a21dc43e887510fe202c3b39141107e04bc099835f12ee32840a386bf0d8a5d0c34886890d261a2c16c938719a2197c23380af090e24cc1ec80990b6a1dec3c1413390fe20fc43e87671ac649645d297432c422f5432f80af03661b941ea842523462ed2097ca4106be298a08cc96f11fd03c6667835f17a503162a286a0814b03944a740a3ad724eecbaa409f8a6e0dd204ac003229102261ed80ae80fb316c3338c5c80f3333c3338cd280ef05f4057960b1e7642dcb058db11b46199c32e8db51b6601f44bf9258808f088c9fd4013a16e2f0a001c08900f201dc29a80470026000c39986f10db61b6437786dd1d8e05ac0b286c90bfe116c338852f0cb20a84059821081134284009407780ee3b9a023c0131d8e05c47738ec7002605c40b28159011201e422d8e510dba1b64a1a816b0e6617e402386ef104e39846ef408980263b1c04486f1046a012c9ab8165000627ac0ac80e7286205ac05980790db21b7c4d3834701450226763801302e201e4009845b01123b9c08c81111d8e004c399816b02b238fc10840899d8e025400981710111025603c8ec700261b6436e853508b605ac0ac8165013e14bc1508e4480f3004c8a880131d8e059403c8733034901e6763816b0025011e763801302d6011c25a86f3003e01e44a580c480f3011c03c8111012a028c76380130102056425a86d90dbe269c1a382c701ae072485540a380260204763815902e2000c377976706f22bb204ac079015e0254763801300061bc437781711d7e19d48a892eb0c6e194471e8e931ed23a9204ac541023101e676380130e661bcc03c80af02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0788615055e488438d821111ba20841a1861511f20adc05380bb00b6501c02a827e817700040e340139bfa0006b78865b0026000432f871b1ac604ec086823102c65804265801f080e05bc327889f05c209f405d416f89961c840f88cd682c7358c09d810d0462006c00c80130e361854b9783e70586231a086cd630276004c32f865b0c2a05bc0868163117905be09d8d330002197c057819710fe20fc8848721234608bc7c0832503a2078c219966719ad04368e983ea8027196c05287210026076432f80af2c465bc40e8872910fa21fc403883f021a0d440c181c30be2074c0bb8633247a583432790bb20b2227a086c16f03b25bc432f9623003e1c840f381d5051e043491183aa821b05bc39081d90cbe588cb78865b1ac6075413c828f24e2079c31980af003e0744394887f107e0784b97810d0e3219340f283f7270e060c23e81650056581a086c16f1ac65cbc0ec87210cbe588cb7881d5051e49c40f38231045e18cc30a824f06f20c240c2810c849f079c0579623003e0744394887f107e1c840f283f703064abc0b280bf021a581a0f0c231045e18cc69986150b32086c25781a11f024fcc45c861b1bd507566b186331a66227c97f8d6b2dd21ac4327864d064e11f419592af0ade0ed20b7c17103b218cc1ca96f10cbe588c39080131a6605bc0ea889f25fe1ac4327864d03c24d840578599231e3f9c106823b0696161c1fb9151034107c62be81ec83c307840f8868683ab079c0ec820b10a649c41ca94bd02df076410e865f2c461c84b7880af03a2474c31980a50e5221f492186152e5e0f9c105927124de214c02583f7247a0ed454784fb02de05747d98a31035636dc90987a7100a075419b827083b3197c0ec41ef92f633aa0b1c62f0e4219dca2091d3054200020a5c0c717da031c674413d818e49b200ac015024b031c70240a5818e049493e9623003e052c2f3872102c602bc09e81d1014a29aa0b1c14b2c4604940b185452249058eb1180a50cd229aa052c01f02960494394887d10fe1d9c41f835f115e29bc1b386bf0d8a17c42f585b30b6a1a4c1b180a4824b058ca2f812482c7031c5224125818e291400f814b0bce34b452691ad10fe20fc6b1813b0bd6287409285a7045e08c410d8008825751f4004411981e2070a080c4c5098e1b9c4ac84ee818f588c08c81710c3e065c43b8845102e07bc063816302021fb495a8b27061a04ac5b3410182c605c4080416381e207bc0b18171018e065c43b8845003e0aa46548cad0682329c1b9821d0c560f8431286050c0e1b4430a8963102e187c0a3975b18ce13840048b63022616643ac834903ce1ed48c7824f256642321b9c17100b50aa648780f1028d031e0f780c7121e052e0788324818f052c1548163003e031c0f7819702e2187c390837306be19bc0788341064a2eac7f286151746319c004805b12821664150934b014e491c8c780cb0f350dce00f817106be2ec2154c1ef02e2187c1548abf06ba04ac84c42a982e22aea0f7c2a902e207ba154c3ff02c6065c43a914110fa1d9c43b880b003e052c14093d501e23cec35f86c50d120aa42008bc111f62d9437b869126aa119c2438483240200fc04c87790f020dcc2da94ee8803065c43e876702c64f540a5952501e23cec35f86c505520b34344839507fe007c43f883f100e21dc405884505020d7c65e86f714464d5423384870906480404b803f01320a7c3e9877d043a4d3c3db8607049e21ac4a643ff87fe42cc65b43ff82c6007c9ea83411c05058e0b1819710ee205c1ff80af06a6002461b952487ff46e40b881630c3e071a1fdcca706be2eaa1fcc4971baa124a1fac59d08e64b0a1a3cd87068d0fce13d8f00866b151448d414b82961162129c3530011093e0cb8877108a4f1c43e876724860c441278253059e0f0c36041e98b12002208ec5a30aca0fbc2778821023904ae09591a3038d04ae2cf812b2555050634283530a6228ba095c1e7028204ac0f483351c0905060f391a307e6155c0a043f383d20c920a0d1a303ce549470281e72346007c0cb887703a627c42d381410e3a51cc057855b2f1a00242d5901487e31574b2f84412346516c4ec95711252402a1eec3d5015d0f6629c80ae87a307842d643c7847608e21dbc5350a8a372426183b6878b13a4ac643c385520acc13543c1869a09721ddc70b05c508a61149126876b356c23280ae875f400484c43a781ae279cb544377a67e166c2ff42df86ee038c16f40038006174a086c00302190c9e0018326868b000c1a243a5800610a2197c003065d0e8e00194ec8743000c31c433980060ce21cfc0030a490e760018ea8870f000c76542c180060b021c2c00315790de6001954486eb000cadd4365800636b21acc00320310d5e001864886a7000c798434b8006185a1a3c0031e650d0e0018c248677000c19d433f80064f9a187c00326010bfe0018b4285cf000c7fe42e3800636aa170c0031f9d0b560019216858f000c47742bd800656ba15bc00321850abe00193088543000c57341bb800606ea146c0032b690a2600191c6842f000c10b428780060f1212bc003111508ee001916a8423000c37642018aee58642f641f7a0423ffc2b9901c83c7000c3738568830707640c197712c46060c0f1872910fe20fc43e880703b21c840bbc06d015e) (q (ReplayFast.packedGroup 6 0x31443e924304d60b3c07188750fc645043b388770fb65bc41ca835f028e02e42a2964f05fa55ec18e86a1022606dc65680872cde1e22062c87f107e21f43b3807900b625bcb7883950002031c1af81470a8a07ba05dc001003e5924052872510fa1d9c02d80772de20e546b1806101760fec063835f018a051a063c07900b625bcb7884d70c1e007c0008bf32562070c6338955001102ee12180b906be58845ae40b9ac42304203bc0010e4206cc00f805b088201dc56f93ac80ef01dc052801f000201e402d8d6302761c841a887f310fa490ca528293051e087414082d704e221ac7b3407780b6183c0008d6302762bcc3908351211a029403b82432a66205203bc0010e420d4400f838b15c6435a02dc079003e049446c807705d605c41a9805b0b8228e405380552c0e07ac0ee89128153187484f827b019645c203cc0c724da1c8400f95df2de2000405487f310ee20b449d8ab500121694203846700f2592405280b926c605fc923926f113e1a2405d96cd02020d7c42d954b15ad04060a3954b15f102ee390801f2bbe16fa05cd623274102a6b1180a90e42007caef80010fe621f43b3893b043a01e405c8b21164a588458f40b9800202941b08c011972238c65b40a9803e00043f9887d0ece02940548c3d0e42007caef93ce81531c8400f95df00f2000405280a923f62d048478af481531164b788721003e00043f9839501522c5c59b88d710ce1a82054c01f08b25bc400087f310fa1d9c1ca962116662c5446a80c480f3007c39080792bbe04f203cc0c724da05c400f800112761c84099801f000224ec203807908f249bc44f8c430592177cade845880f3000449d801f0e42006c1a9812e803f588c00f407780020c8a032c9710d41008607280b8802b00040528b4d16ca519c5dd401380262cfc16b8b0080270b441698d528007090c3e295ca8003031c000926d00260004063800300ca00541f78095004201dc6358e0b1b92513443b807911ba02a203cc335001101de39080010006031c0328663004201e43448015012a004c1c68875228201dcb79950923fa169c9bc800880f3185474c4077871a21d48a086f70002031c0018065004210c438c81630c2a1cf48a28689213e0962010c001018e004c0018065002a0fbc04a872103be01e40108877105a27d40048da708ce355a010c001018e004c00a809513ea376a00ac001002603c400a8021018e3f8c07880770b5e0c9203bc0c72ea10086063800100064dcc010807729de1c9443f883f01760dc46f88c508177031c6f88cc280ef000c00080c7136653ba010c0c71bd2080c7054015802a0084078805b0002004c063800300ca198c30a87210e32132c11d80772d6a1a2405d85a72a1231ac70586fd076e45fa05dc6150e32132c10884311eea14ca010c01500b60004063800300ca198c46e86150e420024410807700421c6421896b50d121abc35880bb228a54241b485a70b5626cc2aa844d20d614ac34292b7217102ee00080c700263f8a010c0090002004c063800326e600846f48725098203c405d853f1c15008600481010002031c00980f11bb6008499e8cc2804303c40048101018e00040019373002618542608021028e0c0c392402191ba031c0328371023a0082080c0c70002000c9b9861518a21c94260830301e23182055c61504f22cd435882ca80ef185415f82590d621a02010c0c700121c840108ddb03be01dc03c84c10175008606389db18d5000e07881710002031c9368001018e04340018307060a1bac0cb871b000218540638325002600541ca805b058208e402c805121f600841af8ca5130e33940628cb4804321fc41f80c717722fb42a28c670be2433c004401580020492009c0010029000e00080031bfa0404331810107de007c00180130c2a1c6c108819710ea450443e876700020294063814b07ea008434480ab02de27fa010c6150d025df448a84d5021200820b7c5a70202052c2ce800107de007c06380030026065c43e8767014a02ac0b78de50b6e002423a94f70b1a063c9a3416f8eca065a0a5c00102020fbc00f80c70006004c0cb8875228221f43b38615014a052c4fe8689015627fc3ea96551ff22cc20a5c10107de007c00180130c2a1c6c10884b7032e21dc4168001018e002448a8ddb0aea119cb42410188e2004c38d833f0006575c0008f9881572cf4b3f8e16800703c400180ab02020c940098001018e052c2d797508297007c000814a8203000c0008197002602ac0638db90201043634e936b1c0904068be8324817721fc41f8875228221dc41680c70012376c2ba846726aa1a244ff85eb1c1502ae30a871b02020842001c8dd0026185438d8211096e065c43b882d00021c8400184c907de40ac2d0800901760d141fe810d01565b1c24c410d8002031c39085a71bb601f433c40bb84f62bba001c6150e36084425b819710fe20fc43b882d018e007c6dc85a5015a000c05d80091bb61e1c8b282008177000c46e861507e611d41a383f88027004c05d8615055e0024910801f056e1c6c10884b7032e21dc40b8001018e04342d280ad0ed204441929773060637220b1c6151d5603040688279127d043600986150e36452c10840bb8c2a000491082af0e36084425b80bb01e2031cb6140bb8c2a002400f81970002031c18196ae8027) (ReplayFast.packedGroup 6 0x4c0c24141cf8bd620e441b88170e7504f621880650a6a573c92e85a72c7e033a087c537021d043606681bf00ca063c07881c321aa55e42d7817723460492066cd6300ca0404086801f03060d7433780f1038604f40c786ff0d16073c0ea80cd0a6a31cc26595d1019e1f7c00e40cd81e2070c0e781d515ee169c00e8a0720a61a2c07881c30b32052c3ef80cd019e183c9a5847b03a60a8468080190fd507560e1812513522dd20e7c68b0dfe468c09285af230504f607881c30202183409e80cb098a468c7c18125290e073c1f683710952033a09ec66f021203c426b813d1016205c32f80af29d20f5424484e5012e04440f394bc827b197c430883909ae070c09e94e912f5073e5ca90cd015d043600f800900ca19bc0868118838f070c0e385a70b5616bc004947d0249071e33781c307de02bc39b90d5031e071c00491a3024a2e5429e964506aa04020e3c615098a468c4cc410d8c1e15c40a58d630212208408680cb234613bc09281c70a6a043c85e962c838f27a4a5a410dae4e02bc2d581c72a96119c9c38689230204320e3c83311260436aa981038cbe063a03ec0650d7e218440583d712ea087403e861f038e040c08684410fdd071e1b68100821b4e5c14f407d93821b2ca2e404980fa01241ca96232a4901f600f866d015e199c0248395018e273400484bb00fa381431083db1ede57d203ec0f109ce012600f866700fa516c0868fc900910436b1181710cda02bc08688df06a60024a9284bb018e03c402481c7170a2de487381ce838f071c8bb90492131071e40d884906be051664094b718e904363338e0480fb012422c831b1f910126024807c81d30e8c21c4049803e19b438580c70aba0e9405780490cce4b5c07483f108b103a61d1936480fb012403e801f0e1603c40864049803e2dac2b3801f0e162dac18d8667009219b439780af038e030c06996432cbe4cbcb5284b11c12500c0748145092903a694b82e32b1a374407441c7803e1c2c18d8b6b0e5e13dc3638f28809301240e3801e8093007c3338199080602bc0f380c7063601f417582ef135e555c1a792bd23360e0c91e9151010601245a941998cda007a03ec01f0e161a7c03e819903e219fa0ccc01f0e1601f42ea89b7232a5cd43738199074e0b8478a82ed038f079caa64199803e1c2c89c81ec821b57fc8ed807c81e7173c004401f8306007c0bf40c7818e19840bf40c7818e198400f40c78cc2060a00fc2eb003e25bc364869d0ce9007e06381d901a6515c1758bf506f607b42d2962312de06fc331818f0d921a240cc801f02ee3c14067401f8332198c0c7896f037e180c06380f303b23e1c069945705d62fd41bd81ed021a29642d286c90d12007c33e80f1064a3f6c1a98009032a0b54b1181d5044a5a4c5f281f683330bac0f6810d14b206640788325038e0072086c0c701e607641758293021a01546428bf483b3515c489410d81e60a4c4b7973081e707b4a2b82eb12de0a6c14c805101e60d4c51c40f380a2123c925845e818f25bc17580c7014207ac07940c781ce2f4200fc10d003e031c5e280ba83ab0d7c04341c792de06fc0e388490cc6063caa881d186be016a0e3c35f0bce0d24a2b82eb24720d4c00481c707a21b349b586a92011071e1b48891014a436c06240018002514a0dfc00113a106ce0008f0c832f000464b418f80022fc20c2c0011675003e000800e83070004830417f8002278a0bbc001037d05be0008a7282970004495413d8002249209dc0010a9504ce000854c825f0004664412580022f32086c001187504260008bae820700045c4410180022dca067c00116b5032e0008bbe818f00046d040c5800233d205dc001195502e60008cf0814b00046074087800232ea03cc001133901de000899680cb00045fc405b800229b200fc001152100760008a4a802b51fc0044003898a0022000c07900b6040c00e801f0006588c5e08015032e21f43b38001177658845de401dac46007400f80010fe621f43b3800306be32dc03296211971019602d8079000625bca92401d8006016c00f835f1c06468c665801d2de2051a00ec01f00021fcc43f883f00b601e46b1813b045e183c266853f0bd6033c05c400380b6358c00f80a50006065c43e876700ee03c41928545010e0d7c00e8cad133e0192043c07900b6000c0cb88771ac604ec10e80f1064a151403b887f107e21f43b39243102e202c117860f099a0a0400f8001014a021c06380bb125a2ec435f86c50bd617c43448a0d07860b642d381af270e086c3c0846700121de424392bf2ee502ee03c805b0006065c6b1813b01e20c9403b822f0c1e1334633956301731d74004408792e21afc5c2868b171501de02d96f100b6007c39080772bbe19ba03bc05b003e0d7c00e8adf19e50076001819710ee01e402d8d6302760874192854503e60444117860f099a34cc00f8c670012076c10d85a7003a54242f1868921c60a82001c05b00f201dc1ca96f112de02e403c805b0ac2000400f96491ac604ec10e8281014a1fcc963887d24860d7c6758cf3132a051c60680870486593c001826d054e0b7a05cc05b00ee5bc41ca8001003e59246b1813b043a029439280bb129a017406280b9038615143508b4b1762557c5b140b980ee000400f9649014a1c9402d8d630276087405d894d00ba))) (q (ReplayFast.packedGroup 6 0x43a408e80fd1796047c40b925104a5047e401886103d609a436240fd80020d3c08a865d27b2199c0e1810921c25b8c874811d00c62dac29a839522ea072440d881701fa2fba08ec109020252ba089c0010226040451e8109147e2dac29a865d003a291a08ac001069e05c4080840321c205c408081c10c95044e0b881012b7d042e0be8000821342dc000410381b65d72080d60b000103fe024867281af10f406f40cf8876037a066d525213214dc53b40c58cba000205dc65d252902964398c4f1bba378405a8aa4812f025c0528f3f03a6441a052c1cf03b23d0a04bd1031e7a075487f408780021c34143819706ad01e63328000801f17a40074077a5ae09c496a885c80cb00048af8b6b1abe300c60981c721d5013e535822519c9007e3fd97828003588c0004015839243a2001c00301ad001606891b2800305fc0008005009d0006000800582e20012000c35f002a0004088818302fe03c400f8147018a021c0b7812f0366079c9d980bb0bd62dd441c818f102e45d4adc83dd0cbe06fa00ac1d10002044400f818302fe0d7c04381e7276602ec00a81bf030a0f7ca678c65059a025cb03829f002e363200ac35f02fe060c07880010222021c0f393b3017604540898077018a051c0e8830b061a0054052870309f6007c032865f031e1a2c12186bf28da218c304860b0fce25aa032c18303ce007c1ca819f07ba040c08681a5012e12244088813107a21a44bd401583060d240a183dd126900060e880f106be00040a380c5002a05bc0d9812f234e4f1200ac17f003e060c078835f018a01e40a38001020200540df8629185602ec446805b2aa6063c238816303ba1d8c9d980ff00ca047c0c38431027e39c200ac07901e2051c00f8d63017604240c7868b0dfe033c8c185a70b56005408680cd1f0204f40f441098cbe067c1ee8cb309ca096440f82fb0fc1040600f818301e20d7c03b80c5028e00041ca821d030a358c05d80cf031e197c0cf83dd09ca206c40b80fd8ece20e44bd40cf8d161bfc8c186bf0b4e16ac430810d019a202c0f4846709060f348ce40cb87b209f205ec19702ed02e60bb849680d3067c81640658256043c0c481770256522c08e405b8b4e16ac095401da2ea0e4413e4005800a13ec0c181010bce02f40f68065021a063c05c8101000a16a427d962300b6032ca78801d01fa033a002c01f02fe016c092805b06be060cb1180050212052c065827f25a651e43a7868907060e040f38979180e01a41d096e921163404047818f0cf609ec45281bf1f021904146810b2f1d09fe2ec814b0306175c6809623019603cc25d805b03ce301c1d5908b06fe1d2410e83a1019e272c9c3830126aa06fca6c818e824b0d7c092427d839202ba080c11901730d7c02dc17f01e2094c05d818303ce588c0f68079017a016c0b78101180e0e840cd811b0242422c1748f811b19016e02480b9028e588c002839500ee59ec3ed805b1076218c4bd4101828e021c03c8535033e05bc13f8c0680b702f405281472c46021c25d810110320a6c02d84e3037e183c13e429b87ba0a4e0cf925084fb1244bb5957a80b7016c05e8087020201e4088811504fa301c2ad827f81420204967427d90461f9c0528049028e021c25d810101720194097816f0e12063c2d488472c8a0c4c05195550a1a182430582a705b2225a138c85d0b924012136c8730b6e421212cc0cd1465093e8868ba715c508c629085110769040e2d5967515ee040c1ee41dd83ba3faa047c08f27e9047e0cf8aca823b047408f8e228407080c878422f81a6030c06484aa84371d543bc4203a1ee15cc8034201a60a05d206bc0d703d106160df8225009e06120fbc00301ae13ca0f9c5e9116a1eac09941f18afe0754723407b888201ea09dc441027504ce220813283df110420f40af889602ba0f5c451015d079620980ae83c7105405741e1882e02ba0efc411015d076e1e780ae83b3111405741d5888e02ba037c06f015d01c603880ae83a7112405741cf888602ba0e4c419015d071e29e80ae833f150c05741978ae213520c5c5710bc1061e2b891ce80131644004417788ea002209ec47b0011049e2c18008823f1734004411d8ba20022087c5bd001104362cc800881af165400440cd89960022054c6651391024e04983a681471c1c8cf407d80fa5bba04ac3bd07890216131970e803f007c0cb405f80be021203ec2c5067101961ba96ce809f013c00f866e809f019406681bf009e002404a810901e2070c2d590d51042063c05180af00fa5c9c3008689019620f49aa81270bd614d450440a3819a06fc032804f001203c40e185ab012a43540c781010146119c9aa86890152217c35f40a98b56450484b83550e81028e08480090146468c065817710624caa051c1c30012052c092962d023a26a204ac04f00121af406681bf00ca060c2d280ad012a070c2d581c70196531456580af0a6a26a41f183c903ce4ecc3b189450236062c0e496270a5610c4054404f809e17ec084404f819a06fc032814b08fe043408081830b3203c40e1810f0d125ac484f827926aa11ec23c813d0656035c09281dd030e013c0cf84d1005e0e14067811f0146032a09ec47901e216646de88b91305043e07881c308fe019406681bf00fa02bcb9180cb02ee043c09284cb027a073c2d38a0708ce) (q (ReplayFast.packedGroup 6 0x3dcc2119031217603dc01d81ab054a01bc05381df03ca17ca037c0010046056c7f0816d206206ac0b38fa722a23dcc01d8013009600742ae80c5211a07e4119828126b64d14124823f00de21ca053c96503c6017a042c001003a42340308013004615742b38329128208d48708437050243a406f83b102b6059c8a8816d00963f847d38f73206208e407b8043257e07e410d406b9fc2055c818401d8002004c0118567003a0004059865d0caa0ca406f401d800202cc2ae942301aa246421e8673002b18cc06f4013800201ac333801d002642ec015898d002a4232015c01705e60a048a8802b1ee50056000801700d61974333801321760bcc15c942b1ef5004e0008017010a0074035865d0cce41941318269015a423479a80130aa60052042c001003a01ac33390650046157439580a7179608845958085015b000400e806b0cba4194166826304d2423479a942b2c1d029e0008017004600742ae872b21320b5c042d0bb000201ac00e865d004615742b3860f233a2cd494c898d211a50ac12d838725fe00a401680bd2cb500760008017004615741d7800100d61974011856b0ace157429a806f1e762ac40e4801d21d20f34543406f8002005c3338a6b14f60004011855d0a6a07245ba90e92aae026a035c06b143a000400b906500d601bc79a80230ad61d5c2ae898d153209a484690bb05720bcc17880492066029c569406f8002008c2b5855d0ace056c0b3915102da3f847d3903101ee045444d838f00de2a64042848522d204dc87b4085a1c23dcc8788fa509022c4c11e406ba0ca008c14080ad217601ac7b980851e6a056c0b3816d1fc23e9c81881ab07321a6a042c26901a501ae14091511e6a3a043b7920300d619cc31b80cf010a4232067c6510caa037c8b3935480d7000479a8e810eee1f5c134806b0d7a198414182dd21620a94a15908c815b005c00080230aba035c7b9915101d603f44c6908d057207b417b8661015a096c1e5802d019d03f600080230ace02b403740d780020a0483280230aba00f406b866105da0b9407e815b02ce05b494c80831fc23e9c81890e10032006c07b92bf04b610ec3bc908d21d20ec44af40fd8002008c2ae85671e6a034c4c6908d04b600b494a80ce81af000414080230ace00ac79a80d3131a4234339865501be57dc0f640d38002008c2b3806f08fe21ba015c0170046056c0b3816d19ce285c7f08fa720620aecb1d935a804700047ad800121ea008c0158f3503a64384a1696e28057000400b802322be154c84680fd20ca035c1888101087a10ec06994c900560524b1d4101a85a000207ec001004650b421e80c3255d035e8a88f7301ae03bc12590ba81af00040118083003650b421d4023a1ea43a40ea8f3522a2000400b90f503aa3cd40e790e1268642ec8af842301ae199ca198731004645640768711018202fc061903106ee5b9c12f85e30292435c87b8fe12c760a9c25284ff12ad035e8708f73252e43849a190bb0182317c33990f9126a318c846942b1885029e2d790f68137005c53e40878b46468cb7193e880e3549400bc001069e079c00b406f880629fc870401781e200041d68171002e0be4085915b16d60e540378f3520623dcc0199269010e3f82037c00102160eb400b915b1e6a01bc038805d02e20be47b9903107520aec85b80a701be43848b48fa521e252b41ad809b0766423487c87790566128c3fa8781094211a40d390f709622172053c171002e042c0808420810f0544bc24017800203f4085817101ae0eb4174944307520aec08090b7002e029c0f68253032a066c0b981cb263e0424043813903461c2c18f80de810f0004083810116d6037c0438112821345cc20283bf077a0cec7244017800242dc07e810b02e2035c1d682e928860ea4080801704324b9412981930212100c9d19387134e080a084c00104a603f40858b6b01be044c1ad916926a903f600083ad01ae0ba408583a916d6059c7f6808281af0ea41d682bb02124744000810b020205c406b8403075a04241d4939f01fa42dc06f90e122d229fc7d28b1320c9035e08483a9075a4e7c06b83ad0212448c0b8810b07520aec17a811d0202005c202800102120eec88f411d8002042c0b8810122e6596c1d4837f2f0e527c0788253216e40cc0c3820281af000432e8001075a0424b19810b216e035a089c0df022610341014017802e0ea4090978682130004ab8810882274f6c06f4109821200040f38949216e042c33382350202100c8708a7f15324192084c1f50002079cb5b93d90cce08d45b5872b09f6040408584030cc2012408483e925ca094c089811f1bee061c08a80df21c20d6453f81070239047e19893e106b2037a08ec4fb200a37dc0c3811502e6037c848819b22d216a42db8fa51b3504568a89392822700040f383ad05de5adc085866116d610f41bd80df02ce233a084c00103ce0eb4b5b82bb09f6199c080810b080619840248b6b0726488c21e80df22a2059c64240fd800205f400093d903860d3c0b8810916d614d408a86670cba03f4089811d07ba2eb45d581c916ea43a4aab8bb0823b000407e8113022a4f6433381c3069e1974080810916d614d45dd8bbd023a2dd487495571781044e0b8810902022ecc1ee8ba281fb00041a781150226199c32e810916d614d487089352dc6) (ReplayFast.packedGroup 6 0x29fc1318f9500962504017401b800200147db8fad039e3ebc396801b069a0e8c017c0011f6e3eb40e98ef70106030c0e78faf0aa63e6c0118fa322a23d6421c86370cba3da46c68f94803700040118fa31f6e3eb40e98ef722a23d640e78faf0aa63e6c00d804b12a63e547dd82631ed229ac31b868b087210ec199809a8047000400b8fad000a3edc0e98ef722a23d6401f81cf1f5e154c7cd806101de456c0b592a702b249cc7c6801b1f123eec0d580dd0566008c33082f314ae0bda011c0171eb2103421c93652c3602dc6ca82810ec1004e0008fb703a607547d693211f5d00460008005069a00240008023002204647d5802f002628f40cf84dd0cd619b45228a6b2af2199452340138232008c01780130057067c03840138002010401180111f5600ac335802f0a6a01c426e910108c2114c00988b102e23b82020c0010232008c0088fab005e420c336866b0cca01c404f84dd178e21ccabc8bca805f0004002872f221900ae00281550046004408c85e70056002439b80051f5640d488781cd02b23d0402e80e1006a010480681a901f200bc08b818b200a1e2c3c7849d096212d425684fb0fee1e14882911122161a5c2134041800a057488693df1dba22e427d9105269a442a017c0f90f3e2302015c0050b4e00240ae8d5e8047000400b873724560012008c001002e1cdc002922b000200140b08169069a0464004910d2c6a169c0118a3d033e19b403c801114d5008e0008017000a058408c8169069a0024886963502ca0074009819f2a490076000872d2dd606ec4da8001042200541da823107462f8200ac63322aa0d92009cf41000241bc1348265218e42543329274802343545234009802e411cb8140058002005c009866b0cca004400490650ada457c00a8005005643e401182251c2a385c00e8d508047000400b802b21f2004c004856d22be001400a866500222fcc5fb8b8b003b0b5c85d88a3211a263431e845b21d100160008017002a004c2b6915f0cca00440049065005e089400e8005004643e200ec001002e004c3358011001241941798f57145a42ea002c011002600248328015005e1a24113821f04460014048909f00824234030801d131a42c4340807f08c2116cbcc87a521c243a43e680f507621d6a020c0010026199400490c0805f00ac00080130cd60044017800920ca2fa41af804e805f000487c80130cd619943458be706be338a015c001002e0054009856d22be1994008800920ca008e50990bb04c6423495189ef042a095200ac001002615b46c080010026518c0008017002615b487a800527be3f8400a90e90a020eba00ac001002615b400293df08b605ec0c6817880230004336801280130004009866d002a00040098f1f02020004009866b1282492c0028009038a4f7cb8c87110ada004487b9323200a30c409383c68023000400b80130ada43d43358941002213f4874845308b610fc8708f3501aa12747068039284642ec846960d12e616ec04d4011802e21cc00890bb1a62005c84c82d714c228fa008c001002e004c3358941142650a470690f9211a10fc5cd40098002004c335800923de08d4002856d21ea16e411c820b041e004487b921b0d710046858908d1fc20a040dc84ff0d025e648b887cd0592484cb1d81348013000400987110ada16e41e3823904124452002c001002e004c336866b000a419400482f31eae42ec515911706f900260008017000a004c2b6915f0cca19b400890b12856423400e8279004643e4acd867d2752239410190d70012355452740238002004c2b6915f013619b453586650d1606f200ec01720ca098c4c68b1d2175004600080170502001483280130cda401c0fe8011003a42340308263131a42ec230845b19ce00ac87090e9057601141d890d70eb61f3413a401d8002001400986650cda008a008c0010502004c2b68011211a00743984023802e310448b401d8002005c009856d22be1994371871100fa293c86b40118002004c2b6915f013619b4535800520ca07f487a900700c201543b7801d1e6a118422d802b21c243a402283b1048a0044a8d90d4803b00dc02040058002004c33594311282492c11a8281003a00bc0fc820b041242c484680051e6a008c02a876f00f64bcc0718f73052a42ea02ac7c92f31001600b8001002619aca18924b128200740178209211a018410590b1041a07e411a82810ada43d48af900708c2116c87090e9076200ac02a875b0eb21f343fc827511c2435c87b838b073655048df800480ab0004803801300560aac140856d21ea00fc0218f731f4e0a540a6815f21763f8481880e50a021e5475785f321ae43dc2538a0121f100ae07d80f91fc205347d340238002005c14080130ada457c33690071e6a583485d8e65052a494c7b990d701b600cc13a928500e9007600080130ada43d4803807f00b2014402a8f3521c23dcc7d380db0f19005600086650027004c01590e88027005c00080230aba45a400e908d0026159c00a80c3093a12c425992af21ee3cd494490e1007201ac4b990bb1f161a0a035c023037206bc035402b8002004c00a80c3255e3cd410e80230ace103c0ec80df126a0ca200ac0010026008c2ae8085018a10f400a80010046157400e8085018a10f48748667211a01840ad816722a205b40158fe11f4e)))) (q (q (ReplayFast.packedGroup 6 0x4016800504d24134396866b05124554205400d8002001c00f8057002a038c1668005001a09a4826872d0cca114c951920b2856084c12e936f20de02c412b8311065a1f747e680f5036e1d7a006c001000e007c00a80050e5e199422983c100ae038c002904d214a427401b975d0ede1e440a781611fa6409c28081ab0262003407a849f161e428a00fc001002a007c01880e3000e199401e909b209a00e4bae87710ef64b047b2819b03d900f600083c1000900c600080e300da0014134904d20e21cbc396866527ca096c1098039076a097483780d5050e0c44196843f1f9a13ec0db94bf00e9007e000801500da001c002834d0ada05841da8665003e09a483c904d20e2407c197922505fe41ea00fc001002e01b4003856d0cca0ed40028161029e0d34071807b0eea1ea400f8da92dde0cbc52784fb05fe443488781f32069007e7e990270732201200ac00100da001c0028015003606d494889410ada058484d9027076a4294332922500aa429a00dc66b000100560038005001f000439694d50cd60b9c1068014800f0004009866b0cca00f4140800f00823e8c003801b1dee038c11c803100a23d6400f82671f3650ac6f7401fa7f25d7200dc001000e003c009866b2f35001e000801b1f6a01047d1800f007a004c33580051f6e1cb411d820904163e6c7ce8061000e3bdc22d846102d601bc7d78fad1f1a3ee447080e5035e129400f40078002003c1058f9d04123e6c0fc802d0032006c7da800700823e8c01e8281002619acb1182670136004402c8fad081611fc2468f592b06215492f81028037003c233801b041e082c342405984ce0a9407180392eba1dbc3e48e1e80370004009866b001e006c77b80411f46038c233803d050208e49f5803100a23eb47ac810510aa1df43b9807480ab0e7c991401b8002003c009866b009608e4009845b1f5e127c00d87cb00823e8c00780b31f360a9401e828103f2082c13b8f9c803701047d1800f01663e6c152800502d63e34072801308b63ebc03187830356006a003c0010082003c01e80130cca19ac0028fb70e5a50c44a0924b00b23e6c02a8ef708b6118415e8faf1f5a01ac3fc88e11f7201bc0038fb480df16040f6848f17a101ae000800f002619ac33280591f36015477b804b0472082c7ce81f900823e8c15293170079001e00080411f46001400780130cca01647cd80551dee05ac7c680e508b63ebc2308fad07620a947db849f02b23e240d58501000e07ba02ccbb7000101560208fa301c6003c01e8281000a004c152826700f61dbc3b887770f921dec3eb82db00aa3e740ff835d249d0156000866b12821994396872f24e2082c7ac823927d62154618961b08fe471433e89ca8083000400b800f007a0a0400980050cda1cb4a1d8e0d052a3d640208b2913623e3467380dd1dee560c02240418002005c00780130cca50a47cd866d000a284c7dd80411dee116c6738faf05760d3431e8ae31f550106007803d052a3d64009958301b601d40008013001e1994a148f9b007a0a3c7ce828100aa1dba007c0170002004c336803d1f2a0a040078fa3007e01044d88ce71ed60bdc77b8f592b060364022d3f900e901060008fa3008200f400986650cda588c022822517822fcc5fb86030d8a218442294b720962ec2022c0170002004c336866514263eec020866b1c2a228c7cd82650c7a3bdc22d8fae8083000400b80130cda3834732803d0502199433596230e6e004450982251f76228c7cd82651dee116c0778ce71f5e280c15d863d1f3a3eac6a6836f128d003e022800f0082026a007c001002601147ca803d050219940078ef701c600dcbae876f0ee21ddc3e487ad0fae01347cd942b27c63e72026c0e3054a4a3c115400f8002005c02280130cda00f414b8f95050219940028fb708b611847d78fad009a3e6c0fd88711f7605640b580811f123e343e78fab134e003c7dc404f869a0002026c001069a36a2022c0011f2a004c33280051f6e09a41318ef71f36116c230942b1f5e3eb47ce82a302d605647c6834d1f1203944f781ab0a023ac47dd40418002005c7ca80130cca19acb118005002200fc13182251f360d34b778b051f5500fe00b8e12807b005c00080130cd619b41798fa3046a3e5450f8023802e29e41128a2d1ead006e0ac8f88802700047db801b00263ebc0ea8ef701da454470c8001000a3edc0098faf03aa3bdc00d81591f1203b47c681ab22b203648a88f59069a4d0c7d18063079a008c7cd82a5005e3e5401e826318c60a2c0fd8f6903c21e143e887b104e608b2017c6330651008e00091590182013482b80bb04bd004e00b80010036001439780231dee00bc009808701aa4a247ca803f04d209947d18f9b1c1a39ec3339294807f005c000801b077200bc9b28fb9000a4b340118ef7002638747dd809b0e723eac1a694c8805f000400b801b00463bdc1dc80050e5e198432a8f9b005e468c2d181f720a255840548e0d1f7217dc7d18267013616dc2d58aa4805f000400b86551f36197433086370036008c77b8e1d1f760ee420495f30806014c7ca847f1eb209947b494b91f461ed4179877b05022152011c00107724564061932120a219748d187ba803700040028fb70e5e3eb40e981cf1dee3ebc2a991511f36008c7d1801b0cce19842068087092a) (q (ReplayFast.packedGroup 6 0x15c06780e501fa006401280291c6600b40618439013a0ed4052814d2c46148cb2d82170d0a122c0f64003811e058c05f80c3005a015c21c809d0052025405681490bc605d40058111000502b604780c3005a015c21c83b52346358cb2d4095813a4b8c061802d00ae10e404e933f2cb60ed2047c0bf011e00a40a4809d014a05d2047c0c3005a015c21c91a3252a0ed2027c04f00d5015e02b804f018a031c7ea4057805a030c04a84372346027404785210bfa254c07580c5252a015a04ac08f018a027405f83b5252a02548d185a30401023e06982170476049406180bf0182023c14e40a58222007a04ec0c30182009464c401781e2033c00b4077a0f2075483a401f81e2000c192400b815204bc14280a4800f12c43758231067d000e003812300e2000c002800702d2007c02784d7033e002c00281651ea200bc1da80770ffa195409b4077809200140b28f51005e0ed406d814101d205bc3278146805f00bc83c826904ca4344852924524ea031494a401f803e001c00281690006059450e828101e2047c0f6819b00563d444428f7e80170014003804f0246000c002800702ca002c1da8077018a036c08d81211aea03a41d1863501923e04092407780160014003800302ca015e054805722324404081819f025d015e0548023221a074c7a040238206022408a401d80e202241ee80ac80170014001800701b6002c94a8dd106120c3a005c0c5000e015c1e68003000a053c00581ed1ac6064c08693a300e2124440d8807003a067c89590130ae659d200ec1c306c604b406580ba8017358c02b92e902b654da001c03f0016001c011801d019a168c03b8003013a17fa001c0fb1df602740018f0881f7053c0024003819a3d4478e91a309ae001407d8079142a044c25884b31ea6000c075826d09fe17a4121804f189d044e2d191a3087e4b7c26384f081f73d447a4850100f204ec439882504861e443bf409d82c2001200ec023000e002c00280771e3a013c0a781611df63c2400e80a91e82040c18a811701523d0418a801b022a06ac00280db033201e40a0807b0bbe044c1408f55048218f47a48453074610fc7a384fb07c20f7c1e9813500be1e4c07d877b1dfe02740c88eee822f02a47a08f2b072e0204020c35f008100760058077000a001c01181611e12053c77d800f1ea2013c78e801b01e201e408b8f2b04c63c4400e8f530bd20c9208bc0cf0092001409c813f022e3d0400e83151e2205cc112812a82e72d141ae816680ef00340034023800e00140b280070016008c0028079009e49d200bc01700ed051600b81448127005c1274001812600020b7c9b1000105b600b881482cf005c19041638cce00020afc01710f1057600b943a82b722c40004157802e18820a8c001002e22220a6c017215d052e6a78000828f005c80180008287005c78a4141802e383209fc0171cd904f600b8a4e8273005c73241379b520002099c33d000104c600b8942825f005c1b5412b802e3812093c0172759049600b8458823f005c864411dabce000208bc01725ad045600b8b048227005c571410b802e2b6a084c01719cd041e00b9014820b005c7ab4103802e321a07ed15f000103e600b8d9481eb005c6c440ebab9a0002072d4f900010386856800081bf466c00040db8e5a000206bc71100010356387800081a71c3400040cf8e160002066c563000102f600b8a508177005c6a240b7802e3052059c017213102c600b8d16815b005c68940a9802e0e2a053c01705ed027e00b83888133005c5c24091802e2e1a043c017146d021600b8b828107005c5c54081802e2d1a03fc017183d01f600b8c2280f7005c1794075802e29da037c72f000101ae398800080c3005c5604059802e2bfa02ac01715f9014600b8b02809b005c60e4045802e351a020c01717f500f600b8c7e806f005c6414033802e3202011c00100364a447888f2b0cda008c000866528560a62006c1650009002e000800b000e0014006834d00021994336800502c200f48138017210e0bcc14080e1006e0a547b28033008900de00b908705e6038401c803700ea1dbc3b887c90ef601347368040809b0a0414880991ec9010684a8281210207f41568276807b000433280050e5a50aca058701058d00e6826927520b9003601f800d0002199400a8017102a0d7449e403195d22d52006c001002e00fc132866d001600341b195a2801b000400b866b0d8a21846158e0480170004071800d04ce002c01b81fb2eba1dc43bb87ad0fae19b43358a6b0062005c1148267009900c600b822d050229e2007c56d0001002e0008005069a0004006826701c6001c002800b0bce04640a7816100f61dd43bb87a90fae19ac0078fcd03ae407a005c01f001a002c003400f854a00c2005c00101c6099c002800f0136004403d87770fae05840a7856d054a19ac3368a6b001600c611a8281251d003e000826700da0014024870b029e29ac397866b0cca058400581b5046a5bac007820d04164a2c1da839d06660502005c01701c6099c03d87750f5e1dbc9018791054a017483c8fcd203e3d2c0d5906f0f0200c427d81310266002c5f2824d25c21a3483e4031802e0e64066401f8246001a006d62300190056000834d000900360038015003e015c0068031005a000400b82cd0cd6102c7be8a1e8063) (ReplayFast.packedGroup 6 0xb5c0414021810e026443280b50101005e1ef9674801b041c0958157024e00fc2d5954e8017031c001815680135414040400586c60102001c0370d16001400a80370d160034b118037002a000ca2a80bc8007000c005806d00120ca401340098d1218dc00a80370006002c339808d00da007439b81f100ee286c00482ed022a02a40124009802a000c005806d003a1cdc0548027002e0ca4004822500ed002e31b80230d12002c010867280471a2c01b8005802a0012001c015006e1a2c00286890c6e000c00584d30043103400e80630cfe1a0c36486e90fe2019401680fb05225e12005c01b11d5000e3458021006a1a2439b868b006e0054001800b0042008c05486370d12286c09e909f1e7e09740294023803a29ac3649343015204f402b40218016000c00a801d006e1a2c31b86890042008c33986c926861cdc0548057022a08940044023a2a208740b18b59233a088494c829f15c1008600a80370d161cdc010816300fa55a40548c0d06da017a010c003002a00dc31b87370d12008403f8a1b213e09740548ae500bd00860018015006e1cdc1128a1b0c6e1a2484f825d0152004c02f400b8006005401b868b0332006c02d8c69044a2d62001c6890006002c00d8021009608dc84f8238804300dc34580030016006c00a819918d2180c03e805b0d1200841e68627109a1f1c0238ae1213e4faa010c0370d16000c005801b002a066463489510c6e47bc00e868900ce00842d184f107ca262484f82348043311c1ef81711871002e3458037002a002c39b921f02c608d431b91ef003a1a2484f81b527d602a404b80671512008a005c01d001600360b1921e8007005401b86950d161a5c00180058332487a001c01d0c6e000c3399569233a00ec076800d0009000e001800d00420016002915100723e4c80d8fcb1ec203dc06e81ab0ebd00e631b863d039200e400f901f12c23f32001c6370076098412e825f042a000c06887e880cb038414386c901f210e2031c43d2e9208ba02fcf3f00a718f478b403b9e1618f47874037807600dc3458091033200ec01b868b01221a240b18085062218dc39b808702ce014c030909f04ba02a4004909480a7058c1888637050249843d08223046a07240ec81d5016600748d1904f20e64a5412e403b806e1a2c1ae836f062218dc39b812501e2070c9d581ed0076043448b8a35200a16ac0548ef28077468c07881c302c605c40f68199021a04ac0e0806916c900de1b18037007623cc01f403b80760116b118070807712dc070801d006e180c17e868b0dfe1cdc34484b9097602cc01d840f0c7a14a429782b5021e04a4421831d0ed622544d6805302be011201dc4b9016612dc070801d0c060bf437f86370e6e017c15a86431086215c3b58319063a0dc40af81290076066445b8f2680bf090c02d8089135a212c40480af00b6067c078807480b706645354045a34601c41ef80530162011402d91a880a7468c0cc804f811201c2021c0890c060f644dc403b8c6e051201bc68b06c604ac0b1835f006d00d60b18a6a800b0564002402d82aa0012010c16b000900760378004800f00140b0800500f203140b8801d25ce40a403780070b4600ec7eb401d800a01bc00385a302c213e2003c00502e201e40b580c5018e01bc20183b50caa007484d80070086432a003c005003a01e40b580c502e2100c7a38005054a008400e806f00f205ac062817108060ed401680d30c6e038c133801f223a00d403987b90ede05548b792031fde23a4a5c82511e96446c83891010962001c4a0835724f210da010c00500f205c40628403003a01bc88c401d800a008406380c500f205c400e806f02d6100c1da865521a2010e03d915702ba05044ef80aa8043008400f401d94fe007416b8d5d1b3a0f746e2403b80a6052a016c64f004d00a6024816f0211009e002806f0769009600b929700ad008626e807080174abc025800b047100660b780a6802f3d0488281d52219004e00495870105002e01680c30006002c0248163018e10e401291dd009e1eec047400b804a013c00180bf018200b404f800b01e203f4032814712a6502c0ac80170006039c04e80d903f2004c00c903f1f8e409c7af9039005257c407b82b100761e240ef805e8033000c07380ef00323d947bf8f6d1eba0c541cb8071033e013200cc01300320274013802922425de40f18063004100a61ec81c71e75009e01d81ad000603bc0fc802708fe596c014970101ee017c90981db0f4e244486540299fee3fc40e78fee804f06b4013824700563fda00bc003001603f40ac802d0182051c4a98065017e027c02780e7013a015cb2d847f0052005c27d8013206a3fa40138f788053062405c400b817e030404f804f0006039c04e80c303f200b4014816502b2002c06287bb011e10dc27d806b2202004c81a8fe91ef2010caf880f7004e076c02f408f80ae01ae08180232232067c078812e80af443488281cf2201002e001802902b2036c027809d018600b421c80f10182097c06186bb017e027c79b85e30016357c081819f012500a604e80c3017e00b4014810100d610dc0a480d301e2178c02b406582ca03f2027c04f024607da02bc0fd018203d409980650015013e00185a3013a02fc014818701ce0682001c003004b035c0274003811e000c06080bf013e))) (q (ReplayFast.packedGroup 5 0xba006c00b0012058c0638be68017046431b80210026008c00e800b0d12227c9c3942b081a2e9a005c02302c6049c0118163002a0074010800105ae1b0c434883f0bd6169c00580e5027e4342005c00b002a000400b87370046058c0068b58802f000c12180168047004c0008637001219cc0248bed000600545aa8031002f0dbc00b40138036004a010c0090002008400d81528043588c078802b0385005eab78c19111e1b4ca1c4013801204aa006c01310c9002609280f103860084004962300020d7439b861f04a605c42d5800d00e22d8c03c819f002d0086000802100f20d745b7800100460b5c01280348047588c000835d0042002401180f1038600540128079177a10745ac8bef0e0e3c140b889ad0d122eb4421884b01be03ac41587e3103a0da42d396b9062e0c645e581810daa15dc0794023804a0024010807900462fdc5f98035ad5626b2012c00102e201141ef88ca8043588c027861f001219cc010801502a1008630f9623178200840cf8118804305c4b118403023900260248009001754740004009802a588c00580010332031c004956f111a223c40b88412e0e2eec04481192c462eec14982528003008403c8021000206640484001810e026400080610042006c042927b109a1f1c08282d300690086b118087000201840388021010a058c062809100f60074169802501e2005409b81c302ce067c844402580020184010808502c6024404382d3018a026404193d710c61f0c01b802504dd00de0008061004202140b18091010e031404c82d301064f5c43187c3006e087442080030dfe007403d806d04ca191400a840f2ad207c201bc00100c2021c010808502c6024416980c5006b09ac012c01502d90086b118021010e01c4044800100c204c4315884510c2031c61e80908043187c04c802101fe020a010d6230c06021c0388089000204c431588431052000c0104001ac46021c01a8085004a01240488071006e01e404c80010c0600540b3808101e2070c01c853701665c4c36286890d1e1a34430886310d2037c0758845105a1f0c3f3883f06d2169c0798623280209bc2f78317036225f201cc035004a00dc03c801502ce04dc00e90a4806f012400a81510ce500d6b118025003a03c40e1801500e2006c062819f026e059c8524025ac4600440414021ad4e0092000c6bd004218dc00e8015026e059c8529623002a020407881c30c3e0b4c03082cd00e214dc05997130d12037c075935d0bae427c6f7801502860002016c19f2149008631b80150041009600a8080804300fc011801300422fbc5ac841d16e2000c1808c1880430b5c010402397ee) (q (ReplayFast.packedGroup 4 0xf2001c01526ee588c01f801b000e000c6b18009016e01c41ee801d0002167c026819f003e4464319802f0af20c347894009ac46007400d80710c6e0c441218917003e429426e909b0c6618b42bc8f1d03aa4b6484e400786c60002001c01500060d9c000400395b2588c01f8243000603c4002800106c601c402a800700360162003c637026e00740164003a4522874001801515b1000e00083670002001400183110e6e042a001c00305fa090c70080b506ce01640b18050800b588c0388001000e005400240078002001c007803f0c0623cc12184b900125e5442183630166035415a400991e612e425e84bf0486089438382fd0c060f8426d957b1d3a30ac3ec805d0f821f94428826b0146275418e896b2e0e22840719213036e081c253808a800f000400480890c6e187c339800b000e000c38382fd0c062144446863f2ade103c05991e901c2007425b938f0a51002e024809b11e612ec129400980020bf40214001800200fa003c84513590006004800b0002006c03c8be68003002c00080c502ad0006b118007000200340048be905ae0074010801121a200a45f64007ac46002c0048be7001a004c327800117d20b5c003801d00420044868801f17da01ec00c8111002a03ac05081751dba0672009d623003a00847a88027002a) (ReplayFast.packedGroup 1 0x80c50006055a000c00106c605c40018001000a01e41af8032800b588c03880f1025600040448403023a067c1024003800e000c002800106be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39496 : (runProg 6 (evenMask 217) (s39496,get4 s39496 0) p39496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R Z7302 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4662,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z5421 u93 93),Z1758,Z1758⟩,⟨Z2507,Z5835,Z2507,Z2507⟩⟩,⟨⟨(R u76 Z185 76),Z3864,(R (R Z7573 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨Z1931,(R Z5516 u93 93),Z1931,Z1931⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6338,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4276 u90 90),(R (R Z7771 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5592,Z2198,Z2198⟩,⟨(R u57 Z3030 57),Z6779,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4394 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1588,(R Z5345 u90 90),Z1588,Z1588⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨Z3382,(R (R Z7028 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7408,(R u65 Z27 65)⟩,⟨Z875,(R Z5062 u84 84),Z875,Z875⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨Z2570,Z5974,Z2570,Z2570⟩⟩,⟨⟨(R u78 Z287 78),Z3939,Z7615,(R u78 Z287 78)⟩,⟨Z1129,(R Z5156 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5534 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2854 117),Z6426,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4302 u90 90),(R (R Z7823 u40 40) u104 104),(R u78 (R u76 Z477 76) 78)⟩,⟨Z1368,Z5274,Z1368,Z1368⟩,⟨Z2226,Z5610,Z2226,Z2226⟩,⟨Z3071,Z6815,Z3071,Z3071⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4418 u93 93),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1640,(R Z5363 u90 90),Z1640,Z1640⟩,⟨(R u126 Z2391 126),Z5752,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7480 u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z921,(R (R Z5080 u84 84) u90 90),Z921,Z921⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨(R Z2635 u52 52),Z6106,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R Z7696 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5195 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5552 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6534 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4330,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨Z2250,Z5631,Z2250,Z2250⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6851 u40 40) u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4478,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5381 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,Z5773,Z2430,Z2430⟩,⟨Z3509,(R (R Z7183 u40 40) u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R Z7523 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z5106 u84 84) u93 93),Z969,Z969⟩,⟨(R u116 Z1860 116),Z5488,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2697 116),Z6206,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4258 u90 90) u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u7 Z339 7)⟩,⟨Z1207,Z5219,Z1207,Z1207⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5571 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6638,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4376 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5328 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2281 76),Z5663,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z790 76),Z4582,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1732,(R Z5400 u90 90),Z1732,Z1732⟩,⟨Z2451,Z5801,Z2451,Z2451⟩,⟨Z3570,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R Z7358 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z5425 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2521 57),Z5841,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,Z7584,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5138 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5521 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2825,Z6366,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4282 u90 90),Z7779,(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5250,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2207,Z5597,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R (R Z6788 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4398 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1600 u93 93),(R Z5350 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2342 u125 125),Z5707,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R (R Z7048 u40 40) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z7419,(R u65 Z31 65)⟩,⟨Z882,(R Z5066 u84 84),Z882,Z882⟩,⟨Z1793,Z5446,Z1793,Z1793⟩,⟨(R (R Z2585 u54 54) u58 58),Z5994,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4126 u84 84) u90 90),(R (R Z7626 u40 40) u104 104),(R u78 Z291 78)⟩,⟨(R u7 Z1139 7),(R Z5163 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z5539 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2859,(R Z6454 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z493,(R Z4307 u90 90),Z7829,Z493⟩,⟨Z1373,Z5279,Z1373,Z1373⟩,⟨Z2236,Z5616,Z2236,Z2236⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6832,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4434,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5367 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2402,Z5758,Z2402,Z2402⟩,⟨Z3472,(R Z7133 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,Z7493,(R u65 Z63 65)⟩,⟨Z932,(R (R Z5085 u84 84) u90 90),Z932,Z932⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R u116 Z2642 116),Z6122,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4191 u90 90),Z7701,(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5199 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5557 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6554 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z545,Z4342,Z545,Z545⟩,⟨(R u76 Z1426 76),(R Z5315 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2259,Z5636,Z2259,Z2259⟩,⟨Z3257,(R (R Z6864 u40 40) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z746 71),Z4502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5385 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨Z3517,Z7207,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R Z7528 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5110 u84 84) u93 93),Z982,Z982⟩,⟨Z1893,Z5496,Z1893,Z1893⟩,⟨(R u116 Z2704 116),Z6234,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4262 u90 90),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u71 Z362 71)⟩,⟨Z1222,(R Z5224 u93 93),Z1222,Z1222⟩,⟨Z2171,(R Z5576 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R (R Z6678 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4382 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R (R Z5332 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u76 Z2286 76),Z5670,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3337,Z6983,Z3337,Z3337⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z4594,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1743,(R Z5405 u90 90),Z1743,Z1743⟩,⟨Z2461,Z5806,Z2461,Z2461⟩,⟨Z3577,(R (R Z7260 u40 40) u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7378 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1766,(R Z5430 u93 93),Z1766,Z1766⟩,⟨(R u121 Z2541 121),Z5851,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5146 u84 84),Z1105,Z1105⟩,⟨Z1968,(R Z5525 u93 93),Z1968,Z1968⟩,⟨Z2833,(R (R Z6382 u40 40) u104 104),Z2833,Z2833⟩⟩,⟨⟨Z440,(R Z4288 u90 90),(R (R Z7790 u40 40) u104 104),Z440⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨Z2216,Z5601,Z2216,Z2216⟩,⟨(R u121 Z3048 121),(R (R Z6801 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4403 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1604,(R Z5354 u90 90),Z1604,Z1604⟩,⟨(R Z2347 u125 125),Z5725,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R (R (R Z7448 u28 28) u40 40) u104 104),Z35⟩,⟨Z909,(R Z5072 u84 84),Z909,Z909⟩,⟨Z1799,Z5453,Z1799,Z1799⟩,⟨Z2596,Z6014,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4134 u84 84) u93 93),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5173 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5543 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2864 117),Z6490,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4311 u90 90),(R (R Z7845 u40 40) u104 104),(R Z515 u12 12)⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨Z2240,Z5622,Z2240,Z2240⟩,⟨(R Z3120 u128 128),(R Z6840 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4446,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5372 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z5762,Z2408,Z2408⟩,⟨Z3491,Z7155,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,Z7501,(R u65 Z67 65)⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨(R (R Z1844 u40 40) u52 52),Z5475,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 Z2646 116),Z6142,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4206,(R (R Z7723 u40 40) u104 104),(R u71 Z330 71)⟩,⟨Z1193,(R Z5203 u90 90),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z5561 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R (R Z6582 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4360,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2271,Z5642,Z2271,Z2271⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6874 u40 40) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z754,Z4546,Z754,Z754⟩,⟨Z1714,(R Z5390 u90 90),Z1714,Z1714⟩,⟨Z2440,Z5788,Z2440,Z2440⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z3840,(R (R Z7541 u40 40) u104 104),Z160⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5116 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1900 117),Z5508,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6278,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4267 u90 90),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5229 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,(R Z5584 u93 93),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6734,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4386 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1566,(R (R Z5337 u90 90) u93 93),Z1566,Z1566⟩,⟨Z2295,Z5678,Z2295,Z2295⟩,⟨Z3352,(R Z6992 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z801 76),Z4610,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1750,(R Z5410 u90 90),Z1750,Z1750⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5816,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R (R Z7273 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7400,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5057 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5434,Z1773,Z1773⟩,⟨(R u121 Z2548 121),Z5868,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z3911 u90 90),Z7602,(R Z268 u14 14)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5150 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1975 u118 118),(R Z5530 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2848 u53 53),(R Z6410 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4292 u90 90),(R (R Z7808 u40 40) u104 104),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1363 u28 28),Z5268,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2221,Z5606,Z2221,Z2221⟩,⟨(R u121 Z3058 121),Z6810,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4414 u93 93),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u30 Z1620 30),(R Z5358 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5732,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3428,Z7100,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R Z7469 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5461,Z1814,Z1814⟩,⟨Z2625,Z6078,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z317 7),(R Z4154 u84 84),(R Z7688 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5182 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5548 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2869,Z6506,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z522 76),Z4317,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,Z5300,Z1385,Z1385⟩,⟨Z2244,Z5626,Z2244,Z2244⟩,⟨Z3231,(R Z6845 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5376 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z5768,Z2418,Z2418⟩,⟨Z3503,(R (R Z7164 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,Z7513,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z5102 u84 84) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z5481,Z1853,Z1853⟩,⟨Z2665,Z6178,Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4254 u90 90),(R Z7737 u28 28),Z334⟩,⟨Z1201,(R Z5208 u93 93),Z1201,Z1201⟩,⟨Z2140,(R Z5566 u93 93),Z2140,Z2140⟩,⟨(R u121 Z2949 121),Z6614,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4372 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,(R Z5324 u90 90),Z1461,Z1461⟩,⟨Z2276,Z5651,Z2276,Z2276⟩,⟨Z3319,(R (R Z6896 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z783 u12 12),Z4558,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1725,(R Z5395 u90 90),Z1725,Z1725⟩,⟨Z2446,Z5794,Z2446,Z2446⟩,⟨Z3563,Z7241,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3860,(R (R Z7557 u40 40) u104 104),(R Z165 u12 12)⟩,⟨(R u117 Z1053 117),(R Z5121 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R Z5512 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6318,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4272 u90 90),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R Z5234 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2188,Z5588,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z6757,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4390 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1577,(R Z5341 u90 90),Z1577,Z1577⟩,⟨(R (R Z2319 u46 46) u61 61),Z5685,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3372,(R (R Z7004 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z811,Z4642,Z811,Z811⟩,⟨Z1754,(R Z5417 u90 90),Z1754,Z1754⟩,⟨(R Z2503 u128 128),Z5822,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,(R (R Z7284 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R (R Z7348 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),Z4666,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R Z5422 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2509 57),Z5837,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R Z7578 u28 28),(R Z190 u84 84)⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5518 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6350,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4278 u90 90),Z7772,(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5244,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2200,Z5593,Z2200,Z2200⟩,⟨(R u57 Z3031 57),Z6780,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4395 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1589,(R Z5346 u90 90),Z1589,Z1589⟩,⟨Z2334,Z5692,Z2334,Z2334⟩,⟨Z3384,(R (R Z7030 u40 40) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7412,(R u65 Z28 65)⟩,⟨Z877,(R Z5063 u84 84),Z877,Z877⟩,⟨Z1789,Z5440,Z1789,Z1789⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5978,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),Z3955,(R (R Z7618 u40 40) u104 104),(R u78 Z288 78)⟩,⟨(R u7 Z1132 7),(R Z5157 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5535 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2855 117),(R (R Z6430 u40 40) u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4304 u90 90),(R (R Z7824 u40 40) u104 104),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨Z2228,Z5612,Z2228,Z2228⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6817,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4419 u93 93),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1649,(R Z5364 u90 90),Z1649,Z1649⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5753,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3469,(R (R Z7123 u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R (R Z7482 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z926,(R (R Z5081 u84 84) u90 90),Z926,Z926⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R Z2637 u52 52),Z6110,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),Z7697,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5196 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5553 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z6538 u28 28),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z531,Z4332,Z531,Z531⟩,⟨Z1391,Z5312,Z1391,Z1391⟩,⟨Z2253,Z5632,Z2253,Z2253⟩,⟨Z3254,Z6852,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z740 71),Z4486,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5382 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z5774,Z2431,Z2431⟩,⟨Z3510,Z7185,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R Z7524 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z5107 u84 84) u93 93),Z971,Z971⟩,⟨(R u116 Z1864 116),Z5491,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2698 116),(R (R Z6214 u40 40) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4259 u90 90) u93 93),(R Z7744 u28 28),(R u7 Z340 7)⟩,⟨Z1210,Z5221,Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5572 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6642,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4377 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2282,Z5665,Z2282,Z2282⟩,⟨Z3327,(R (R Z6954 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z791 76),Z4585,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1739,(R Z5401 u90 90),Z1739,Z1739⟩,⟨Z2452,Z5802,Z2452,Z2452⟩,⟨Z3572,(R Z7254 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4682,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5426 u93 93),Z1763,Z1763⟩,⟨(R u57 Z2522 57),Z5842,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R Z7588 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5139 u84 84),Z1088,Z1088⟩,⟨Z1955,(R Z5522 u93 93),Z1955,Z1955⟩,⟨Z2830,Z6370,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R Z4283 u90 90),(R (R Z7782 u40 40) u104 104),(R u65 Z430 65)⟩,⟨(R u30 Z1294 30),Z5251,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2210,Z5598,Z2210,Z2210⟩,⟨(R u121 Z3045 121),Z6793,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4399 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1601 u93 93),(R Z5351 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2344 u125 125),Z5709,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,Z7050,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z7435,(R u65 Z32 65)⟩,⟨Z885,(R Z5067 u84 84),Z885,Z885⟩,⟨Z1794,Z5447,Z1794,Z1794⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5998,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z292,(R (R Z4128 u84 84) u90 90),Z7627,Z292⟩,⟨(R u7 Z1141 7),(R Z5165 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5540 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2860,Z6462,Z2860,Z2860⟩⟩,⟨⟨Z509,(R Z4308 u90 90),(R (R Z7833 u40 40) u104 104),Z509⟩,⟨Z1374,Z5282,Z1374,Z1374⟩,⟨Z2237,Z5617,Z2237,Z2237⟩,⟨(R u116 Z3105 116),(R (R Z6834 u40 40) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4440,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5368 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2404,Z5759,Z2404,Z2404⟩,⟨Z3475,(R (R Z7140 u40 40) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,Z7494,(R u65 Z64 65)⟩,⟨Z938,(R (R Z5086 u84 84) u90 90),Z938,Z938⟩,⟨(R (R Z1839 u40 40) u52 52),Z5472,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 Z2643 116),(R Z6130 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4192 u90 90),(R (R Z7707 u40 40) u104 104),(R u71 Z327 71)⟩,⟨Z1177,(R Z5200 u90 90),Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z5558 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R Z6558 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4344,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R Z2266 u12 12),Z5637,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6865,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4506,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5387 u90 90),Z1706,Z1706⟩,⟨Z2437,Z5782,Z2437,Z2437⟩,⟨Z3519,Z7208,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7530 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5112 u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1894 u53 53),Z5498,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2706 116),Z6238,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u90 90),(R Z7750 u28 28),(R u71 Z363 71)⟩,⟨Z1223,(R Z5225 u93 93),Z1223,Z1223⟩,⟨Z2173,(R Z5578 u93 93),Z2173,Z2173⟩,⟨(R u121 Z2963 121),(R (R Z6686 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4383 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1554,(R (R Z5333 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u76 Z2287 76),Z5671,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3339,Z6985,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z798 78),Z4595,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5809,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3579,Z7261,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R Z7388 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4706,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z5431,Z1767,Z1767⟩,⟨(R u121 Z2542 121),Z5852,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R Z7596 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5147 u84 84),Z1108,Z1108⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5526 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2834,Z6386,Z2834,Z2834⟩⟩,⟨⟨Z450,(R Z4289 u90 90),Z7791,Z450⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨Z2217,Z5602,Z2217,Z2217⟩,⟨(R u121 Z3055 121),Z6802,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4404 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1605 u93 93),(R Z5355 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2377 126),Z5727,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7088,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7449 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1805,Z5454,Z1805,Z1805⟩,⟨(R u116 Z2602 116),Z6018,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4138 u84 84),(R Z7648 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5176 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5544 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2865 117),(R Z6494 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4314 u93 93),(R (R Z7847 u40 40) u104 104),(R Z517 u12 12)⟩,⟨Z1379,Z5293,Z1379,Z1379⟩,⟨Z2241,Z5623,Z2241,Z2241⟩,⟨(R u126 Z3205 126),(R Z6841 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5373 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z5763,Z2409,Z2409⟩,⟨Z3498,Z7157,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,Z7503,(R u65 Z68 65)⟩,⟨Z943,(R Z5093 u84 84),Z943,Z943⟩,⟨(R u116 Z1847 116),Z5476,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2647 116),(R (R Z6150 u40 40) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4230,(R (R Z7724 u40 40) u104 104),(R u71 Z331 71)⟩,⟨Z1195,(R Z5205 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),(R Z5563 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z6586,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4362,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u30 Z1449 30),(R Z5320 u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u76 Z2272 76),Z5644,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3263 u125 125),(R (R Z6875 u40 40) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z758,Z4553,Z758,Z758⟩,⟨Z1720,(R Z5391 u90 90),Z1720,Z1720⟩,⟨Z2441,Z5789,Z2441,Z2441⟩,⟨Z3546,(R (R Z7222 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3854,Z7542,(R Z162 u12 12)⟩,⟨Z1023,(R Z5117 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5509 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6294,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4268 u90 90),(R Z7755 u28 28),(R Z386 u104 104)⟩,⟨(R Z1230 u84 84),(R Z5230 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2185,(R Z5585 u93 93),Z2185,Z2185⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6735,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4387 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1569,(R (R Z5338 u90 90) u93 93),Z1569,Z1569⟩,⟨Z2310,Z5679,Z2310,Z2310⟩,⟨Z3353,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z802 76),Z4614,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1751,(R Z5411 u90 90),Z1751,Z1751⟩,⟨Z2481,Z5817,Z2481,Z2481⟩,⟨Z3619,Z7275,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,Z7404,(R u65 Z23 65)⟩,⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨Z1779,Z5435,Z1779,Z1779⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5958,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3919 u93 93),(R (R Z7607 u40 40) u104 104),(R Z269 u14 14)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5151 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5531 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2850,Z6414,Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4294 u90 90),(R (R Z7809 u40 40) u104 104),(R u78 (R u76 Z467 76) 78)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2222,Z5607,Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6811,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4415 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5360 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z5737,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R (R Z7102 u40 40) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7473,(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨Z2629,(R (R Z6082 u40 40) u104 104),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5192 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5549 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2876,Z6510,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z523 76),Z4318,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨Z2245,Z5627,Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6847 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5377 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,Z5769,Z2420,Z2420⟩,⟨Z3505,(R (R Z7166 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7515,Z88⟩,⟨(R Z966 u84 84),(R (R Z5103 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),Z5482,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2693 116),(R Z6194 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4255 u90 90),(R Z7738 u28 28),(R u7 Z335 7)⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨Z2145,(R Z5567 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2951 121),Z6618,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4373 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1473 u61 61),(R Z5325 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u76 Z2277 76),Z5652,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3321,Z6906,Z3321,Z3321⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z4562,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1726,(R Z5396 u90 90),Z1726,Z1726⟩,⟨Z2448,Z5796,Z2448,Z2448⟩,⟨Z3564,Z7244,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3861,(R (R Z7558 u40 40) u104 104),(R Z166 u12 12)⟩,⟨(R u117 Z1056 117),(R Z5122 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5513 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2758 117),Z6322,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4273 u90 90),(R Z7763 u28 28),(R u1 Z398 1)⟩,⟨Z1235,Z5239,Z1235,Z1235⟩,⟨Z2189,Z5589,Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R (R Z6759 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4391 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1584,(R Z5342 u90 90),Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),Z5686,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3373,(R (R Z7017 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4646,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5418 u93 93),Z1755,Z1755⟩,⟨(R (R Z2504 u104 104) u128 128),Z5823,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3645,(R (R Z7286 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R Z7353 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),Z4667,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,(R Z5423 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2515 57),Z5838,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z194,Z3868,Z7581,Z194⟩,⟨Z1079,(R Z5133 u84 84),Z1079,Z1079⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5519 u93 93),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6358,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4279 u90 90),(R (R Z7777 u40 40) u104 104),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5246,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z5595,Z2202,Z2202⟩,⟨(R u57 Z3032 57),Z6782,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4396 u93 93),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1597,(R Z5347 u90 90),Z1597,Z1597⟩,⟨Z2336,Z5701,Z2336,Z2336⟩,⟨Z3385,Z7031,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,Z7416,(R u65 Z29 65)⟩,⟨Z879,(R Z5064 u84 84),Z879,Z879⟩,⟨Z1790,Z5441,Z1790,Z1790⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5986,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3963,(R (R Z7623 u40 40) u104 104),Z289⟩,⟨(R u7 Z1135 7),(R Z5158 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5536 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,Z6434,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z481 76),(R Z4305 u90 90),(R (R Z7826 u40 40) u104 104),(R u76 Z481 76)⟩,⟨Z1370,Z5276,Z1370,Z1370⟩,⟨Z2232,Z5614,Z2232,Z2232⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6824 u40 40) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4422,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1653 u94 94),(R Z5365 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5754,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3470,Z7124,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,Z7483,(R u1 Z45 1)⟩,⟨Z928,(R (R Z5082 u84 84) u90 90),Z928,Z928⟩,⟨Z1822,Z5468,Z1822,Z1822⟩,⟨(R Z2638 u52 52),Z6114,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4186 u84 84),Z7698,(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5197 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5554 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6542 u28 28),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨Z1392,(R (R Z5313 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2254,Z5633,Z2254,Z2254⟩,⟨Z3255,Z6856,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z742 71),Z4490,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5383 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2433,Z5776,Z2433,Z2433⟩,⟨Z3512,Z7191,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R (R (R Z7526 u28 28) u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R Z5108 u84 84) u93 93),Z973,Z973⟩,⟨(R Z1866 u104 104),Z5492,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 Z2700 116),Z6218,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4260 u90 90) u93 93),(R Z7745 u28 28),(R u7 Z342 7)⟩,⟨Z1212,(R Z5222 u93 93),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5574 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z6654 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4379 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5330 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2283 76),Z5667,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3333,(R (R Z6966 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z4586,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1740,(R Z5402 u90 90),Z1740,Z1740⟩,⟨Z2453,Z5804,Z2453,Z2453⟩,⟨Z3574,(R Z7256 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R (R Z7365 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z5428 u93 93),Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z5846,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5141 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1957,(R Z5523 u93 93),Z1957,Z1957⟩,⟨Z2831,Z6374,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),(R Z4284 u90 90),(R (R Z7787 u40 40) u104 104),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),Z5253,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,Z5599,Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R Z6796 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4400 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1602 u93 93),(R Z5352 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2345 u125 125),Z5714,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,(R (R Z7077 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z7437,(R u65 Z33 65)⟩,⟨Z887,(R Z5070 u84 84),Z887,Z887⟩,⟨Z1796,Z5449,Z1796,Z1796⟩,⟨(R u116 Z2589 116),Z6002,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4130 u84 84),Z7631,(R u78 Z293 78)⟩,⟨(R u7 Z1143 7),(R Z5166 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5541 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2862 117),(R (R Z6474 u40 40) u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z512,(R Z4309 u90 90),(R (R Z7834 u40 40) u104 104),Z512⟩,⟨Z1375,Z5284,Z1375,Z1375⟩,⟨Z2238,Z5618,Z2238,Z2238⟩,⟨(R u116 Z3106 116),Z6835,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4442,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5370 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2406,Z5760,Z2406,Z2406⟩,⟨Z3477,(R (R Z7147 u40 40) u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R (R Z7496 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z940,(R (R Z5087 u84 84) u90 90),Z940,Z940⟩,⟨(R Z1842 u52 52),Z5473,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2644 116),Z6134,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4199 u93 93),(R (R Z7713 u40 40) u104 104),(R u71 Z328 71)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5559 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),(R Z6566 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4350,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R Z5317 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2267 u12 12),Z5638,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6866,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4510,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5388 u90 90),Z1712,Z1712⟩,⟨Z2438,Z5786,Z2438,Z2438⟩,⟨Z3521,(R (R Z7210 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z7532,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5113 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1897 u53 53),Z5501,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2709 116),Z6262,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4264 u90 90),(R Z7751 u28 28),(R u71 Z365 71)⟩,⟨Z1224,(R Z5227 u93 93),Z1224,Z1224⟩,⟨Z2177,(R Z5579 u93 93),Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u125 125),Z6690,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4384 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1557,(R (R Z5334 u90 90) u93 93),Z1557,Z1557⟩,⟨(R u76 Z2288 76),Z5672,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3341,(R (R Z6987 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),Z4598,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1746,(R Z5407 u90 90),Z1746,Z1746⟩,⟨(R (R Z2477 u46 46) u64 64),Z5810,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3591,Z7262,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R (R Z7389 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4726,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z5432,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R (R Z7600 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5148 u84 84),Z1114,Z1114⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5527 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2842,Z6390,Z2842,Z2842⟩⟩,⟨⟨Z460,(R Z4290 u90 90),(R (R Z7798 u40 40) u104 104),Z460⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2219,Z5603,Z2219,Z2219⟩,⟨(R u121 Z3056 121),(R Z6808 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4409 u93 93),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1606,(R Z5356 u90 90),Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z5730,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R (R Z7090 u40 40) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7456 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1808,Z5456,Z1808,Z1808⟩,⟨(R Z2611 u118 118),Z6030,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4142 u84 84),(R (R Z7662 u40 40) u104 104),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5180 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5545 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2866 117),Z6498,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4315 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨Z2242,Z5624,Z2242,Z2242⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4458,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5374 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,Z5765,Z2411,Z2411⟩,⟨Z3500,(R (R Z7158 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,Z7505,(R u65 Z69 65)⟩,⟨Z954,(R Z5096 u84 84),Z954,Z954⟩,⟨Z1848,Z5479,Z1848,Z1848⟩,⟨(R u116 Z2649 116),Z6154,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4233,Z7727,(R u71 Z332 71)⟩,⟨Z1197,(R Z5206 u90 90),Z1197,Z1197⟩,⟨Z2131,(R Z5564 u93 93),Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6602,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4370 u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u30 Z1450 30),(R Z5321 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2273,Z5646,Z2273,Z2273⟩,⟨Z3317,(R (R Z6877 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4554,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1723,(R Z5392 u90 90),Z1723,Z1723⟩,⟨Z2443,Z5790,Z2443,Z2443⟩,⟨Z3547,Z7223,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R (R Z7547 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z1044,(R Z5119 u84 84),Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R Z5510 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6310 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z387,(R Z4270 u90 90),(R (R (R Z7759 u28 28) u40 40) u104 104),Z387⟩,⟨(R Z1231 u84 84),(R Z5232 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2186,(R Z5586 u93 93),Z2186,Z2186⟩,⟨Z3018,Z6737,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z594 76),(R Z4388 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1571,(R (R Z5339 u90 90) u93 93),Z1571,Z1571⟩,⟨(R (R Z2316 u46 46) u61 61),Z5680,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R Z6997 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z803 76),Z4618,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1752,(R Z5415 u90 90),Z1752,Z1752⟩,⟨Z2487,Z5818,Z2487,Z2487⟩,⟨Z3620,Z7277,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7405,(R u65 Z25 65)⟩,⟨Z864,(R (R Z5059 u84 84) u93 93),Z864,Z864⟩,⟨Z1782,Z5436,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5962,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,Z3923,(R (R Z7613 u40 40) u104 104),Z270⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5152 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1977,(R Z5532 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2852 117),Z6418,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4295 u90 90),(R (R Z7811 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z5608,Z2224,Z2224⟩,⟨(R u121 Z3060 121),(R (R Z6813 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4416 u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1637,(R Z5361 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z5740,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R (R Z7113 u40 40) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R (R Z7474 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5078 u84 84) u90 90),Z917,Z917⟩,⟨Z1816,Z5463,Z1816,Z1816⟩,⟨Z2632,Z6086,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R Z4166 u84 84),(R Z7693 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5193 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z5550 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,(R (R Z6514 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z525 76),Z4322,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨Z2247,Z5629,Z2247,Z2247⟩,⟨(R (R Z3233 u61 61) u64 64),Z6848,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4474,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5379 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z5771,Z2428,Z2428⟩,⟨Z3506,Z7167,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R (R Z7517 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z5104 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1858 116),Z5485,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2694 116),Z6198,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4256 u90 90),(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨Z2151,(R Z5569 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2952 121),Z6626,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4374 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u76 Z2278 76),Z5660,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3323,(R (R Z6912 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z787 78),Z4570,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1727,(R Z5397 u90 90),Z1727,Z1727⟩,⟨Z2449,Z5799,Z2449,Z2449⟩,⟨Z3568,Z7247,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3862,(R (R Z7560 u40 40) u104 104),(R u76 Z178 76)⟩,⟨(R u117 Z1062 117),(R Z5126 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,(R Z5514 u93 93),Z1919,Z1919⟩,⟨(R u117 Z2761 117),(R (R Z6330 u40 40) u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u90 90),(R Z7767 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5240,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z5590,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z6761,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4392 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1585,(R Z5343 u90 90),Z1585,Z1585⟩,⟨Z2323,Z5688,Z2323,Z2323⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5419 u93 93),Z1756,Z1756⟩,⟨(R (R Z2505 u104 104) u128 128),Z5827,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3647,Z7287,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R (R Z7357 u28 28) u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z833,Z4670,Z833,Z833⟩,⟨Z1761,(R Z5424 u93 93),Z1761,Z1761⟩,⟨(R u57 Z2516 57),Z5840,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R (R Z7583 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5136 u84 84),Z1082,Z1082⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5520 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6362 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4281 u90 90),Z7778,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5248,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5596,Z2204,Z2204⟩,⟨(R u57 Z3033 57),Z6786,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4397 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1598,(R Z5349 u90 90),Z1598,Z1598⟩,⟨Z2339,Z5706,Z2339,Z2339⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R (R Z7418 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z880,(R Z5065 u84 84),Z880,Z880⟩,⟨Z1791,Z5444,Z1791,Z1791⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5990 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u78 Z290 78),Z3967,(R (R Z7624 u40 40) u104 104),(R u78 Z290 78)⟩,⟨(R u7 Z1137 7),(R Z5159 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5537 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z6450,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z484 78),(R Z4306 u90 90),Z7827,(R u78 Z484 78)⟩,⟨Z1372,Z5278,Z1372,Z1372⟩,⟨Z2233,Z5615,Z2233,Z2233⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6829 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4432,Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5366 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2401,Z5755,Z2401,Z2401⟩,⟨Z3471,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨Z930,(R (R Z5083 u84 84) u90 90),Z930,Z930⟩,⟨Z1827,Z5470,Z1827,Z1827⟩,⟨(R u116 Z2640 116),Z6118,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4190 u90 90),(R (R Z7700 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5198 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5556 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2911 116),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z538,Z4338,Z538,Z538⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨Z2256,Z5635,Z2256,Z2256⟩,⟨Z3256,(R (R Z6858 u40 40) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z745 71),Z4494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5384 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2434,Z5777,Z2434,Z2434⟩,⟨Z3515,(R (R Z7197 u40 40) u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R Z7527 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5109 u84 84) u93 93),Z976,Z976⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z6222,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4261 u90 90),(R Z7747 u28 28),(R u71 Z361 71)⟩,⟨Z1217,(R Z5223 u93 93),Z1217,Z1217⟩,⟨Z2167,(R Z5575 u93 93),Z2167,Z2167⟩,⟨(R u121 Z2961 121),(R (R Z6674 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4380 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5331 u90 90) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2284 76),Z5669,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3335,(R Z6982 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),Z4590,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1741,(R Z5403 u90 90),Z1741,Z1741⟩,⟨Z2454,Z5805,Z2454,Z2454⟩,⟨Z3575,Z7258,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,Z7367,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4698,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5429 u93 93),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5850,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5142 u84 84),Z1103,Z1103⟩,⟨Z1959,(R Z5524 u93 93),Z1959,Z1959⟩,⟨Z2832,Z6378,Z2832,Z2832⟩⟩,⟨⟨Z436,(R Z4286 u90 90),(R (R Z7788 u40 40) u104 104),Z436⟩,⟨(R (R Z1312 u28 28) u58 58),Z5256,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2213,Z5600,Z2213,Z2213⟩,⟨(R u121 Z3047 121),Z6799,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4402 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1603 u93 93),(R Z5353 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2346 u125 125),Z5717,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,Z7082,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7440,(R u65 Z34 65)⟩,⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨Z1797,Z5452,Z1797,Z1797⟩,⟨(R u116 Z2590 116),(R (R Z6010 u40 40) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z296,(R (R Z4133 u84 84) u93 93),(R Z7643 u28 28),Z296⟩,⟨(R u7 Z1145 7),(R Z5172 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5542 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2863 117),Z6478,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4310 u90 90),(R (R Z7843 u40 40) u104 104),(R Z514 u12 12)⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨Z2239,Z5619,Z2239,Z2239⟩,⟨(R u116 Z3117 116),(R Z6839 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4444,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5371 u90 90),Z1659,Z1659⟩,⟨Z2407,Z5761,Z2407,Z2407⟩,⟨Z3489,(R (R Z7153 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7497,(R u65 Z66 65)⟩,⟨Z941,(R (R Z5088 u84 84) u93 93),Z941,Z941⟩,⟨(R (R Z1843 u40 40) u52 52),Z5474,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u116 Z2645 116),Z6138,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4200 u93 93),Z7714,(R u71 Z329 71)⟩,⟨Z1189,(R Z5202 u90 90),Z1189,Z1189⟩,⟨(R u121 Z2125 121),(R Z5560 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z6570,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4358,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R Z5318 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2270,Z5640,Z2270,Z2270⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6869 u40 40) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4542,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R Z5389 u90 90),Z1713,Z1713⟩,⟨Z2439,Z5787,Z2439,Z2439⟩,⟨Z3525,Z7212,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z157,Z3837,(R (R Z7534 u40 40) u104 104),Z157⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5114 u84 84) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R u116 Z2713 116),(R (R Z6274 u40 40) u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4266 u90 90),(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨Z1228,(R Z5228 u93 93),Z1228,Z1228⟩,⟨Z2180,(R Z5580 u93 93),Z2180,Z2180⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6726 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4385 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1560,(R (R Z5335 u90 90) u93 93),Z1560,Z1560⟩,⟨Z2289,Z5673,Z2289,Z2289⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z800 78),Z4602,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1749,(R Z5409 u90 90),Z1749,Z1749⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5814,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3610,(R (R Z7267 u40 40) u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7398,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4730,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5433,Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z5861,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,(R Z3903 u84 84),Z7601,Z247⟩,⟨(R Z1123 u94 94),(R Z5149 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5529 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2843,Z6406,Z2843,Z2843⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z4291 u90 90),(R (R Z7803 u40 40) u104 104),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1362 u28 28),Z5267,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2220,Z5605,Z2220,Z2220⟩,⟨(R u121 Z3057 121),Z6809,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4413 u93 93),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1614,(R Z5357 u90 90),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z5731,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z7096,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7463 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5075 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1813,Z5457,Z1813,Z1813⟩,⟨Z2613,Z6046,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R (R Z7668 u40 40) u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5546 u93 93),Z2083,Z2083⟩,⟨Z2868,Z6502,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z520 76),(R Z4316 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1384,Z5297,Z1384,Z1384⟩,⟨Z2243,Z5625,Z2243,Z2243⟩,⟨Z3211,(R Z6844 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5375 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2413,Z5766,Z2413,Z2413⟩,⟨Z3501,(R (R Z7163 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3792,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨Z958,(R Z5101 u84 84),Z958,Z958⟩,⟨(R u116 Z1852 116),Z5480,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2658,Z6174,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z4249,(R (R (R Z7736 u28 28) u40 40) u104 104),(R u71 Z333 71)⟩,⟨Z1200,(R Z5207 u90 90),Z1200,Z1200⟩,⟨Z2136,(R Z5565 u93 93),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6610 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4371 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u30 Z1455 30),(R Z5322 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u76 Z2275 76),Z5650,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4555,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1724,(R Z5394 u90 90),Z1724,Z1724⟩,⟨Z2444,Z5793,Z2444,Z2444⟩,⟨Z3550,Z7239,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z7549,Z164⟩,⟨(R Z1046 u53 53),(R Z5120 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1909 117),(R Z5511 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6314,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u90 90),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R Z5233 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2187,Z5587,Z2187,Z2187⟩,⟨(R u57 Z3019 57),(R (R Z6743 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4389 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1572,(R Z5340 u90 90),Z1572,Z1572⟩,⟨(R (R Z2318 u46 46) u61 61),Z5682,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z6998 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z804,Z4620,Z804,Z804⟩,⟨Z1753,(R Z5416 u90 90),Z1753,Z1753⟩,⟨(R (R Z2501 u104 104) u128 128),Z5821,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3642,(R (R Z7283 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R (R Z7406 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z868,(R Z5060 u84 84),Z868,Z868⟩,⟨Z1787,Z5437,Z1787,Z1787⟩,⟨Z2560,Z5970,Z2560,Z2560⟩⟩,⟨⟨Z286,Z3927,Z7614,Z286⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5155 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5533 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2853 117),Z6422,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4296 u90 90),(R (R Z7818 u40 40) u104 104),(R u78 Z473 78)⟩,⟨(R Z1366 u28 28),Z5272,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2225,Z5609,Z2225,Z2225⟩,⟨Z3069,Z6814,Z3069,Z3069⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4417 u93 93),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1638,(R Z5362 u90 90),Z1638,Z1638⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5751,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3445,Z7119,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R (R Z7479 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z919,(R (R Z5079 u84 84) u90 90),Z919,Z919⟩,⟨Z1817,Z5464,Z1817,Z1817⟩,⟨(R Z2634 u52 52),Z6102,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4170 u84 84),(R Z7694 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z5551 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6518,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4329,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨Z2248,Z5630,Z2248,Z2248⟩,⟨(R (R Z3234 u61 61) u64 64),Z6849,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4476,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5380 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z5772,Z2429,Z2429⟩,⟨Z3508,Z7179,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R Z7522 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5105 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,Z5486,Z1859,Z1859⟩,⟨(R u116 Z2695 116),Z6202,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4257 u90 90) u93 93),(R Z7741 u28 28),(R u7 Z337 7)⟩,⟨Z1206,Z5216,Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5570 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R (R Z6634 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4375 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5327 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2280,Z5662,Z2280,Z2280⟩,⟨Z3324,(R (R Z6941 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z788 78),Z4578,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1729,(R Z5398 u90 90),Z1729,Z1729⟩,⟨Z2450,Z5800,Z2450,Z2450⟩,⟨Z3569,(R Z7250 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3863,Z7561,(R u76 Z182 76)⟩,⟨(R Z1070 u93 93),(R Z5127 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1924,(R Z5515 u93 93),Z1924,Z1924⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6334,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u90 90),Z7769,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5241,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5591,Z2196,Z2196⟩,⟨(R u57 Z3029 57),(R (R Z6774 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R Z4393 u93 93),Z599,Z599⟩,⟨Z1586,(R Z5344 u90 90),Z1586,Z1586⟩,⟨Z2325,Z5690,Z2325,Z2325⟩,⟨Z3376,(R (R Z7027 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5420 u93 93),Z1757,Z1757⟩,⟨(R (R Z2506 u104 104) u128 128),Z5829,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3649,Z7293,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39496 ok39496)
