import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473723) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 9150638986443679940632) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 15435874362) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973774) (lf 8191291205416773091360) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 15034171548) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 125358687682646) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 114362363281476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 12214951990) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511141) (lf 1026943871886327852) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 6272613635771236352008) (lf 5302214727) (lf 5302214727)) (lf 1153054011597390000)) (node (node (lf 10330573015638421454868) (lf 9150359763266782461976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282388643) (lf 8486367065097252634678) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748167) (lf 82473304375316) (lf 119311441748167) (lf 119311441748167)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 1026919681556774964) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 1080983770222166080) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 93469628776486) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95118293049477) (lf 1026904287253135384) (lf 95118293049477) (lf 95118293049477)) (node (lf 10846928735012479320070) (lf 1080992563899269226) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1080992568060018794) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 1769560) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893637) (lf 119861129830486) (lf 1677893637) (lf 1677893637)) (node (lf 4228243495) (lf 1008906384169156660) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 114358336749576) (lf 1712209) (lf 1712209)) (lf 8121147479)) (node (node (lf 972861642219094152) (lf 8855256894083166552088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499191) (lf 1026943872557416502) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7969849205141493235732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 12215091254) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6778593349) (lf 128655746220096) (lf 6778593349) (lf 6778593349)) (node (lf 15504007363) (lf 122057199960106) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 15033663627) (lf 1433735) (lf 1433735)) (node (lf 11812520100) (lf 7084369473998944649260) (lf 11812520100) (lf 11812520100)) (node (lf 12175328513094792527882) (lf 1117024664016584816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833871) (lf 8191291225207982391364) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 47830433718291) (lf 15301640199) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446929) (lf 981894682009731124) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206673) (lf 114358336749576) (lf 15101206673) (lf 15101206673)) (lf 25233924184)) (node (node (lf 103914654638235) (lf 8633941001194523066392) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 900825483422728250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 130851950936086) (lf 123709622509721) (lf 123709622509721)) (lf 3195173))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 1080969474155085888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 125357748158536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741613220) (lf 7969885249331675054128) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 5436219409) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 7896071249239915102252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906463941) (lf 76974940848136) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 130855843250256) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 1026906487148806168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174817457) (lf 9150620987438333214772) (lf 16174817457) (lf 16174817457)) (node (lf 981902380672499858) (lf 7969786150348663422988) (lf 981902380672499858) (lf 981902380672499858)) (lf 1157561459784024256)) (node (node (lf 4228128799) (lf 1117012564556840984) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 131956025983034) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 91270202834976) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 35736342749209) (lf 819749700650844204) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 16643981370) (lf 106115691421857) (lf 106115691421857)) (node (lf 1004422578034032798) (lf 7969759141945038684196) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 614411) (lf 85772108652568) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 125359359230052) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 128657222615126) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 130855037943876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 136347495383051) (lf 12013707411) (lf 12013707411)) (node (lf 6936768500368374268044) (lf 1117015864433901612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 90169080578056) (lf 7449731143) (lf 7449731143)) (lf 811059)) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 29140480991253) (lf 8633977046484216512566) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881943) (lf 90169885884436) (lf 122610110881943) (lf 122610110881943)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 1116991674104348724) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 1035951072483262528) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 108862791794726) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 1116976279532273688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282290339) (lf 16644276344) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013061) (lf 16107913328) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177957) (lf 107764890763326) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516071190675) (lf 14362435670) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 864790088797077556) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 130851011411976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986667575)) (node (node (lf 10404224882845061103626) (lf 119856968450072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512784544503578646) (lf 1117015865104990262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 8191048005539336503318) (lf 1777753) (lf 1777753)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 3422855203) (lf 15033663546) (lf 3422855203) (lf 3422855203)) (node (lf 15369543875) (lf 8412679177889687191624) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 8781505956480817807402) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695919) (lf 1278091) (lf 1695919) (lf 1695919)) (node (lf 11812503688) (lf 8412535047308448284716) (lf 11812503688) (lf 11812503688)) (node (lf 15772278987) (lf 126459138850916) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090831) (lf 122058944790596) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447049751) (lf 15435874315) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783085) (lf 1008923976355463220) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178546321) (lf 81373255860236) (lf 132505178546321) (lf 132505178546321)) (lf 16712122584)) (node (node (lf 88521223348365) (lf 7896107267041817853976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814563866) (lf 1035933474257109050) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930377) (lf 7674728322658879438870) (lf 136904298930377) (lf 136904298930377)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 123158725361736) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 131954818023496) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219110) (lf 118759067680816) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 1008916279237083180) (lf 1417261) (lf 1417261)) (node (lf 14027366541) (lf 82472499068936) (lf 14027366541) (lf 14027366541)) (lf 202317723467824)) (node (node (lf 7896026205551422750854) (lf 1116978479696379928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 729109) (lf 111060070252556) (lf 729109) (lf 729109)) (lf 3227907)) (node (node (lf 6375596059) (lf 1080987066072694808) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 126458870415418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489179290) (lf 104464342564896) (lf 122060489179290) (lf 122060489179290)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1297071879269629976) (lf 1026915283510263852) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115557105825) (lf 981902379396546624) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 104464611000356) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1663115) (lf 819738704125280280) (lf 1663115) (lf 1663115)) (node (lf 15369281669) (lf 136354475507832) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 128657894621290) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 1622086) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 12886007872) (lf 14161207443) (lf 14161207443)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 7674593206973476683784) (lf 16040730831) (lf 16040730831)) (lf 2023635)) (node (node (lf 119307280507017) (lf 8855247886883911794712) (lf 119307280507017) (lf 119307280507017)) (node (lf 169328347742228) (lf 8486466144289054965814) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976631495) (lf 104463537258516) (lf 122609976631495) (lf 122609976631495)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 900819991501799478) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 15033958464) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 130853024677926) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187975) (lf 94568470110252) (lf 1187975) (lf 1187975)) (node (lf 15503646887) (lf 7379508371979579588652) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211819716) (lf 1117018066946818148) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906676909) (lf 118760007204926) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 1785991) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 7896071253637961613364) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 7674728314962298044424) (lf 16174948559) (lf 16174948559)) (lf 16577781975)) (node (node (lf 120407060603027) (lf 1053925882802421784) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 8855464076158700388406) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 91269531746326) (lf 66526426882121) (lf 66526426882121)) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 1278010) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 123159933681736) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542244) (lf 118758665027626) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 2214731789) (lf 94567328596012) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 100067101294636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 131956697071716) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 114362497499206) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615582834835) (lf 16644104312) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 1080983769416859700) (lf 132504104607919) (lf 132504104607919)) (node (lf 712787) (lf 87970325725196) (lf 712787) (lf 712787)) (lf 1941693)) (node (node (lf 720662262378037388) (lf 109961363914776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 12885426234) (lf 12953559197) (lf 12953559197)) (node (lf 1117015867454570696) (lf 118757322850326) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326247))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 119861130002518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 1035951073959657558) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941351) (lf 111063425695806) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 8412679162496524402732) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362766885004) (lf 6051225685288554807304) (lf 114362766885004) (lf 114362766885004)) (lf 132507191877809)) (node (node (lf 48929945346069) (lf 774702702684110872) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187603) (lf 1026920777309962294) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 130851279847436) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 10805829787) (lf 8634103130781108699160) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 1835066) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1576312102153994270) (lf 118757993938976) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 106113677910173) (lf 98966515957812) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231151776) (lf 8634040102376557953088) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709622460577) (lf 7969885242734605287460) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9887652990688889487364) (lf 963853892201398296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8412526040113556504708) (lf 15302099044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460469257547055112) (lf 15302606948) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1071986469458690218) (lf 130855440597066) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1220629) (lf 13422362631) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 104462731952136) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 119307817394313) (lf 1008906382290108440) (lf 119307817394313) (lf 119307817394313)) (node (lf 103366241173652) (lf 117659958689846) (lf 103366241173652) (lf 103366241173652)) (node (lf 122609976533143) (lf 114359142055956) (lf 122609976533143) (lf 122609976533143)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 1035927980323160118) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1613893) (lf 125357211287616) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 104465013653546) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302667) (lf 10469457931) (lf 1302667) (lf 1302667)) (node (lf 11208532105) (lf 8855247897879028072492) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819656) (lf 15436873830) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856929871) (lf 8191246189211708604484) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 810733705035423890) (lf 1835143) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 7969885227341442498568) (lf 15101206729) (lf 15101206729)) (lf 2039929)) (node (node (lf 981870491076804746) (lf 981890282084106264) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1107989974220161190) (lf 8855491097756464660534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 114359276273686) (lf 8120901657) (lf 8120901657)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 123158188490816) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1053965471529648200) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757741859012) (lf 118759067680816) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 3288473609) (lf 11543085063) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 1053936877918699564) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 136354877866086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 118760812511306) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 85772107989016) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766673) (lf 1080987067951743028) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 7010528436916257636364) (lf 14430134467) (lf 14430134467)) (lf 17249018049)) (node (node (lf 846764701413179532) (lf 8855401009271242670104) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864795044384964764) (lf 1053959967663112250) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9150593986187843141784) (lf 118757591285786) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260715))) (node (node (node (lf 13490004101) (lf 3506553) (lf 13490004101) (lf 13490004101)) (node (lf 10773348927599370608644) (lf 1053959971018719318) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8486430125394151096454) (lf 15034138710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 1556542) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1204243) (lf 1116992772206690358) (lf 1204243) (lf 1204243)) (node (lf 1351106279510409228) (lf 123159933452332) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 7010456377123196321800) (lf 5436465227) (lf 5436465227)) (lf 1153054011731837104)) (node (node (lf 18143619751945) (lf 1008900884731887640) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 7379562420672666271798) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 114358605185036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795)) (node (node (lf 10671579287) (lf 8855473066865280729112) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 1117018059967332410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 7305793446681575456800) (lf 123710025162959) (lf 123710025162959)) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 1080992560946430010) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708973726) (lf 118757993938976) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 128657491460202) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 8634112172065223917654) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 118760409858116) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 117656804573242) (lf 5570224147) (lf 5570224147)) (node (lf 97318390243469) (lf 1035951071141085228) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 87970057289736) (lf 6375989323) (lf 6375989323)) (lf 974947)) (node (node (lf 10330573011789929414664) (lf 94568200896536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 87970862596116) (lf 119311441748119) (lf 119311441748119)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 1035926880811532340) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 1117012567241195584) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 118758396592166) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 10537246853) (lf 1035911486507892760) (lf 10537246853) (lf 10537246853)) (node (lf 10847144907794593103878) (lf 1117021360918298730) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013063) (lf 1117021365079048298) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726117) (lf 130856380121176) (lf 15906726117) (lf 15906726117))) (node (node (lf 3556974613) (lf 123159664746582) (lf 3556974613) (lf 3556974613)) (node (lf 7449468967) (lf 8412535051706494795828) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 118756383326216) (lf 62127843434569) (lf 62127843434569)) (lf 8121147447)) (node (node (lf 972865490711134344) (lf 9150404799263056248856) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 30239992635415) (lf 1035951071812173878) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 104463537258516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 105563585773626) (lf 1335331) (lf 1335331)) (node (lf 6778560517) (lf 131954281152576) (lf 6778560517) (lf 6778560517)) (node (lf 15504007331) (lf 1392682) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 136349911810059) (lf 1695879) (lf 1695879)) (node (lf 96768164659336) (lf 7379517379178834346028) (lf 96768164659336) (lf 96768164659336)) (node (lf 1486246156383641610) (lf 16107962480) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 61030076833839) (lf 114362363281476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 30238650343447) (lf 15301927012) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215908654132681342992) (lf 1008916279773954100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948497) (lf 118756383326216) (lf 16174948497) (lf 16174948497)) (lf 140754200477912)) (node (node (lf 86322065875085) (lf 8855301930079440338968) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 963875879145439290) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 8191210135125922136086) (lf 136903762043081) (lf 136903762043081)) (lf 3227941))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 12886179904) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 8634112164368642523208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 108863462883376) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 12080021511) (lf 9731940489) (lf 9731940489)) (node (lf 1053937981860438154) (lf 8633941012189639344172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13624713357) (lf 7969624018563054534664) (lf 13624713357) (lf 13624713357)) (node (lf 62129856716849) (lf 122060286967896) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 1035913686403563544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 126455917625396) (lf 16174686353) (lf 16174686353)) (node (lf 680005) (lf 96766418878476) (lf 680005) (lf 680005)) (lf 3162371)) (node (node (lf 6375612447) (lf 14630977560) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 136354072559674) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410684874907) (lf 7674593220167616217120) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3375425) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 900814493943660588) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691323553) (lf 7896107289032050409536) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179345) (lf 93469494558756) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 774702707851493400) (lf 1155211) (lf 1155211)) (node (lf 15369347237) (lf 126458870857830) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 131955757547606) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 114362497499206) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 475143) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 15033794604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 7010501413119470108680) (lf 14027448523) (lf 14027448523)) (lf 679987)) (node (node (lf 119307280507029) (lf 7896017195049270280216) (lf 119307280507029) (lf 119307280507029)) (node (lf 169328347856932) (lf 109963377180726) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804250415303) (lf 6494019607249497178132) (lf 135804250415303) (lf 135804250415303)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 12080873524) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 1053965470992777280) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 111061815083046) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 6715425585324827770924) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 16644784248) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974509) (lf 108864402407486) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 15034171527) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 123157382381620) (lf 12819243183) (lf 12819243183)) (node (lf 1513271052884049936) (lf 7674701293364533772296) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 16712130791)) (node (node (lf 1270031589404983306) (lf 123155503333400) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 11437512780695877238806) (lf 15033876534) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 87970996813846) (lf 5973401673) (lf 5973401673)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 125354795368506) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 8634040106774604464200) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 107763548586026) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581133446) (lf 810742494416699403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1400875) (lf 8486322023603420708908) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 8855491123045232099428) (lf 14698504387) (lf 14698504387)) (node (lf 132507192090799) (lf 130855037943876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 1080992560946429963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 9150548929844295155764) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 81373255860236) (lf 132506252353681) (lf 132506252353681)) (lf 17181909208)) (node (node (lf 103914654638229) (lf 1008916277894905880) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414162721943142426) (lf 1053947873035026490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622395033) (lf 8191237156723686408214) (lf 123709622395033) (lf 123709622395033)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 1080973872201597000) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 136352864600136) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400238163494748198) (lf 130853695766576) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10805715081) (lf 1026920777309929479) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 8633977040986658373676) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513037) (lf 7674521149379438624776) (lf 15906513037) (lf 15906513037)) (lf 132507192107185)) (node (node (lf 1253401) (lf 10470227992) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 864791188308705334) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 118756651761676) (lf 5973254165) (lf 5973254165)) (lf 3260675)) (node (node (lf 4228112407) (lf 1117015863091724312) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 128657893703738) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 107762877497376) (lf 120410617757850) (lf 120410617757850)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808763408) (lf 1080958479038808108) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197630113) (lf 1008923977160769600) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 118758262374436) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 83566776221707) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 1835164) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 136354476015736) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 130855172161606) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 119860190306376) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488437388) (lf 125355869110316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 93467615510536) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 99517816152213) (lf 8634040096878999814198) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 107762072190996) (lf 122609976631447) (lf 122609976631447)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 963870386285101110) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 8486529200181396406336) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 96768432144426) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302673) (lf 98966516621364) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 7896017206044386557996) (lf 127005875298467) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 15302656100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941677) (lf 130854635290686) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626117) (lf 1785995) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040452267) (lf 981890283963154484) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 7969876220142187741192) (lf 123709085573321) (lf 123709085573321)) (lf 16577781943)) (node (node (lf 120407194820755) (lf 1080947480969297944) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 125356540198966) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882073) (lf 104463671476246) (lf 66526426882073) (lf 66526426882073)) (lf 3293467))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 900825489059938368) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1026940575230492744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603336999258325028) (lf 130853293113386) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473613) (lf 123156846174252) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 963864884029112364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 136354743648356) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 118760544075846) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118207768879251) (lf 16643981323) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460909) (lf 14631206964) (lf 12953460909) (lf 12953460909)) (node (lf 680003) (lf 7969732107153134878732) (lf 680003) (lf 680003)) (lf 17181802684)) (node (node (lf 846764701413228692) (lf 1008923974476415000) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058221) (lf 13422362682) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 130851950936086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162411))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10773348927599370608674) (lf 123159664885846) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023044291) (lf 1053965472469172310) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 114361960628286) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 1053942377423388726) (lf 14027071633) (lf 14027071633)) (node (lf 1351106279510458404) (lf 8634040091381441675308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756332376204) (lf 6125012661583527231496) (lf 129756332376204) (lf 129756332376204)) (lf 132507057660081)) (node (node (lf 18143619768329) (lf 7084324427007554584600) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 1053942375476838454) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 7969885229540465754124) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 10805829783) (lf 8855464059666025971736) (lf 10805829783) (lf 10805829783)) (node (lf 105565935550638) (lf 1035953265466703930) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 122056528871456) (lf 123710025195735) (lf 123710025195735)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 864790094971142196) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231053472) (lf 8855401031261475225664) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345441441) (lf 7969930278730879074340) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95118293082253) (lf 123155503964184) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 1080990364876013670) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 1053968771272491110) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1071986469458493610) (lf 118761215164496) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 29138736029715) (lf 13422878792) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 107761266884616) (lf 16040714439) (lf 16040714439)) (lf 135255098540210)) (node (node (lf 720660063086346376) (lf 8412535036313332006936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517749035156) (lf 123159933534262) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3408215) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773784) (lf 1053942378832674870) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4899512387) (lf 8634112159970596012096) (lf 4899512387) (lf 4899512387)) (node (lf 15369789635) (lf 108863060230186) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 105563586388032) (lf 1433739) (lf 1433739)) (node (lf 11879637129) (lf 9150395803058917769260) (lf 11879637129) (lf 11879637129)) (node (lf 972891882211803272) (lf 1080992568462671978) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856929839) (lf 108864805060676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 810731505810817156) (lf 1835147) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450033) (lf 8855301945472603127860) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 108860778528776) (lf 16174948553) (lf 16174948553)) (lf 206716307161176)) (node (node (lf 981871590588432522) (lf 1008911879848329240) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1107989974220161174) (lf 128655075131446) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426767385) (lf 118757322850326) (lf 66526426767385) (lf 66526426767385)) (lf 3244321))) (node (node (node (lf 73735) (lf 3457387) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 1026926278626541632) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1080987069293920328) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757741858980) (lf 1441840) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 5435957257) (lf 819754097288069172) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 1080958476085575724) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027415749) (lf 131957099724906) (lf 14027415749) (lf 14027415749)) (node (lf 1080995317913600174) (lf 130855440597066) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100615985488019) (lf 900805697582202904) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 1117015864970772532) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7969759128750899150860) (lf 14430134419) (lf 14430134419)) (lf 17248952545)) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1080981565829988410) (lf 1564735) (lf 1564735)) (node (lf 1117015867454455960) (lf 1261594) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3309867))) (node (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 11611185315) (lf 1080981568782991446) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 8486529212276024311894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 130854635290686) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 1116992771199516683) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 1080983768879988780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 7674539163777948139528) (lf 5436465223) (lf 5436465223)) (lf 1085498367919390896)) (node (node (lf 48930482233365) (lf 8412490000317058220056) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 118756651761676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 12819095707) (lf 9150620972045170425880) (lf 12819095707) (lf 12819095707)) (node (lf 105015575691422) (lf 15301640250) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162911) (lf 7674728328156437577760) (lf 123710025162911) (lf 123710025162911)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 15704342586) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 130852622024736) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 221195) (lf 85772108619800) (lf 221195) (lf 221195)) (node (lf 125906229436579) (lf 136354072854648) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 126458199326806) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 122058944790596) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 125351036928011) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511117) (lf 1053965469650599980) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 7010483398720960593928) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 10330573015638421454856) (lf 6715425574329711493144) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 819754100241744018) (lf 105565330604086) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610110881991) (lf 6272631656766815633428) (lf 122610110881991) (lf 122610110881991)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 106113677893785) (lf 1053941279321047092) (lf 106113677893785) (lf 106113677893785)) (node (lf 13356277955) (lf 14631305280) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 1359910) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11610988677) (lf 1053925882802143243) (lf 11610988677) (lf 11610988677)) (node (lf 10847144912192639614982) (lf 15704752234) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 15705260138) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941739) (lf 1818718) (lf 1941739) (lf 1941739))) (node (node (lf 3556941829) (lf 1117010364392734806) (lf 3556941829) (lf 3556941829)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 62127843385361) (lf 122054918258696) (lf 62127843385361) (lf 62127843385361)) (lf 7986798679)) (node (node (lf 972865490711117960) (lf 100065759117336) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307581975) (lf 1053965470321688630) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 117658213859386) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 136352327729216) (lf 13490495683) (lf 13490495683)) (node (lf 15772442819) (lf 130853293113386) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 1277959) (lf 1433759) (lf 1433759)) (node (lf 11141415048) (lf 7896026213243641315372) (lf 11141415048) (lf 11141415048)) (node (lf 13893198019) (lf 16644833400) (lf 13893198019) (lf 13893198019)) (node (lf 13503516619794991923246) (lf 118760409858116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47830836387863) (lf 1053968765702455398) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124826914795126800) (lf 9150485879449511854132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353737) (lf 122054918258696) (lf 132506252353737) (lf 132506252353737)) (lf 17181909238)) (node (node (lf 103914386186389) (lf 9150449835259330035736) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629418) (lf 123158187737146) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 119311441666201) (lf 104463671476246) (lf 119311441666201) (lf 119311441666201)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 29140078338083) (lf 963880281889751112) (lf 29140078338083) (lf 29140078338083)) (node (lf 113812943986883) (lf 126457259802696) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 7969930285327948841008) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 12080021515) (lf 10805715085) (lf 10805715085)) (node (lf 1053936882281627786) (lf 9150449846254446313516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906463885) (lf 81372987424776) (lf 15906463885) (lf 15906463885)) (node (lf 202317723713616) (lf 130856380121176) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026202252887867526) (lf 1053928084913078296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607889) (lf 128654940913716) (lf 132504104607889) (lf 132504104607889)) (node (lf 679957) (lf 104463000387596) (lf 679957) (lf 679957)) (lf 3187075)) (node (node (lf 2080595991) (lf 1026943870544150552) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211743) (lf 1785914) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489244874) (lf 93469226123296) (lf 122060489244874) (lf 122060489244874)) (lf 3522861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 963864888726962220) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744817) (lf 1008916280579260480) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490649) (lf 7969786163542802956324) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1269899) (lf 774702701744422923) (lf 1269899) (lf 1269899)) (node (lf 12148056197) (lf 128657894113386) (lf 12148056197) (lf 12148056197)) (node (lf 48933166964745) (lf 125359359737956) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245347) (lf 118760544075846) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10403111059) (lf 1105978) (lf 10403111059) (lf 10403111059)) (node (lf 8707655931444491223180) (lf 8634103141776224976940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 7969732104954111623176) (lf 14027448519) (lf 14027448519)) (lf 1666396739890462770)) (node (node (lf 88520954929289) (lf 1008905282778464280) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856916) (lf 1008923976489680950) (lf 169328347856916) (lf 169328347856916)) (node (lf 119311441649815) (lf 93468420816916) (lf 119311441649815) (lf 119311441649815)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 100066027585590) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 1080987068757049408) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 114360350015526) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 10201686040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282355879) (lf 810742494819418156) (lf 12282355879) (lf 12282355879)) (node (lf 119310502109321) (lf 1053967672163516516) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 111063425695806) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321931657349) (lf 15034171531) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 1080962874132086836) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 104462731952136) (lf 14027448521) (lf 14027448521)) (lf 16712130775)) (node (node (lf 87421711769747) (lf 1026904284635545624) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901719) (lf 90170020102166) (lf 8120901719) (lf 8120901719)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 3422904355) (lf 128653330300986) (lf 3422904355) (lf 3422904355)) (node (lf 13490495621) (lf 9150548940839411433544) (lf 13490495621) (lf 13490495621)) (node (lf 55531981545509) (lf 108863060230186) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1187857) (lf 819749699241558060) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 8633895976193365557292) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772246211) (lf 9150639028225121796196) (lf 15772246211) (lf 15772246211)) (node (lf 132507192058063) (lf 111063962566726) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517438318590189256710) (lf 1117021358502264843) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460911) (lf 117659824472116) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609906933904) (lf 82472767504396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2105581)) (node (node (lf 103914654638221) (lf 8633977029991542095896) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 1080969471201902650) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930329) (lf 8191246163922941165590) (lf 136904298930329) (lf 136904298930329)) (lf 3260711))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528357404677) (lf 1117002669220626504) (lf 55528357404677) (lf 55528357404677)) (node (lf 127007486189767) (lf 14631485526) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 107764890763326) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906414733) (lf 82472499068936) (lf 15906414733) (lf 15906414733)) (lf 141303419363537)) (node (node (lf 18143619768341) (lf 6641602569237720039448) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 963870381587251254) (lf 3959857203) (lf 3959857203)) (node (lf 565269) (lf 122055186694156) (lf 565269) (lf 565269)) (lf 3293443)) (node (node (lf 6375596055) (lf 15033630744) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 131956428636218) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 108862389141536) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 1297071879269580816) (lf 11544002604) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 869299194305052832) (lf 8412679173491640680512) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 141302345490593) (lf 1343524) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9887652990688889487364) (lf 864774695634010123) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 125905692565637) (lf 1053967667600113764) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1835226) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 118760812511306) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 123158725189704) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 93467615510536) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 119307817394325) (lf 7084369463003828371480) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996881045) (lf 8855401025763917086774) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 123157517402166) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 7969786166841337839658) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433745) (lf 100066027552775) (lf 1433745) (lf 1433745)) (node (lf 8486322024707295297670) (lf 1008905284120641580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 1053968771675144294) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 131956428857456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 1008911881727377460) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595529) (lf 107761266884616) (lf 132505178595529) (lf 132505178595529)) (lf 16577650871)) (node (node (lf 711654513434574986) (lf 10201022488) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135802505322647) (lf 8855473083357955145782) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 107762206408726) (lf 8120901705) (lf 8120901705)) (lf 3326235))) (node (node (node (lf 13221798021) (lf 3359083) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 963875883843240000) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 14631370824) (lf 1630279) (lf 1630279)) (node (lf 195719848296484) (lf 104465416306736) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267569981440010) (lf 119858310627372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 128658296356966) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913796814) (lf 130855172161606) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 100615985504407) (lf 774704908015599640) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 1026943872423198772) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 90169349013516) (lf 5839151171) (lf 5839151171)) (lf 17249018097)) (node (node (lf 846764701413228684) (lf 8412679151501408124952) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 1026938369496236090) (lf 12685058205) (lf 12685058205)) (node (lf 1117015867454570648) (lf 7674593216869081333786) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3195179))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 1026938373254447190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023109831) (lf 1080987070233444438) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 118760007204926) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 1080963973643681799) (lf 14027202705) (lf 14027202705)) (node (lf 1351106279510458380) (lf 8855401020266358947884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129755929673868) (lf 6272586614173472079880) (lf 129755929673868) (lf 129755929673868)) (lf 141303419117745)) (node (node (lf 48930482233367) (lf 7895981166252251250712) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691405347) (lf 1080963973643714614) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 108861046964236) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (node (lf 105565935550622) (lf 1053967664244621370) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195727) (lf 1310752) (lf 123710025195727) (lf 123710025195727)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 900818891990171700) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620096835744) (lf 9150548936441364922432) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 141302345375905) (lf 8191327236412815376420) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10537279629) (lf 1026904286984699928) (lf 10537279629) (lf 10537279629)) (node (lf 56628540137507) (lf 1117019161895043174) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455614661) (lf 1117019166055792742) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062978719843958954) (lf 1704016) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1677893651) (lf 13422362635) (lf 1677893651) (lf 1677893651)) (node (lf 4228243499) (lf 7084369478396991160372) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 108860778528776) (lf 16040845519) (lf 16040845519)) (lf 2023543)) (node (node (lf 7969714099905612644488) (lf 8486322012608304431128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846776247694688404) (lf 1080983769551077430) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 122055723565076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 1080963976596946998) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55530236715075) (lf 126456722931776) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 114360618450986) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 109961632866376) (lf 1695883) (lf 1695883)) (node (lf 11879620745) (lf 98967589650476) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1117021365481701482) (lf 1663051) (lf 1663051)) (node (lf 62129856897103) (lf 111063828348996) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 810733704834072708) (lf 1080989262411497483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446959) (lf 9150449850652492824628) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027399313) (lf 111059801817096) (lf 14027399313) (lf 14027399313)) (lf 25233924214)) (node (node (lf 88521223397525) (lf 8412580072309605793816) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 131953610063926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509769) (lf 122055857782806) (lf 123709622509769) (lf 123709622509769)) (lf 3277089))) (node (node (node (lf 188423) (lf 3539307) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 1035933477881299008) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 1117015866312949832) (lf 56630687948871) (lf 56630687948871)) (node (lf 125909249589412) (lf 130853695766576) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288604689) (lf 963869285364187188) (lf 3288604689) (lf 3288604689)) (node (lf 129204361715875) (lf 1116987273641410604) (lf 129204361715875) (lf 129204361715875)) (node (lf 15906513099) (lf 136355146301546) (lf 15906513099) (lf 15906513099)) (node (lf 1080995317645164718) (lf 118761215164496) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782145171) (lf 963856092365504536) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833297) (lf 15033860148) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 93467883945996) (lf 14698569923) (lf 14698569923)) (lf 17248952513)) (node (node (lf 2214846491) (lf 117657945423896) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 14362001466) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 8191210137324945391642) (lf 122610245066955) (lf 122610245066955)) (lf 3375405))) (node (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (node (lf 12148056227) (lf 1117010365802020950) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093574) (lf 8634103164865969160278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 108864805060676) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 12214255623) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511147) (lf 1117012565899018284) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 6051252706886319079432) (lf 6376005711) (lf 6376005711)) (lf 9445818464107209818288)) (node (node (lf 48929945329673) (lf 8486276976612030644248) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 1008911881861595190) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 130851279847436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 1053968763756265530) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 8191237162221244547104) (lf 122610245099727) (lf 122610245099727)) (lf 3391803))))) (node (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 16107044922) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926440472734) (lf 91270471270436) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 352267) (lf 85772107710475) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 1786012) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 8855491115348650704982) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 1605700) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 128649974464523) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 1080987067414872108) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 6125057697579801018376) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 88520954929301) (lf 810731499703140376) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 1008916279908171830) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 6493992585651732906004) (lf 135804653084887) (lf 135804653084887)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 1080962877085319220) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 1026943873228505152) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214162190496) (lf 107763280150566) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11611119757) (lf 1080947480969019403) (lf 11611119757) (lf 11611119757)) (node (lf 10847144912193109417990) (lf 16107405424) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125705) (lf 1117024663613931632) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 1949806) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321931657363) (lf 14362402902) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (node (lf 1513254010252492816) (lf 1114120) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 7986798647)) (node (node (lf 1269787) (lf 963853888912834584) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 1080987068085960758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 7010456384819777716246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 14631010362) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 1008923977697640520) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 104465013653546) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 1277963) (lf 1695903) (lf 1695903)) (node (lf 11812520072) (lf 1008906383632285740) (lf 11812520072) (lf 11812520072)) (node (lf 14698537163) (lf 9150621013826612281444) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090855) (lf 8781623064364780814404) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 109963242962996) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 130851011411976) (lf 123709085524113) (lf 123709085524113)) (lf 140754200477912)) (node (node (lf 103914386186381) (lf 105563317338136) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629402) (lf 1026926274868150330) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043033) (lf 7305793441184017317910) (lf 136903762043033) (lf 136903762043033)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 55528357404707) (lf 119860190478408) (lf 55528357404707) (lf 55528357404707)) (node (lf 118210990497987) (lf 128656283091016) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219142) (lf 114361021104176) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981793255562) (lf 105564659515436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906513093) (lf 6051207670890045292552) (lf 15906513093) (lf 15906513093)) (lf 202317723713584)) (node (node (lf 7896026205551489900678) (lf 1080949682677350424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 131953475846196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 729157) (lf 108861046964236) (lf 729157) (lf 729157)) (lf 3195139)) (node (node (lf 4228112411) (lf 1035951069798907928) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 125359358771258) (lf 34638576148511) (lf 34638576148511)) (node (lf 122060489244826) (lf 96767761055776) (lf 122060489244826) (lf 122060489244826)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 1297054836638023696) (lf 123156846313516) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 141300197744801) (lf 109964048269376) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179297) (lf 96768029491236) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1400971) (lf 810731504870522904) (lf 1400971) (lf 1400971)) (node (lf 15369412773) (lf 131956428996720) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 126458871365734) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900334283) (lf 122059079008326) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 12013723795) (lf 475147) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486540) (lf 8855464070661142249516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 91268592222216) (lf 14966989007) (lf 14966989007)) (lf 2023651)) (node (node (lf 119307817394327) (lf 8412526029114077249560) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387137825643986964) (lf 8412679167994082541622) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415255) (lf 96766955749396) (lf 135804250415255) (lf 135804250415255)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 864791194482769974) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 1117015865776078912) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 118758396592166) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187979) (lf 94568469331979) (lf 1187979) (lf 1187979)) (node (lf 15503581351) (lf 7084360466799689891884) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013001) (lf 1080989269927788644) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941733) (lf 114361960628286) (lf 1941733) (lf 1941733))) (node (node (lf 99516339658901) (lf 1785863) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 12080070708) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 7305793433487435923464) (lf 15101206735) (lf 15101206735)) (lf 16712130743)) (node (node (lf 120407194837147) (lf 1035911484024504344) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 8634103147273783115830) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401625) (lf 91269531746326) (lf 5973401625) (lf 5973401625)) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 131951865233466) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 117661166649416) (lf 125907571875973) (lf 125907571875973)) (node (lf 195719848542276) (lf 114360618450986) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1140957193) (lf 94561892663307) (lf 1140957193) (lf 1140957193)) (node (lf 58827831894059) (lf 8855256905078282829868) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772377291) (lf 128658162139236) (lf 15772377291) (lf 15772377291)) (node (lf 132507192058031) (lf 7969930297422576746566) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301523) (lf 1117021359777448042) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686383) (lf 123159933517876) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 82472767504396) (lf 1728595) (lf 1728595)) (lf 2105533)) (node (node (lf 103914386137229) (lf 9150485864056349065240) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 1116998268757737530) (lf 12953559213) (lf 12953559213)) (node (lf 136903761928345) (lf 8191291199919214952470) (lf 136903761928345) (lf 136903761928345)) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 13423050824) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023060679) (lf 1026943874704900182) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 108864402407486) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 1026920777309929483) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 1008923975818592300) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332376260) (lf 5903651732698609958920) (lf 129756332376260) (lf 129756332376260)) (lf 141303419363505)) (node (node (lf 13745439023113) (lf 6715389545532692463640) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 123157516599350) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257321074708) (lf 1146892) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3318163)) (node (node (lf 6375858207) (lf 8486529178191163850776) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 136354475212858) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 114359947362336) (lf 1826911) (lf 1826911)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 819754098697355316) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231151792) (lf 8486466149786613104704) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345441489) (lf 130852890460196) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1206973497100812292) (lf 900803497418096664) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 125906229436549) (lf 1080989265364385892) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473106039095364) (lf 1117018066544164964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690250) (lf 1654858) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (lf 1859763)) (node (node (lf 119307280490633) (lf 7896026202248525037592) (lf 119307280490633) (lf 119307280490633)) (node (lf 103366241173668) (lf 9150548930943806783542) (lf 103366241173668) (lf 103366241173668)) (node (lf 135804653068487) (lf 111060607123476) (lf 135804653068487) (lf 135804653068487)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 1026920781068402742) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8338874188302428700867) (lf 8855464081656258527296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 96768432144426) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 100066027552779) (lf 1695889) (lf 1695889)) (node (lf 11879637157) (lf 8486313016404165951532) (lf 11879637157) (lf 11879637157)) (node (lf 972888033719779464) (lf 1117019166458445926) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929895) (lf 7969885260326791331908) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 702645114753925252) (lf 136354475368568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 8412580087702768582708) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 7674737322161552801800) (lf 132506252353743) (lf 132506252353743)) (lf 1117028512710705334)) (node (node (lf 981871590655615114) (lf 7896071238244798824472) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 855784546461073558) (lf 126456051843126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 108861718052886) (lf 5973286937) (lf 5973286937)) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3391851) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 119859653607488) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 1026943873765376072) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 108863462883376) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 1116987273641295883) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 1035922479140782124) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314768067) (lf 131956831289446) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 114362765934666) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171548823) (lf 819740904289386520) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686381) (lf 1035951071677956148) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 93467883945996) (lf 14698602707) (lf 14698602707)) (lf 17249018081)) (node (node (lf 846763051944411276) (lf 8634040080386325397528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1035945568885194810) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962432152) (lf 104463939911706) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244331))) (node (node (node (lf 10268778629) (lf 3473785) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 1035945572509204566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7896134315035445444742) (lf 1117015867252473942) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 122058542137406) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351104630041640972) (lf 117659287601196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756332327052) (lf 84671522357256) (lf 129756332327052) (lf 129756332327052)) (lf 1153054011731837136)) (node (node (lf 48929945346057) (lf 981879286967664664) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691405331) (lf 12214288438) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 7969930265536739541004) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 14966595743) (lf 8634112137980363456536) (lf 14966595743) (lf 14966595743)) (node (lf 105565935485086) (lf 1080989262411497530) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 130852622024736) (lf 123710025195679) (lf 123710025195679)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 123157383184436) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 117660629778496) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909264) (lf 118758262374436) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11611021453) (lf 1026904284635267083) (lf 11611021453) (lf 11611021453)) (node (lf 56628540203047) (lf 15436316774) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125765) (lf 15436824678) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071985919098699946) (lf 122060286967896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3556941843) (lf 13422911560) (lf 3556941843) (lf 3556941843)) (node (lf 7449468971) (lf 7896026217641687826484) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 111059801817096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147495)) (node (node (lf 972865490711134356) (lf 8633895965198249279512) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103366241058964) (lf 14631223350) (lf 103366241058964) (lf 103366241058964)) (node (lf 8191327264458147414166) (lf 1212436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326223))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 1116992773615976502) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6778560579) (lf 8855491103254022799424) (lf 6778560579) (lf 6778560579)) (node (lf 15772475619) (lf 118758665027626) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302663) (lf 117658214293590) (lf 1302663) (lf 1302663)) (node (lf 96768164659336) (lf 819749694074175532) (lf 96768164659336) (lf 96768164659336)) (node (lf 1486230763019452426) (lf 15705309290) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129856897071) (lf 7969930296323065118788) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 810733705035423876) (lf 1117018059967332363) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079633) (lf 7969930263337716285448) (lf 16175079633) (lf 16175079633)) (lf 206716307161176)) (node (node (lf 88521223397517) (lf 8486367048604578218008) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107989974220062870) (lf 136351656640566) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 1228822) (lf 136904298930391) (lf 136904298930391)) (lf 3178789))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 1053947876390813760) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 15034024008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 7969876242132420296752) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5436088337) (lf 1116991672695062580) (lf 5436088337) (lf 5436088337)) (node (lf 783720904639398026) (lf 11543199788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027415693) (lf 136355548954736) (lf 14027415693) (lf 14027415693)) (node (lf 1076488969238724782) (lf 122059750096976) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782210711) (lf 119857237655576) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460881) (lf 125356405981236) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7674638245168773726220) (lf 14698569875) (lf 14698569875)) (lf 17248821441)) (node (node (lf 2214846487) (lf 1053962169773539352) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 15034171450) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 90170691190816) (lf 122610245066907) (lf 122610245066907)) (lf 3391789))) (node (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 15369281699) (lf 14362574934) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 8855464093750886432854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 111063828348996) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422724115) (lf 12214919222) (lf 3422724115) (lf 3422724115)) (node (lf 103915460059277) (lf 14631141420) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (lf 1153054011731607728)) (node (node (lf 48930482233353) (lf 8633850929201975492632) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 8412580088802280210486) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 82473304375316) (lf 122610110882003) (lf 122610110882003)) (lf 3178761)) (node (node (lf 12819095703) (lf 8855491081263790243864) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 1080990361923141690) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 8191246169420499304480) (lf 122610245099679) (lf 122610245099679)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p33532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e43387e2a0631d6c380502f87a63ed6359830a85ab1cb43a141a9810e079c1e182d503511f567da87d4a05b079c7fc8fff83ce017c1d28ffe8f371e6c1f54fc983ee183c11c447f80d211fa16ac7b105a93e3e3028607100f155c2f547b19f921ec220dc83f100d105620d874f082920a640488289e833e3c1668f40a05702340fe9018a05307cc065502782a2045a812c42508a5408e23785a29e130124784502186661b7a80fc5190d010a8e02f82a2a017017c805501d8b96189a80dc0f50a1a032a80cc0f50f17143c06540998f16026280bc34d019540561a780ca9f1b183c2d14815902a1dfa3b7c05b01121dbc7c64ff99ff2084a809c31b1f1d209e43f88269f63023c19380ca815b02b47d8814ca023022c279500f87620fea26cc09109b1403629f87009f7700bc04c4f998d6e2a7a7c6c4f900b6108c24584608f3f1e7c0564795815a1e5443e877f00e121ae3ca80ac8f371e6c0564805910221ac38647cf81ae01d602d80748f0f05cc06b83170f0d1e9e02d8f8c8f0f016c3c3883f0f9e0a8400480031f311e1e02d87870f4e3eea3cdc79b10be20127cfc0ad1f3e084a805c10103ca021c1e183a503523ffc3d187ae9f4700340568fa30ecd1f6e41f87daa01307fc1dc5007865a1b7a3d9c065040216240b143e983ce02141f481a9100e20fc3d9478b8f1602b23cbc79701593e961e180ad1f4a06a2802c32d0ded400e7fa8404a0033f6c106478f8f061e3a7ffc10102953ff60fd8ffb86560fda168c08705a11ff644087fc9ff31e8c3dd4fc990be1f62181c08b01ce0c0c7e44ff78466189a7fac873101d28965128965824625927f9c46f0b4d1de63bc883490e721d4439479d8f3a02b2418c88110613cfe1b6838c8fa71f4c79f83428ff710043bec77d0ff53fc615b83b89fdf3dc41c54fed8a7e1bf27f5c36d07153fa60fd83fa9fcf18ac77c4fe5883a3e2e0728f8a9fc70fec0fa841c9fc314440654fdf86760b1a7eec51d0c09207e071881e8f9721b43e54fdb8f761e0e43687829fb305cc1064fd791061fea7eac0f30c3208fa7e9c42709ed3f4604182f101313f3e06383fa9f9b3dc439e4fcb8faa3ed41a24f39808a3ce27b9cf730e791e3643f878c9f2f1c347cb88429f9301340544fbd810e017c1258fbd05a63f1e3e48fc590fe1f527e1c22d08393ebe02f8fbc8f171e5443e878a903f022c02180a88f8f06240e94773808601140eb476f903e02b43b9879e8ecb1f1c3e787650ede1dfc40e8fae8f331e640564faf9f5e01c27e0c0ad08c21e6440cc86d10313efe3e7883f10393ef612582a29f7701b4000814a9f7302541a18fb78f1a3ed643f87e89f67024428580ca8f4721b43d14fb18f4621b43cc4faf800a11827c5c08b03923e2a3d0c87d0f413e3603680ad1f1a1dfa7d6c85f0f613d067a083429f570cd41de4fa990fa1f1a3d6c87f0f593e9e1878313011e0cc412882e6902b21f440a4fa58f5a3e8e43f87969f431edc1074f9f9f1a1eda0dbc08d036d3e761fd832b08393e6e08281608f4b1e9442f87cc9f33052c03687a110fa1dfa7cbc88310d13e460478f909e6302447984f95845a189242bc88110ad3e4e06f820c9f230cc417141bb811a06ea7c7c24b054106ee08681ba8fcf0d0c05687e71f1b21f43ca4f8b809602a27c4c0b310cb02d41fd47778eee21927c3c52109dd3e161478f449f0702340dd4f818a3218223fcc5190c3d0fd629c86f687e70fd406283f28ef71dec3fc4f619ec21fea7bfc25904b61c6a7a9c3d11ea51de63bc88789efb01ec0d14f7b82b20ef27bcc71f0e753d667ac87fa9eef0db47bac73f1ee70e347b8c8710fdb22043f6477590e61dd440784009edf0f543a94f6d8e4a11642bc4f6b86f60e627b4c7550e893d9e3aa87429017094c016477d8efa202a7b2c40307523d8e40587f791061fda7b0c8830fd53d7e1b5838c9ebb01fc25c4f5b828e0ea23d5c7790f553d66441886e9eaf08b43134839910620e23f7c8750fdd0d461b2835101953d5601380290c913d4e114809d03a93d4619882de9e9f0d0410584049e9b0cbc1704f4b8d4a133c2774f49811e094419882e09e8f0244289842d09b13d161e683969e871d5c3a54f418f8e3cfe43e87e69e7b0f3c3a94f3b816e031c11c4f3980c603ac0c980809e6f217c3d24f3583ee181212ac0bd018600b2129c25304aa1c6a2cfc7310b3e01a428984789e6701a428984769e63145426c4f2f8e5a1802796c6f70e020cb4795c51d01953ca608585609e4f1c3c38a85a0905720ac2944f258eb21d2a791c72b0e913c8607581f3031a08e278fc0eb00c6066425680809e3b06542ed4241820a04da11dc241016608ea78dc5c90e953c663098f178a1e153278ac0c504793c4e07883669e23149c415c81510fa20aa787c32d0db916962d287110b3d187630e87529e1b18443a94f0b851e1982301c50d00d2127421284788c03180c06386009e0f14347834f0980c603bc25580809e0f12942a64f058ab2156c38c83971e070a5c142802c9e03164c2bf819e9dff0f5c3a94efd87a21d4a77dc25705bd3be639e86511def21c4422c88110893bd638c871105620ef2299c5330a8e032a779c7210b661cfa63ac5ad18e93bc6391873e9ddf0cfc3744eed86e60f741e24eeb84ae0cbc15a4ee9867e0bca773c459092d) (ReplayFast.packedGroup 6 0x328a8c0690b49453e33982b4a27b16fc89e478f8f1e02528a6c6af0cb1452e0478331019545263528698a28f036403651458ece1e028a1c7810f1a2152056c05d01594506176824b05a144fe02a802ca27b1d5c3a1513b81d6066404051398c8244de399871aa26b02dc05a86da8fab0c541a187d505a13ede18a824705d60b4a1a2cfb7068944ce0fc810d02d144c62c2912f8a3211f242cc51310b144b61bd83d50731203e3f7880ea257029c0ec512986560fea892d1250839449e28e8f0ea24b406431351238c561942890c12f0731447e1438396a23b1d643a9511b8aae179a09fc107036904e609f8013027144663aa9074a22f1a843a94859885a11e2420c84110b144563aa8752a2270e3c888c7090ca5443e3548700a21b1d0c387865aa2171fd41c551098e2e197a883c4cf214d4416384864ea207020c04390c6a203056487fc7350b4d43f639a83baa1f71d741b086f8a1f30f34147839ea1ef1d7c30f50f58eb61d4a879c07f034943c63ad85450c4d43be1e68752a1db0dec1cd50eb879a0e62874c4cf0bd5439e1138620a1cb1ffc3f78f3ea1c71cd40ac83baa1c318e434b50df845a106286ec4cf0bc9436e31e802ca1b31d443a786f6a1af01fc25d50d58eba0d8420e50d386620fda868c75d0ea5433e31e863b005943368648624a1971cfc7facff508054326115821b0195431e19f82f4a18b1f9417b50c386da0f2a831c089010e3f4a439c87310b13fa61a984169fa718b43454ddd86623fa26e1cf5307a2032c04581d49b531d442774da7884a127c23b420d841a418c04a41ef9fa613620f5c1eb03ca370a0f5c1eb1b4e07b46ee41eb83d6079c0f78da89b8707a40f38dc29abf036c06780d91abd43062308815902a01c23c5c1f701e61e2a85fc63f0d2d42f619686f10a221b6285dc5fd2173155c2f250b783f204340da50b58d6613d2859c0b7016a40fc31f86daa163172c31050af812a418c10750ad822606d2855cf251e8608f2854c1eb074a052a853c5570be61792852c10703e206f40da505d8d464172851c1b5036e04542f247c385d6091c7dd42778f8609dc3b450a18406181a84fc0a703a9416e36e905b0db540de3239036a13b1a94837509b80a20b1284cc6490e35425e1958366a12b10c4217871aa127139c8474fa5810e0c747d2509187aa0e5a7ffc7c10ed91e961d28fff0f4a0a82847c41308221d4a846c4a308f9422e0828189026d42263878744a10f0dec1cb50858a3211fa841c06503fe032a840c613047d41fe1008160a0fb1aac3778752a0f71a9434e4f639ec6100283cc6390cb140a6032902890d300bc43446f38dea1bcc3a950778c56194a80cc32b0406406283ac6ab0ea541ce1018f2a90db091c169886d04e941c609b813f02120e5a837c6dd0db641b631f869ca0d7107c22f50698d92032a833c10502d14196107809720c71e343dc506190fa114a82fc51d207d3cae19c8f2aa0bb18e434e4277887e09da82dc63f0cf94166350869c9fb73f6c107486990d201b282bc36d0789415622986af09e5414e2868476a0a30e2c3f6880d0801413e05a80b307ed3e864128fa0a09b04ac13e802ca0971a7431c864705314126212847ea08f07d41fb504584a60a62821c78300e1410628d842508f140fe19c86dca06314e4818501b8d4e0c2a7e5c1ff061b04140b04309861a1d441844fbd8a761c027ddc3151f960b4a7dcc33907ed0c1e02680e5060e07340544f418d4a1d4a441c027021e0e6414c48818d5e3bf242fc78300d91f4e1768315010e217c00187d290ff1a9c187487d885610a438d48758eaa1d2a436c7c30fad0efe1df816290d7014409d48698f021e3404b43bf8e6a0ee21dbc3b70e260efa433cfbf08c1218602f8f408fa70c543e9485f81063ee204cc08301311dbe280876e8ecb01843b2459f8b3e16820d4c31d0351216e034901a8f0f077c3c3485581063eea423c31b1f7901c602d807080db016c036407380b601ca037c05b00dd0a8602f82a085a7021c16941ab810a06aa230c06108c10256041809489830224260445f80c2117a231c06108c50a9602f82a4854f017c153414d80ba05320a5c05d029512fe04484be8987022426140978106025a420c875108d1f7e44087de8ed321b43b447c390da1f0a412c87d10d51d8e43e8762902721f4412481190262042401c81310051fd640987f48fcb204c3f24835908220d2411c8411045214e433885a909f219c429482190ce2082424c86710911c36441870c907f220c42a482f9106213a404c809105d1f1641f88608f8320fc3e247bd90be1ef23b3c87f0ecd1dc643f87c08e1b21a4386400d8ee200323b6c76d00191dae3b5800c8ed31da400647678ece00323b1c763001940e606b805b2071404e02f90129e9b023c7a64f51811e3d42783c0ef1e0d3c660798f18856b019c15a42e7811e0b9a16fc08f05bd0b8604782e085c7023c1714efb811e3bea172c08f05c911e6034847882c301940b0416780ca059a0b4c06502d1020603180808153022c054416580ca05920b1c06502c506d604681b4837302340dc447b80d211ea23ec06908f911de0348476a07b1cac7b34f33885a3cca78fc0491e3d3bae0338eea8fa71f4c169503b8d5e1d4a81cd00100d93e6e0f98065030e3e6a81bc645005940d617b90338fe2)) (q (ReplayFast.packedGroup 6 0x136c74b80590de21bd4753801f0646118c0b580069243136c27386170ea6007c0e285c10bd224826ffce571d3935b60348e90904b1c6438985a6815b030405f875f07f1000606c8317104a02b43bf800100d915ce92c80631a860b542f791510ae601a40318d3a924f35b479b457385aa15cc4934dfd9d76124c7694df9890e12347624d6d891a122c76e42d59ada496416a4dcfa35e19522bac31b1f5d0b566b6806900c60b5469d80631a86018c2ba4d459a3a348c2bac4891a410b5649c8d6d1a8a01a403280630c22184c68e8ce91a46340c0d1922b0aea0b542da88a89b97372c69d4dcd8d5a1d4a6e5c4851a6937263918dc79f9a3d7a6a2c0631a8935b66b690c0803f007c92e4d6d927235b42438491087201a46e3860b1d1d371e0348e809adb24e46cf8d6d0c163a74034848b1d21007e00f800f0d5e114a6b6c48100d2007c0078d6d243e122c6e48dcb1b9a371c2294dcd832a37ca6e5cec10c3237f26e4c61b0c2e37226e3c6af24b935b60348e8f1b8e122c76f8ec901ae13a44348d6c9b8f12040348065003e006c007816b1b8e114c09d81370d5e3dbc30d86170c1a37240b98dcd0916373a6e4ce01091637fa6e3c06900ca37242458eb91b8e183c6fc4dc99b963b046e4860f02e637ea6e5c60b0c32372c0b98dfca4cb21c43f68f5e9e6f3b4424a8ed291331cec40dc70d10dd15d60ba85751131001e40d88191e6e1e64003814ca4c718dc32d526180ce018c162525f8e2a1c3c2d1525d8036003c09d8f6f026d496e4118878a44b4894868823e8cff1fb41c8467b8cfe1c3c33d525980d23a842468e90a4af36d40b98dea9d173a1c2438e909d033a2c2438e80a4ab13a46b7524d8de60b1a0e2c0bf0389395e034924d1d2138ee71d82ed1cad37e60b98df8a4a747bc3a05251899e1a5a927c6b3014e13da926c48b2181492e21184bea4931fb41c552478c56193a8dad1b50e8149161358654a48702fc058816b047e48b2860c0631a4d002e0058003218149063548658a47f15447b6523d879e0d6c20e522d80ca018c916523b8916124473e52398e5e471291bc6b10ea541461b59050a46b442c89152338d4a1b62915d22b00ca018c918cd2302ea33a2916cd81245a33940328063245f05b4674522d80ca3604915c0631a05360e00d800f026e0f5409d4d819b02360c0b78daaa45305bc6dc522782e637ca912c0bf0162488e11f83d10471488606180b10d56153290fc0691d1d487606080bf00ce01941db872f238a0fda90dc00f003a1abc3598298a2570f5c89552198fda0e326c0c17302f2360290bc06900ca018c6db8d1d02e637b2884d109072d4856033806506f60ef2909c6370cf91d963b282a29ecb07940f38f64a423044c08481d2a41f0914906c3230545410e29390431059010e02180e30101482e12a8478a413146c23c52078c7e1a7a902c6d10c7e19da807c335201d480e05b80b50dbd48062ef8f82a3ff03940df80a8a3fb156437fc4350e35061e0c381628df71bec3a686fea3f7131c85d41c5838a04fa8fcc5bd0c3e454429951f7813a13ca8fac4bd0d0d47ce510812312c147c63ad853f0c4d47be43888450c9d444e39a871a906f1d7c79e48338e5e1d1a383c441106615bc383870b0ca646bc1c64833906620dc42487f5222547b622091eb8c5a193a8f4c1f52295479e26784f4a3cb18dc32c51e38e6a1672882d105071947863a684c909e5477e35b86310d0d47761eb86b3014e0c3a223c447089e00b28edc07f034141b6048808f20d947667448d29090e3a4a8ebc72b2389475631686512217442c42651d38116023c358829306214746143839ea39f01fc16451cd9c8635bc1768e5aa0ab024404580250022415427851cb817a02ec048808f0e1e1cac8dd492da28624b28e4c091011a17a28e3c72b0e8947163ac874485ab16fc16a51c184661072464d1c11191470e03f81a2a3630244047905d0116009400886a5236147068cf91a9125946fe3548752a37b0d84380518f811602348c751bb8d3a1a7c35086dca3730a3c32d51b78b8a16828dac87123671fb479f4f758b72048c7ba51a38d56468a8d8c4f509e614e422951af90921fc28cec3cf0116023c1ad919ca35b022c04681d6a33f0f44045808d233d46ae3989022a35302f48d3c0b9012202348a186070bd146963f78feaa3470244045853f09e546863168650a33f08b40ea48b3859a1a22444c889024622ca7adc7291eb546661e99198a33b1ab4187519b90a620023bdc3a90ef61cf28ccc2870621465e39183a90e7e1dee3bd887aa32b0af420e5193804202e40b49143126546462a684f2a2870244046880680df00bc8a1806ea31f0f4411281d4a31b022c046822703a9462e29c8626a313376471f83c31ce9461e391837307ba3d928c2c08b011a07528c1c72d0b8e1d643a3518184ba097c38d4505810e0c543ce44638a0a108c3328462a2ff446c26c517d82620e7a8bdc595085e11fa8bcc1fb036945de078917583ea032a8b9c4e10ea545c607881f7019545be74184911d3545b628d847ca2d70c9c17d916984a20b7a8b3cd6f006e367a8b2c0470101458e32a91619dee1cf28afc5590b2e10c438d515d88ce00b28a8c06522a1456e3168652a2b30154830515790e61a228aac77710ed454e7fa8ef0a27b1cb489e400d9052) (ReplayFast.packedGroup 6 0x16ec62345b1939616c44e9534b8e461c845bd40e583a6075c072823ea58b4b1427a5349867e10029a3c32705c14d1639982b10c6e19e288ac6a922294bae39992eaa68719f433c93418a3611da94ec6af25394cfe15c867aa51b4a343f0533d8b8e3c8a99dc20703a54ce640f84b4a66f1c8c5dd5051867e09ac8284f719ee20e42922cef910e21c24924516384d6458c92293358e0a442a999c7df10e14cc60b085a6a65f1ad437c532d8e66190c38d532b8096039c054532981020b22993d3230ca14c9640f84f6a6473bdc39d53218c7a4c7e13f865aa63b3e2c27b531b8556190c13053198a2e1bea970c6a925c146f63ae91bc8eeb1dd439e5161a2c247aa97bc33b25ed4c5e02a8452a62b0dac44c53138a76493a988d00525994c3e1b086faa61b20bc437530b84d64c26315871f1df11c9e1b587270e194c1e1b18700a1b7198432d845121b54c161b08416a00b40143805007a00e1c02981c73307794b5e39992d6a60309ac7f7cfef1de14bfe1b180caa5fb1d5497652fb8e6a05642d052f98a7e189297bc20708094bd629f861ea5e714fc37b501586c64052978c73108de1672977c53b0ded4bb63978744a5d70ac41dc52e98e3e1cf2973c67b057612d2972c26b25c70dac1c546ff88661bfa970c7550ded4b7e131926298df16b463752dd84d60e4296dc35b0e014b6619d830aa5af0ac433e52d586ae4b2a969c4350c914b463988676a59f12c402484b8a59b145c36f52cb85160c2a48ac00112293fbe1b58fee8a17142c2a652c99e7e0e341b58b70a58f1cc43405275879e49d2943d2870e7d3dc67b88740a58b136428584f6a5870f3c88e515387ba454a48bc001122d4b06013802905ce032426c52bf83f60fda95ec1a721854aee014801702754ae6225924ea56f14f406552b58eae1d4a959c55900594ac619d8404a007400c39f52af86ae0c4a956c21701954aae21c924e9d1718c438f8e8aa553148431252a7906a212a951c51706664a8a952c25f04a2196a951c2e70056136290fc71f243e477a950c5c10b3931662da8c5898b716d462d529f8e2a1c3c2ce529d8896479294dc0f30a994a667f78740a52f145c36d52958a721892949d1fd09b14a4643186e4a51f1cac33b528d8fde0e42945c21d08314a26091896aa50f19fc43852859e521c6a941c55b0e352106316884123d94a062ad815d21fd203e4078404a2df45bc691527f8eb618923b2c765034549f609189b0a4f7007406082e6a4f30d641894f61a1863d847f5484190821a2a93bc4590ccd49d61a98312a4e7113427b52718fea0e32932d2651de149be22882950cbd49b60f880caa4d70a2c33052698882458a933c28b0cb50cbe03f819c84af095c19782e6a4bb041c09e525b83e208f292cc3550625430619986daa15f1c8c593504381b6410a826c0d1215d3f46146904c9f4b079c7d24883820a220a3d2c3210f491f4e06987d28edf036c3b74dfd8e424302071c08b01c500e601c8fd09bf337e46fe525581aa025a8bbc32b22ed3ef63558fbca2430f54890523d8eba48f20c3c1f3030d403e0ff900ea29f0cdc8a74855819e215278dc7571e35438635190e0822b07f408a51d387a6474a926c12f22593bee1978efaa467013414c400b8cca002a915c085010e430a914c51d0666032a6d3c5190b0a369a912c26b05ed4316831826b218a2172910c0130052114a90fc8730e7d483638b867ca40318e4351865aa3df1ba48aa8740a0cf1c641de476582ce419c0d2400b80161d928d7c2030c09451e74b8ea70d0a390a860c5ad0aa215f2845c7250e4233627c0c7350e6611ea6a2cc650d6e319a493c9271a8901b6017806c9e5716447c04115822a4802071c06301c63caa7edc24506420a827d7c04521153d360fe813e9e6f190c0164edf884a414a3c7c2571e9901b6067878f00d93b263528645099a1a5a6e6c3d70eb63732760c031228d1b5e12782b48dab1b5406486d684ef013c054403f807e09da75cc71f0c5647bc39e4e8b90361cf26b6c665241924ae06180c10d5648ca409c5e709b1185e3e482a08ae71dd43a045058c2e1d4a16ac2d10fb61412106c0d1041901660ef80d7006215ca000c00100c6016416a881302de05c4691481385aa35b4032806319d212346dd42d58002046402c922d02d6018c6b6848100ca204c674848b2452030c05f80b105aa1864912854c90270164000816f218101660318d271ada01a42458059019e3a2c92a8e9c80b30004018806d1ada122c0008031018201a4033806500b200743bf878110261e347458e251b7e3a7407d84db09d23a5c6b785010846130404a892b0d060ba41708e429d1f0cfc2024e57839a1d4a700c1df207137fe0ef80d70ae5217e42f87ba9257021c125876692431aac32d48698e76496c24c4001800243023bcc74d09ed1bd62418d348ae705cc7ed806c85ab186491041ed8d5247920e2c8770e81000600080691d15007e1668eec800f1de43a04001890215cc16a80c3016201a403380631bfe136c27480011b2a359c003854d003e0714926401f8bde17a4495400780c601a468e80cf0c32485c4344001a1820b542838dff090213a426d85730bde030c058806700ca01646cf8e971b7e38946b7808903da15dc06789210a9a001c72d800102d6007c3aa85da800f019c71280651b7e))) (q (q (ReplayFast.packedGroup 6 0xb3417954a38be652840e08622981716b42da8c0aa94317cc88d522f9c2a35bc1778e429b033604681922f19c9527e1758400a8fb17042f98622a8071b1c34c52838e624a0a98cc08d005938d677d94029c1b1d3c0ec4057825a015a704c09128f935863a786f89ab714c498c4d539aa638d46b082ef1c19354e6a982eb05e2356a6a9cd5305da3822a4ed4372225526e40385e92933143c3035497825e08faa4ac3dd164d4dfe388937ea80719eca018f32a81b06c4a065493864e0b8a889c5572225440688091e2a9230c9c1968698a91f0c9c16f548d9c2635ac1788e58a91707e40b154899caa35941788e10a90f015432c525580764952a42c25105c9520e0fc810d02c1520620c947f83f63e0aa3ec427005951ee06482de829b03ec0a6547986620b9aa3bc3bd077207fc0b153d981664f621f4c31d07d13c0e1ea8f02a8eb0f5438b870f24be44841cc859d040204ac0b05359a6b217aa1f4c3c307d151ce19c86dea8e3146423c47879c06350c7348dd10f0e38baa27d44f163551be60483dd177d51b67c181d2a8d718e435490e10d3a0944a23546986f6444aa33c4cb09dd0efe1df83b6a8cb06bc2f3546186e62cba781cf0328825182a31c733286e1c6aa30c12b0731517e1ee8c04a8bb20fc344545b884a5102a2ccbd1059a3102a2bce391c220bac72a5455877a514e088871aa8a3396470982eb1c7d513e66e82cd181115fe2bf858704a5513639a9282a897196c38b8396a8931aa431c869d254a511e34e86cb05bd511632d87170c7618f41ce9443825600b2a20c37d06fe00b2a1bc381286d503e03380c1281d50fea1d819b02ae3e0aa1ec58f0b061c6aa1dc153033550e62fd927ea86f0e0c01654158dbe1bea7c7c1c31f1d470ea0a80e48edf0ef48e183b883cf3a6c74a8e231cea3a346918ea31bb20c8c33281e70edd50d60d885eaa3870cc40ff83f6938b470c4e25433835a049c10b81d0a8631cd42ad83830e3550be0ec81d7042e3e0aa16d42319893dee39a8f7a9ec330247b08b68a857029c279542982b20edaa13c12f073d509638c83b8a203176c88085d0981b30bc2da8c0ca84716d462f542187ba26d2a0fc55f0bd550760d785eaa837057c87f54198e5e5062084c10902161c6aa0cc3830771505e0fb8606a55b088c956541583ee074aa09c1fd03a950461b6836b16dd499e31c86a724cd503e03280bf07ee0edaa06c55f0bcd502e38f8c84a8131a9c41b45b793c616dc62a51c38b5a16e44db4c4d844e05648e14c1d8a3212e24ebc5ad0b72275a4e7c9cf0b6e16bc62649c5983a16bc4e241ef83de13caa03c56722c14f9e01093e6a80b16b42dc8974a8071cc433c49cf939e16ac4ed4dcf9b9e0e2a83fc5a320fe1672a00c48703054ffe3908c8aa7fb1c8c5de53fba266074a9fcc2cb097a1a2a9fbc2a907794fd6212847a8d0f18b434353f3858e459416053f1a6ae1cea9f7c1471b754efe2de93bea7db4f1c1cb4c118aa230429f5c5cb21e1462e2de918aa7d313ac31253e7802204ec8d652778d6e49da9f2c5bd21e14f8e42291eca7c314e49efc07f0b9612ea0f7c51503dd4f763ab85c90e854f6e3ab85c923154f6605b8608a03b14e480e53d78a7212e29eac5410a5e032a1f4c0fd07d14f4e3ae835108394f4627181d6a66b4cd432853cf8e621c6c79bc6411e6d4dee321937aa79b01fc1624c798b5a31e29e5d32d005907160e28650a793154498a51bd8d5614ec8de53058eba4c12885d10b22b540d61b59034a78f09f4146802ca78b1ccc158864108d219f29e1c2631e894f0619c83350cf54efe23784b0a77b1aac27b53bb8ab244e20e2c84903890b5618a82d4a62b1c8c98a53b986c6152437d4ef78e763bdc8d049d38b7216b44e94cb5a3ae32d29dbc0a303b14e069c08cc2a76b0dac091838ca74b09ac9d253b3834e074a7b3c72d0b863d9a9d8c263072d4ebe2e18748a06b09ac81a45618056009c2b053ad8c5a1a22946c26b251a0bda9d5c12d0146075a9d4c36b274f09ac8ea52918d6e4a4295bc52d256d1c1e091826b0e0d4e961b59234a73f009c9cf53a38e024e8615e84b4a73f00ac2b09180a73b16842d185190c094e6e0e981d52733012c09d5397816e181a7c3c4bd1f0d4e5638f8946a7270a3c32e53918ab21c6a9c7c4bd087213ba9c6c133052e0e729c5c7450e961cb42e95389895a0b129c3c04f03ad4e162238658a7070cfc37353818d6e32e29bfc55726854df643b884f0cd14cee0d3933aa6f70aac33e5379848e1da43eb82d0a6ef19f415c84b6a68f09449a353758c6e19729b9c46f25a14db6399936ca6e31aa4931536f8d5219829b6c46f0cf94dae09189cea6d3012416151378c6e44da9b3c2910cc14d9619f8774a6c7112432f4c5d98ba27aa4e5c5b50b72272a8abd1570e7940d681a838a90371c7c318881b1ef14d86225865898bb16dc62e4007800e15ba5a1cb5b0b6a2d0a5c3c5b5170d4d7e0318067058d3db660f8c0f1eda30f29aec50f098e13ba9acc5150c0d46460458091015e02f48c848978002225a623cc4726b14d6e11281d32266067a623c5ad0b6a311a98fc63d0d5e4c7a9accc5d0b5631da9abc7230e3e2eda9aac63d0cb14d4e31886b70d114d463918721163d4d3e33e8677055e1b6a9a6c1f503a5461605780b9047e46122d8c5b10b66) (ReplayFast.packedGroup 6 0xe32abdc75103a955e639a81590b4555de8f685b5264555d63ea93acaae7147491854038c7e500aab8c6af0cc155be083810b0bcd55b629f84eeaad71b1c85f5569899610daa12c7112849559e398937b2a3e00b2005c509001555960678070aac7078406f879eaac30ccc173555f8a1a11f23fdceed07ba1feaaaec61f01e6188a8aad1550dd11e4e3e08792a4630ce436d417fa46205fc0b98dbaaab71eb40d5485f805e217aaacc3d103a9555e8c082deaaab2024293434385da0c541a15553a3023d4224ec49d1dbd1186211850108c155461b983c6aa9f07f40da554d8402059aaa5d22d11093fe61d884148fab091c17587d48297077c7fc814a8fcf021c18a82eb0fcd55263978748aa8f1d5c313548b81ca07cc0e9410d821a522aaa2c0450275550e0b381650166004c04055418a2610b423f553f8d5243eaa9ec05d00be0eaaa9dc043057d54e63a88700aa6f1e8c3b48555029954d60828164aa6707fc0b355318246486299ac15903454916922870326694916922873caa5f08941e890d4aa5b547ca1b8f7aaa57015414c5529821204ea9d7c72d275d549e1479525072e1d443a790890cb5549638987170e8a1d3432d5523a88200b40948398aa4319ec25282c6a9b701fca6d551f8c8211cc33e551d8d520a3c9908f0b0cb60e6c2158053025200b2a8dc7190e2616824bcc5b912f15466352911caa2f196426d94469aeb3aac7318d751ea20bb472655158c7e19e2a89c3ef082954461e69086aa1f0f34a86c28f210d542e26b85e4aa130ac416055079dd60b02a82c2250829540e2e590e6a9cb18b4424885329ca1942a80c0551c1153fe3328e90a9fb423c11b54fb83e206d23cac05b0f29103e280842308bd097e17182df04be1a5a204c40f08121d4aa7ad4f51019388e71183a51ce953e63908f7687bf0f7c200429f853e19a2a7bc8ff07ba2432913cdbd244e3492433c509048a219aa7ac7fd29e70db41e345798aa215e2a78c263224553be39a9214a9db1b9c8aad1550e794d8631c86a326c153ae03380650e2e1c3c1de54e986da1c32a73c0db01be06128a2d14500e10e9e1b983dd074d53969d6826305960c2aa71c6ad0eba0d6c37c54e18e664852a6fc06900ce19eaa6ec6ad0e9e1bbc18954d184060feaa13d18105cd4a2e3ac928aa8071a84a0150b5814e42d29c6c3d5284d4a8e1e690d4a4df0f549c64f958ebe3e528f3c6b324dd3efe34a92a29ecb1ac493540e38406038a01cc0d3007135b635291e685071ac41414187820a061a430c72f0eae5342231c1dd1ec90b3e1678860854f19942318fbf054d219e33288671ad9203e4078f3ea9b711bc2e284b886b30d641a480caa9b3190423b54d7808a020288fc3d3223d535632c9321088d534e1e98752a9a317343a354cd82d252ce1bf8398a89703cc7f054499fea1cf2a1cc32d22e1401e80386f6a37318dc8dc543380fe05642e281a0a4f3366c691816f1b75026e04d9278a59b013c02981d083d3031406386da829f1aa40a783d5051e512a0a7c6a9029e0f5c053828b255d053e0f492cd1236053a966c6a90eb614fc80286f703da196427786392599053e35481e90a7e468c3ad870106c652cca679321089200b40a794390bad053e354875b0e020d8ca5990050dee089c09385c124fe3cb428e81ad2866053c27194b128921b7c9318637056e4d0aa59c75b0c3e189c10d8f2ca8731d6c29f870106c6401437b91a3287217e428b862509e6073487a5439a19250e4065543b8116024427a41e983d2469a9e8cc471d414d0604680910bd5469e2ed942d1d413d866fc8d429d3f05742d194710b413a561b182c09d1b1ccc1588dd982ba0ef248ad437289907a648a94cf0d524c840f486590e2a1c5c31d8c951bb200b412a91a683d3533c3549321089207a438a8717192a3764704802d011a17aa6ecc127281a06c408b85eb02a6053c26386068a0705441de41e98d5207a4046808b012202e4279949b1929130e1a786cf0df507a6a6786a926421124016865b299a0b949e8874f03d2157c0d885eb09c6136c2639005296507a607c94d11ec217446238601287638fc74f8e951bb2140c0f481ab0f6a20a425f84c308461a1474693411d4550ee093810d0382067a7b0d4d10e9e049c1318f6129a613a41838701057a50eaa69c12702a652c42ad84f3286607442988543273a032c78f834f058e0cdc37c4f61834e044ca26942d1ec1534626d84d90a2e43629e8d4cf0d524c84224802d024e32542af81b127a217aaa58c7110e26045a7b0d4b11ec1533e354845126cd533635493210c72196432d845128d6138c26d84c92996246ca59c0911c1250cc06592ad06c652caa65c34f0d961beaa64c6a921a30f4486854c78e660ac49a154c5859a415aa61c1d12266066aa60cc3d0c623102a5fc7170e1e0eeaa5ec2a904c13d86a278f60a97716d42d68c4ea9730f4411681d8a96f080c1fb50bb8bca17ac85d81fd019552d6399867c9237000448d54b380f603daa58cb531fde2e7a5c3cb8717510a0e31e82830cb552be0f88f82a95b07640ea810710d552ae029813aa8df51bc62254a98ab210daa05c08d1f0602fc01653918e6a4e42845d08b2815529e90186fc9e070c44189834b05cd0a5e14b8f02916718c4459531987aa07640ea812b263152961bd913885e7)) (q (ReplayFast.packedGroup 6 0x1bb40bd815f22f6166cb0a47a1987a30041ee8bb68b172ecc61c83dd17f516162c585810e350c765738ad107ba2b7a11dc0e11f7505ee339851b066e1b7c341954110b210b405c817b03ee08ec36b878100fe0c2c253831d00de396474d8e130f8638fa18ed45128ae25e42dc8cc48477019c39a90fd2c1e215438c825906f611348db84f704760b24050923282f719cc42c84812a8210b40ed80b900ce05ec3d0960f10aa565c2c282c9009a340c6f28de91bde37cc6a88087063a13f46af47a18ce60cdc36b878100fe0c2c2538de51bbe37c46f382eb00dd05ee339954110b210b405c83370f42129c2508855229e1b5c013825900fe0e5caa28ce102f6366c0b68dba82f705ec0ba8d7e99c30c2c992939b035e25dca2b8979934a50844e3485580ce01e4b0747a18ce6550442c842d01720cdc03387812c1e565c164849f009a13da3c0c6d7059116466f88d0302ee36aa01bc3370ce6096caa080370b22005415a815f06f643f22c8c3370ce6096c21688592a8200dc05c8067288216448a786d7004e42441cd81370b8a055c03f81a303ee07c410f911b1501165e7788bb28b2310b405c94412c0d113e05c80670cb6490422796110dad026606b8fd8806f19cc12d954110b210b405c8067006e08042c285910b2e14ec7de82bb09761134b079614806f096c33988591c3a00dc7de406f92f22c2201bc5a90ce6096caa0803702be546c87e40378576096c28d85a90ce6216437884bb056e0cdcaa086df0d22076c05c8067229e0054013825909c600dc0ab81a32c1a4ab409e40378ae2120409d803722f6166c38d4037806e36646a48ce51b1236346bf80db05de05dc03740378132355c71e8e411a2600dcacf40998f02348468c8d0919d23384692831d007a017417780d509fa02623c0c03102fa01cc3bf87810f421e340a68d4d1b5a0bbc42a4e1d84b610b428d8673066e550436f86a110b202e403386e10a7646f4ad18fbd056e0aec70e849f0b1616042c696132c2b3dfc8a75613a1fa50dc27b80a307b21d4a70ec4810172019c25d84e3089a387415a961182be583ea1b90fc9c3b009c70e94ab027a055c10b81a29c3b35ac71f8e1d1b3558360ab81a09c3b00dc69180cf2aca1e043c4878d101202541778e1b1c3a13f4294560b82be582639a85a084b719cc19b851b04b611fcaedc43120b21b7a92bd2571a35096e33983370a36576c12d47c381c21f0a12dc673066e146c36f869d0e2e096c15a960782be43f2b01c0cf00dd5796af283108f4b09143d255ff8c32176aafec42708a554563639514abf7258c0918a22abf34a245154ac796422b1c1358ba08e871d543a18744a5ff18148d480ca9e5f03bca6b474b97ba2e641ee8c1e8e871d0c29f872d0e22143c797860703fa43a23a1c7430e963d2c62a474b8d421d5437b86c9200a1c0448d95ff0e9607f497f474babfe1d0c3a595fb18a93cb68778c5187a204e23a5c74318a21d54afc47438eaa1a84380891b0e96580caff874301da0124796808103fa57e4afe47438d421d5437b86c70e8658167488e9d0916349a37ac48b0de9580e3aa86a10dee1b1c3a196019d223a742418e868e8744c489785970e8557fe00880252b62114aafec5cd0b8e1802afdc6a10eaa1c0448d85f706c63cb2afcc4cf0bd61c443a255f7802a00ac22955f586c20b229f5c22727d5577e05d80af058a577c16355f385620b1aaf8c8c12bdf04bc8d655ed8122023c82c49238b5a248aaf5c33f0ff546e635791b8abd33bc47ac8eeca333022c04791988033022c046801903a223068d188c0914316e445055e58022008caf240198032022c01280210022008c09b93190275579e045808f10fd57961ab8298abc71d3c8c255e18116023c3a6874f0621577e14383669b0f0bbc1768d86abbb1a9c8364eff8d663bfaaedc6a10dbd481e048808f240d576638987170ced517617982cd28ba1f72a62cfd72989575e837869aabab37a40b98db2aba705bc6c855d18e9e1d12ae7c5050e0138ee3579191089650ea6b3ce3b1acd57363579262a41b1c4c90655cb8eba43baae4c0bb01720fdaae3c53b08a557168de8f38a37702f405d8091011e46eaae1c73307f5570639995be9fd30f3c7f455bf856219f438b83b8ab7b468c837503d817a02ec36d903d0dbd436e35790daab7700ac0148384ab730a1c9c65271a3d64584426870524e149ee188831324f63ec2adbc0290aba553e2f5954f0bc956d699191eaab67131c2fa85e4ab63023c048905cab5f0f4c143830aab5b171487955ab81d64592ad4c29b0cd1569e0fa90fcab4b2114924d11124913f363918fcd25c51c26384838aab470d5c7de55a1845a188a7cbcf970c9d567e27e9042ab3b08cc86a559b843e080c31154498e465122accc0792b2f113425d51f98bf247e2acac5b913cd28a60918a2893d316e44f45439844a06925b0c34f055a0b1a5a5d4390ded276e5a5812313b527562dc89d493f727ec0918b60ab271b3ca25559186da0b341e5558f9c4a36fc1d28e78a2af18c435b9156ab1b0f74776840125b30b2c96c54e586765392ac5c5851e65562621985dd09b1561e084802c9e9b17ac7a685e4ab0b09ac922558385161ac432d558181d608e248ac915005950e628e9438aaff1aa437b557d8a3a145485f4d5f9abe00bc3ca436f86de) (q (ReplayFast.packedGroup 6 0x426e74d871521d1381e10086069b5b40dc82c46eb9c0e38441d28dac86b70ce410183fb06b658e4b1e83d10a3a1bac850875f20fb0d7c20e46eb8672080cb1b963d07a20764083947f06b658e4046851d0e6a4f4c82f90b322260eb4a8f949d008a426a1adc339040658dcb1e806900ce080c19c851d20fa3f7430383fb0e6a416c3ae806900ce00741e88203067214742f083fb083a53aca5a905f28e60d6c3759446a0fb1d7c034806707a2080c19c851d2c26107483e95c320b558f619c94b6ac27147482f961328e558ee0ef820eac73080c19c9073011a58deaac83f69c0305cc70056358b1255326e7c36d1b9d53f607894fcac671d641e68418ac63112cab8515dac12478c0ae915c9c171454705545b80d2516ab17c3d5256958b684a8476ac5700540138136ac53009c01590db08a5589e099812b1e6d58960299060ac47013c830562187ba303ab0fc487102958760ea804b03a5205640a840eac370aa47bd5619859a4d4a959c10b2565349669283b69efb08bc7be5429855a0fb4a1456178bf2188428685a4a3371a248cd83c4a7970deca5293caac2b433c149865eac271d6c88b5611a8821c6a811c5c52045583634e84e30621581e35086a706cd576e2fb9464a4a31a9492855bfa6461952acbc02b05be0b941998ec8ab13191c74d54d5832e3cbaa69d0cf0cb9531635590f4a55f1ab414492aea6cf535499090cf088e4d9aa2ec5cf2a914b6e3ae86ad25b541a63659068a8af0f4ca20839ca8430f341cf5253879a54440288f6aa2ef0dec098839aa1c70dec871493187ae074a411c8230e421c7c391871d126232546368b9f193e24cc92989e302b217041588ef525f6168c7bd83b70bf211cca1b80772842068c8bb82bea4a716e438f8c9f0e462e7c3908c6d24a6514e23793a7856219ea929d3a719321c0c62a844124a551363a081810f5621e2a15c64108e619daa10c051008e06829d3c723173e1c7c9a28c9e9d2b0dec7bd48238e421c7c39187050e3a24c464a8c6d173e327c4998e9516a6208c3638ca5274e4dc40f6826300aa0ac43c8827f2a3e2bfc016943702ba0e2c1dd87eb07b653145f243c39cf2390c1e18ddaa74f2d4c64c875b0e0a4e9c57f8fdf86ae1ab4806482399521c7c64f8723173e0ac4a108c990e4231b435a871d104619f4adf87150c7e55cc65291e30b5216f43a08c5510974f8c43848238e3e327c3918b9f05621c84636942119321c0c22a846f18aa16d4220864f10962114411886309321b9c0358fdea8431c7c64f8723173e0ac4499872118da24c438e86372426547ca10943705220b14024865ca8431c84636871f193e11bc62a8723173e1c747bd83bd13c616342dd8ea09d2b1c7c64f942119521b343678723173e24cc3908c6d12621c741bd82b107720ef4a8f815d21064f1c74a54218e462e7c1bd89330e3e327c3908c6d12621c74a1086d30da218fc9c8944d05624f1c1dc83bd2a22413c84154218dc21c8c5cf837b12661c7c64f872118da24c489a9421285631543908c6d0b7a1c7c64f89330e462e7c498871d08de0ac41dc867d20e61c542ce542b93c616ec38f8c9f0e462e7c35a874110ee1ddc373833b09020ac49f9542186f605642e08f7b21c619cc83985a4a7f71acca69532587a60a1c8434ff1879a0deca888ff1082d382e21384d89ac708c48584d5d859a390a513c123144d31de2dc8c769aab382c6b18d5505d6357293cc74d0ea2105a63bc5af18ed366629c84f682df36e46cc816f1a4127ae25184f693a7274c4f5417d83fa3e0a0b8d27902e235fc0be8ce882e305dc0b88ce4a6273cec30351b78e221c641dd50df8ebe0f4486f4d3986b6105a2c8c581092234e20bfc17f0b2140ce819838aa2f71adc372465f8d62197a8bace2f074a37423d8c7b1035544fe21c93129fc3049c8954f678d4a1cc438890e921ba06bc7b34fd9a7f6066a7ddc73f10e21fb496f838a9f1b18b498a4f67aafa181a74dc4cf20f539663a684ef1c8313d471bc0e90151383e359942a90531c5c38783b88f6b1adc318945c8f231ac4145926281ab0ce48ba409782d604e46c0400589fa03540d587b51f5a20a43c884bf000a025a705ce0b1c6e0bbc7074e0b85e20bb470546f1865a1bc41b34e3f879a3daa71ec6d50dba145c34e4e1d82f6366a6f9c4c91bbd063e0c781629bcf18e432f4d8d81ea36326f2c66f0cea1c6a2eec6090bba17848744ddf8d4a42fa6d5c4ff064a1e626c6c32d1fc1362600b80809abf120c8354d578de215326a8c0c505cd353606d87949a934524ac44d3f8ce634ce28d847e82d307fc0b44d2585761052681c10f28a5338603180ed0195317643e913e80130024150407181b601c24e5c5152b11215619c83fa84771b8c11d47c39f1a169a377c3630e0203bc16445818b0234cc2458ebe8b03120c2438d3e82f7272c62e40378ce60cdc28d803708fe5504aed4037806e19cc19b851b10b2576c23c40378172019c233817b006e16042ad86ef055200b2377c53b2b31166e1cb8f6b089f014409b40378ce600dc101817b0a360cdc36f86a1075a582c24f84a30b0a1a44277425b8d5a0d5cad7417b8a7600dc0bd86730a360cdc36f86a10e020d841f9417b8eba0fca01bc673066e146c370825b085a2164aa08f670dbe1a84348844f006e1d3c3ae875b0dde) (ReplayFast.packedGroup 6 0x109415c80630566171c23c80bd019258a415a45c78942012421282b92b9a114a159c4a100920acc04080630092128415484250562482c1c1802127ea2454314855b08f251c422a829b25f616a42e385c123f6323c649871f1ef24c3433542b3884a12840248063015e02dca1b847908ee0acc3378914adb33b1476984831db95b5e1ff8e5aadab1cd42d1925f0e322452ab5c7212ad53f06356903098ef107c7e04915a72224524e9cc7713a55b4e3908ef6ada311a4aec4fc180c214247e054a581225294b2c56cf8e365b362af855d0059529621994a4ad971acc6cc56c98c4e07dc30f56c78c725b16b4b96448d131cf4438885729da0bac34447d58e3e1adc9749157261253b443b87d50eee038437251578e3e455ab61c6390cbd5b062a586fc8497092c18d82d28477092c11d56bf8d4e191c16d8698aba7574c68c51d187a64742b5ec4ed03b15aee77d8f91077148a62af8116819f023c914400b819e002ab5cc0b3018e1532b04d60914a121ce7bc887326a5392e7658e4b0d0a3af2b4cd6991e4d2ba62da8ae8ab0f018c0229586ad6f06cc2ff911aa9ff0ec4b1e45a18aae1682733cea729fe38926c3c5ad16992e5e32284d70d3d289e51389668d1f1c5434785ea93472e5c4d185ad132d2e5e2d785b9172d35e66c38d4a85db393c6bc82ed1ccd5ad62229466ad6703d42a656b18eb614fc38084f301ce09dab57c7130e2e19e213bc4f304ee13ba180c74f0ea24dc41808700ad5b10e432fc28b0cbd5aae1eb8aa8a97b0b6c32394bcad5301ec15f56a7899e377aa7ac1a729e9409e1c19026ad4b1ad492856518c8e0982935c74f0ea20d5c14592010df21d3c3a8828b24d6443c1419650a43301fc2e293348e0b1c1490c56a38a2215327acd0c31eb21ceab50c7630f7e09d2a7ad4f508055a7e145835726de1be41419201221e59462749650ad3b17ecb0555398e9e54e214ac3d7052a2a1ab4dc7170e2a057408b56958e6a5a52b48c00f0036018cb485699a8e2497ab4bc6d3217d5a562d191b7066a16027d5c0bb286e3eaab48c13d0341583e13d828900595826b498a629f571cd47d5960eaabb3dfc6f282b1070928a6aae82370c450a56b4a96910b820f5c1e995f907a60f5c51583d72d2a5a442d48a290b7a17cc5288a6f1eee3cfc39187f1220e29044248aa523da0a5454c4a2987ae58245544969945225a2b48c74f2d2a0f5cb485495a92a2cbab4ac3d7152555461ee9550ad270f74520560987ae44f45494e559ce639543718e7a8b3f155c2cf538586da475289bc71707064e1287fc4cf09e50a562ab85e507ae446c85b90ff085a01a49a087512c1244dc9318295286d58262ab85e507ae446c85b90ff0a2610b4b04875108f2127c935459f8b3e1792b48c343214e17cc30f85390b3d5a3e2f992f4ad1b36446f4816d1b65167e2ab911b216e167ab39c31510d942b60fd90acacdb52842f994fb0c4956de2c490b7223505a63898719284d043e0878168ab431c5c38987192302095cab08678aadb044c0dc556b8e462e62ab2c0f32cd9408e3989022a2830c5c8a04343899656da069c0d3068502660ef8098a10307dc840409b87a2026a854c7152151492e280924a9ffb101c7fe4d5781ea355aa8fc75f2b41535635996729ac7151c6b14d5f89f6357aa15c73128551bc607a86f0831f07cc0c754a38d5655b2a2ac02f2ac9511e398951ea1171ce48454eb58d563ad2a22c4af29a941e63519078a6ff1a84ab541bb83f206ea996c3d5288942ee2ab90baa5df0e0ca2a52d58d42511a781c6ad1e050a9e19182a6a15315749bf50678e9e528a441c0131105273e4e489ce9dbf1ac496a4eb787024cb275ac75525dd34de7998edf09e51e063c082c6901701444054d31843a1052004c7a30f9600248544d2f87ae523a2f0c4070b2310343a943458bc23cc204ac0d3068a02522c0c71120cd12362c88581091a12242428d308b2316446978493091e34da697ceb5092a34ba2c8c5911d6d5a2e3578539089613ba97ac75b25e95a2619e86bf0dcd5a1e35a9344ad0b0cec29086e8ad07071c279568187ba59eaa26c147289959fe1e8835f04521072b3ec4bb209212e2989c1f7262559ee1b98f5aa24b1d7c1e8912521bd59e625e96778a7213bab3ac51d0db54ece08c93b2ace7112c935567185620edab37c5cd1e8505161138624828305140a08fa282430484821566d8a2203529f7c5b327dd59ae2e085a4acd3069ca5054d384fe534a97cd34f0a224b42767c75b25f116462c88ecea5971ac41e78353259534e61e7875d1a71599e229804f09e559961359234acc739146b882ed1cb9598666c8cdf0d6e3372aead5d51a31597e6fb8dc102e634a2b2ec6af0996112427a4d578a22355ab2dc7310b455966a9181311ed5428e85185e8acaf42ec26a80cb2cab17fca3256538c7e190c1735651aac20c22b27c5d50a8a175ab26c639029e592e2259240ac93133c7a6855f026e014c0258d6cac8f16e44ee56458d3a1a5c19986dca1df1d7c87749c98b6a16e42d689c896972d2c380564380a6114ab20c0f1047d36be2d1810520fd343e6f08daf02e6343ab1fc2bf2c7b0cd415a5639879a0e5c38991c4ac6f0e5c3898746ab8704bcad6422f845e41f26f3c6a31bcd4f4e1b98804a1671ddc3f8470984d621143f687090ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x486000827d278e1914b6740c38ea23cb2060c6a70ea502fe00094d2816352bc0ec40ad83c253b48aa832509fe037c3cd4069800204cca2140678002029c1f8834b06ba44ac0eb920b0a62383c26484c71e06009ca5740658eb60fd2031c10502c50076681816280371c4c3a24001800202b448d96e71e49003e3189276800301a4032806302de0004108800f0b5205fc25c85391135003e05680b1001e437c49c400f815a22149af85e10d4a003ca6f926104c625449ca89451285003e10880b103ce4d7c05680bf0036007400785e109da1384abd892b1f0618542f2400f801e08449af80ad02de0d8406180c100d2019c0328063076e04840bf8f0f20b61cc42ea401d801e4d7c05680b106c2030c06080bf00d2019c0a186052cea3d9c82d400f801e02b40b7801b003a04ec00080b126be0d8486f8539128e55cc7ca4211a6be000493088851b0616a4056908f0d4a019c032840b076e098c1b080c301821b6ca6f8210803b117c00e81e7087202b49af835302de48b4454888b111e22148b1889c910b079c225800088bf00740f380ad01620f449af8e3f245a076409084ed0bc1007600080ad01620f449af806900ce01942058413076e007487c839f21d6098c9068f6f1b061a942d4821192a25b849ab88ed1dee23ca00ec1e70002112c00e41e780ca36fc0318d2703ce00040318069096a148425b85a902e62214108806700ca563c9af845f015922169af80ad00ce01941db845f881637d2108d35f015a0d8419d88f923de23da0a1c0ad26be0d840618f0e826b1d7c7ab412182de5b844484001927205bc44b80b1122e02b4116816f00ca018c00d800f245a05fc08c813b0b52175ca7785710002485c4738ef110e221e448988310f5617cc0a1845e816305bc44288f102de006c0078121026e02b4058806500c643ac0b8922d1f920842090c13502de223c47888bd024104d6007801b02de04d4478806500c605c445ec9390b7a22f2478c067001e006c0b788f1026a079c0318925058936f635a94ec924b4d7c056921b211e48b2478d35f015a05bc0328dbd1c7e23c4454892511f248b40a3840b2dc63712478d35f015a0f346de839f00ce01a4875920d04c643e471f8e811c46102c73c96e311da3f9c4784e2382de552a005c323001536f60b7801b001e04da6cec41f10cd16ce2d9944c9b0702b403480630972424c25b401da6be02b40338063001e00741a98299058935fe1e68d0f8ebe08cc20c4947815a244635290ee921b1d7488749038ef2107245ec001117923fe3af83d11f8523a60918f76842b15449e9421180d2019441241818d56572a055c215015608420a1c1431b7a078c0c0445f815a0194031801b001e117c6ce88e9244d117e283845e91d308b409b483d84c6480240cc1a72aa117c635b93828aa70cf4455445f8be220f440c906b08be154c2b748df8a7212d246ec28f2401236e1ee949f1dd922ae38f88aa919b1d6c29f910e91571adca7646658d6a4e0a30ac7150e2201a4033867c87e30f5c05386b3062502b605681e7915605be49c891b0b96246c034806327ad0486032838700c624e44559691034502b648d921d122202fc034806500c6006c007816b015a04ec0b88d8124863f5430785bd0242237c49281231afe36542bb8d9c82430194031800f02d6006c09d81710b7a04840b781231b3d05be0318065001e05ac00d813b1b02081c03381e682430194031800f02d6006c09d816f02e216f42d4848100d21c8c778887110de1fb441c93b511ba15440a3857b1b6e33a46bf85070241079e46d88dd076e3bcc1ed8ff4837b388c6dd40ad837a018c03280ad244e05ac9168d8302fe485c0338d0f243a244406080bf03ce57541fc858129d65384a3489470baa1994b09965e83cf019c03283db076e53da056c91102d606f4032806302fe48742f781e70baa0fc4312940f015a53dcaea43f182d6019403181bd02fe48740f385d50a72246a0f3c1bd00ca018c0bf891b0b7a24e20ded21d12a20fc408c8207122206f40f385b90e461cfc43c87ab0302051c8a9890283cf02fc058816b047e246c03480630b7a454484084b8837b02fc058816b046e0fc40de823f07aa246c06180c100d2019c03188cd0b7a4544840861509661d4ca6286a522e61b6c1fb85b903cd233605f80b102d608dc1f881c9023208fc1ea820712364874488806700ca23341db921507b61c742dc90ca919b3a0447489a30e7e1544438887b106220442b784392d9653144668e8f11ed0fc605f80b102d608dc11f8207123601940318171225a16f447f8911243a02fc06083f112a2018c48695d3028e1d2a486d18712195a461139690adcf172449c521da43a5b9ab74c62b0aa21c942208f96adcf5b9c06080bf07f20004b7088e6adcf3c6c49c56e58a424552b71c3db2dc14df6315937c9133154444c56e180ce0194ac756dfa4a21c5486e56dd887215ba9c3c053270d251639d8871108a3bdc89189449d031c8439188e88deb1bd47408d40a4771a5c34e83332aad34ee19881688deb48ec37a8d3aadb714c42a192fea8e3112c8a64eb384c658c2756c6b90a461b9231eceb31d5a1a14723424f8c7a093c32d4aef8b5a2bba986c029003644b47e89086a5f70764936c75109ed482e046926c991f17449e845c78fca0bca159c4a10092) (ReplayFast.packedGroup 6 0x3cb40168151024e48a2b89c75120315c463af8efcae1f48742f2570d896a5504277570b86a623fab84c29104fe00b2b83d26326420a4401657058832188c4a28626ae070fb41db550b8892542ab51d1352d454e869d0936eae030f5487a56ffa11e1892b7ec5f70c495bee034912ca86318e4a184d339a661bdab7cc3ef02aa0edab7bc51b09695bd62d68c12ade71aa427b56f1aa8213c274fc7351d3d5bbe95f8116addb348c6cd81791be1538e7d594b6a5b755bc5404d39a9c64b6c8f48d38ad3318ecb4c56eb8a8614c4065490d86c2243211ec0b7018e08f2b73c1ed0c6e1124a635049a5e61aacb7396b09fbf1d6c7ef49d58b5a27523fcc5450eb6172c7ae90d70ff24122988c75b25e61aac29f93112d615b9e35a91f4a54f3d54a184653a54e194ab71c6ab0e0159562ab9654adc3086420c56db8eba49e437c56d584be1a6ab67c6cd08ea19dab66d66707794e5e0599396ad7b1a8436386f6ad2314d42a480ca9ac31d446b040e580d20392b42c3c717e1599e1bd8163020a0e62b2fc6ab2d61596604e80caa9b319ec33c851929b1588e277962309e531262d68c48acaf14dc065564780d20762979c75b0d564bcab14c75b2019589e38a859529694da602a9368ac4314dc9e5927e931716b42dc898a9f830d5c7e056158b5a591ab09cd8321e15846286962cac1f50349cd4c4d8b7a3132aeac59b2c56057492155cba12a12daac9c44509dd559e11a835f0829559639982b10a0645dc8654d63a7b2358a281c3830a0548a60d89228aa973c1425a55479e6e489aa96c1510341548e1bd8e3f2a0204141de551fa5de51da9b6c2b126d95476154827d058945de1469176aa173cb448a55019e065442a7cc53f07e2383c92780552bf953de2ac9152a0fb08d483e54ef820e04daa75cf5f16c95396a4e8c6aa9c31aac87d54df83ea219411c54d386c24036355900ca94b0f3498245a18be61682a4ec81914dd317e25e90a690332e2c62f8818a60304bc0cf4c5f97a631849808c5ea8fb0f5c84f53018eb6518c5a3872311d227441138c55260251f462753018b5a53e4980811922562bb2474c5b911d1518e3ad86ab1edd47061a9953b24e92066635881914dd225e3af91c0903320645e98c6117162d1c39183731ee6561408c812315da274444b8c5e903331ac40c8a6e91ef52842f990a70b3e42dc21685a4903323dc40c83fd28c5206647b8bd318aa2e2c607942d0b5a5104627887129421ff440c48f797a6527463083d517161c8c39d887118be1d7c7a088f718cd52765e98b79293a31a2a4fc33f108d52765c58c0f06e63bc4438887b0ffa20441e2840105960cec19f91dd15d9518e2d48c0f224a50b2a2bc1bb03a54496116919f224a547aa26c22703a606ec0cf54418e7a1c8c5c54bc18da21b4c0654b79a8822f045bc544b806637fa5e0d4412c422f02a21c6d1240a144c85f544197a60f745c55437a3020b92a07c2cd27593d8e7b19680a7db003425f53d7859a3f4a9eac34706aa032a78ac0b51e294f3e0f98166a79702dc0638236816302c40eb53c79f0655629cad21711214d9eb42924ea6bf4b8c7af826302324bda9a6c87b04c6046440892f7a2564bdc1f8489187ae2242996c1ff0b4d4c6616282c125ff03b404052c3a906522a670c2c119c20b1295bcf1f00860762959c0b9018a031c0fd81f5219a13acabd52ad83f64d3293bc60f2d794986b15839ca02f0d7c80b40cfa5ea2d2c31340018002033a905c0012415490e00096d4a45b0004b6d522780025b3a90ec0012d9924560008914a4370004a52480b8002202a90bc0012c1d3eae0008faaa26f000489b52158002595a8f4c0012ac9466e0009658a24b00048924b4b80022d2a80ac001202936b60008daca30f0004a2b5171800258528b1c0012c51457600092b2a19b00048664f3780023cda8a9c001279d45460009626a29700048ae50db800254b2867c0012c21432e00093caa0d300048344fb380023eca62ec00118b9432600095009b1b00046c640d58002035285dc00128c5424e00090cea103000497f50178002405a839c0012acd41ae000959286b300041ac505f8002512a81bc0012a3940ae0009522a03300049b34ff580024ab27eac00121753f46000932c9c1300047044fc3800252727d8c00126310a5e00082969ecf0004a204f5780024f52796c001286d3c1600092b69e0700049e34ef38002436a223c001088d3a0600091e89c4700047d84dc5800245c26e1c0012295360e00090c89a0700046e1478b80021e2a4a8c0011fa1251e0009072928b000480c4943800240aa1a8c00106a124e60008f04819700040654533800214ca016c001005903de04e80f690a3215c428492b814a0c42492c4cd2c85246e13191a0922f0b348cd4913880223e6165833b23b923de31695b50ac64f4a479c12f225523c61bd962c91db098c93a48e78b9a089caa348bd84ee02a400b8f3091530f44a8c489d8d664b0a30ac615234113861e68353050e138244dc2632719225e113912a91231acc0538310911f1ddca7286e6911710e425e8da8910b599c277479b814e075a30ac5c7109913868e882c91e72107222fd49101ce0d9a1fad6671e950d7635284cf1d361a6c31f905e8697218c9c1421180025b34a85802c83cf0cec07b416f800240da0a1c00127d9)) (q (ReplayFast.packedGroup 6 0x514c9188339017a548c1fb46898b52189c4e945fd8d1217f446492e72e9625dc4d18a5f80fe04bc2aa49a38e72297c821497788d2190401487311c9e4b442ac934f03d2147499845fd8d120f542fe807f025e44843898717235a5d2c23484452bb24d3c28884b48bfb120433185fd12ee2b445dd873913462e144ebd56b0e7621ec40888790f5621dc3bb88710fbe0cfc8818eef270613fc35d89a516ee23f45d98b9905e656d474784011e9e09b4133856d087e07846a68141030525deab58977280a1cec43787f713072b9c56f89832d022bda4bbd56b12ee275c39d887b1022277e62089a9867e517c2004977aad6585439d887112ee30e460f82158c5a08545e849778e7621ec408886f107221dc3bb88710fbe5cbc19f840522063bbc9c18bdd136a5cc410480df0d76051cada8c771bf917f634485fd0b7a3a842378731152a4dec17289770b72277a4bbc3f30b7225e44d48977059a391a2fecc9507aa4614398846f26f65954baa85fd269e55a438b915101ca0e740d88f0294232be464882cd17bd1a2634488c9079a2844a10977508d20f3446494212eea4efc2e593c386862a029dfc3cd11925084bba807f25f3111425b4e4f8e624be4a6d4a118d121ce47278a35142255ac4d1873b10de28dc9df8a3a9c9f1a247278a112c2a2a6455287230e7621bc9dfd5b51dee18b41318f4506d21c362b1870c942316f45084e4f8e461ce452f8a8915021cec438884516fe393c821c5d51d41393e2378aa18e622a825bfc6290e2e4f0c3284a119192284252fc8c90b52274c508c46f0e624dec6d74689aefa1a242e5853929b60fcc750975f1cf11a2624086630a724efcab5873d10f620445088689145e282419f84012d2628b2344d56b0e7a21ec408886f0fee5de4a4f8a5f08721cf443b877710e2215c42283f3234218b413180412f0212f42788da9103e2dfc1728e4f09f2410c68a8d2d0d0a1a2418e5781a8b23f4aa4fd615293e2942bbcc73d10f6204443787f722c2297cb0a949f14994efe29c846f0b7a4efc21c977912ae2ecc51d977fa3d6212443b85b90e815de639197791872458452f57798e461cf443787f710ee1ddc43888450e625de48b0864f0c524b4433e86b505365dfabbcc3f312c2162c2dc8eb09c9f1b9476b86851c9d527e39197792bd20f741d3949f08015dfe1d3938315b15dd67b39774aefb198c0f2ca3514b2292439183dd06e61cf4438886f0ffa1fdc776955103ca0e9abbdc4c5269d5de6b9783dd141a59ec4aa577785160d4c1644fd9845a52e408395589eb70abc1d5c1e92cea4cc208dc11b075515561e882251fb10eae3fb81471eb60eac122832105461f243b386330aaa1c32ab4c64108d211142ae95689b5f5d3c7a290eb051a36ba978c5bd25e14b9e3af822d2e96437c47f85390c4a11a4222957325cd5dd6815802702855dce3a6874f06155c4e147844707360e5c0949712954347ec9a74a958be65d524a5c203225124f64a590631279073e0d894a0838f1d4c72b81c7039e1894aa68116888f1c5c1be837f088e4e4a527c1070275292e1479630942328dc54a8a1114ea296c52585ad2e5d284e51e8aa11426298400f8a4eaee308cc6bf87658eca07fc0d15421851a04c4a10576f86a60a1c8e74ff78ebe3fdabb6c5ad14e94bc62ab85f325e15dae3af8233203927662d685b913b143ce2e590f2aed316b45194b498b5a2d22bb3c23303495d961e78353112d5d8e2d68c7eaab71c843918b94a043069408281a29ce71c4438a934e82ef36cc0bb8d1883cb15d41d481e50202556c3e44e718a221b6a6adc53b1c1e0d5c8ee86fb1ab64082002ce731ce239dc6eb80051ac92dc67f592e316e15d861608eeb06152e362d68b8ca67f129499f41f983f2070c0cd52af87ae0284957575f8b5a1d2a0a9c153065d5d761ec91be99971c7c66549998b722662badd0d700fe1714b8657598b7227d2babc5b913f94ee690193b8a67313dcaa09338adb7007c5f850adae622eca4f2c5b913c91b5e1b082c9058e1b5c19b83352db504fe85681fb027e0e62a2cd45915cd5d2eba6828d04fa5d2a939c0a324e55d56b2a8557281a4cc2ba9c2030b4d5d461ea938d2e9e0e740998dafa2ba36baba7c71906fe41faba6c3d521220e7c0998f66ae970f540348f6707315d2610181ff0b4954861b0875d260a10740fa83fb0d9e0abca9084c2ae8f14ec03f9121271a0df41bf828d005a111423484b4a4c302d411c4b7f86fa4982560cac104d62dfaba2d6910df55d0eab884511fa15a7e12d828706ae541a665c7210e462e4261bc6ad2d3d2fde14583f0965b5cb49324ab996ca2ae459d972f16592c3e6658bb1161e2fdcb978c36ae830a3c9c6573f80860b22b9ec1fd0c0d534e3ae94d2ae7707a41fd4c2d997630b45d38b072e5e2fb2b9ccfef04c65732b9bca812e6b48740d985ea9f1b15447c657338d6a4bcab93d72729495cc661c8ccf16262fecb97c2cd2bd15c96b928b229eeb1c8c1b58f74ae5b159498a572b87f65ca605a82af27e55c9e1f992a3043a0fec36794e0ae4b266c09192c8ae471ce4a4e57219e6e19e2935c63b2e413b7e9358edeae4311248a6571f821204dab8ec04d00a20762b8dcff503b1484e31b9213084a4d0ab35c1592cd55c662ad8e9ea3eb4534b45862923e95c5e22593e0ae2b) (q (ReplayFast.packedGroup 6 0x57c438b837f1e065b3ca2382af05723fd4b8d81d303f2596200cc01d00320f34951930503ea0bde98283612a425caa00cc01d00321d6c2ac92f3201a1ad419d956b2c2a1cec4388857215a0bdc5bb8bbb281e2b4217bc53f2c2a42b4ab5873b10de1fdc43888570fbe0bdc4c184390ac64ef4a518093097a0be4343864d27a630122acc75b0e6214fc35592f32346403426186cd202a17ec76790cd03e607c4b5894a122fe3d1c2ac85a685ef55ac39d886f0fee42b4ada8a03180a3224b408c4080330074331873903ca00644e985d52ad60fcc39d8eb110e2162c42282f71096527217bc53b09860b8c7288a112ad231da00cc0190e720fcc17b87b30bb65274758858b0e8221c4422884a8f671cc4237937b05ca1aac29d8c772d6a284472145b1888a113486742f78e621ce42d4817b1332279423787232e9e4decba88263051a3be4314862d244e324200cc0af017208fc00c40e5a9260b0200ec01d01ca0bdc399837b056249347bd83b9077a16c471f83ed0316061c547875f1fee188cbb58e7129b116c617b842f01c90bde072801d0b620bdc1e68d7f112e44a4553812f25590bde07285b1003a198c547812f05ee277c03f855485ef03942d8801d151e4e341318225025e0f3446494212eea190401495c318b60bda2d8c0e5003a16c4aad85fd0f661cec43888450ffa2c3c50983d5025e4e34113826303a646840d38bb91806554461f47b3aec6556c2d6856722c2321a2fecc75185916c6072801d0e7216c49fe85fd29ca16d45ce8b0e8bfb14e4a6d45b1985a2a3c09783d5235a5d2c23991210e2e1ce4727942c81cb007439c80e50e660dec15883b9077a07fc2d883cd2a220fb4b3388831346166c2fe85db126a2e622fec75f224a467c11687b31c8d16c6072837b0e660ac41dc83bd03fe00742d8966702c6547c1ea81050c5243b413189d927fe4c9c54b45b1934616c2072c01d0e7203942fe88c919862a9c89292e70bad17f69fe89d9177a1cec43787f70bf91c36316870d22c117f65028c4319165a0460340e5803a1ce439880e5119217f455390df11fe5d2c89484730ab217ec99645fd91921cc4547974b005625dc23985db1b5d039600e93fd0e7a21c43fe87310e7217f450989ff161e039454a846f29ca2e76abb8cda93ff16e42b389ff22c227ca2fec9e9185903966508c21173a2f84b978afa803b17f4072873306f60ac41de801d249a3dec8bb842f079a544471f827d03160624a5d921b20c2098c1e691511cb208bc05484f12c223d82217c37b0e660ac41dc83bd03fe10bc8768ffb03120afa217c73305620dec1dc95c906f61ccc15883b9077a07fc28191772aca3c0c79b842f1f721a028a8cc6718c25b4c627401d81ca17f400e4b99aa2209f49298e3f22ba494c1bd873305620ee4a918f3708e6478cab992c68b630dec39982b107720ef40ff8ffb209e0fdc2d880bb108100761bd873305620ee41de81ff003a0f34a88925307da599c441859b13923254892919f1eae16247ca49c9a286155c8a9401d86f61ccc15883b9077a07fc7fd904f07ee02ec2d8826310820074b33862913920f540e28a9890830dec39982b1077a05749dd8f028b6343b4a6b82be81cb17f4331873929ca039442085b093bf0f3439c85d1173204bc9ad4841aad621041e685b50e7621c443b88450eee277c3af8897046635fc19d91290dd2080c95449df99662e6465f891b92364e32420d56b0b6a42b44ef9577177516c607285fd108216c2056c0ad0801210639c94e50bae55ac2da9151224a2a944209577176521064208c8113ea2fec0a38373232e0f6c86f8a988b6303942fe873929ca16c4ab5873b10e22114659884ba3da32fa420d56b10961cea072c5fd0e72539407292c30b6a4cc485689df10822eea998c5c1079a2324a1088971afe5dd489484732e914b0e07285fd0e7253942da915125862eec5d9884196ee2b441668b9f18be2102961c7230e7621c442287fd245247b455288ff21be3294b2a9128a4532c4c5fd8ccf059a0dcc64c96690795454685689df17762694220977e93bf1c8c39d887110f64f8c40889df162d2a868569577154903962fe866301ca508c5cc83d5224204bc9c6871706fe46b41318f0305ef0bdc2398aa09733079454083cd119250842cfc3432ee9039639885fd0e72176c2cf80e511925d2c01584731b5d03962cf83d50bfa1ce42ed817b0e6253948c28b992caa155ca1b915106d20df41bf974f08e601a40728f671e06069c9db80a30e8208fc43880f10ffa354c18e9684a2a30f548c2871b0c8245441ce92c324523c0a2cfc5fd0e62198c39c817b146a1c8c39d8871108a2a042ab91431512176ca7281e506860f345bf859f0e3617fc1be837f1ece0584781839f00a6561c4b5817f1e3245ba705cf471c16169a723cf570c4935362a684f098ef0f548c2974a983f0a34029839e97bf1cec438862d2b6a158c4024b9994222e6c391873b10e221145cc91ed19212e6661395e917cd0bde508942f17362be4049872305ee4ccc39d468988e65d3a2fec7390bfa1ccc1bd82b1278a0ef44d1868900fe45dc281951d005a577c71f818b2ed6248c750468986f61ccc15883b9077a07fcb33874f079a0f5482783f71ff608dc19c95f3274e129425386891d41268e1bd873305620ee41de81ff278a) (ReplayFast.packedGroup 6 0x3f04824429d828e1ce47508dbf0baa593c4b941118aa20a741688111253a3bc4438872305c2263c31693d3130d0b8698a862d13e904467788877109e0b540888dbf13fa1c8c31886b71d160e8c33442d593f226441b58e8a85a30a7408d814705a22c3c0c28dbe85a3051c0888dbe853b1ce408d8ef110e21ff475085d52c9e3f0474e829d05a218a4316863105aa0b849b882631f9a25b2170cef110e21ff44bd801f13590b56b2589ee85a3154477888710e464f4c98a8986853b3bc443c87ab10de20e40a38dfd1b7e539c03084fb02ca44cca9982e101f2376c73c8fa51c8506160b391332a6654d40f980c5016639e46fa893106ce5b5a038c1471de221bc3fb968110f21eac43b8777109e1c8c318829f08ba17c48ab86b7115645ec334834100be0a7416a82d104121f5c2d981850f0600c403847d58d523c2a08dc739023600723e8c6311d16116433583a31bf91b062eb824c881f50042b7424d961a550c9f7411ba6961cec43888310e72046c4ca8b7b0aa228bc1268019163a3a8409185d5250e15bc131843926ea14e49278ac0849b046c5bd855109024d2c39d88770eee213c5c0863108ba3a2c2078b8322ae1adc455917b062a093433480e1054255543e8440f823628bc360840e8db349bc7e846c18d565c045be440f823626549a58b1d11d22daa08dc11b0032206c08d8b0f00324a7420789891f1a26f2207c1471b7e05940b391332a6a009c06281f305ce24c41f3d4591c85046e240934b0e7621dc3bb884f10e2215c08d83e7182e306c31886b723be22ac8bd866709f2103c0708f1087cf1b6408d934b14961cec43883e71866154431693d317910f9e39d88710c621b044db83e70aa24f4c5e343e78e7621dc42786310d6e19a402f877722f622ac070915708ba21bc3fb8ef70faa1f9c1f3967a936f1cec438855127a62f3236cc11b022236fc36c881b936e3dd459846d9828e206a088c16502ce44ccaa680270052044406280c705ce204c36c91468d8318c44e189bd0aa21b0240dc9890aa20dac40d89be961b4fbc0b3953503e65bb2557d3891d41046e4ef8fc10a8a046c9a5873b10e21d6c42b89731b7e2c340a38aaf182d2c363ad8857137e2abe31886ab1ede41224b9c1672a9a07cc93f411ba6961cec437811b0c6225cc3549321161a2abc9e4898892e725cc5578ae1182a56145984973931226f4ac28972955f051c6df95351b3e048c5574b0d95c22f0c1728d5c95e330b439d4aaf96ca26245578b29028e0b346df82e11c851e56578801f17a91b0e61f8b0c8d834f4c3ea420b828e16cc0c1820904161e5222ec6310d821174333429f8c621b0c14f441f8e7621e43d5886f1072051c2d9857d0306082c20f805a971f2e3cac28ac495eb2bd400f8bda96732bc42f88c7e8237252459c89bf0236305a47cd15711f222aa5f9c9ef18f65a045f9500da6be2d927fbcc8313ee5a045fe411b9fde046c93242e182ca059c01380c505c13bce51e8a33001e28e2763c777109e1adc007938314190a6e31891570d6e22ac165866906760c2414d953a9d7f18dcb4c406787ae019a72fc75b2d81393e1ea930c98ef008c63b4d498a2a3522723d26b1de50ebe29f93bc821f0ebc0874de58d52545a0a0c05d0281040e08195369aeb0ba46ba4daf8e6a436a02dc05b2289166e1bd859a9a771c54a3a4ca18aae4852643c0352c3d31de00a916281871d3c0614ae995d22c2263ad1d322e1003e392800e852f0a5cba64c5baa62270261fc8db17e92b8e3a0886f0fee56145ce8ae292db25b400f8986985b21c442b88450c5a47ac610d1a117bf10e45d7c26317712b365d7958515992e6613192630ea24adc5cc92b10591046e01e87f706d654f408d4bb991224fe485a4b9d92fe2b34579968115b110f621e862f0c9d2e6610381d903a6010ca418d27289636fa587c01902722a5c6cf8a25253a04e46cf91f30e822a86438884523d604e42b68d9e952f1ce400e49ff9d1e2cca4efc7392085276631b828f272643e44d3c05320e110bea9a816506fe43aa0f2c5ad0b72269a00cc019085e079488f91d1050e0d4c81782571a760afc0c9841483cb10bc00c91d102620f4c35991992eea0a1c4cc911f0e261c64adc93250cc6277c23981e50b824a842d185fb0bf23ebc4ec80ca93bf006421795b9264a198c0f28019085e474409883d30d664664bba89df00fe172c23492f893bf52ec00c9325085e1e44adc956b223e0da454c8bdf154927661578347057d268e2228d9893331acc04f925893070cecb724977886e1c4433e492b862624ac188493591220fc4495c34705cd212e75f8e5f0dc63b1a3d9c9d31d4115666f284b48987558433d442f80320a1c1e986b32332474488f95a1085e224400b9070885f1acc1e995a112563d9a00cd1b90031033e4e7801d8bae3a8200cc01d0032033c71f836125465714af940cf80320074217837b0e660ac41dc83bd03fe0ac41fb8ffb0d9e130c5b09729267e0b0200cc01d00325c9c00c801d0e721564a3187b3293a033c2d485c12ad62a82067c75b0a7e1aac8d180ce8f671d6c2e585450d56468c80e864d96964bd22acc01d00320fcc33187390ab255ac0f283d5025e4e34af882632e8e311c2e8873b1b4a3ac4438858b108a15b432a4559803a0064331873103ca0f54890812f271a)))) (q (q (ReplayFast.packedGroup 6 0x1c8c08e41c786ae1ab4bb0411d86d61c32038caa71f32223a02dc7132e9e119c7b3403f8e462bc200ec3570d5a5cfc189400b8016016c5dd400b80b6322400e800b00b6280c39c8a4b0d81002e00e80191996016c39d887b102221c40058071023a00fc12487390bae332c39d887110f62044126811d8ffa320c5798c7d0c56071446d8bd8807f016c00e801919961cec4388551007e27dc4f8862b27a626c201fc05b003a0064665800b090201c41c3829d19961cec43787f72d022fd4665873b10de20e40a38dfd0aa215ec283806110e21fdcb40887b102221e43d588770eee21145ce8ff71806241c92393092d123a3c19f8eef27063d3c2218267041608242008dab023a00fa038c73b038e21c2005c01d0032016c00580711906312c1228c7c80e3016c00e8019001601c4124c9cd13ee27c4122c4411d7101c602d801d0032002c39c85d719961cec122886f0fee5a040a380708017016c644805b1406016c00e8019050e332c39d8245049221bc41c87f72d02051c6fe800b00e32934143889100e23742005c7390baa2a9424086b3014e22446cc8eeb00e21b542568db11a9e374c0058cec8493332c39d88710e72096c7e08eeb0baa38bc0388dd1074631cc2a88147100a27dc31589f0848b21c466581c79876306461a862b0aa24f4c5e5401d80b62d9400e899f1726048c3908f7716e5007639c801d00b62d94391873b10e21fb497182632c62016c5b281c7159a2d94391873b10e21fb457193b513e1071e54b805b0e8221c44188b65038e267c5c981230aa228ec5d2856f0a724aaa0e3c05b0e8221ec40888710fda2d941b58c5b25323d7c131811925ee25920c2c33b059656ba0a0c40f0af9046e2a887230fa104468e986b12e8502b68e986b1051e5d0a038c16502ce009c6a8405b8e72007408d8071015a0064665873b10ee1ddc088805b028228e450481838be228f20a0c05b022202b400c8ccb0e7621dc03883d30d66292c51c8a3d0b6628da02dc111023602b400c80710306292c665873b10ee1ddc0c2805b028106165ca8b910be22b120a0cbb1159217c45d6405b99961cec43b8777109e21c442b886f09023bdc31695b520c610fc221870d049215b402d814113ae2ed20a0c45d0be223d45ba82cd06f24fb4345405b8e7621ec4088877109e25bc5678acb157e3d3c22e855306f2016c0a04183815a044400c8ccb0e7621c442b8071050e0b84448845505962ec49a98bac828321ec40888790f563d3c0a08182822302b400c8ccb0e7621c40388111030a215c51c8631209228d20c2c071015a006452583d519960614a628ba0830b1cec4378ef70e1a098c1b490908223332c1c3873905d20a1c7e0835704b617547758e1f1c5e39a4122831705421f243b8827304e2110cada40ad80e21d0443882d100e202b44ab8721142e23a451640ad8e42044408d874110ee1ddc03880ad130a26840c2899b083e4a744b785f1133906163a0887110ae1154ac2896e815b044439c811b015a3a842ea81851b7e4a7435796312d16112c935853928763664aa0914d2e123a4438a87170aee071c3068ea4815b1544390811102361d0443d881100e215e43348bb111de23ac5648b231d1e0cfc47480ac8cd312043348aab13ae2c92334c8e92b0a2afa2bcc74110e2215c41880a708aa2c8c5d081232dba5b2a22acef70c5a2f7cada441f8f220a2c1eb8f650d620a0c557976106530ca415a41118e8221c4038811105a3265c58f81230e0a3ddc5b641118e723a842ea8fc10eb6593c3a0887110ae01c4088898512de56144cd957f08961ad48fa4111823601c439c8ea10baa593c39085510eb61d0443d881110de20e443888310222443c19d8405040e49fc2f785790af611540b696dd27410446390874110e2215c3f694c525e61ad4b928687111656d2038c07113ba01c408d811105a2107c52580191de221dc3bb866914ee29ec2f88a0c8cd30f4c3598a7b14ee29d42d9c6b7111d107e08d8071022200641688a4b083d0b8614791d30d620b8220fcef110ee1ddc20f8c7f18f623e459c441f9de221dc3bb887110ae1ff443787231dee18b4ada826308722ee457a870d06e62f5c2f88ad286ef09c43e0881c85a30444525811100e20ddc778887114ea215c31682d114e50dde525801900e2046c77888710ffa0ddc6ad879486ef3bc443888570e461ce4ada84390d5614ec27784bd2a821a1c25886b525e617521bac3730e1904460388ef110e21fb49da8b4c80e3046c088801900e20dd41bb8a4b1de221dc3bb872312ce258c4b085f122ae22ac77b895505960cec131902e86ef15445258ef110e21c8c1bb841f13dd0dde77888710e4618c49e989ad0c623bc443b877710e2215c3918ef72b6a10e45d789b30be225c21bac3751496154477888710e4625641b993d31d1618b44f743759de221c43918377114616cc1ba89ee8b67154420fc62d27a626ba1bbc5510e463bc4438863127a61aacb8089aa86eb1aa414782e1888e1b6214fd6910e0101c6088848100e2292c08d801912920a7c778886f0fee2fca038c29d022212045258070853f154477888710e4618b4ada8443100a15b41bb8375083d01c6391811b1de221dc427887110ae0a7c038893d19a21c8c0a38ef110de20e42a8857b1bfa141c43c87ab2b6a110c2b6820a85a3) (ReplayFast.packedGroup 6 0x40dc1478717124115ae5298a55023629722a9c3a314b1110e29d929d08961aa4bad43a380160e8cba0800b08860e8c391971718161cec43887ed0d5e09142a98e8b187a2cfc3918fba8aa715942a88f5f16610e8e005844307461ce4197872318161cec4388845103247b461c43a3823204bc391873d10e21fb42a98f5f07462cdc2a8862d048a20122a9c7230fda215c7af8b37166216b422a4507844e43ca197c2270b960cbc89981d30e9e4072221d6f50e46002c39d88710fda110c60985510d5e2f149e986311852141cba08b348a0f4b7c971445dae82002a221c7232dea1cec4388c13184e154431693d31789107e391873b10e2211448d440f96ca04646e343e7a4e22c9a1d1cb3115c24ea460a43798e461cf443887ed1ebe15ac8b043778e7a21c442b82e18c5a45845ef8ef88017002c1f989791cf109161b58244801716e400542d5899617aa168cad91352300a14dca4f03a9082e0a7853b2571071e1f28fa0830b2464aaa9562830711cc056c5db20fd025e9278e091c1d00fe9b383f0803b10e408c9104801700fc5dd803f015a007404b800b0032060a005c03f003a0614056800b0e8221c43fe8a09173e285ca5081a72b2228b20c1c741141228bc43b8777030628e204bc00b015a061400e809702231aa4990875b0a7e468ca6796b12c524bcc935900506c6145c01680cb2d6e136204bc03f003a06143ad80ad00161d044388845146e2e7c29f91eb0be65284b3684391d9e004c8ff83ae803b00fc04b801d0032002c14a828702221ac40568a39147a21cc96c88aa822300fc04b801d003202b4005838705d215c43a0887110ee21144278777147228dc38f863123d646841058bbc812f00740c2875b27f500763a08877109e00fc056800b012e061414a828b003a1e449ab8a3929aa0a6c51e409780160a540c280ad007e1d04438884510ae044400e81c70e6228dc5cf89570d66266485394a123f612f4a418fd30b420b2c2de830b06220d1c021920b012d071e3a08871007e215c0c280ad001628e45cf90a7097a477c51e401d9f8200720c2c03f015a28d2088c2630516468451b40ad807e061400c80ad02224fc44388857177a2ddc5689619176d04460c28019007e0a1c08893f110e2215c9ab8455176502b60c294630159061601f8b2716ee269409191b4815b2eac01fc03f154a071c01f81850e461cec43d8811015a336c4d48b16815b0b4405682d1050e00640058295038e00fc0c287230e7621ec40888710ffa211466786b307e2563419d8c0322aa14849278439248e3352168c1c7007e1c8c39d887b102221c43f6900c838f00fc6204185807e2a9401f818528c632fa0c2c1850e4600fc39d887b102221c43fe87ed16ca0dac1c581c705a2236c9da89b085a34ed44bf41c796ca4ed44e04185807e002c14a94c5197d00fe39181c705a2006416a873b10ee1ddc01f82e1154e2a7c2f88a14807f0b541688019038e00fc3588aa7153e21cc0c288aa85c30b541688019038e002c52c8a6114ba295c62f921e85ab00fc168828f0032071c49086292d3e3bc4438885720922a4a168c1c7054304e4126d5f91b3d082613192e31435071e01f872300161cec43888770ffa215c3bb8209049a006405681c7053a0a8485394a1097a069c8ef955118010a8657f85f1193d0a76b6d8b0a838f00fc0e38209049a02b4603972f163109361048723038e1cec43d881110e21ff43f6803f00161ce412682a11d420a742de82d1157a007c59742d1a5c63d7c131811917324dd2150c7230e7621dc3bb88710fda0a841688b630be22af2168c36b1ebe4ed42b28e8b13f90a865b38f5f276a159416a429da53a176a126c2090e46071c39d887b102221dc42788710fda00fc1458791083e4d7c3918b6705362d8a124c5db1d4108260e3803f041200640568c43187a51644394209838e002c12487230e7621c43f682090e6209342ab9655039e2a540b083f32aba563a104c7230e7621c442b87ed049a429c25e820923be30f2138c6d51d450926391873b10e21fb4124424d96664ed44dc424984e22cd2104c9c3167623a45e641c7807e1ce400581c7029e0fcc124824d1cf1071e005803f038e0822138d3b513750826354932105ca0f9a0e3c28b0f220a540e3403f807e1c8c104873b10e21ff461c8b13003e2fea104c03f04121c8c00585710c5a09c4778811d1dee56d44388877109e1ddc14e80190ac64f4c1508c070be23002150cad704162b6a14ecef110e21c8cada811d0c5a158c9e98b2e84e318b4391873b2b6a21c42b193d317a109161b98b288413082454c82090e46002c12280192aee2a4cb91875b277216f42a293e52d9208da122c72315421cea104c03f215a00fc10487230e7621c442291ed2e46518c391873b10e2215c42291eb0872091443d88110d5614ec27784bd0d0e1ad437d833b080209361ee8bf0848b1aac29d84ef097a5e02104c03f0e46002c39d88710fda091410442498b7a3a82122c7230e7621c43f6884523da5c8c1f98e791d420c742de92e516b900fe01f8245003209246688cc911f22a62124c245050e00fc1ab83f11531091601f8ef110e21fb4104cb5f276a27d201fcef110ee002c14a8209003200fcb4f86b300e1082e02086b722ae45ec333824706ee357a104c11d007e28aa08ecef110de)) (q (ReplayFast.packedGroup 6 0x450cb2e839d0b82089c0e785f322561a2c87387310a82202c93d439d852a48dc39c876084171c8c39e887b102221c43f6935f16a501c608d811d0222002c105839d0e461cf443786b3052a107c1f985c110ee2a64b04844322c21c34a0380a50ada0da41b980711b42291c09489c8883f0a54393439d84162a6439185b28417044400595b90e461cf443d881110e21fb49af837716bd0476088811b0016082c08e8455141e1c8c39e88710ffa007c524411d8016158c08e420b8016046c08e82950526002c088811d02361ce410582950d565824a248207073a1c8c39e887b102221c43fe8a1f05c229221cec5c123e10b8620f8fcc823b046c00582e1023a1154391873d10de2a241ba8a48823b1e541ea800b025e046c08e811105c21c8c39e88710ffa1dc4391873d10de21c442291a104c60e741b4870c8f2b002c08d811105c204741f2c7230e7a21c43fe83e50ee32f9c00f8b0087cb1c8ca0383e488ab1aac22a42e18e46044439e887b1022046c00582e10ee217048f8968f040e100c1ee8a468ee3002c08d811105c20a5435587278e461cf443d881110e21ff44228a891492107c8d042e18e461cf443d881110e21fb408e935f06ee56e45aa411194c60b8422e811085c30b84391873d10de30e4386837314850b86088811b001604bc1ea82e10db3170411386c183b20c7ca2642e180160444391873d10e2211448d8c268527474c1228131025231d42249774848b0a4c359839d048a1c5c9b142458526474c1ce91870e2e479a088c1110d5e1c8c39e88710fda2cfc9718f5f04c615a42b2931524c65302088c111167e2b9cac28c388223298c005811b0222029c14a822703b2046439182451ee62cfa088c7390222046c17082950ec248da170c2e10e46296c2d9d161280e15b49328a2a85c30b8405387231872110eabb91612e4610e4b6542e18e461cf4438885705c2309a1e9c62d18424582088c11b07a6110c2d9811114b116ce005856308870f4c355811b0016110c52c84558b8247c429f968f25ea08c445e81ee8887046c391800b023a1cf4122886f0e1a309a1e9c3d30afa1ce41e9800b088629621e9c11b0016298c391811d0e7a21c46138857108a1ce422a91eb227e303208ec5c102390c7e2e090a70be6137c87342098d5a023c04595e5061d046e391800b04121cf4438887b0ffa204408d831f0b661b041e997410c6a52ea1e9c6af07a60a4cac685ad17b91b0618f87230d82002c08d831f0b6616a4113812f07aa074c89993008d8316b42b3916114e918ce11388f28b671ce42d98c4712465c4a2d9c723280e31ba2a9c5ad19010c7e104831f0aa62944b978a148aa70c7c08d872304121cf443d881110e21ff41e9855305261ac4ac68a508aa70c7c391873d10e229fc2a88a990c5a4f4c528441f84c6563218fc11b00165d04005811b2b7242b4005841f0235071e83186871fa60c7c9bc411b8236071c6c3432f8ad23d7a0e3c7230e7a21c43f68f5f0ad2046a08ec22723e1046e0e38a2b038e047435785530412002c0b58fcd04c60cbc319863524c61c8c39e88710fda3d7c7e685b30bfa046a31ac6af0b964a74225968b0a723664aa0881f096518ce391873d10e21fb47af8fcd05d21e442d9c11f007a1c8c39e886f0fee0daca9e864b0aca4c5474586330c6a2524b50411b8e461cf4437883910ee213c53d8a6b02362a6a197c1c7023a16cc2a941c78aa6047439182090e7a21ec40888770eee002c0b58739065e19a4b8b86c115722af447188e5168e3a3c9c1833f1dde3ab435d840101be071a360c11d0aa60cbc39c800b0cd21e44345cb6711f22d8a334d3eb029d0cbe005811d0d5e192c39182090e7a21c43f6816b06d63f347af8263065e047c2b293151d1618cc31a92630e461cf443887ed1ebe3f3401e886f0fee0daca9e89490eda1f0413a972f0bfa2ffa197c7390016154c391873d10e21fb47af8119065e053c08e4667a3be288a2fec7230e7a21bc3fb836b2a7a21ec40888770eee21c43ef91031d1e4e0c19f8eef01be1aec35c81c70ee9154e2a98a1f0aa6199c08e872304121cf443b8fcd04c619a42fe86af2c62498c5348ec7151519a6391873d10e21fb47af886f0f2219a454545538cce0474104868b0aa62d6447c879116ad1a2e08e86af0e46082439e887b102221c43f68fcd26be098c345926316065cbc5f4468b8e461cf443887ed1ebe21bc334c6310aca1c9a333c11d0cce287c391873d10e21fb47e68f5f04c62484314972c8ccf047400585638e72110e221814e8aa72cacb978ab486f358c40a7411d801604746c387230e7a21c43f683791ebe31bc08c8553065e5db22a9c5b5189104762a9811d14421c8c39e88710c5a56d42b193d31431047608e8a988aa7154c5af85530e461cf4437856b86ea2cba2a9c72304121cf443887ed023a21ec408935f21590f9608e87230e7a21bc1ba8b2a82930f940a483a88747215c5dc4215a02a1bf2104c3a3042a082400580190e461cf4437883910ee213c45d97130ad5082610a85530746002c391873d10e21fb4b8b86670d5e082493146678e461cf4437883910ee213c2b545b3801615f410fc8c10d5249acb5892f32c52145c80a84d9043e17dc767457d8eb630da2bdc3692761085610a83a314b508561d18a550e461cf410a88708af3) (q (ReplayFast.packedGroup 6 0x40ac31ac4c50195046e1fe811a8c670dec12045fd8c8219ec94b84368bdb1ccc1dc42fb85f64d1a2d9c50d2d6516861e6837b0e660ee41f7837b0e665b322b1d09504aa58b2292c37b11e2425412a4285a192109c142845289c30ce4b9d410f8732043c0cd44639a8a31a222ec2c72c7a105a227c94b0c49110eb1f8416887f1074a6f8416885f34f468a86851a8d107e6fc8dca881f3b5476686851c990f9e74e8d2709223a1a1f2c75f20f90ea67728e690dc63b72138d12907f6498420e42138e2e10da08dc2130752046c2d48f43139d046e1d4811b14da0ea408d85d70ebe09c41e689d907ca0dec3998ff107de0ac4b6643e5885e36ec1f28a3f028e29f208dd1d702362a9c91c842f0daa35146e0895b1462051c532411b954e1d7c08d43e592ba255c2a8872907ce258208dd239085e475ca9386d509c2046c6df83e51d4e103c35b8c7a87cb051c1f28a36823727742a8811b07ca1ca41f3440fa3da210c41f8a77141a586452243e5a3da210c4178ef28237046c4bd89ef07ca26b21f3c62d08823e5c1b9895887cb2144b0c43a99522174c792421384260de4554439d8daa3a9a1bcc3cd112e1d7c43085cd2c6e0af4bb8421384262a421bbc51d0c0d084e79291d70daa084a1bad6b325361072109d3810eb205ac1e691c50e263d141cc8195032e062c20e8df71a52370418180d703be35c442f8212864f03247e7431f80360e6218ac203214203241fd43018bda2a02120c3970732014412042e188de1cc4ba785a3072e0e642ad844e84e3598413842d383264652168c0532c860a760148136843f269c1cf420b8e6a17040ac85a0839f528c26c8f312c41071e422885723d64e3c343411b93e6003c4f74111a2723cdc85d410387e22244193942680e3132c0d8802c80170fc48ee924f1c1e0944864940d2581001e00380711775001e038800b0416001c2e0821f020623dc5cf41038416001c038810302221abc93589012e0e073c5cf41118236002c038811102d64d5c39e887110ee21ec3ef87771022071a08dc20b0016089c0038295225604b4093918d0236040a10fc10304165c5c005411ba126197c224828300590446105800b000e1704038968f173d001e00380711481001e003845d0205001e0388007145e040c105800b02d6044431a811b147a22dcbb48a33116a28245188721067e47bca7690030eea148c29286bb0489046e00580070206082c10f811180e2001c081820b00160444bb4874110ee5c5c3c8884f1de628c2088c071000e040c105853f298a0c04ab5873d10de28cc50b8a2d1472154408d40078206082c038800b000e0444ab5873d10f6204443b877710e21f7c005807102d6071e5c28bbd15a2440c19f93831dde3a3c20086bb0d72037c0f088fd1f410446005820b02061ce43344007844e44ac1eb8119024e04b48c690932ad61cf443887ed000e2c7c79f8b6c800f16b42a896ad000d040e00580710416040c0888a410b82089c09783d50d8104460388a4100e22ecc0888103820601c45d94103801601c4105810314822e7c2e082270be6419c18f90e703b214e408c972308820f9a081c20b00e2002c0e3810310e221148f5843908824f84b9141c780e20a740e387211465071e038820b053a1acc174862d0e7a458477c887110de10e402087ed10ae15b4220843f0e1a285c45a8f3f14620dc4b3c81c6853b55ac1bb42938a8a435a088c00b022218b444d8ef8848b07847d0420b80e22eaa08ec2632489046e31894e88223006466541038e7a1c845c7935080e3047400581032e82040c088807116ca082c552864b02361c8c39e88710fda4b8c131887b10220b4439c837882371c8c39e88710fda4b8c43d88110ffa236c08d4103823a0914081872304161cf443887fd00e2002c113812f07aa074c0d3955117ea082c391873d10e21ff4081800b025e091411383d503a6069caa8884500e200649c694f117f909160388a8d00e2082c08183d5001604bc391873d10f6204443887fd17d60f74aa8933b0805040e005816b00e204441058b651f9a1c8c39e887b102221c43fe86c30e461cf443887fd10de1fdc1b58f731f9a00f4a9e958504d2235456c83dd2aa23bb41d387750752118c18a82d3108e1f5c315810329d1082e0388c408223044408ec0711549046e391873d10f6204443887fd1f9a0dac7b9803d07ba3bb4b398400822301c4391800b07ae044439e88710fda1ff408d80a703ae069caa8912b044e2faa08dc119025e53aa088c0710e46002c61582270c66103c89540718e46002c08d81110e7a21dc43d8777102201c410582450b82047450a8eef1d1e148410386210be62a1a08ec11d00e2082c391873d10e21ff4509420b8016082cba0811b048a002c2e0822700e2047439181110e7a21c43fe87ed02d60a4c833831f294207640d381192aa23d7c597429399522bfc2fe8b5284171c8c39e886f04162a641ba8a508417046c005820b025e0f5436c824582221c8c39e887100e21ff414e420b823601c439181110e7a21bc43887fd07ca48a4386836b28c101c608d800b052a01c4149820b02361acc14a872302221cf443d881110e21ff451582e114a1082e038811b052a002c105812f0489082e08887230e7a21ec40888710fda4d7c053800b023601c43598295023a082cb2a91fb0aae) (ReplayFast.packedGroup 6 0x39648c88859103623aa48cc6a5232205ba481c6032a2203cc1e688410562008474a859a8c07060430148f598b22a8a301c91911ea240c48d437590b2143430183750a9a1d3407484f4923721641e682c9051e0a1c13e828d204a396422e49039192246407983cd08e6240c1cf839906fe3c0a481c0f3123223d4337c2c900a20e4c13e84930cde0b1a47ac919079a16cc46488f5073e0e64181837f118213c42168f0291eb246446488f510b20d341a9932b12060a3c146902509e25ae442d48f5923203cc23a96b3123203cc39883cd2372539448d83972c4a09f414688f5021d246e07991b929ca246423983cd11823d9ca1088b688870f34221491991920f3448d83970732014448c91a6926305ec750491b81e60dfc3898719015a50841e68919a7865dd2483d6611d4d147e28f80ca92070b241a688f2920307d4163833507f52356b3a88d491fb105493c931c91ef44a4b1948f58bb61614218902a91e73d14162837d056923c679d8327082923be1938f3b2c6523ae1bd85db2ba923a67cd8f1d0b4923563988f370d01230660f945a917b3e6ca59816090cb21946bb46bb8d76114a45bc5db021d1a2e76c868b1ca1107e20f8f608db318fc24944958d421c02249d28329ee00b2087d16f021e124c2478d40821f34d424a8ec281e70f3408780f30d861b62217d5ab085d03ce08780f3191e449447f82bd271a175a45ad51107f5043e45b923901e622d445b8759021e174c86f88ff06560fecb1788bb84064aca45bc8b501e617443af810f0bad22d679280f3224a4f42455cd171cca122c73048a39e66143427a809d0a99226e0979438821f0894097810e8f0f3ac48ba878689233b147b084911a85223e30c86f490ab215434f488ba2d21a743a68fe324f121e60fa83fa90e70b1c22e87812c7a1d7c2b14865892a122c6b944fd9e6613f23b8c77124792186799916d21c1217e26880ca8b430ac42d04851859a455a40ccf3309e11f5e1818fe48ac7158c20a41a588c63b92079c1a5079a1f5c1cf8f450e2e03cc38988c906fa561c2668818908f0aec906481990321f5c7a2871701e61c4c38c882f8d4a48ea40cc3cd0fae0e7c0d28f450e2e011407987132e3e3ce41bf871906a65d9420a917921d22a023ebc1a501e60f3402382bd051e09f4143881f10324594ad587d701de240a40cc1a5050e207c15e80f3079a225c40c8a6890370244266977490330b4c14786c3079a0af444b8c470ba201ec02386a51032206c40ec453084e13ca40dcedd1d8a13c42418f331da520662a680bd0a223b24bba480b9ea21a7434f874d01aa10723f3c711086d1f5e22984270fa31a9476486450f2a1a72393c6a724e9197e32f8414834b069439380ce8ecb1d7cb824727834a03cc3ac891127150c5e4e78ea0834b069418b82c8891b0abc1da80cb064e49e218bd421034a54444648f451ece0df41bf871701e60d4c1a6948f0eca14941629639056a53943939771062e123479986730d3d1d966f38e0920b91496704907a86f31d7488b41a584fa0f340d2889706f2323a1dacbc1055e42fc26980ca86f31d6491c91d708b906961bc87d1034a08cc9e841a58fa20de40d2875f27a1069607989110fa206941c9828f03460f3420c8765076a589413e9421204214941bc8c471ec229a23e8c37901e61c9e48885d089fb45b434f437986f229a40798379079a50844649775062e475c1f393f52c090c5e6ab8ec883c73b8c6bd8e691dba38bc70181e309fa020c18b805f0e4d1f0671e86988f57134c34b479586660b7a29bc2391e1e38f4322825484731a6434d809102dd046e1e68759083903ce1e6811b01e608e4951842f9e720e7a11cc0f32bea046a117c0532e3d064e6868e1b09163862079c19302360f3407995ab21a903ce117842f03263c9408d83cd294a0d84147828d058e0cd407986fb0472249ca728e3f0b3657cc1d98f552e3d08e6339916c81e707d41e680f3047214dc06583fb0042166a217c1930236175c8eb92390dad08be951811a8327046c1e6822f03260b4e3ae83cd057a0b4c20e84171ed60874464842f10aa1bea217d1e929c108be08d842f0eba0f34ace92a3045e08740ca90ab27a110be3ae83cd07321c4c7b4810f043a08cc2e8842e821f0f3408784188ee3467469c4193873e064c86a44439e8a0df4221442f9ed610ba393c0d11f3d1b8e18d83230642392236cc759238a4e2c38983e522ca0e5a361c3cd1e4a47140cb87130731046e08d8aa48d8328044e689f1266e49a2217d4cd0341046e08d8739085e033a35dc425124d1a2e3428ee48cd300a400b8136892312448298edc8ac702d42b1465f864e5ae4432854c8ac7031411c442f82360f3421785631e8a421c1cf837d0326006432f84152c7a0b0232fc3cd0ac60e7c84381970e720d347508c470ebe35fcacd83fa8ac71ce41e682bd112e323a217c11b079a10bc7a2908706fa006416482c5069a0ad2273c6af08924422217c28f02361ce42178233191d10be08d842f29763a82217c28704fa0a3408d8739079a17443af88971afe0c0c0878f49072604a4217828521de139c3129573228d10be1e687390ba235fc0878129112e0d341f280190cbe5c8c39b86d50ac61bd428284dd085e392c243840e8cbf0f3439c85d11afe0fbc36a865f1f66451a32fd05509e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c3898719079a0e7c23792d10756055eb248a8081e7204c18040cda6ae1cf2026c0cd009a03cc1e683e5027e225c2e08233057a0aec1a69125073e3d147d788c92a36585c2fd8ce0827f45940408045073d043e18483130d4e509a066c04d01e615c41e683fd027e043c1d095111c7e494c1bd8735057a0ae479c84151d2a0ef41ed804301023cbc0ae932504fa02bc05b80cd028631747a88915108240fc84a91fd0c8a055c0c0840f1c9a38a476a8e631aea08ea0c0c1811abe120c40b846318ce3f147298e311cd635f416791408303389c75e82a71d95055e7708e2d1dae0a9c768410f827e043c09f804d01e60f34464974b005600a40ab82250d8604bc9c697412b72098c15e82b9083a105432f94470e9a3d440e9832728fe40fc5cb946708720624a168ee5030259820c4c5a9120e06069ab95bf1965055e464974b002e01341e6842f010202d4059835f07f6105209fd2a3009a0f3479c842f05a60e7a087c10f009a03cc1e688c91f0a0a3c87c89390e261c5c09f81970312168c460865c827f0114b8f410f821e013407983cd11920a1c88f835323a21c4c38b837d1e72561c20e84150e9a0b0418995af064e58f44cc80431b8611cc0cb9748821f013408782b9057a011c464881f01e60f340c083990e321c4c1bf8f67288e04fc0f181571e0e240a0abc32702ae169c101828482af055c0c8859d050b0d0c30241e3882a34c4790913b0b464e7442c954e827f013415e8047079a10bc09f418181e6013408788f704fa0ae415e80471192207c1e683fd1e720e4c8ae841d082a1d340c0870f0e62539420f816b00f6065c094902b03120a14783847110b2457c812903f1016078ca3c8ae905da23d42478e4a850b013415e8047103e03ccba485a51e2e113c1428276889f0f6cb6c843715d214546e18d7509120bb220fc731103e3cbc04080b7083e0a7423c441fa9ca2074b004181809a043c02388c901e609f48ae8393079a06040cb902b0312060e84a85a2830301340878047057a3ce409fc4151f120202087c8c91e8a01341e6839f008a3d9c1be87130e323ce4079810f05821054b1e8335201e0fec2399752821f23247a2804d079a0e7c0228f670e261c6440f80f301da0aec0409447032e0624a8d85a31e2e240a026c0f3027e01340c090df07da0fbc087418183020134a87804d01e61cd41bd925320c225240c143758d4a1f020c1c04d24a60dec0798735027e4184a88924d2e9621049c890950c8a48e40c1429788c639747498d291d123a6406cc0d9190d06965bf8c8c83071b540bd85db083e0692026c13f009a437c3af9711117604fc02688ff21be0cac079810fa33e0f341f280cb01d317e47ab8f94809b232409f804d052e0f3414784e6815b00a43988182809b060409f83cd009a0e640999121089e03cc47b85db29ca02b432f929b1e32143447440ad8d76043a026c44f119204fc07983cd015a0894097938d1136066c20e8e0d0b1201340e98f67287e132c85c40ad86fa0dfc3898719119204fc07983cd11ee02b4a7288c1116e14341ba854d253611cc074964689c31c5c38987192952169c265860488bb3bec44583370d3d113e1b0844f027e448407988f7234d113e464844f08b91376ae98db2889f0e4c1bf8713027e03cc1e6834d06be471422782250336055c06591fb28d911761b0813f21221c4c1e680f311924e341cf812b238a113e389871929ca05ec2ed80ad0b6623048b744439f361f0a09fc13f2a1e04fc079873506f6180c221844f077a0f3444b82b10b362444953444f879a225c319444381e604fc39a86030ebe110c2058ff0888704fc30180f30886170499a44438e6a0deca8883cd04820adc1de413f879a180ca62813f0c061d7c07983cd1192110c44b841d044222f422783990e321c4c1bf837d0f861d7c07983cd1e0611cc22e444f8c06110c464813f00a20f3444b875f083a088445e80f304fa457422e873109c1110e46484430c0603cc22785c12ecd113e0798603079a0e641f2834d027e0dfc781844f081644f414782b7288e45ac131875f0cde43bc4888f5709ba42f40ff8d81228e1b02337c6250bf644a2227c7130e321d7c1e68d7f0832088406588bd08e21f0a221c13f1192110c20583cd0c061d7c079844f0b825c12227c60301e6232409f84430816014409b810729420d343af916b21de244422784dd1eae07a44aa4443869a0f3430183e5051e01443af80f3227a35fc20c8f9b0442032c2fc81370052114ca728443111e1692221c85b07cd04fe30180f308860d4c09f444391923d143898719079a0e7c3af841d08863e6c270c66f0f8504fe30180f3069a24f4205813f0b82068c0ab88b4827f180c49e83cd073e3d141be948f0e2e1c4c488971f002e180c07983cd027e528419384e109b225568a38a82927b0d341e6839f26563d1430183e511921c4c38c875f01e610647cd82210f86032c23a885b1207216446084f08c0703cc30188f78e5a4712475c8f70235180e30193250302240c30180f30e6a0dec9298e3f2a220f34a86827d20c223ac953859b21c63a540ac83ef027e0adc49e89498116024405780bd1a9924f639a9061122a457496985eb1cb24e7478e841c91d703cc39a837b079a543492990611c7e1a9447587529237191438a977502de176c74f48eb8d4a) (ReplayFast.packedGroup 6 0x147a1dac6a506290cce237936d056219ec320863f04aa1b6a0e4c0f30e6a055c095818107260ee415c81c9125a0b520e4c18101e61cd41c983b9056e49e40ab828705620ab477d83bb02560a34147827d287a0c54324887d03910c56322823904aa1b720abc0f302ae0c0691c82ec85ab09f4026950118ba572a0d2c4cd20f5055e0c0828f01e61cd41c983cd04820ef415883cd0b36055c95340f3809a46f407941898b7227b208dd3092ead03ce0d28181119209f40c48069076a03cc1c9828d192a0b5490e843f214a105408d83150e6e1bfc2f241c98dfe0722170c6450665072693c8415039213d20d2c189034a0604464827d00d2013423380f305c234ec23384cb089d0b8614688c904fa45740348393079a132c40385e5038642942c3841d10fa1d3427a41a5834a3c94649804d034a06240c0828f050e232413e806908ce34ec1da8263088e0b8418041a5809a06942e18c9286671a5c34e83331115069602685a903020a1c464827d031201a41da828f088e4fc44388845034a1c3c22e4465895a0b1a22ec5a90603119c180844f888a52a2180d3f110e2215c25e8300834b060413e828d119245741c9828f034a1c6a223c181051a232413e915d031204ac0b78951009a0ed40798287079a111c1938f51207e4522223c467082a49e47cd8219088e169479a8fdd0f55111e2338447095a432422e82c6887f4d642f343b5809a06248eb8181051a09f41c988c902562544234842f0baa3cdc0798287079a0ed400c8cc4876b11a421f83b51ea2113c864888b018a2152227c71108d2111e2668436876b105493c821904522f041da867a887f11a443e9376885f457483987310db23d6ca15418983020a3409b818901e62a04478956f2626428420a441f88da12c2209c2c70cea12da170c9e5261256520c4c181051a09f40798393051e098c02683cd087e1d6409b8241005206241708a812c921924084871d1d422a444f28fe72b29103e5448ef715190bdeb309662853b2794891959483130f34079843f030209f4143804d03120a744394189879a03cc21f8759030209f4464828d07261b640c4429d8e9a207ca2284ad09ed0a16233829c81e70a140798f250f650b562ae81af05a903ce14288c9030203cc4a8835f069a17548e28711192a0bdc47580cb214a13442f542f784325194101963285a7032c232829c850b23240c080f312a20d7c1a682bd009a119c167828525f10b3eb2a885f1fa90a160c088c901e62544146827d22ba0134233834d057a0e4c14280c705390a9e2099558853b1114aa542858b52060402693af056e511c233916b06be0d3415e833b11920a3c13180cb1e1e086414e8173050a169c387871d054e324c9f88871108a323477b912313ed0a162d484670b0e1c6c43e8629096a148414293f119250a9e266869e853b16a423385710902163ca1e887d23fa18a432284b50a420a149f896611c0a3b2c6a38edb1daa035c01a8814850b21c443b88450eee19443748cae82e7349c6fa81731b7d03ce14e80f3050a0a9c8eb88ef08fd0a9e176829d81e623241af834d009a11ac06582a7059d03ce0c088c9050a3c0c13e828d069a0af402680f3096e12e426d97371e0903ce1e6829d0baa1d640799313062a1062079c18111920a1414e85d5238a1c3c8eb8f03020e042c8b588ef1e1e4524079429d853a161c167c18111920a1496d8f02853b06041a682b7050e0f3414788c9050a3c0c441810b053a0a341af85a71f92449c1af834d22d60b3cb8f8f550d361d344a58418859f145406582a78bfe2a0214ec7310cf6169c28e905a850b0604146829c847700a479b85fd099a25da0c0c3cd2a223d141be818125460d84a5281f505820bdcb1e418184760a141e6839f0302013403c83f120e108ee14283cd073e3d14389871706fa544446481812b0e013438c823b05820a9cab482b52c7a031406484150c0e42942f342a7850a0b0477d804d05a63d1438991c5047654440c0807906fa0dfc16782b52c7a0a9c19b927904710b3e16083cd073e3d14389871706fa54444649587009a01f438c82af08d257642079297059d103e246920504321054266880a847701347a287132a2223241698285079a0e7c38b837d0302561c03c807d06fe119c02d9445095a0b0477d823b2c7a23f211dc7170e261c64157823b2bb10a167a28713238a0a14176c5d50f650a9e4e985d514223942142c2ed009a0b4c7a28181079a0e7c389871706fa54444649587050a0d4c1a682bb067601e48e2844706fe1c64233805b0b5251142568437097a131467082192caa107c20782a6883f1d3427294812af5103e9f8887110ae0c066468a111fa63242176c04d1e8a06041e6839f0e261c5c1be88c92b0e0a141a6835305be0dd2169c3cd073e0604026807920e10a162348846830357d4164804d1e8a5444464837d06fe0f341cf834d06a60b7c0c0974d050a23ca167c445086d0a9eb308c9719821b9c43181c719450a161af834d0e26471438b871908d2576411d85d525f108ee1d58bc104320a142d3894704750a167e5823b88321d34266869c843f1c4c8e285d483033d1438991c50301078e38987191fe506061629511069a23cc7a2837d06a60b7c0268717079a06042ea821f096e19cc8a4818980322a420c0d511069a23cc7a2804d06fe)) (q (ReplayFast.packedGroup 6 0x493454041c980b60584a87804d079a3dac094908704fa0dec926806900fe1cd42e28e9505620b54012864922262a020b0c05b009a2324a1083cd2eea01fc0b0889b0686016c026816100fe226c540416180b650841e688c92eea01342e281c902c20d0a0e4c05b009a1714540816194be0132034c3cd06f2016c1e680691ed604a4843827d247250840b08205039200b4750821f924624da0e4c3cd00d2421c992804d00b601fc0e4821d1df60b1a10ec6450349072632293c50391081602d83cd00d23dac094908704fa0deca10819503160814016808f0176087415b82b1083a46ec3a68314843b0ef4981870f2375081602d83cd00d23dac0ca908704fa4c9402693c50c8a081420e84150e9a3d441f687c0840b19140268069278a0f3484381c9869a45ac1ba416180b60f340348f6b0252421c13e837b249a4c94a10804d00fe1cd42e2933521c650a40ac821d29f63d4419984470e2a0c54347939c80d3016c026807f02c201a4112812f2b5a15520b0c04d00fe5c9c36b40698d4a0584034805b11920f341cf91d128420814bba416180d2016c46483cd073e50840e4977480d3016ca1083cd11925dd4322802b02c20a1c03481c9082e3d440d241c98c8a06e68b581a480d3058410f8393050e016ca1083cd11925dd432280290056013403f874d0eb20724170842709ae1bfc26981b90c021cdc2098069058e3d443388698839319141a682b722d6072434e8469084e10cc11d421f8726016ca1083cd11925dd401494f70d4a0a1c02d9421079a2324bba81c9040b206c17041c9805200ac1a6916b0a6d0586026805b2ede01341e6805b28422324bba807f05921914015948f034903ce16f87c080d306540c58415040a405a02dc04d237a0f3407983e5009a01a487c91d11c7e0e7c1cc88c904c60a34389805b1ece05848e280a9059e11141a1853909e210b425885a9195655ac17b418189ae553a034c3cd01e60f94026818104fa072410f90df11fe467c03483ef07da0af4169421f809a072491c818107260a3c143827d04c60f3407983e50ebe1f5c16782e50b360904010827107de0fb40658533089e189c87b840b2cea17e428c93a7043e58541da444f879a07242cd802101e60f943af81810726090413883ed07de032c08595b3009a14cc91c828f04fa0b3c14382e50fae0a3413185a90b7a16847aa83b516365c7c1d9844f09e21194551833b194e2a743da8a46889f598436a83cd0b36008402683ed07de14cc3af85150c4a102cb3143b5a1160bde54c8ef7154909c620b82b7076d07261e680f302c203cc0c0827d119201340e48f1b079a1d7c15e8417083a0ae4146813702160a1c3eb83e51ea20c9c06a8271095a12ac250891122e619ec7a6821f12be32a42dc83a884e30f34079875f0302072415e8417064e0a1c147804d1e360a3409b810700521f5c13882cf1eaa042439b94a109b214e427842cf922203ca138c0f3009a3c6c48880191551072607983cd0ebe072420b89010839087e17b8b1a839303cc46483cd009a0d340e4821f069a1d7c4a584190c2630746e2421f8ebe1d9411085330c3d07260c0828d01e60a3c0e4804d0b7a013478d8737026e24447aa81088393060414680f3026e07242059129040603cc026875f2529072602688c9051e3c6c15b834d06760a1c13183cd07ca1d7c20c82210c1e1864065956f08da12d433d84390da200645418a99148e456c42685c71635060607983cd009a3d1484387130e2e0584b8f8079059201347a2871701e60f3484388c90e260584b8f8079045e1d7c0c081c908165c120e4c34d11921d7c20c82210a6612ea0c0c3cd210e03cc0268f450e2e1c4c0b0971f00f208bc0c0840b2252080c079804d0ebe237c251862483030f3484380f3119201347a287170e260584b8f8079069a08bc1f2875f0832186411080cb030211b44794181896a01320b0c75f21be23fc1169711225207ec10193e903a9016e2de805a81e701348de80f302c20f341cc8713238a1ecc0798161079a087c1cc4161879a03cc1cc837f030238fc464828d1ece1c4c38c804d00b6119c0e48327076a09c4894816108ca1382138c7130e32080c99641c9809a0f340c0827d050e0a3c14680f31c7e0e644648f6706fe016c138871308ce1c5c38c81c9018a03240b085b109c107260e482b508ba0d7c15e82cf089e02c222ec467082a119410c82290c6a52a2227c467088a52a426f84b4850b0b7c0d241c988ce19f40e48f5b25a109c638991c50b52119c38b871904c60a147a88327076a483481f844f064e2e5c11c91af0e9a4cb413843b5a01e0cd4a6885a6850b47142d4846704c60ed414283ab25a2113e5489357081d0a161da846703920a121dac34d0ac50a1616f87c10e9a49e420c835f1e763f2481485a6839319f40abcefb034903ce02691bd01e60c04142804d030209f414680f302ae04ac0e483ed06660fbc39a828f07260ed42278649004a119c43e8f050961113e0c080f304fa0a341c9844e876b06040e4804d04fa0a34079815702560fb419982871ea20e4c1da8447a3762452142c04d030209f414680f302ae04ac0e483ed06660a1c7a883ef0e6a0e4c1478447077a0ae422783b50c920094142444f92762452223cf51009a16242c6943d076a4b4c32486d521720094a3f8f531e0a) (q (ReplayFast.packedGroup 6 0x2b41da800728de13620abc4e102ea09cc89080ad076a05fc32084e102ea447c848827d02ae0ae433d86d30509055e27081750c82447c84881570c8206e4163417580b60fcc05683b509c205d4adc84d1000e113a0bac37d015a0ed4270805b02ea5d2c8d6839304b60bdc0f2425b817a02ec00386db04b50bde05d80af240e57748a783670581079605e87170e2646c49a7417584e602b41da817f02ea0e7c8e88719015a0ed413995d9241a0cdc15c83972cea4a5c2f283aa82eb09cc05683b502ea05fe23480ce82eb5764906833702ea4a5c10984e1226a0df41c9817f088a04fa0bfc05b226a0b24209832c82eb576490683370726138400b802506fe09cc0b2837d0e2e1c4c38c805b07e602b41da86d11b060bdc0bf807d0196576c2148ea103ca05d4b0a89e083cb5854a37417f80b609cc38c87130e2e0df41bf8017241a13841c980ad076a576419b80250da2360c17b816507e60b2419d8429096e05fc25c842712f2151cb03906f0596281c4d28e7503ca2712214c4e108ba02b21dac757238d0bde900816529ca273c2eb83b502fe0bdc09f80ef1df6149424243b587e625e475843ab80b6001ca37837f02ca0fcc26e89e0872f005c012806884e702b4270913d00b609cc88f909122420e6413e828d025627241cb974b04aa502c04580af017607541b383ab08de0ed49f943ab8e62110c8d88e72872f0094239842e84e71cc405684e10e3210a41cb84e1015a1cc41be913d00b60eacba58273015e11bc09f95df076b453c903800704b50eae27080ad0e621c641bf942b08e60ed4a2383370756117600b802500d21a9426685051c1d10a69a090a70be65d2c21692a12ea90e5e09785c1289909ce1be87192e96004404591930f863ec2056c4e100b602b41cb425b8122023c1f9894f28de18f2056c27304b602b475a825b088a016c056827304b63b2400386ab0a76139212dc273015a3b24214911f04b65684b4f442980b613841398429015a3b24003946f00560fcc172845d084e18f465e445d80b6001c1f987d508525394a37845d196110a643a8f6908520b82272d467192511762208ea884e702b47648273085602b4753442ba70232fa209c287126909ce05684e10c8210ac222846904e64a3c209442b815a50ac270805b1d92001c1f9842b28de311c21ac5d11d6110ae320928f238e07e4212874d114613ba214c713224109e63a589790b5e1672139c6410fce19da109c7190425000e139800304f1104e21384350cf65b449688677212244842ea82b9056e104a056c05b09c202b40fc83692e96109422e84290d563dbc37684ee8853016c00384250daa11a4b5184ef0e9a471c6624397ae960da6af7918483f30244216974a815b1ad402d84e1072e02b435591191ede1bb42798e0f09de022c051809d2e9610ac22284e524d65394003946f08524484097938d06d21c4c0fc8cb1196e2fbc5848cbd0c56245a0fcc08b0d9a1b3c33e8ff501960ae40fc81d28853010c2ed8926815b0e5c270805b015a549c2cf86d5238e1cac3a685a1183e10a4ba5845309ce578a214c4e1072e02b42cf86d50e56471c3a685a1085210ac9a7851d0bca32522d0c6d5287613bcba585110c824d3a2cfd52700b63d0422e8c1f09ca5d2c22995e32396139a272c02b005210ac2228479050e025c6ab83f088bb1a94a1d90b5086f5d2c0d2c6450163565c0d240ad80b60fcc1cb84e10ec23d047b780070daa44d40f4946f086e13b40569121025e1c64389871706fe02c42f2851d269d02b6270839700b6461411f974b03aa00a421484451f0602b42cf443789c21174890812f0e321c5c8d684372e951176270805b230a5d2c32094a90baa11721cbc39722321384048974b00b6133400384cb19250e5e270805b01225d2c26684cb00521b5489a81e909ca168439583968b43016c3b08f6e89cb3e0c272957b292e02c22cfc5e50bd61474b9e459d8b161e843a585510c56194c2b7458f97e230c41ee8baa8ac739c425a4555816a02dc36e43158daa05bc349868d01760c5229bc645059d0cb619683668a3f162ca37844126ae56fa247cc570b6a32c2102c53904091216b6c84851d86122475d4485891e121476844fd9a5a3abc2458eaa89cf173c3a444e180b6582402d84d987e639e2269c6c700c911ae235881b236204c4bba827d0fa11346235881b0c7e04c413e8478898b16d4a3744bb95020d0c8d4977488d70a348be43978c823d1cbbd432985920ca41624131873e0e5c09887190e261c5c23544a18052009425044ab9df619ea250c4d7243a553a246c28d04fa206c35284790c8a464481544798d4a41ec3ca869688d7206c41741e58ff607921f2c6d507c905de0bb8e7488cb14e435284f688bb274c73a41759bd205d46d9444fa8de39e2219d46f07cb598473d43cda26218921dac7130d110cce05a82b485ef04fc02180ed016a043a170c5d30bb61cb47b440699ece565c03442d588f2482442c80c92da90b4ea01863f26fe1b1c71a42cf8d424b5434b40b3818a02cc1b3427188fa51ec27e4205888a12c2034c717034a3d9a02dc05b00d25dac02641618b5a24a2034c05b02c2493491c8069152107261a191a9005901a610281c900b60f340b0908704c601a491c924d2a1e508400c908b081e087c2cf423b83163a82102c05b02c2) (ReplayFast.packedGroup 6 0x3d600d9177037216a41bd805b02421cd48718e9502b203d4ae482a92486425401641218372058400d81b9249a048454085a9036e52ec8bb924d1ac60cc40548539088a5bc4258433184fa45dcbba802d072a05448ed41b780b6006c0dc80b1249a0484540917706f643b484381b7025200b4a5d87511ac602a44d14121803606e421781610242006c217924d03720cc41a18f02866316a4094815123b652ea090c01b016245dc926805b06f643b409481b7024202bc05d95c926820d9c8db8faf059106de15482c1030302cca498ffb10520982090c343005903d61bd8129089e0e6a058c01b027e048402d801b037202c4b0a837b01ea09f414684470c8a1c542d48a812d3a06dc352825b06ba5a6a090c0f5051a006c0dc80b12c2a1cd40c0912d025604820c0c181003503d602d801b037202c4b0a85a906f643b484390912c561d44334833115020d7409b8053008a0e5c07a82ad05890d7601080130216057474f914b29c643f2198c01b06f642440c0c35d016302c423283950302006c926846b150102c6232827d003645dc0dc85a91ed61d44198825b237602c47814465803645dc02d90ed210e04a43a8825b08ca03cc15482c5058201ec1094465855a52441604181803645dc0dc85a908ca09f40c08395025211a4046808f012202ec05e91bb0d1e41bc11c4469a2ee4934250919a830309f48bb924d1ed61d44198825b237609f490e81811e050cc60a8844f03421c3c15c80f3076e0ce4198869888cb006c02d924d22ee0dec876908702521d4412d91bb08ba1c44267954e88bb489c154876f04c1113e0a8850305720682221c3bd02ef3ebc15f40f582ee03d20dcc01b06f6016c0dc924d07aa4244221873305624c0c1dc81ff2cce5724420444380360dec0dc909104c6113c09f8443193104fe1bd909104fa44b4099812b08261a948d8813f08b9113e00d81b906f64244227846508d23de4664446990e2215c6648cd117f62c4cb0c8cce88cb06e400d837b212209f489681330256493409087110e1e4d0422e412186f6016c09080b92b92450c0b183ba889f098c232844f0e763bdc438884522463352232c27d04c644b4099812b06f6119438e908b22860482232c73b10e2211432886292376117605896fa8887110c227c7030389110e39d8ef710e221148918c9a8373006c1bd805b03721ccc158930300320ee40ff863f2b92413c8698437978245221aec37b2c92133c1cd827d08f21c5438790e921ba42dc1ae94be83732a1c0dc871f153d06e654f81b900361cec54c8871108a448c13190870ea21cec54c8871108a491c21c8aa710ee1ddc21b8aa48373006c0dc873b153221c4422837b2c92133c1cd826304fa19443148478886f45ec7c3921e88671474b2241b9803645dc1bd805b03721ccc15885ed2606006428181ff2b92413c5e0972083732a1c02d81b90e8210cc5538a630e8221dc3bb8a1527063e6455244338686016c352846b099e1d3c5538a63142a21ec40888770eee3a3c77782070a42407444241b983722a22217c05b21c63a5415694b7257e446a0dcc01b0e8221dc3bb887122ee06e454784bb08562a343a886e50a42071a214c71526810d76aa9835c83732a245458eb9087206e2209c3d500b60da421b43abaaa20eac77643e58d8e18fc9b943b5899e47dc65043ab8596069c84d439fa406397a1ccd1fb099e59121cbc053009611921c9c25709850dfe05384452d950df6aed80ca866718fc8a48efb0cf10c7e42c90410d2d0c564328ce285ef14fc27b95fd04ed0b568b6955f0ded08568348214850f216416a802b0a6d0a1622087a128de25e42c5924726ae16ec991427980920202139c0491e124c1c040401b80360f5427042719df60b0212dc647027d084ea488366840b1bfc01641f9816200b20f5cf390e9e1d4426d86270c4a065c0f785f30bad03d607a82c883cb18fcb4b91690d3906e66b68e371e9504be16a812f0c8a09c20bfc50b09e905de40f8f2f09ed03d6995836701ea13da0abc6490b0904fe0b78315011e08e2097c85905aa10c42389644815b472490e85e6803702b4a62801a80d3119c2de82048037055c056805b07e601a400386d500363c6c219401b89c202b400d974b235a0464011801101163ec48c9918d015e01a402d800707e6055c09f812f2a4e44f40bf9055115a18640bb412fa8de0fcc1f2401b80b601a400380ad00363c6ca3783f302ae0f9200dc157015a13840dc913d0eae006c2ae875303ca04bc1cc871309961d1c2f29277042504be2708157015a06e489e952700b60fcc08c812f02fe39e20f2c1f9225e17920bfc17f0af6079200dc1b9015a138400d812f0b9a513200dc0ad03721d5c18f80ad037244f4a93805b02ae138408c801b2122098c0bf84d8803702b40dc8757003507962c587a10e965ba45bc400583d636cc6eb8101000906e60ab80690daa016c00383f3086501a605680690d4a4ad20bfc58b16f2110413c406989c202b403491b12e9501a6056817509c201a4848805b051e098c1f9815729ca39e4262851e80d302b427080692b7211aa034c4e102ae1c5c8dd974b002e01a427080ad02ae1c5c8dd974b06fa005c0ba817e80d30a1c034417f86524c64199813e82eb111435284cd2ced055e02d80ad076a13840ab974b2362096a0abc05b02ae)))) (q (q (ReplayFast.packedGroup 6 0x4dc1ae81050776413c1fb82030152506c097849f13d506de334962b036d07ae0018a84839f1d3472c943b0409050e15c8143010106e695f904703a905ee19c817a815f02bc04041938e5e1d5c3a2410b80360dec02d872f25da139c3a782410b363dac1de83bb02160a720c0c5e7040210fa0b0c5570e9e20cc0bd95b721f9056e15482ad037102ce00d837b01620ef41ca8240804b0b1c0598ffb077d006615482ad01e5000e00193250035000e012800311ba0062001c02502b654343a88f0b004a0a3c525816102b654343a7875106f64244876805b00a611240018129032606043778579262202a404781ce830311240c041938252056474a8fab055206e20c0d4bb023210e4543908b0e721cec4388831152606042a7856e8303014c9a08f4d005a138c0f582a903020afa001c025051e056c876805314960584a86874f0ea20dec848805b026e042c0828003124209cc98894bf16c205ec64a4003804a0a3c0ad90ed00a60dec8488137020a292c02d8003297e413c84b932880071ce4012828f02b643b4029837b212204dc08581612c560b94a778449149654343a787510c960e1c38d94691f02175c4e78a871e9a179c54984db09c607ac2fb862729fa354c50588ab03260c5401c87930005073e39c89230ba2387c7288d7b05de22c20b0c8dd0049056e012828f00b6480400340699af23612012c069004a006400d8733056254520a1d04f07710096034801b02b6087c0a186ab2e02468c29f86ab06f6016c22a802504c20b44334962b02c2073a0a1c01b043e1cd403486ab06f6016c117924d225a0f540959091026646140a1827d22ba08c41708915212a060c0ab929f02be3cbc5b0922c84631aac29d844523fa13ba117c21f00d21aac0ad801b045e009417082310e6a0dec02d827721da08ec130828d23fa21f472042778cd258ac168816106ba4b14025813684c31cd41bd823b02af47f4b1140258d560dec29d93b902ae009413041578a76005422680792b32055c25a426184ee1cd41bd80a909ee111411d962b22ba04dc0b081051c1508ee87692a71e0508c60088024845f006c1bd815b043e3a5415481611501087e03486ab00361ce410f85a9045e47c4b0a8227046245dc3fc80a905ed08be2d4805b13a6311c92691770a7601fc86b951d2cfa111411e902104a9087e03486ab02b6087c3ad8f6f2621087e4ef80690d56056c00d924d22ee087c3fc822f05ee0d8c1cf422f8152039c1cf421f803649348bb815b06f6422c39d840f10e22a345408a8904c6215c31690ed0252072415480b10e221c3c7a693f904c107fe88992d3214d055e233815683731cd41bd805b22ee438c0ac95c9296e24548ae802d0862169a0dbc6492509056e0dc81b700d2006c39c822f006f087c15b962908263bec156828d06f609f422386450e2a1a8402d815b072a04dc01b828703fd056e10f82b72c52104c156828d06f609f422387150d423dac0ad9539050e0b8488080252dd6080492f40f581ea07e2117c1b9036e006c39c8069019e056c1ca94c505d9056e29d828d04fa1a841bd912d1ed654e486c802506c60adc0fc906902b616041db8ffd022d087e146827d06f6016c39a8447077a0ee4322815d2b923c0a0ffcf6b06f6111c32286a100b600841ae928112361834ae740379ed61cd41bd859b04820d7487e94b707ee169c25180370df506e600d81b700d21ce4146827d00b606e40ff83950252206c0fc82cf2b9220a20ffd24d0d4200940fc81510a0652c41db870f209e07ec7a890690d3106e60dc828d04fa1a8402d82ad056e0ae4b1481ff072a04a440d81f9059e572410f823b297d07feb14924d1ed61d3ca9c8fbd004a1744b758155034106e61bd805b21c63a540ac81ff055a04a42ad96ee82ef1cd41bd9091210e43b402d962b016205dc16e81b92c561cd419880910d222454117804b27790b7615686a10d321a6c86c85430a7614fc7d9828705c2057c92f41b7836e006c1bd909105ba43b2198c74f0d4213cc6d4932b00963ef483041b98a763cbc0dc42ddac922a1a058c37b21220ef480480b0853b0ab40bd41b78036421c876837b212201a4350805b22ee04a40db802502de07e41548261053a14fc540429d8e9e1a8486c8fbf0dde09da012c025012202bca1d95c704ed07e60b781f883ff45dc1bd805b21c63a54ae482a902de24520dcc6f1059105de77d8f51291e05dc1db41b7824205bc22e87111e9a135c26a802d0552098416e817b076e3ebc0aa9015057d05ee95f94b70bcd048621495ec82375aa406540f5817257248dd8163297d01a60dc801b06f6016c034873305624c0c00c83b903fe18fc38d80f52a3e165434086d307ed03d602d801905621ccc31f92ef06f60ee498181ff249a3decae480b11e064f14a5d40b186f60ee402d90ed1ff6110a034c01b037203d4b0a80b106f60484896812b212209f40bd811b13ca16d4450974b00d2314a08dc01b037203d41bd81212122098c08d417b84c61cd439c85a92226450c62e92d30c9210c485389e902f6565414e84b1108a32fc2909290824302c400d81b901ea58541bd812104fa2a1c0b0c3430c92444a090c05b003606e407a96150e6a02c42d4837b21da421cb1586690e9e192438d9113150204842fd85931e565a54a5b90fc824328a4311815f2b4d) (ReplayFast.packedGroup 6 0xaac16344659ad6580c691445d832e0664895445596922e349728aee83930c2c0a487390ec23bfc0e4444f814e349c0368d6e88872be4ac28b4e8617000c1854211a81a0842114c0a70d4a49d41e88229295910be1e881d92ab2049ca3f44298d4a132428884ee882759548fd901687ef3e7420c43998d4a0e621eac4ab22910e9608394aa8737037c816430b8c960524185839b074a0f541e882250d66029c1a9927523ba098c165840f10e221148d08b650cfe04640eb81a707ed103e39e872317550fde42287fd23422d9433f90c324f90f561e8822527ce08a611482190d66029c1a9927523ba0b6406584c9216a383c296905f1d924c5a1d2c1490736029caac83a51bba0d4c8ee43a5874a0e6a1dec015125508360b58ea11bea39e46b7819703c208340178d26874b0d4c20a439f8d5643421cdc30b03910e5e10181fb2c1d0e5609693b686fb48cca56437b8e7201bcac283798b7226321b9c6a5099e49441b38bc12c890d9e26781af0bd10d76082939a8617052418580a70d6608b41e89765295a49d2185c1490c960c2c2d48135066314e4190c5b52e450c2e18583210e8221c4437870915a21c8c1b5870d06cd0c8618590af16ca1cec437856b164d0c2e0a482f78ebe1a9477e424b9e7e4ecca7941c985ee2d72059c27b01650526001814881bb0cecb14401b8e461cf443787f710e21ff46e483dd074e3bb400d94490eea092c0b680dd0fb21ef4b1d414986ba28ac52081c90e461cf443d881110de1fdc43887fd1f9a098c6e4836b05d2001c352868314c629441d5958d052a291c5388eed2aa20e9c0a4824b01fa1ec2182cf4b09e60bfe0528452809f468c29f875b0d4a133c7a08f4b09e6013c04f830505fe1bf484d8dad036641a2146c723066242ba0e4c003039228ac1468a3514560d7452097652bf23722146c7231b8e15b48b041c986ba28ac0e48a8d17761c8c1908dc683930f3c3598373150e46a4267924504c60d4c393830b1332029416c82db0392487414690dd019655f49ae84391d722a2a1b9c6b3106d0da61e7837886cf561458b435d94560ce6ac28a1486635614568432d899e597a190d76512c90c6e052844d1ad9056e110815a862b2cfcac28ae685ef561458542d185624f320c1c2330b82060c99a82d100ee04f2170c3612a110b76a0289d52b0a262a149c5cb05250a36009828c85a300a4b8c40bf802a02fa13bc6a304ed00261d28008859f1c546a4429d8ebe5bfa14bd1ad2e350a3e0019044851b02e4b9a427d8e9a22ea108d1c9042102fe01180be84ef0324b634273870244da004c321001109865558aad156e2acc1b9862b0b5a2262120d19f2b660df211dd3712a120ac49a282c501da0cb211ac70f0a06424a118ce092e1d08be0088ff52599015e0508056801f003c54f421f8aa253a2102c3d1044a10720ffc493005a1c6423985a683d705dc15f41cf845a3f649e341b782b2170475f418d857e3fe40cd418b846610520c1c2330b8205640cf4177882a06341db4161a6ae1cf44388b2723662dda0adc23520d1055e26792512c8a147406390a282871d2c5bc84590f4104fe18d886c826f524478941318ea607641138760825f16d42dc89d082531a84269410b8ac20b7a059c2db2c1902c690e90ca80b7404c7e3824a806f111478b402584a64262006c423001a492a00dc72306e61dea001c02500061cc402d801b06f60ac41dc95c9004a1cc415888410161000e0128003238e1cac791874f00360dec15893031ed604140c594768007009402d801b06f61ccc15883b9006e000c8bb85030162572413e921d0221000e012801b0e660dec158800328ee00847278aa8806f006c01b924d03d500de012801b0e660dec158800328ee00847278a84804b00dc00d9549006e042c3968f69016644f400d93250826016ca9383d5210e44b41b4974b249a0dec00b80290ae2170c0a19625004a0adc8fe90950daa0a5c36a842b23b102ce085801b02ae02cc74a812902b502ce098801b06f6055c01b810b0e5a02cc15693251ed2549c02d828d026e156c09792a6826300dc0ab801b06f6042c39680b3055a016c89e908702c22a02085c0370216006c99292fd0326104c36a842b1d4d042e01b952700364c941bd872f02ae042c8bb84e702524bb43a481972c4a54740e7410b8262006c0ab813f006e1cbc1bd95270306042c0db4157806e055c00d4131806e04fc098810b150104c609f801b264a00dc39792fd0d4a05dc0c19177026204a41ca8919003202c20c1c5d32a9105de01b81578e5e57447b5413f8036064c01b4131891a04c2099d6eb0df504ae7ab84f281eb5bac380403780b608141ea80f500360dec926912d2a1a421c39a8133025609f401b86ab28c60da4b7d915d0462176c48a8c5d23fa42540ab8183253e13d4298815f1f1d00de0018cc500b6000c01b820507aa006c8438263264a543413e837b01ea07fc10f4037840a0f5400d950d249a4c9407a8037027d03d610283d50006016c00d9325249a44b4a869087026604ac131827d01ea05dc355946306d25d2c649921d099617ac2f2941d03865264279417799be31140bb944f19b2448c42687e51dd22c6a0bbcbf9198e2c440bb8ccc843f308c6538c9d17c62bf46518177867e1ed201bc03702ed08160018aa8825f58ac33487350d4a)) (q (ReplayFast.packedGroup 6 0x2ca0cec4f302fb133c22141618006071416283291dd6191c82c410b861600ec00385c500fe02ce240816b0dc2349c74e80db00ea1e24404852909fe13ec27c8ea71d223a5c363954080770524085803b03920c2c003864b01660cc409bd1b10006493c70784c902a6086c09b4153814e0f5c89583a503a902ce0e4830b000e46c40a4810b07ae00ec3258227072a44ac093816f066202ca085c10b00060724325803b05ba0c2c00391070b72278a085c1c90076192c198810a81a30344832410b8076192c19081490616001c0e4803b0b52089c313874f231a439c1ca83a900061a94325807f0216054c0e293df09c605820a9c03b0b52072418580070292089c313874f072a05d48c690e7075201fc085802d02de4f7c0a9816182fa07520a9c6a508be138c16182ab0865042e0939457033900ee0a981490216029c1eb800303920c2c00386a5236200ec77f8161043618748f0813682c3029c1eb912b03aa52b46f881072a8a520c7098d23289636ea01dc1530292042c05383d705d2072418580070d4a192c0b58227072a44ac0ea810702de02cc29085390a5e1504b918f0d0e820dcc43b8f831042076c6b58df1209a01b401d849a81670f5c352924f0166025a0a9c1490216029c1eb800303920c2c00386a50c9646c40a9912b03aa041c0b094ab0a0a493a0b0c0a707ae1a942e585050425054e10d86191c1e132409bcd8327aa0b648ee410b86161ce40a981610292001c085864b2e4604dc13042138d4a13cc27b892503b104de31f86a50c9606941f98e7512f20c742208e8308a6590c98b80a30092523409b96ec82c30c2c0038739029207240a9810b0c965c8c130863f0d4a41b400185d7220e0a34235873f10f620440b08207043618641158bc10426377c8a484c91d02395418e958513fd058618580030c96042cb918739000e07240a982610bae0a34883846b0e620584199833b1b79098632583f3050a39e2085c30b0006072400386a50c9614e408584cf1e9613cc22681c504c218fc74d845f04e10986325830b000e1a94001810b099e072429c8f4b089a071427984390e8221c4422864f0c523a6c22f9506838b0a64128904a82173a841858007021618fc0e491b10d4a0524130821b04562f041098ddf09920712130c1c90b7a042c18580070c7e000c29c86a504c21d3c31293d904260582130c10b0616001c0a481530c96098400186a5089a12b4147829b03b10a3e31f800308be119c16442618616000c00381c9021618fc3528d9908be05820e2c63f1782032c1ea82af094e0b1a0b0c30b07e637d473c8e5b063a0ffcac28b3282173a8418581c90a72120400386a50292042c30d860f1e82395c0e58d99095a3a746938ea522ce567a085c1c90b7a14e418580070d4a1ce40b08737038a1d3c31284330992182406287c10216555a0e2c739039216f439b81610616001c0a4815300061a9432581c51b3207642269528838b1cdc00186a50146117c0e2914906ea0cdc16081e78532158414741c5a73e3bac001837d0581058631481c90b7a000c3a081c510e22114327887b102215b43fe830b199605846e48b2f04c2236c60893d282a7072418580070292192c0a981e7099e46c40d2822f0a5e150423b863f1bbe0dcc2fb8bc088ef0724325830b000e05241178521220e5c8c3a08877104211dc1f984ab1d6111de117852f2362133c352860b21ba0d9c38a96c51ead08be26786a507e9079e185800709421d0443b8777000611ac0f385210dca1ad41178731066508be0f3830b000e000c0a984a108d61d0443b87770a421b9435a8ec90c7e414c1ea41e7845e000c32581532e460c2c0a4800703921284235828d0c7e1a9411386270c421d3c1ca84770bf6079c764845309ee117c220884a83cf1a9483686b5178253b404e807b03cd11de0a481c9044e08bc313874f072a128418580070d4a1884abe8153034a11dc18580070c965c8c0d28453090908be1858149000e0724250864b02a65c8c001846b0e8221dc3bb88210c7e089c35285c1045e14842a086e504261ad46ef914909be123403584410935123677d81490c96000ca6182bf025a094414c422f8392170432581532e460c2c0a480070942089c352848d0e9e18940d2957d0c1203140fe849f045e114a246c1c90b820c2c00386a50c965c8c24f8149091a0722250cea10616192c0a997230e8221dc41081c90b82128429083f31cf212ae3a587a108823b9a250c1c90b82192c0a997230e8221c4422830b000e1a9424f8439248e4fd40d283f30f42114c03b84fc891b089c1ca848c893f13bc7999600891b0c2c003864b08e30694229415383920524113830b000e14e480e95030e9e46c41ca815307531a9426785f50bee13cc04e80cb2d8a1c540b781b121d1054e0e48149044e14e4a81807f0b960c2c003817500061a940a9863f29b655f47ae8d630c12084c101820108d60ea469f878688d72becac28b5082a707240a48227203a1d0443888450e9e0c2c00385392a0601fc2e5817508d617ec0a98f8303aa0c2c00386a50392052429c9503044e40743a783952362172c0ba807f0e8221c4422846b02a605bc21984e321ad054e093815288d71a9484284b30872193c31484330992138ca098608886710cc34b41c980060722234c4cd0059119e31f845f2466) (q (ReplayFast.packedGroup 6 0xc5c91c82b101f604e495d820d21be0a3c79483ad0766073c9cc82f71eaa1c6a07dc0fb057611b2238d6151b3503ee156835d07de14cc80783fd074211b42058d9f1a4e36fc74e8d811bea03ec06d814a88db23fc126435da1be0932086c0c302720edc086818706b90fa61d08e791c86367c1f48dda8893147480f4317889248e418b446b804e004c14c4467a472311c2ec8ea086ef11bc0ac965a861f434c7fd830e846308c4a0e837688bf136ca4d4331879e544c20a8fa707da0cc21ffc28b2c621ac41a9845f23820b0415f820907fd117e96582a9055a0b9c31c96c323ce542a0a9c0a70d66054ca56924f133205fa160c7350581116e1138fe088ab1454312444da3f2032a11dc29104750ffe03b83fe81d31d7c47f828f069a03a480b4443a53a110a224d2390bad110e29c968b0d5e112c99c44358d465c42212c0192e0603ca1e4d6e70791103e3549321299e0ffe935802c87cb1aa49909201286251ac864907885230a441f243c98d524c841b0875d2a7e443c28883c90dbe480ca3982ad16c205dc9f943e58562511c7968e8d2e110f563549321299e49acb8a43c98c7237921dac6b506fa10aa1bac4cb06e90ea631b926b298d0e0e0d2802d2e1211446f343198e6618dc9a282b1296a146c1c1834d202e1b6c18c8395a42641e21c1c2b10c6e1ccc9a292ef296a146ca849709084a41e432c923124f10df631c925080c706ec03181d286f711242288f2c86eb1574a3394990bc90d8e35683d7044e029c29f8395103a0eba1a7c6a120d21bda198c09f01950c866a58d7905e2362a18cc3ef02be0eda16ec72f05623c8c1db94191052570433c858d03d2058a0cec6a106c206743af956720d23fb2169d36b168901c68ee80a707e242d412881d7051201c2160c3831bb10a6e1e883b724f2105412b81bf061d099e3a687510839096e1c08266841b1d7c1064215821a10fa106c8ff224a0a3c1a68215202d0006352825b041a0002051c44d014635b214bc1a507a21a942678015014611e46b684f30e2a0e7c0be8f1921b90a3e1e883ef2dc10a361c082a904a64604b28425b8d4a0e64106d0e90362096a0c0c2b1041a04340c0872f0e2a1c64a8f420d856205ee98183b70b0205ecb5741838466000c2e09219224a060a0a6c2b12df21ccc0ac85c1285205320e2c07f00061ccc15881c52be60b44b7c836106be0d3480b820d08da4dec9d3952b0ac50a1e1e88225072907fe0fc802d03fe11cc46a4285879e0ac411283951b5d09c6576826b168d09b69a1867d005648cc7998d3709e9083631f820c84cf09eca5e4001a1ba494474d90e9272e07f40004261858a06441db424b8d4a437426784328447022c04683d103ad0856ad985f50aae3e5429985d6829b3bd40a642138e722d0c8118b5680a3014414c420d8e660ac45e0867884130e04b0d41e78de613ca0efc2db0421073629e84528393023c045830e838b1ccc1588503278a485c168419d8442544a0cac0a5089a5b2a0bad47904ae0ee20a6cf7d0b4611d40654129818a031c36f412187da032a04ad3412b66032a01dc6b304f643248089216805f009c1c082a928ed006e0a4801b014e0f5c174803b0dc20c2c00387390c96000c1ab92af04120fc48ee826305960b641f981210a7e14ec2988543081e21c404a80811a4e396c6b78e79063200ba04ac7fd1fea0a5c0ea8119034e19fc5a18b2b041a52541e4402f805e0252090c01b00760524185800706ae477470786950df5006e01d801b0a7614fca11830b000e00ec00d853b05a6192cb91853f0e72103c43b88210a8614840a481290242133c0a686cb1faa0fcc2558434829b133c09086a524a25b5434d8715069e3bac2f581b102de028c9b48d6c8253000c01d801b0a7e110a059c4cd2b25017610d822b0299006e325873902920c2c003803b0166006c02e875b2d7a0984b91405da3461d6c00186e10d4a192c240806502ea04a493990310d961b2474e83632c26360c06590cd0b7a37d42fb81fd04060804842873701be079c6ed8e791b7e3a442958e15010a04043d0831d0e960174416845b04ce09b43b4401b816600ec0a4822723e216a41858003000e0a3439d887127d61a0c32581a5045e2d4c3848ad5062a006c568416182de4942059c0b300060dec0b0830b0e72000c059803b000e1a940a494cb1d4217540ca81cd0339065618580070d4a05248c283b508850586059800306f61ce40598161049105f62299643276d05861858739000602cc01d86e1000e1a940a4864b24e63a846fa8e9d0baa037c2b883e5032a05f40b04195890212b42538e871d2213ec4158d5e82171fb43fe824a81670c2c00380b3000600ec3528149081e532c43887ed08aa110c09083b481673a840a4830b000e00ec0858217044602cc0a6c6a50e9e0734279809109920852059c30b000e00ec0a480b3032a088c10b80030d4a46b40a6801301464eac27984cf1f0505361858007007641a4764864b08a60712059c1990165042e7508739021617442b8816b0392065c0c88df51d3a367c6df80df03be05343d187bb2c75072618580070076042c352864b03921d3cb5e828707e65c8c2c784fc83930c2c00381490c960e542388003038b0c2c0038f4b0885042e0b5803b0dc2120403f810b1a863b7406d80750f12202429540b38b8a) (ReplayFast.packedGroup 6 0x5ac1fe803300ea1e143de80ab029900ce06b80db1bdd002611280910a2a405c100800900d6068c1e881fd040610640e9812721be0d8415384df06a6138cb0e874d251605ac1fe818300e63bec01984812b161bd2019c3fd06c20d4c0b582250122145480b820321be0f4494584190e9a07f4b0e82a709c6137c004820100d6068c0e98127030601cc1a68033252e1b7415581f88067024428a901703fa080c1fe836106a605ac11290df07a24a2c20c874d2c3a0a9c27184df0012080403581a303a6049c0c18073059e08e404c803305523dfc2c3873680670adc048834d06c200b415a842d006612d42318e168133000c15882ab070a1564a72407380d608040fe820303b6000c162829908ce090c2bf86010ba25c3426784810cc607a403980db00ea1dfc3c28fa90f7a05747c98de080e736e4039815d1bc637540b1809882bb1b8c15140738f9a3ea43de877f013201cc01a8dfa801308941e880910a2a405c0fe82030832074c86f82a706a6138c001928b0e9a08040ae816d001201fc15e81970cc205da0c5cb87091e2ba45a1826b0dd505de0bb8ac7037a123c574826b168505de3758b871c2500261fe82250122145480b81db040607f410083d108320a9c26f816d02d605dc0c58ce9031e33bc67c8cf31f2600243dd418f82c63e4c68287a519fd062e6888d2b19d61e9467d4177844a024428a90170402068c1fe835303b6080c0fe90df07a21064945961d054e138c26f81d3024e05b43a6816b1a42062c0c1817719d1062e6858d0719ce33c41cd8cfc8307424c8a6417780060a64233857f0ba25c3433181771f26341467f8cef201634020bbc7bb02c61f2c679857519e905b615d8d2682c71ee43d681010355057611296f91a4a0adc0198d0882ab023405e8d02806708940b583fd006601040a681551a4e05ac81c81e11cf105560a683fd02d60894019804105520ac4a7f8d271c0236fa0a6c2251be900ce6f58d1b0066380481c8db503c20ec473640f38ba23a82074d26726c256c400180f301f650c41c195b1000603cc07d94310e6a48e4010801500560a340748583126103ce07986a32641046e80b811a81e70534ad8802124720f2418c88610d4618e4212801901e605440aa83ed04ee5244a8281eb284a10540bb81b5219210fc0c7414d8d4618e4ad883e52852082418c80f281d300b479693f680f7176c70e4021800601ec01080fb01d20a82011c00302d900868cf95b1004605348d18020829b0f3caf3402180420fb435280bd0122023c83796d48047022c008808f0046000c1a98299245e22c203dc02107da5d94119807b012205341b0815d0d4a5b520aec0bd0122023c84e414d817a024404782672b7a5b5203dc2332eca00841f783ed0ebe05340ae820504ce5b540b186270c4a170428e8609128e01ec196906f22d20b220b1d6d50a22032c03d854b0aaa0794164415d80420fbc80b814d04665d941f6875f0d4a058cb6a414d80420fbc119875f07da3d5c31386250b8214542ee40218ebe559c7f4814d0042343c119818b0ea20d841a6815d0376055480b81632daa3ecc22a41639b1a1474312415d80060234011808f0022022cad88299078648bc4684021800603ec0118021012202e40b194bf08f10536ab38735236205340ce822102ba0edc8db87c3055a144c065415d833a08843af91b1029a057420b84c9202d05760ce818323620534ab3841107d20ab40ae853927e505760ae8183033a08843af95671fd246c40a6841107d20ab41df8381091a187c2cc849f259e07e224fc2ad0306559c9f9448daace060c8d8814d033a10441f482ad0b7a4fca1f4c4c9205106763af8fe9236206740a69567083210543a8834d0376057c7d980cb0a2a0a720ddc3b7297e59c400c418382b208cc2e08d25034505360dd814d030506ee85387350ebe3fa486f800307fa04e40dd87190e2e0e04ab6923b24f2523c1f441bb8006437c09c875f1fd2429c39a83fd21fa0ee40dd8efb07d10de61bc89e52b0a01ba0cccf2521aa066436b434b8e120d2a057c011015d11f65a38feb17a511de39e871f18c911d60c48cc488e707640ea81072a8911c624a941488db0c2c00341cf9a6612d20c7c18f188e073a233c25100060a620abc6a502ad110e225814e8817417413b9168880f09ac83b435d87a20c5e3af903a86231e4431c86af1d364944267815705b20434707430184d60db488542f787b649e2169c2d906210a3e23e847b016e3622126c0cb205207d48db421593a227f422c89dc841b07cc10a41cf9ec231520a5c2d313f611644ed410d8a221b7207dc04b01f6043424083010ebe052cb1882bd02db23fc150414b9c4a0e8416382c51a4e45ac72190131f521dfca2a8d6f11020c0a072d48501c9043691c810d08ce175c89281392bf211c2086d239021a175c4e79125027225a46cd410da472331207dc04b01f60ae4b18831681f7012c91c83172eee0bb43af88812472110c176406386a62fda025c317090248e4180875f01f6018c09c80c3021a5c2c10688ff051e59fc1f681cf202e14cc9cc804b1f2a009c4a3851905321d4c2768ea71c2a38947438d9d1d21018e180831724720ff41d082f707da0fbc299846d0816101c126820d00c6074c7c180f91b3e3a746fa8dbf01be05b40a542f786ba0c0207dc3010ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x6c430381d70e5a0422086ca93014e0f5c0d79655213e075ca0b8217281a52aa038ca93014e46a400183d70a5a01c406281af2caa427c0eb9417042e4aeca0692170276224400a82e680e314b478293d523ba0fc416b807108be11140d8921680e30fc4144921d02020f5c85a807109964b4c90b81b102121cb421f40a19526029c35991a900020f5c050810d2d725264a06811302fe0dd490b89988227029c359810107ae136c2f287110e3245641de9060821b04041eb924f1c1e488421384c7242e114c0be889107e226649c381f11c450286549810123520004b2a855723f61cb49ea91dd07e24604a138289016a15349279221012d015e395800100062a4c1eb91a900ae095c05087150c861904b298393016a032408680c50c0e11bc99e823f02a50436a0692170205028633c867d0a36430202bd1a9000204340018a9300ae503405095bb27290286549810d0002015ca0691a90e56028408982892a8d044e4488a9280af044c02b80a184f64c6a02bd1a90e560f5c02b8641022a06c40169217014224ac3a68744822b1c541eb909f0bd647740fb814c80af0f5c38d9227022a028414493870ee65874184805703ee5902089d1a90e56000c1eb871702260e140d881090f35044e38b872b002a09ec12c937b0cf211240f4913527aa181c161846f267a0202000c10d15261a9c93391a900021cac31f944302ee3a6c353800307ae0b6416d8113244e0a240bd4113870a044c90881091fea470a0bdc3d7002602841c283130e36371408a81d482ef000431f91a91526060c0bd835506e50006549800102ee05ec0c1c28904f608420bdc6a707ae0c4c80d80a103bd05de8d48a9306aa05dc38a84cf2dbe0dcc2888e0e82ef1794a3284d527a900063538a9307ae029c2678d6d1c1e10cc287871500020c6c94d864502f9043654981770d4e096c8d4810d0512084490e80010e5e0ac4791944302f61624703410d952605dc1eb91a90d4e029c4cc84cf05a635b46508e0f037212740c1810d24a25b7ca5f82012931060e31f92d682ef05dc54983d70d66029c0c1830f018a06e20c1ca930306095c15b91dc830709ec1448a9323524874053800307ae0edca0c9217012e132c85a85e5283a111478c949902b252b20bbc72f15260f5c05383f11122040c1a38257037250920b1c75520ea2a4c1eb8b0a82ab49acb848e4682971abc71d929d24c60a441d440ff8d5e1cbc8f2929d0c6e11441bd871b244e093c85440f98e561cc42eb400d82021ac40018791186e0a2ca6a8f3d246e003407c92ed000604e4afc83f32c12368a07cc101027255c414a93f524020ba432585d7139e3b4c70f8da500c2052c4448155144e57ec512803d1c8e021c123921f04ea03e42118ffe801b0a2cab8879129aa48dc14a93f50d623cf422884392b061c3c38b92010506040461b80030e8a058c2d496ab000e05d47218e151d22021c123800d18d229ec22c8a9a801b001c3a08877109e21c431481770e42215c41880610aa215bc402803d01fe0e24006866716c905de31488bf14f229dc11a86b70e3e56a20b6c4591d21058e14a94d51d4252ecb55415d8b5648fa044c061011200320aaca2712d257ec8ab8a24829b131c9ea41179c1e250c2f24101a4ce029c1eb86b105160a0c49540e382de092a06dc0db02323cfc3f587ed1fae2034489905681b7029c1eb912b03ae081ca7a40ab9e0a383a04cd1f3003625a203bd46f0036162a03ad06d178101ce38a8717022d01a638f937d25d100ce190806880130d841a68225001201d415d8099231e00cc28e912701b6416c80b873121be1c44a0e8600806700cc03a8361069a0894240807300ee3a7401980991d221224750407780060d4c03a82bb231e0af40c881011c8e01dc86f82612b1e2b1c70a4077869a00cc1b08225090201cc03b8099231e0d4c00480ab00060aec0718101081a031c1af834d1f0604541208fd5064e4bb42e8410187a2065c112834d0066120404c836100e6076408084ed2c0104061a68353001200cc2408077057a0264055800306c2089403982bb01c606c40c8810121be0984ac78b9a82030f442c840e3a31e0af411283d10f8e038c0cb81d281c71204112819f090a049c63b8255224a3c941e88e471d92075417184ed0b220edc0c59189037a1a2c5b940ab80660894240918f057a0aec1e883530006405c10181fd04024a2cb7c90df03a6049c0cb8e4702ed02660198481057a01dc1b0834d06be08940398009013101d61b0834d044a00cc240807300ea00cc1b0834d044a1204b0280738a1e02ac86f96b280670024112816b07a20d4c1af834d06c20ff401989430a1e02ac86f84191e2e1d34153807f050e340c04582010346128c0ed85c50c025074388921d04864dec086825f029a01cc68c8ce91a26347c67b8d2902021a140d440ab840605544a2407381ae40043e74033806601cc0558d1d00eb463c03a40ab80e602aa06dc0e306b502ae03f82bd00ee00241af834d1d22026628c80990406463c80b40998a3208941e890df08321d3484080b903fa074c0938e47204a13ba039c07300660d341b084230132349c15d82bd1c2a38944338ea68133449c3318461102e209c28084232cea1a0c2604075801208941e88519202e080c100841903461d346d384ee80e7002474b4033844a) (ReplayFast.packedGroup 6 0x2ac04d800b074200dc0258007152632ec5b28cbd0d561d547b740ab806e30c40258cbf01562fc40058001003e1ffc3f792e5196502ae04d8cc3006e30c401b8a9300020ba4025800b07420fcc3578bf126420b9465f83dd0d5e007c16687ff0ff61fbc19d8feb04c60bc4b1895711ab2053c27487550e01026e5f880010096002c03a833f0ff60b3465f4075806e30c2025c6a500020ba40258c95099e32cc31c8057a0ba4a9423c404b992a002c01b800117e230c41d587ff0fde4b940be400b9756026c6618c9523522a4c00082e900961a940d284cf0016015c158863f2e0e3a6c23c801504ba01d404e84f3039a35b203ad6a70da218fc39986a500ea0dcc10082030781015e64a80570095028626786a524a210ccb2285e90a225a0c7a0405780020ba40018bf116ba32e41b69665014232ca025c00105d2000c01b8c31197e2fc45ae833f059a012c21586d51972455c1a587b5198a32cc131872f2a4a5aec722404b80020ba464a8bf1197e0b3401b804b00ae3e4482790971c65012e001814b0095015e39791a900060ac407f92ed00ae3c8c16e88290e9a098499e826c814302ac900409b992a4bf4001804b000646a4355803700020ba4549814f24d64c84a6783d52c9a01c4221840f0a76592c139810d03625034b79870f098e401c3a791c3020a3e2c1dd839728e63fec37d404b80023314659958516b900de54983d1006e1d7483a40378162026c0508037192a46a439c8003019231e402581c501e50326050809b056202c464a91a915260f4400082e92caa155c8fd8413058204443a68eb70206032479b882908124eda088c3d12cfe048420b4103813602849b68a93192a46a42ab8003016200dc00082e90e723adc08183790491040e15882c10e660a1c0ac942903fd0326160800300a20afcaa29429023502c60508c952352026c54994c9253a0c62055c4cf0815028601b830b1966026c94e804d006e1ce45ae942d2e722eaa04dca93073e32548d48001006e02c40508003013602ac595958517cd02ae01b800101562d5cac28cb28157000438f873d10e2215c4598001195a4c2c5b2409b816202ac0018c9523522a4c00082e9006e1ce435284cf0016026c0b7839924a2092c00c84332c8a058c07d8c8f1dfa50942f4851123c2089403f85e103860632058c03701621c8c64a83b50002000c5ae80c90e7a3f3443b877702060bac3738cc28207330c65f91571971032664a91a91526002c0aa40b1816203240018b208193000401b80e900062d645ab8b2b10a22d92058cc95076a02c4074839c816332541da86af006e2dbc5d380c9016200045d282cd22ae2eda064cb6f00020ba438a870f0c7250dc36a8ba5059a3912058c4cf26ae0e6474d84330bd22e3416581a71eb102ae01b830b196502865498c9500020ba435a842b0016026c0b0403780062d7401b8cc515260f443ac903a806f00dc659409b81460a5a01bc03715260f4488e8cc480c70bcc8d287e0806f000413580370d4a2fbc9c28cbc806f2a4c454800104d600dc91c8cb50c5a468442687f528220e3c2b681230aca3e5c8eb89e71746460c3948c70806f1aac65f800104d6448c4218fd7006e2fb41b682cd0c2a0f1419d82f6806f00041359123109a1fd4421883f2c324b9491c8b6e8003000c0a98037192600045498b0b00c6323405386b3169e23b49224037a352026c549817700022c2c05386b300c60f443a980370e2a1c5c387810304a605d48ee8349054e423c08b81b12e3a044496940379526000458586b307a21d4c8d4809b0eba00dc06480b7018e131c0558e0f216a3c5c08940379526000458581772352026c01b84cb014202c439a8fc30512040a058d1a90d660f44058909f066206bc1ac40b1844a0864204908f041a0a6c21f40a18d660f4405385570bc6427c0eb8409030e46da01bd1a9013605dc5858001152600dc38887190abe02c4a8883f101420d62058cb0b152642d40008c5d05020944050835923b900de85a8e0f0d660f443a9875d23521794a0e860706b21cd488991dd07e246040b48055016a00dc086409b952605dc0008b0b014e1acc03183d1099e002c6b68e0f23520da408785110ea605ec74d964501360b6c02a80b1243a08c4142822881371acc1b484cf2d8a383c05383f101360a9c4a1837282f71c5c38786470d263174448410f814e35b400584cf0d664944b5f869b0e2a1c5c38782d921d2045c62e810e82ef00045498b0b00c6054c659830b1989058e0fc82512b11054e0a98001152622a458283d10eb241d4583816316061adc1ce4163a3ae00020a9c89d000104560eb82cb257900060008b0b02c6054c00d811482a700046628c3117e200045858a9302c632540bb88710fda05ec0a9817d80062d720bdcc95152611d42b4856718f2493479f8eb90aae056410941778e824ba42d48475285a32e463c855706ed058e54981011965054e1b68741236a4d3494c414d9e7e1fac7eb836d07ae22441f882cb06760f2c40781a7040e427a08acba9152630bc5f781150277000c5ad411587ba036a086d21d286a00b2050ca93021a42d2038d29d029d015ea2e93af030100060008b0a801706c42af90e8800332540b191a900ae00040018a9307ae040435980a7014201c4b5a924f1c1e131c08693d507e209ec90b800b0c92)) (q (ReplayFast.packedGroup 6 0x459405a80b701de11c2046c16b00861dc403d836107fa00e672d8d6f1c86034c3f4878d0072385203ec36102d64bf48eb8f690ee21cb436b807d2a86023405c81471b7d02e60b5807b15ee010c8e6408d80860a3c03d80b9011a473456240b980864734565408d808601ec8e6816d158501f68eb92fd0dae232479283610eba06042578701261e099c93c832701a901ee3c780e480f3023c04880bb017a575a037c09108d1012e2de80008093022c047808d078647344684045882a105c911844d01f500ce15d875d008a0124a9c86fb092a105c0fa833701d60ae401995110762012c4a380cb0a36169407d404baa12044a024c0450eba0ae4024804b045a08643b884171df601bc0458d5511a501be19a91e90265012e02480450eba105c025806f0a8a02ba037c0eb066a07d4b2b804a8093011415c80332a220f446b083370a2201bc0758049049901be024878b20be582c07d4049827222246cf40458eba0ae401983fd1ff210741e895391ac214441e782e11a4a3bec40f94730d06396c6b787d31c8500ce15d80450eba1aac0198f090e0100ce01982bb008a1d7420e86ab082e07d419a943b01e901160248033008a0aec00182b91e4a0abc155806f26ea01e4892817680f34dd479280b9082a099ca1d807901324ab4064811501ed01e603d807900fa04140638114820b032c8418203020902e69ba8f2501d6061404c95811e76060c0258f210172105c0c38079020b04140834187808615343bc418581d63c94111821901960454021808103ae004ca5791fb05d90456782841e80df01bc15d8049055e00cc000875f04420fec20b406f856601241578033008a0aec00182b91e4a1054133841d24c61d7c08a809900de0fea08ad2ad07f501beba48106809300cc15d82b91dd63ed40248045000601bc1858f251b3e0264892818480df3bac02282bb00060ae47928d9f022a385472d82eb1c85012698f8eeb0066011415d800305723c94b1e82b5082e02d43af977300920204b188f2500de0c2c0c2c9e51d4101be0c2811500dd061623a9450809301e44984033808a000c15c8f250ea20f440198185056a061c024866102ed061e05a82b9010258c40bb418587a21d4402280031e4a093c0bbc0991b3d00ce15c875124c60f3c77d80450576000c1e783d1103e3c9404c8033079e2c6c1858b1280df01bc6cd40458006314402282b902ee41c20c1c1f72b0102a605482951f69060605a80b70a920d94238417f87b6343c0004177a24a00020bac003169905a60018b66805f00bc14c41358b5200042da85ad189e14e409a844b02d25a2a09ac5530b5200040ba85ad0b6a313c29c8135000e32242b4856724e205dcb0a417da24a001a0bdc263074505de9268d8682eb16b453f416f84c60b420b4d29d2a8212c20b1d1a116c903061eb80c082c31a9c16940bf804e02fa0aec6d11be5052e48e814a82af0404a7c41558b9a44920a9cb8b0277318408d800118d629bc0398c69070e040409d8153268a573435a8263181e2bb423e90b32705054e0398c6908ee21c443b887b0ffa1ddc4088bd32456303c5768c65067e3bbc9c18e8f0d7e1af4200814b81be061209dc101086a31a448f8bd315da319c18c82cd22ae3192090d67b189d046e0c98000822f17bc0ae401d807e007497b41159302048c55d40f781963c1403e80f6822349d43b040f18b920002050c0a102ad039e9ee8000815717247924073800a0002038c30b0042000202ac6610cb218ecb84400ba90e196a002c0051d9e14fc02a93db0015015629f80050eb601540a7844300e2462c055963080ab01549b8853f02221aa43ad807301ce15f4a6780a880e70154002875b0a7e3b3c08886a926e213cc28a900680ab0014767853f23460444354875b00e613cc1d781ef084e272c28a865700aa5bf4b14900706a242ec0038aa880e714fc354875b06061c02002c75b0d5203c430c870100e6044417d800500060d8476f91bf060e0f6422183ae81e31aa43ad92f50c26468c5a540058a7e1aa4088875b25c2001481e864c800b173435481150cb23c7c30785c90eb61c04078900525c244f40398111222a0a7418392ed238e4f3c094900707f20b5411b85172c0a07045bc8004822b1d6c844407382221aa43ad9371022a44342e686190c1e1c0414e80732796401a039c11512421d6c354910d222a44f430c81170b9a4f3c97093710222072c0e080730226103a08bc193022b000c08a8233044e1d6c2be975c822b14fc3ad957f022a4dbc08b80f126e204440948443046d045e1b081158eb655c48878f090591044e05d80bd0dbd04463ad853f221e0d5c08886a9211e1d6c29f8f41000601741ec41118c72592c3ad8f411d9e2334001835706c21d0cb2683d881cf039ca53410793a6366a082c46f0e62169c0f187150925040e001899281ff15dc4ba40f389d60752064c04308e502c6083940a8157443c15e86a924824e8c21881ce81370f5c0538115112101d601580170531012e0fa9580806f1d548e3401f832e535a005c6a925c21d0c3aa851d238e401a000c09b0156007c03a80ab001600043578a930eaa3dbc5ae40018156026c0058001003f000c5ac400b80160e8401b804b000e04ea000c0030eaa1aac5f8800b000202c416687fb0676007c400885301562d5499793ac8163) (q (ReplayFast.packedGroup 6 0x1c245a0853f099e06941fa4047808e0e8432581530119011e039804718d202446358b8b067e1c8c39e94ed22aa21ec27f88111d1e4d241f1814a81232bb46358003008e2e2c04887230e7a2d1c6e4811910f6204497b831114cd0246131828b1f9a2ac2023cc6b0006044c43887ed00022e2c0488c0f0d4618e421a811524c6011c533411584c63fbc50e409181220cbc5a04113a88231aa048d1072975023e047809120f5041eaf488db027e0e9a082c30b15310026004820481f71c9410f40cd81d6033207bd7092b9903ae075873d0e4205d43a080eb2c2a52ec39e87210e3e321407b8c8102de491207bc74101d652ec39e871f0e424a7464240eb8e7a1c7c07580f7197103ae07580fb010903ae3a085a90e7250b4075818881f71d0410592f1025d03de39e871f0e825d5c105808481eb078427f80df07d6106c05040eb82b23bd48d540e7acd61704780957881a3101420082f903c20342072c0c30c2d00960128fa081b300943d340d5804a36aa069c0251f45032e012876a818700943b340bd804a1d8a05dc0250f3d02e60128796816f00943cc40a1804a1e7204dc0250ed902660128768811b000c5a34087810e000c7ef8270810f000c5a3816b025e048c7b840658d420192041c09b0efa4bda03dd0331dd100e603d8cab010601ec655803901e23152042c07b19561cbc01c80e718a901ee03d807d1932021401c8eb318a9021601c8c5500fa326464a88230e7a21c43f6839102465c5c4f1407d80fa561457f407d80fa32640808a8680fb01f49228263070e0c2c1e783532a122f9464f836d0e3e4ba47b9887102321ff4042809b1501021644b88ff2bf100e601c8cab010e01d6b37800080732a1c03a8ca9011a309439c8481029e00e203ac0850e8221dc3bb808d184a02646528075193e17c457f88f9150d01d603a80850e8221dc3bb808d184a028464c8791268a199457f40a1811a01f204cc075011a30942408933013200e415887330f2208ec1ca4099993e2a1c042874110f6204443b8777011a3094043816b125e026457f8101007300e464c4099804a026203ac00316a6023439c8b9f000e01d47e6883d1931026619f8eef1d1e5a242b980df0a460912046c087010a1d044388a8707a208940018b5317ca05fc085408780062d4c4f18123010e32ac04291b517c9021e4f1808718da000c5a981230aa202140008193173e0dac3948147276a54c43f987a9107620d40a04087a27a3252042c5a90b6a32ac041cf43192901f601c8c2480eb006c655403980ea1aac000853f150e24cc03e8cab0072239c62a85b713c6000c7ef8b530e0e2bfa03ec00300ea00043ad8a8716a6561457f95a306ae055a03ac00300ea32ac6548b53150e009492282632b0a2bfc497800110460fc439e833b10e221ec8aa877529da211442b88110a420c9427f83d3080a329406f81e1026e05ac7d0407587fa000c5a9807500021d5c2e4966f227a4bb44f18c6d173e2f941f985af07ba3ac203dc00316a501d662a844100ea09ac57f8a870d660f5c95a8c9480eb373c5f240518232026a024c75109da55ec1d281d8808b16d45a3402f8d4a13242148696804b000c022802f11ca1d0448785690049011643880030ffa011447240478ebe0282022d22b121d00be01788c680673f7c000402f92a600043ab8eff005e000c01940398b921d5c87885450c9900ceb3788e50066048c012890e8067020c0438895111a224c91588010fc64894863889f000a229a017c0010ebe00bc79285c90b9a013401980391dfe232c4468123004a233a01cc001005e00cc44e88ae80673c942e4804d11ca3c942e6875f0072221c1e892b50d4a40ec4528033113d00e6041808702464a34091802511720d74482402f918600bc00080392812253201cc00311c200e449f906310ba200c915890880730404017c8d7005e25340008083010e000c47080390fba0bd419d88fe807302147eb9591121100ce0418087218900be46b80010106021c21a893f00060084470903511f50096872922a80230d840088001004214fc46486a10eba1bf40ad84150c4a3e244a34011919205ac008804500661dc4012802f05c100ce4868f0903d900be02382b10e6601d414c802f1e5a190c98196270e350096008804506c21d740b580330df21bec93c80252e5212949e0403380220d84022875d02d61b3c012870101de00cc8de93f2806701140b5877100f60d841fe8033057212bc0218038808b004403e83610eba05ac16482c72be60aac15788c9004a43ec38086cd0ce219b48a78045260a1054835878b03e601240b8810910d501260f981f104420f441b0816b0bb6175406184a90ae2209488d929303da02646728d951b1e364c06c8d96808b05ac80791e921aa030c6c0402584ce21e493c401186c2023416386d716c200941d8816b00220aa4164877100fa1d74022953f0df21bec02882672bfe05c2022c08d0dae0d845b0875d0dbe1444b7140258ee20d849828415009254e46b0812920bd004636b8b610ee20d843ae818100224c14024804502523582008c0b70eba060436b8b610ee20d840fa801121f6044c14f4011858e0eb41d981f505522d8416486a900ea0a64a95802500220934ba296912ded02368de808c816f0d8486a84152a72358429a9472811b0d843ae816b011a) (ReplayFast.packedGroup 6 0x2560238053003603ac438884500ba1acc39c83d7014e0254895822500ce098c098853b249e10e49244067a25608941eb80a70d66019c098409580ba014c00d80eb10e21ff43f68051014e011c43d881110ee1ddc42b88450d661ce408c8127025a19fc131889101923bfc04a81110137029c1eb81d50d6614e4858837f09e6025c1a286952d7d025677f826311220b2c1f880a707ae1acc29d81e729ba025c25e96bf1fa6007613183f106ae0d4c601801d1795011e029801b01d621c43fe87ed00ba025402889b507ae0e1c9f38857108a048c38283d3007230140518047099e01d40864095812a006c07588710fda014c79f8a50812b4a2402940858a7202ca03ac2db2b11014e001801b01d621c4422805302c6098c42b8b6500ba18b48f58439177228aa019c03300b9014e0018053145501a610e921680cb004c35984cf243a02b4095809f0129014e02e8065005e05a401fcdcd000100be02e801b04b603ac43b877710e22114370805d1dfe029c1eb86b30e7201e43b0802f04c60fc401f816106761b9c37486b50a42043c76491e11b0607640ea8053016100be05383d70d66194432a8629087201d4927803f09ea00bc6c18f57051201bc0d681d480cb000c00d80eb10e2211402e86b30c960f3c1a981c90282029c1f8826302c6195421c8d6d02510176000806529a60172032c09b00d20174185806501d621c43f68845010a019456f409b80e20172034c003157a019602e830b01d621c442b884500021c240328069000600845b2816323d61ae435b8b6305623894597920f27ae1f242108827097d01a602e830b01d621c4384816880cb017418580eb10e21c240b4805d00060c2c07588770eee1b9c37280e110e21c240008857108a0ff40108b6502c6503caba405d800601a4032805d00360e84075958510e221dc43d8b67108a1f7c427877710223bbc9c193491d1e078406f832509fe561459788e3016e02e405080bb0f961e343e288090a4e026c362871f0c563ae489184831fb619aa04dd1eb059a4954863406980060c52032cae700062af400d80eb10f6204443b877700ba2c640328341080a037c374406580ba006c07588710ffa21ec4088adf06da05143f68f3f023e0e844228065248a09bc13488d916320274072809b0fb6026443b877710ae034c0a380d501961b9403484f9162a1a1c39982b1162e3edc1998e210d2a38aa065c05d01d621c43f68adf1e7e047c46c924504de09a4422806501361f6c0658fad16321ff435c8fb70356430a06ac6e701aa1ba20a3c8d906da051405e87b70806048c107414587c2100c0ee83c6813b0cf41ef40658c5e15b4327405d828a019456f814700ca017400187ed108a2af4042cf3f162e15b48f54065800600040a3870900ba2d94355853f2e66071a02ec001003614fc0d2805d0c9608bc042405d8a8a1a8402e85bd02923b3c04e80650bee00e204ed3d9013a43fa032d1a300c905268d185450eb6086c115834e80bb1a842a290f500ba47c20a3c87101d6006a0a2c3390283000c5154113a432044c064800104162a1a032d06900c9044e08980c9844e0002024c0110ea208b48cf81550092437c47f827d01920f9c1958f56827f467c0d782410a66177c7ca40f3844e1d7c1fb90df040607ecb8880f31f2904eeb858000826703ac02640778c9604e4099814900ed04ceafc8a2b1e7e1fd443d80eb155101de1f9896900ee3642083c1230e0a4a1a082c28b009b041401e804d00020d740034105a40200f2026c03d24022a94001803d2b9a00442da8a41153e18c45968a2a807b006c0268011000630e45af85b5000e1a0c2cb887110de21ec3f687fd0fee20445b892c9007a2ecc391810717f501360268105061604865d98f7513e90126b88822d00910416082830b2a5e2ecc668872302410136026830b16bd02b62fb81b3015904be37a801080a33fac79f826300a104a61a980030452029c112842f2a090486000875f11fe00244c18144809f013c0a6411588820042089c1491531035e0018b5e8123035c06c408d82462812043c5cb0001020e2e0800080eb0b64a48887e808f1acc05384cb088a13d2008c04700021d5c8e3801118c9013e08c80828023013c023875900223bf4537404f809e00440238001256a0f5c537404f809e2f4c5768003168e0db41d0966502a5013e5c58aed0002000c5a38c0f008e013c63080732cde31a489e89d1067e313c5bc8f6317a5013e02392e50fd601d43fb913d13a22de40908bd28023000c5a380870d662bb40088c0f009e2e2c0468c6916f24142046c7512232011a027c74d25da011a008c6b30022011c0268751009e54645b2404f8ea2013c02391d700221abc630951917122bac9d28c62810f1abc6304011809e1d440438c69009a011c8eb801103322742043c6e10d06011c8eb84630739013e91c804780062d1c6358047009e29bc630846d01d621c44228c6723d610e43168003248a05ec138404f94de31ac0238001011a192c1ae813b000d011e0008c6b008e5c8c0108003168e29bc6358047009e5c8c075887b102221dc3bb8c6118d221c43f688452b0a49141318c0f003a2bb2027c04718c231ac00d804718d6024404380011416013c533408798d6011c000809118c2021c4e8836315d90246075887100061a8463082e90002)))) (q (q (ReplayFast.packedGroup 6 0x1c5e74041800e2cf201ec00715c900ee0038c448067001c66f402d800e3022015c007177d00960038adc803b001c554401b800e3372007c34d06be003a00cc0071635003e0038003001e00e455483d1048208b42ab855f273604fc2eb400f800e4494554400d800e2da2005d40d0071001e005800f29aa004400685bb051604cc43888310fda040417480070036048c083838d06de1c2c1b8856f008210ec13a87bf118a02f2006c00b001e0404006896a801f003400d89f5001a001c00d9759024646d45fd400d80161ce400c94d50516003401580732bc2003c1ff8761036e560a007c00b00325354145813310ee213c008810100e61e4401c831114fe2a940078aa6803300cc005816b05d2113c0198019003a3a8422e800a803b006c2da80110226154a00cc00b006600f4000819508b60072005c0010076001c005804504c600647e68b76803300ec005804504c6001c7f587f510f600ec06687410c6e16d4016400b8076001400380eb10e221bc3f688390032301c1b68feb1e7e2a9c1318119011a58c4ae682270022335c35780250c72379c18f80e71952322c08b800a804b1c7c66d86310aca201200cc03b00321d7c012888114a1009601d80e901d621c442b87ed000e0db47f58f3f04c61594ae680510d5e5c4454f96191549006600c80eb10de20e443888570fda00ec002800717a22b9c7f58f3f14c6098c09196312b9a271c01c85650ad230f410596191eda31042f7800a80330064485804d15bd0066075887b102221dc3bb882110e21ff43f6803b000e0db47f58f3f028a02741318123024a58c4ae680110b6a00642b6856500a23a3c9c18eef01be13fc06c802500c21262028cb151d162c5a00cc03b01d621c43f680071fd6098c35795cd1e7e049443d8811013a0db43fe800500361a0c31c8051003221b482b83cb00720f6c0d3942521d101361d080eb10ee21ec3bb881127063bbc7479349064a03d2022d631009900ee01d801b008a162c01e80010066001c5898121176630e49f5872326ca3342022c03b007a000401990df11fe252c29c8f94807700cc0008007003603ac438803b07a2437c11683db02162fea01dc01b1872006c5fd8053000e00cc000803b0232141c00885b50246011400d8125023e03ac43d881110e21ff43f687df10de3fac1b68b1312820514132856d0aca00e41058c810e4253a4314805b2186069c0d581d10f5e024c3c1809905ea3b0422b886880b70b2c1668e9b199d014e00d80070076048c4fa40458036089c4fa403b81d621c400387ed1e7e006c5fd403380362a62003c007028100aea6a8104800f000c0198b670076040455e8001000e10d459f805100564d8402240518c7203ac43b80390eee5a949c1402b8006040455e8b271de221ec40894952691001e000800300662d9c01d80070002000c2d48135008a16e40818c4d02f9001e0018b6502022af43a0887110ee215c3bb86af2e222cbc0038b3f2c324e0cb438b62801750348e481010d4618e421a901900160844015827f26aa03dc026837b01c600641be83670e223ee41dc403b8036035a019c01b0002001406b402f8c7e023c05a80c505b210da016d4710021007629c837f003a00ec927401d844e026c448401b803a006c0758871108a00b48f68010803b014c00d924504d209bc0758871108a00b4008843d006600bc1c3887b102221dc3bb87fd0fda0e8402e82e9003a014479f8001144a082c53c8065153e0ac4712805f054a016c3e490c301fa030a032c053003603ac437862b01f5014602e801b01d621c442287ed0ffa21dc3bb887b1022014c0179245149a0076028801c806701f4029402f80a6047402e8739005e05ac019889100ce0b6c093812d00ca025a019c02f02d600cc032c521005a0044029801b01d621dc41088710fda017417485b50882569424b849b007209bc134806d099e01940448371023e0e32032ce7f09d235a2019c02d00ba192c0198038808f1acc27982ff09dd00ce3598343099e0c12017c02d0c9600bc0198047068608ba023c053070e006c07588710fda291cafc8f3e8067017401986b300f201c401780010a8200b4029801b0e72096c023806505b23d5c03786b3052a057c2fd83130a0a546c79380a50db2111a037c739005a033a032c011043a0c240528043015213a44e785d70921011e02e86b30a5e0e1c39c8347008e0bf4aeb84cf00ee291a023c05d0d6614bc786805d068e096c35980790072133c03296df21ba17a48bc8f0f0e324baa017c05d0d6600cc03c807100a6006c07588710ffa1fb439c83d7014e014406081610ec200bc09b8f570c220d9c5f0402d803603ac4388053005a046433f8263012a011c02e86b3015a01bc03f80790636133c03a921d1e9901fe037801b005a0254023807f0c96014c1c3805d022605ac24082e9026a00040ca85cb27c204f492e846509c6507a037c01b01d621c4029802d023202543f68f3f148d00b602380a30036011c04a806f0116017404f80a1014a1acc12d80b1005a021400040b180fe05440cd81a10b96496c11e8f15049a409a056c357239d028ebb580008143011c00d9433026a00042e58ea080df01bc023801b0c96044c03f804702d6120402e82e9026a021c232406f808e006c02e86b304b601fc00081950a72172c279952d00dd) (ReplayFast.packedGroup 5 0x126004831c808f002437840458012522a020cf43000900fe2e48004807b1734002403b8b7e0012019c757000900be3968004805b1cac002402b8e8a0012012c0f10009008e00483f28043001402a865d0e9a422200ec11b0009006e89e8004803331dc05f40098002001403f8008801f4fd4003400d804e11ac194400780c23a42002c049003a001409d800507a2001c18b8000800f001c00283d1070e0004007889701e60cec0108062800b0074001800d0032006c31c80050d4a019c02b401b800a001c0368005000e00b41b68019004a3fac91a87eb00a63f5c31f806720f611e4165838120ae0f6c9754005803200143528079000600b4012800d020203041b680070ec2006c1318feb246a1fac0298fd70e6618fc0ae802f1b0651f489581a70212430c16580688037029c08083d70d4a05840338e0f025614e403280228033000c016801b00320034080836d000e4754131804f0075006600d8003005a00ac00c82cd001a0db4019803b00be01ea019c01b00a6586442b88630be200ea015c005006500960028033009200b4012802b00a200ec00c95eb20a20b2c026800700ce4172012c03b00a200b406d8048800b0004001800d000a001c3ad803f007a1fc44248045003a373429f802504d6101c8ad8040808b00746e68005000e1d6c00c853f0602101c020c01b2d7a014a01ec005000e00f47f5801d04d6373400c403d807a0014003803f003a3734012826b00820e2c426911080831f944088005000e09ac96e8123024a0374068403d80060104022836d007e0004002875b000e00746e6853f007a09ac7f5910b0fe2006c42496bd080e014a01fc049003a00fc037801900e6001c00081150872011c2a2805b02464b743f887e300ea0cec17c8093277901d63ad8fbc80df10e41319571000e01b61358018808f10e400282930109008e033807500463c34023406180de349a02fc26304d65734003402380be0184036400f801e008a042c115000d003e004800e80c7003400c826b00c50126001800c801302ac001800911fe437c02485e080e301c46f68dff1b6d002600180090272367a004c0030012021403f95f8810b002400e407f8b9a3c92004c11929721d7c11680090c4a13acb884009ae2201fc3af800900b6000c091800c80ff000c055804880c7006c006801900c600b2037c06f1d3901f62eb875700ef175c07c874480eb019c01c401189060042038c487002101be2458010807317a401c406d8bd600e2033c4cf007101960d7803880c3135c01c405f8aba00e202ec50d2119001e0038cd280b7001c5034053800e3362028c00728dd0136003944e808b)) (q (ReplayFast.packedGroup 4 0x349c01a8070802f00fc019805d0799005600d8041007a00fc92b82151cf9004602086190c1e002400d803f002206fc0978f330071004602086190012006c01f8819025d00260048011008200fc01e82791f1239e2004c041007e00f400d8013051e010c001801104f23c7c05a80ed08e60f5c02480091ace006416f40138082006c01e803f00f90046020803d007e02bc00d80330046015415e92ff00ee004c00b847b0042005474e8011001200dc73e4015808200f401f92ff002e006c019807708f60054076801f057a0aec0118043000618642398eff1a5e011c733804f1c223594b468e3905de25f202ac023008200f401f804300d6006c001805f0c161864a2280ef08e602048b283d7002a005c829806100aa01246aa82e520f200dc020803d007e36d4742857700b5018600d8041007a36cca44968d1cee03fc737405f808200f401f80430006017c79c926d08e5017e74e8023008200f401f8043003600cc92792fb24da13c489d95ab1e823ccc00a82e51aaa0124008ce6d002239ba007c041003600f401f803300ee003a02dce7d04f2347202bc01b00010106020800080330064afb40518066000200cc27f003100de08a8050801300240a14005806e001202ac0090e95014e7b4800480a300242c5404f80121e82026c00912f1) (q (ReplayFast.packedGroup 3 0x440b38165001a03141ab8780800f002402080150b1a012c01d8013001e5ae4003400f8012010400a8083005e00ac3a7803b29060c34022800e802b010400a8001807a000200ac05100120594014802702ce076c06380c5279e54cca9a8013005600b415a86dd08fe3894733804f1cf634646c88e6f1bd21424191803102f20242009c0570082002401280118322550a007c0030541002600080030082002401e82a08013008c0088041007a002400980151b3e003c30c804d1a3236cc02c8de8802b010401e8003001e182c00594aa802701040048011001e18640b940118026006c02080090022005c020803f002a) (ReplayFast.packedGroup 1 0x740208001010e002402581652c6a002c0208001007e2a4a000c0410002001c0028073001201040018053005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33532 : (runProg 6 (evenMask 217) (s33532,get4 s33532 0) p33532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s33532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4899,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),Z7480,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨Z895,(R (R (R Z5029 u14 14) u45 45) u48 48),Z895,Z895⟩,⟨Z1818,(R (R Z5806 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2665,(R (R Z7743 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4368 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1113,(R Z5292 u48 48),Z1113,Z1113⟩,⟨(R u7 Z1990 7),Z6781,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2930 u116 116)⟩,⟨⟨(R Z569 u28 28),Z4782,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1276 121),Z5438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2217,(R (R Z7051 u52 52) u116 116),Z2217,Z2217⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,(R Z4946 u14 14),Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z5629 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u110 110),(R (R Z7576 u52 52) u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,⟨(R Z938 u20 20),(R Z5051 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,(R Z5832 u45 45),Z1848,Z1848⟩,⟨(R u126 Z2800 126),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u42 Z455 42),(R Z4590 u45 45),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u7 Z1146 7),(R Z5320 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z6843 u28 28) u92 92),Z2030,Z2030⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z596 u92 92),Z4810,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1341,(R Z5488 u48 48),Z1341,Z1341⟩,⟨Z2238,Z7141,Z2238,Z2238⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,(R (R (R Z4965 u14 14) u63 63) u127 127),Z810,Z810⟩,⟨(R u42 Z1726 42),(R (R Z5649 u63 63) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2547 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4096 u14 14) u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5209,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z1894 u38 38),(R Z5850 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2837,Z7809,Z2837,Z2837⟩⟩,⟨⟨Z497,(R (R Z4689 u63 63) u127 127),Z497,Z497⟩,⟨Z1202,(R Z5355 u45 45),Z1202,Z1202⟩,⟨(R u102 Z2071 102),(R (R Z6876 u52 52) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z681,Z4834,Z681,Z681⟩,⟨Z1393,(R Z5509 u93 93),Z1393,Z1393⟩,⟨Z2275,(R (R Z7256 u28 28) u92 92),Z2275,Z2275⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R Z4988 u14 14),Z859,Z859⟩,⟨Z1788,(R (R Z5697 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u122 122),Z7714,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1072,Z5238,Z1072,Z1072⟩,⟨(R u102 Z1956 102),(R (R Z6721 u28 28) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2878,(R (R Z7848 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z540,(R Z4745 u14 14),Z540,Z540⟩,⟨(R u84 Z1226 84),Z5410,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u106 106),Z6988,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z4881 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R (R Z5563 u45 45) u93 93),Z1556,Z1556⟩,⟨Z2336,(R (R Z7413 u28 28) u92 92),Z2336,Z2336⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z764,(R Z4922 u14 14),Z764,Z764⟩,⟨Z1635,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1635,Z1635⟩,⟨(R Z2453 u127 127),Z7508,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3976 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5036 u14 14) u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R (R Z5813 u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7747 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1123,(R Z5296 u48 48),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R (R Z6796 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z574,Z4786,Z574,Z574⟩,⟨Z1296,Z5450,Z1296,Z1296⟩,⟨Z2222,(R (R Z7085 u28 28) u92 92),Z2222,Z2222⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,(R Z4950 u14 14),Z798,Z798⟩,⟨(R u65 Z1694 65),(R Z5633 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R (R Z7616 u52 52) u116 116),Z2507,Z2507⟩⟩,⟨⟨Z294,Z4042,Z294,Z294⟩,⟨(R u84 Z945 84),(R (R (R Z5056 u14 14) u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1855,(R (R (R Z5836 u45 45) u63 63) u127 127),Z1855,Z1855⟩,⟨(R u126 Z2809 126),(R (R Z7774 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z469,(R (R Z4620 u63 63) u127 127),Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5327 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u38 38),(R (R Z6847 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z620 u14 14),(R (R Z4818 u45 45) u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1364 u28 28),(R Z5492 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z7185,Z2242,Z2242⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z819 1),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1744 102),Z5674,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2556,Z7659,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4120 u14 14) u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5216,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u102 Z1900 102),(R (R Z5856 u63 63) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2854,(R (R Z7815 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z512,(R (R Z4707 u63 63) u127 127),Z512,Z512⟩,⟨Z1210,(R Z5383 u48 48),Z1210,Z1210⟩,⟨Z2075,(R (R Z6891 u28 28) u92 92),Z2075,Z2075⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z689,Z4840,Z689,Z689⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2285,Z7267,Z2285,Z2285⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R (R Z4995 u14 14) u48 48),Z873,Z873⟩,⟨Z1794,(R (R Z5706 u63 63) u127 127),Z1794,Z1794⟩,⟨(R Z2635 u52 52),(R (R Z7728 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4334,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R Z5251 u48 48),Z1076,Z1076⟩,⟨(R u102 Z1963 102),(R (R Z6754 u28 28) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z545,(R Z4749 u14 14),Z545,Z545⟩,⟨Z1235,(R (R Z5417 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6995 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3321⟩,⟨⟨(R u7 Z720 7),(R Z4886 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R (R Z5567 u48 48) u93 93),Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7444 u28 28) u92 92),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4931 u14 14),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1646,(R Z5617 u45 45),Z1646,Z1646⟩,⟨Z2488,(R (R Z7522 u28 28) u92 92),Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3990,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5040 u14 14) u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R (R Z5819 u45 45) u48 48),Z1831,Z1831⟩,⟨Z2757,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4466 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z6813,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z581,Z4796,Z581,Z581⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5476,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2226,(R (R Z7128 u28 28) u92 92),Z2226,Z2226⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,(R Z4954 u14 14),Z802,Z802⟩,⟨(R u65 Z1701 65),(R (R (R Z5637 u48 48) u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R (R Z7632 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4056 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z952 84),Z5196,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1865 u116 116),(R Z5841 u48 48),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z2816 126),(R (R Z7792 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z480,(R (R (R Z4646 u45 45) u63 63) u127 127),Z480,Z480⟩,⟨(R u71 Z1169 71),Z5343,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2059 102),Z6858,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z3058 121)⟩,⟨⟨Z632,(R Z4822 u93 93),Z632,Z632⟩,⟨Z1384,Z5496,Z1384,Z1384⟩,⟨Z2250,(R (R Z7225 u52 52) u116 116),Z2250,Z2250⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1757 102),(R (R Z5680 u45 45) u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7683 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4200 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R (R Z5221 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1908,(R (R Z5861 u63 63) u127 127),Z1908,Z1908⟩,⟨Z2863,(R (R Z7825 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z522,(R (R Z4730 u63 63) u127 127),Z522,Z522⟩,⟨Z1217,(R Z5394 u45 45),Z1217,Z1217⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6936 u28 28) u92 92),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z700 u110 110),(R (R Z4848 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1542 126),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2289 u106 106),(R (R Z7288 u52 52) u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),(R (R Z5021 u14 14) u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,(R Z5797 u48 48),Z1802,Z1802⟩,⟨Z2657,(R (R Z7735 u28 28) u92 92),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,Z5279,Z1088,Z1088⟩,⟨(R (R u102 Z1972 102) u110 110),Z6765,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z2914⟩,⟨⟨Z550,(R Z4770 u93 93),Z550,Z550⟩,⟨(R u57 Z1245 57),(R Z5425 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R (R Z7000 u28 28) u92 92),Z2189,Z2189⟩,Z3327⟩,⟨⟨(R u71 Z733 71),Z4890,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u93 93),(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z7449 u28 28) u92 92),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z787,(R (R Z4938 u14 14) u93 93),Z787,Z787⟩,⟨(R Z1655 u92 92),Z5621,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2498,Z7548,Z2498,Z2498⟩⟩,⟨⟨(R Z270 u38 38),Z4014,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z915,(R (R (R Z5046 u14 14) u63 63) u127 127),Z915,Z915⟩,⟨(R Z1842 u52 52),(R (R (R Z5827 u45 45) u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2767 u125 125),(R (R Z7758 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z440,(R (R Z4509 u63 63) u127 127),Z440,Z440⟩,⟨(R u7 Z1137 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z6839 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z590,(R Z4806 u48 48),Z590,Z590⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5480 u63 63) u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2233,(R (R Z7132 u28 28) u92 92),Z2233,Z2233⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,(R Z4961 u14 14),Z806,Z806⟩,⟨Z1712,(R (R Z5642 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R (R Z7643 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4067 u14 14) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z999 84),Z5205,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1869 u116 116),(R (R (R Z5846 u48 48) u63 63) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2828,Z7800,Z2828,Z2828⟩⟩,⟨⟨(R Z489 u106 106),(R (R (R Z4670 u48 48) u63 63) u127 127),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2067 102),Z6865,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3071⟩,⟨⟨(R Z650 u93 93),(R Z4830 u45 45),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1389 u92 92),Z5503,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u42 Z2258 42),(R (R Z7252 u28 28) u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨(R u65 Z851 65),(R (R Z4984 u14 14) u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5689 u48 48),Z1773,Z1773⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z7693 u28 28) u92 92),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4249 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,(R Z5231 u93 93),Z1053,Z1053⟩,⟨Z1923,(R (R Z5868 u63 63) u127 127),Z1923,Z1923⟩,⟨Z2874,(R (R Z7838 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z529,(R (R Z4737 u14 14) u93 93),Z529,Z529⟩,⟨Z1222,(R Z5400 u48 48),Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z6973,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z704 u110 110),Z4873,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1547 u93 93),(R Z5555 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2293,(R (R Z7358 u28 28) u92 92),Z2293,Z2293⟩,Z3522⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3863,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z890 u20 20),(R Z5025 u14 14),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1814,(R (R (R Z5801 u48 48) u63 63) u127 127),Z1814,Z1814⟩,⟨(R Z2661 u116 116),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z387,Z4362,Z387,Z387⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5285 u45 45) u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6770,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2926 u116 116)⟩,⟨⟨Z557,(R Z4777 u48 48),Z557,Z557⟩,⟨(R u57 Z1254 57),Z5431,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,(R (R Z7029 u52 52) u116 116),Z2210,Z2210⟩,Z3337⟩,⟨⟨(R u71 Z742 71),Z4895,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z5575 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,Z7461,Z2432,Z2432⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z4900 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5581 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R (R Z7484 u52 52) u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R (R Z5032 u14 14) u45 45),Z897,Z897⟩,⟨Z1819,Z5807,Z1819,Z1819⟩,⟨Z2719,(R (R Z7744 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),(R Z4386 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1114,(R Z5293 u48 48),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R (R Z6783 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z570 u28 28),(R (R Z4783 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1277 121),Z5440,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,(R (R Z7072 u28 28) u92 92),Z2219,Z2219⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,(R Z4947 u14 14),Z795,Z795⟩,⟨(R u1 Z1672 1),(R Z5630 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u110 110),(R (R Z7593 u28 28) u92 92),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u102 Z291 102),Z4032,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z940 u20 20),(R Z5052 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1849,(R Z5833 u45 45),Z1849,Z1849⟩,⟨(R u126 Z2803 126),(R (R Z7765 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4596 u48 48),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u7 Z1148 7),Z5321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,(R (R Z6844 u28 28) u92 92),Z2036,Z2036⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z597 u92 92),Z4811,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1355,(R Z5489 u48 48),Z1355,Z1355⟩,⟨Z2239,(R (R Z7143 u52 52) u116 116),Z2239,Z2239⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R Z4966 u14 14) u93 93),Z811,Z811⟩,⟨(R u42 Z1732 42),(R (R Z5651 u63 63) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 Z2548 121),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4115 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5210,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R (R Z5851 u48 48) u63 63) u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2838,(R (R Z7810 u52 52) u116 116),Z2838,Z2838⟩⟩,⟨⟨Z499,(R (R Z4690 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1203 u20 20),(R Z5356 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2072 102),(R (R Z6879 u52 52) u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z683,Z4835,Z683,Z683⟩,⟨Z1461,(R Z5512 u93 93),Z1461,Z1461⟩,⟨Z2276,Z7262,Z2276,Z2276⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R (R (R Z4990 u14 14) u63 63) u127 127),Z864,Z864⟩,⟨Z1791,Z5698,Z1791,Z1791⟩,⟨Z2613,(R (R Z7716 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4309 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1073 u93 93),Z5243,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1957 102),Z6727,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2888,(R (R Z7849 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z541,(R Z4746 u14 14),Z541,Z541⟩,⟨(R u84 Z1227 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6990 u52 52) u116 116),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3317⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R (R Z5564 u45 45) u93 93),Z1558,Z1558⟩,⟨Z2339,Z7418,Z2339,Z2339⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,(R Z4925 u14 14),Z775,Z775⟩,⟨Z1640,Z5589,Z1640,Z1640⟩,⟨Z2485,(R (R Z7510 u52 52) u116 116),Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3982,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5037 u14 14) u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,(R (R Z5815 u63 63) u127 127),Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7749 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4417 u63 63) u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1124,(R (R (R Z5297 u48 48) u63 63) u127 127),Z1124,Z1124⟩,⟨(R u71 Z2007 71),Z6797,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z576,Z4790,Z576,Z576⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5453 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2223,Z7107,Z2223,Z2223⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,(R (R (R Z4951 u14 14) u63 63) u127 127),Z799,Z799⟩,⟨(R u65 Z1695 65),(R Z5634 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R (R Z7621 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4046 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),Z5193,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1857,Z1857⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7780 u52 52) u116 116),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z472,(R (R Z4622 u45 45) u48 48),Z472,Z472⟩,⟨(R u71 Z1163 71),(R (R Z5333 u48 48) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6851,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4819 u48 48) u93 93),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1365 u28 28),(R (R (R Z5493 u48 48) u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u42 Z2244 42),(R (R Z7192 u28 28) u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R Z4973 u14 14) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1750 102),Z5676,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2560,(R (R Z7665 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z333 71),Z4191,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R u102 Z1902 102),Z5857,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2855,(R (R Z7817 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z514,Z4711,Z514,Z514⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨Z2076,(R (R Z6899 u52 52) u116 116),Z2076,Z2076⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z690,(R Z4842 u48 48),Z690,Z690⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5517 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2286,Z7269,Z2286,Z2286⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z882,(R Z4999 u14 14),Z882,Z882⟩,⟨Z1796,(R (R Z5707 u63 63) u127 127),Z1796,Z1796⟩,⟨(R Z2637 u52 52),(R (R Z7732 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z4345,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,Z5254,Z1077,Z1077⟩,⟨(R u102 Z1966 102),Z6759,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2908⟩,⟨⟨Z546,(R (R (R Z4750 u14 14) u63 63) u127 127),Z546,Z546⟩,⟨(R u57 Z1239 57),(R Z5418 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R (R Z6997 u28 28) u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3323⟩,⟨⟨(R u7 Z722 7),(R Z4887 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),(R (R Z5568 u48 48) u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7445 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u48 48),(R Z4934 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1652,(R Z5618 u48 48),Z1652,Z1652⟩,⟨Z2489,(R (R Z7527 u28 28) u92 92),Z2489,Z2489⟩⟩,⟨⟨Z247,(R Z3995 u93 93),Z247,Z247⟩,⟨Z908,(R (R (R (R Z5041 u14 14) u48 48) u63 63) u127 127),Z908,Z908⟩,⟨Z1833,(R (R Z5821 u45 45) u48 48),Z1833,Z1833⟩,⟨Z2758,(R (R Z7753 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),(R Z4482 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1128,(R (R Z5302 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R (R Z6819 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z583,(R (R Z4798 u63 63) u127 127),Z583,Z583⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨Z2228,(R (R Z7129 u28 28) u92 92),Z2228,Z2228⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z803,(R Z4957 u14 14),Z803,Z803⟩,⟨(R u65 Z1703 65),Z5638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R (R Z7633 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4060 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z958,Z5199,Z958,Z958⟩,⟨Z1866,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1866,Z1866⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7796 u52 52) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z483,(R (R (R Z4648 u45 45) u63 63) u127 127),Z483,Z483⟩,⟨(R u71 Z1171 71),(R Z5344 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z6859,Z2061,Z2061⟩,(R u121 Z3059 121)⟩,⟨⟨Z638,(R Z4823 u93 93),Z638,Z638⟩,⟨Z1385,(R (R Z5498 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2252,(R (R Z7248 u28 28) u92 92),Z2252,Z2252⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z4979 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R Z5681 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7687 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4228 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R Z5226 u93 93),Z1046,Z1046⟩,⟨Z1909,(R (R Z5862 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2864,(R (R Z7828 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z523,(R (R Z4731 u63 63) u127 127),Z523,Z523⟩,⟨(R u84 Z1219 84),(R (R (R Z5396 u45 45) u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6955,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R Z701 u110 110),(R Z4869 u48 48),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1544 126),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2290 u106 106),(R (R Z7292 u52 52) u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3517⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z886 u20 20),(R (R Z5022 u14 14) u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1805,(R Z5798 u48 48),Z1805,Z1805⟩,⟨Z2658,(R (R Z7736 u28 28) u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z369 71),Z4354,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5281,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6766,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z2920⟩,⟨⟨Z551,Z4771,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5427 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z7018,Z2194,Z2194⟩,Z3328⟩,⟨⟨(R u71 Z736 71),Z4891,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5572 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2428,(R (R Z7450 u28 28) u92 92),Z2428,Z2428⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R Z4939 u14 14),Z788,Z788⟩,⟨(R Z1657 u92 92),Z5622,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2499,Z7557,Z2499,Z2499⟩⟩,⟨⟨Z287,(R Z4022 u48 48),Z287,Z287⟩,⟨Z917,(R Z5048 u14 14),Z917,Z917⟩,⟨(R Z1844 u52 52),(R Z5828 u45 45),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2769 u125 125),(R (R Z7759 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z443,(R (R Z4510 u63 63) u127 127),Z443,Z443⟩,⟨(R u7 Z1141 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z6840 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z593 u92 92),Z4807,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5481 u45 45) u48 48),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2235,(R (R Z7133 u28 28) u92 92),Z2235,Z2235⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z807,(R Z4962 u14 14),Z807,Z807⟩,⟨(R u42 Z1714 42),Z5643,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u121 Z2541 121),(R (R Z7645 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4072 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1002 84),Z5206,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1870 u116 116),(R Z5847 u48 48),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2829,(R (R Z7801 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4672 u48 48) u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1182,Z5349,Z1182,Z1182⟩,⟨(R u102 Z2068 102),(R (R Z6867 u52 52) u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z651 u93 93),(R Z4831 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1390 u92 92),(R (R Z5505 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2262,(R (R Z7253 u28 28) u92 92),Z2262,Z2262⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z4985 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R Z5690 u48 48),Z1779,Z1779⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4254,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,(R Z5232 u93 93),Z1056,Z1056⟩,⟨(R u102 Z1951 102),(R (R Z5870 u63 63) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2875 u127 127),(R (R Z7842 u52 52) u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z531,(R Z4739 u14 14),Z531,Z531⟩,⟨Z1223,(R Z5401 u48 48),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z6978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨Z1553,(R Z5556 u93 93),Z1553,Z1553⟩,⟨(R Z2294 u106 106),(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3864,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),(R Z5026 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1815,Z5802,Z1815,Z1815⟩,⟨(R Z2662 u116 116),(R (R Z7740 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4363,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z5289 u45 45),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2927 u116 116)⟩,⟨⟨Z559,Z4778,Z559,Z559⟩,⟨(R u121 Z1265 121),Z5434,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R (R Z7032 u52 52) u116 116),Z2212,Z2212⟩,Z3339⟩,⟨⟨(R u71 Z745 71),Z4896,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2434,Z7463,Z2434,Z2434⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,(R (R Z4902 u63 63) u127 127),Z754,Z754⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z7488 u52 52) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3974 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,(R (R Z5034 u14 14) u45 45),Z899,Z899⟩,⟨Z1820,(R (R Z5810 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2735,(R (R Z7745 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1116,(R Z5294 u48 48),Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z6784,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z571 u28 28),Z4784,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1282 u93 93),(R (R Z5442 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2220,Z7083,Z2220,Z2220⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z796,(R Z4948 u14 14),Z796,Z796⟩,⟨(R u65 Z1689 65),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u110 110),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u102 Z292 102),Z4035,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z941 u20 20),(R (R (R Z5053 u14 14) u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1851,(R (R (R Z5834 u45 45) u63 63) u127 127),Z1851,Z1851⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4614,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2049,(R (R Z6845 u28 28) u92 92),Z2049,Z2049⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z598 u92 92),(R (R Z4812 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1358,(R Z5490 u48 48),Z1358,Z1358⟩,⟨Z2240,(R (R Z7168 u52 52) u116 116),Z2240,Z2240⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R (R Z4970 u14 14) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1739 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2550 121),(R (R Z7651 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4117 u14 14) u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5213,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u102 Z1898 102),(R (R (R Z5852 u48 48) u63 63) u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2851 u63 63),(R (R Z7813 u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z500,Z4694,Z500,Z500⟩,⟨(R Z1205 u20 20),Z5361,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2073,(R (R Z6881 u52 52) u116 116),Z2073,Z2073⟩,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨Z684,Z4836,Z684,Z684⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5514 u48 48) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2277,(R (R Z7263 u52 52) u116 116),Z2277,Z2277⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R Z4993 u14 14),Z869,Z869⟩,⟨Z1792,(R (R Z5701 u63 63) u127 127),Z1792,Z1792⟩,⟨Z2632,Z7723,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4311 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1074 u93 93),Z5245,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1960 102),(R (R Z6738 u28 28) u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7851 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z543,(R Z4747 u14 14),Z543,Z543⟩,⟨Z1228,(R (R Z5414 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6992 u28 28) u92 92),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3318⟩,⟨⟨(R u7 Z716 7),(R Z4883 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1559,(R (R (R (R Z5565 u45 45) u63 63) u93 93) u127 127),Z1559,Z1559⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7424 u28 28) u92 92),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u14 14),(R Z4928 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1641,(R Z5591 u48 48),Z1641,Z1641⟩,⟨Z2486,Z7518,Z2486,Z2486⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3983,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5038 u14 14) u48 48),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1827,(R (R Z5817 u45 45) u48 48),Z1827,Z1827⟩,⟨Z2746,(R (R Z7750 u28 28) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1125,Z5299,Z1125,Z1125⟩,⟨(R u71 Z2010 71),Z6802,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z577,(R Z4792 u48 48),Z577,Z577⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5474 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2224,(R (R Z7108 u28 28) u92 92),Z2224,Z2224⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z800,(R (R Z4952 u14 14) u93 93),Z800,Z800⟩,⟨(R u65 Z1698 65),(R Z5635 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R (R Z7625 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4048 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z948 84),(R Z5194 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1859,(R Z5839 u48 48),Z1859,Z1859⟩,⟨(R u126 Z2813 126),(R (R Z7785 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z477,(R (R Z4624 u45 45) u48 48),Z477,Z477⟩,⟨(R u71 Z1165 71),(R Z5337 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2057 102),(R (R Z6854 u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u121 Z3047 121)⟩,⟨⟨Z626,(R Z4820 u93 93),Z626,Z626⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u42 Z2245 42),(R (R Z7205 u28 28) u92 92),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z828 1),(R (R Z4975 u14 14) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1751 102),Z5678,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2570,(R (R Z7671 u52 52) u116 116),Z2570,Z2570⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨Z1032,Z5218,Z1032,Z1032⟩,⟨(R u102 Z1903 102),Z5858,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2857,(R (R Z7821 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z515,Z4715,Z515,Z515⟩,⟨(R u84 Z1213 84),(R (R Z5389 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2081,(R (R Z6907 u28 28) u92 92),Z2081,Z2081⟩,(R u126 Z3201 126)⟩,⟨⟨Z692,Z4845,Z692,Z692⟩,⟨(R u126 Z1539 126),(R Z5518 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2287,Z7275,Z2287,Z2287⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z883,(R Z5000 u14 14),Z883,Z883⟩,⟨Z1797,(R (R (R Z5795 u45 45) u63 63) u127 127),Z1797,Z1797⟩,⟨Z2652,(R (R Z7733 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R (R Z5257 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u102 Z1969 102),(R (R Z6762 u52 52) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2912⟩,⟨⟨Z547,Z4768,Z547,Z547⟩,⟨(R u57 Z1242 57),(R Z5422 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6998 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3325⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4888 u48 48) u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,(R (R Z5569 u48 48) u93 93),Z1584,Z1584⟩,⟨(R Z2347 u125 125),(R (R Z7446 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R (R Z4936 u14 14) u63 63) u127 127),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1653 u92 92),Z5619,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2490,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z2490,Z2490⟩⟩,⟨⟨(R Z268 u14 14),Z3999,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z909,(R Z5043 u14 14),Z909,Z909⟩,⟨Z1836,(R (R (R (R Z5822 u45 45) u48 48) u63 63) u127 127),Z1836,Z1836⟩,⟨Z2761,(R (R Z7755 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R Z4486 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R (R Z6827 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨Z1331,Z5478,Z1331,Z1331⟩,⟨Z2230,(R (R Z7130 u28 28) u92 92),Z2230,Z2230⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,(R (R Z4959 u14 14) u48 48),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z7639,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4061 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z969,(R Z5201 u48 48),Z969,Z969⟩,⟨(R Z1867 u116 116),(R Z5843 u48 48),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,Z7798,Z2825,Z2825⟩⟩,⟨⟨Z487,(R Z4664 u48 48),Z487,Z487⟩,⟨(R u71 Z1172 71),(R Z5345 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2062,(R (R Z6861 u52 52) u116 116),Z2062,Z2062⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4825 u63 63) u93 93) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1386,Z5500,Z1386,Z1386⟩,⟨(R u42 Z2256 42),(R (R Z7249 u28 28) u92 92),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z4982 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7688 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1049,(R (R Z5227 u45 45) u93 93),Z1049,Z1049⟩,⟨Z1911,(R (R Z5865 u63 63) u127 127),Z1911,Z1911⟩,⟨(R Z2872 u127 127),(R (R Z7832 u52 52) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z525,(R Z4734 u14 14),Z525,Z525⟩,⟨(R u84 Z1220 84),(R Z5397 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2097 57),(R (R Z6957 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z702 u110 110),Z4870,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1545 126),(R Z5553 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2291 u106 106),Z7327,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3519⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z887 u20 20),(R Z5023 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1808,(R Z5799 u48 48),Z1808,Z1808⟩,⟨Z2659,(R (R Z7737 u28 28) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),Z4357,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5282,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6767,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2924⟩,⟨⟨Z553,Z4775,Z553,Z553⟩,⟨(R u57 Z1250 57),(R Z5428 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,(R (R Z7020 u52 52) u116 116),Z2198,Z2198⟩,Z3333⟩,⟨⟨(R u71 Z739 71),(R (R Z4893 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5573 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2429,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z2429,Z2429⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,(R Z4940 u14 14),Z790,Z790⟩,⟨(R Z1658 u92 92),Z5623,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2500,Z7561,Z2500,Z2500⟩⟩,⟨⟨(R u102 Z288 102),Z4026,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z932,(R Z5049 u14 14),Z932,Z932⟩,⟨Z1845,(R Z5830 u45 45),Z1845,Z1845⟩,⟨(R Z2770 u125 125),(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u42 Z444 42),(R (R Z4511 u63 63) u127 127),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u7 Z1143 7),Z5314,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R (R Z6841 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018⟩,⟨⟨Z594,Z4808,Z594,Z594⟩,⟨(R Z1339 u122 122),(R Z5485 u45 45),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2236,(R (R Z7134 u28 28) u92 92),Z2236,Z2236⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,(R Z4963 u14 14),Z808,Z808⟩,⟨Z1715,(R (R Z5646 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R (R Z7647 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4074 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1008 84),(R (R Z5207 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5848 u48 48),Z1871,Z1871⟩,⟨Z2831,(R (R Z7806 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R Z491 u106 106),Z4683,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1191,Z5350,Z1191,Z1191⟩,⟨(R u102 Z2069 102),(R (R Z6872 u52 52) u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z679,Z4832,Z679,Z679⟩,⟨(R Z1391 u92 92),(R (R Z5507 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2273,(R (R Z7254 u28 28) u92 92),Z2273,Z2273⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z4986 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5691 u48 48),Z1782,Z1782⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7696 u28 28) u92 92),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4278,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1062,(R Z5233 u93 93),Z1062,Z1062⟩,⟨(R u102 Z1953 102),(R (R Z5871 u63 63) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2876 u127 127),(R (R Z7844 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z535,(R Z4742 u14 14),Z535,Z535⟩,⟨Z1224,(R (R (R Z5402 u48 48) u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R (R Z6980 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z4875 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨Z2332,Z7367,Z2332,Z2332⟩,Z3527⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3866,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z892 84),(R Z5027 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1816,Z5803,Z1816,Z1816⟩,⟨(R Z2663 u116 116),(R (R Z7741 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4365 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1104,(R Z5290 u45 45),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z6779,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2928⟩,⟨⟨Z561,Z4779,Z561,Z561⟩,⟨(R u121 Z1270 121),(R Z5436 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R (R Z7036 u52 52) u116 116),Z2213,Z2213⟩,Z3341⟩,⟨⟨(R u71 Z746 71),(R (R Z4897 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R Z5577 u93 93),Z1606,Z1606⟩,⟨Z2438,Z7465,Z2438,Z2438⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z4903 u63 63) u127 127),Z758,Z758⟩,⟨Z1634,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1634,Z1634⟩,⟨(R Z2452 u127 127),(R (R Z7491 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3975 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R (R Z5035 u14 14) u45 45) u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,Z5811,Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4407 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1119,(R Z5295 u48 48),Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z6793,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z573,(R Z4785 u93 93),Z573,Z573⟩,⟨Z1288,(R Z5447 u48 48),Z1288,Z1288⟩,⟨Z2221,Z7084,Z2221,Z2221⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,(R Z4949 u14 14),Z797,Z797⟩,⟨(R u65 Z1692 65),(R Z5632 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u110 110),(R (R Z7610 u52 52) u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u102 Z293 102),Z4039,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z942 u20 20),(R (R (R Z5055 u14 14) u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1853,(R Z5835 u45 45),Z1853,Z1853⟩,⟨(R u126 Z2807 126),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z467,(R (R Z4618 u63 63) u127 127),Z467,Z467⟩,⟨(R u71 Z1158 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z3033 57)⟩,⟨⟨Z599,(R Z4817 u93 93),Z599,Z599⟩,⟨(R Z1363 u28 28),(R Z5491 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,Z7179,Z2241,Z2241⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R Z5673 u48 48),Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R (R Z7658 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4119 u14 14) u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5215 u48 48),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u102 Z1899 102),Z5855,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2852,Z7814,Z2852,Z2852⟩⟩,⟨⟨Z503,(R (R Z4706 u63 63) u127 127),Z503,Z503⟩,⟨(R u84 Z1209 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,(R (R Z6883 u52 52) u116 116),Z2074,Z2074⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨Z686,(R (R Z4837 u63 63) u127 127),Z686,Z686⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2278,Z7265,Z2278,Z2278⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,(R (R Z4994 u14 14) u45 45),Z871,Z871⟩,⟨Z1793,(R (R Z5704 u63 63) u127 127),Z1793,Z1793⟩,⟨(R Z2634 u52 52),(R (R Z7725 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1075 u93 93),(R (R Z5246 u63 63) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1962 102),Z6750,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z544,(R Z4748 u14 14),Z544,Z544⟩,⟨Z1232,(R (R Z5416 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6994 u28 28) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3319⟩,⟨⟨(R u7 Z719 7),(R Z4884 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,(R (R Z5566 u48 48) u93 93),Z1565,Z1565⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7434 u28 28) u92 92),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4930 u14 14) u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1642,(R (R Z5597 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2487,(R (R Z7520 u52 52) u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5039 u14 14) u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,(R (R Z5818 u45 45) u48 48),Z1829,Z1829⟩,⟨Z2751,(R (R Z7751 u28 28) u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1126,Z5300,Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R (R Z6808 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z579,Z4793,Z579,Z579⟩,⟨(R (R Z1312 u28 28) u58 58),Z5475,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2225,(R (R Z7118 u28 28) u92 92),Z2225,Z2225⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,(R Z4953 u14 14),Z801,Z801⟩,⟨(R u65 Z1700 65),(R Z5636 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R (R Z7628 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4055 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z950 84),Z5195,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1862,(R Z5840 u48 48),Z1862,Z1862⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7789 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z478,(R (R (R Z4645 u45 45) u63 63) u127 127),Z478,Z478⟩,⟨(R u71 Z1167 71),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2058 102),Z6856,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z3048 121)⟩,⟨⟨Z629,(R Z4821 u93 93),Z629,Z629⟩,⟨Z1379,Z5495,Z1379,Z1379⟩,⟨(R u42 Z2246 42),(R (R Z7217 u28 28) u92 92),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z4976 u14 14) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R (R Z5679 u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7680 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1038,Z5219,Z1038,Z1038⟩,⟨(R u102 Z1905 102),(R (R Z5859 u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2858,Z7823,Z2858,Z2858⟩⟩,⟨⟨Z520,Z4716,Z520,Z520⟩,⟨(R u84 Z1215 84),(R (R Z5390 u45 45) u48 48),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,(R (R Z6915 u52 52) u116 116),Z2083,Z2083⟩,(R u126 Z3203 126)⟩,⟨⟨Z695,Z4847,Z695,Z695⟩,⟨(R u126 Z1541 126),(R Z5519 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2288,Z7284,Z2288,Z2288⟩,Z3505⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨Z884,(R (R (R Z5001 u14 14) u63 63) u127 127),Z884,Z884⟩,⟨Z1799,(R Z5796 u48 48),Z1799,Z1799⟩,⟨Z2655,(R (R Z7734 u28 28) u92 92),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z4347,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R Z5278 u48 48),Z1082,Z1082⟩,⟨(R (R u102 Z1971 102) u110 110),Z6764,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z2913⟩,⟨⟨Z548,Z4769,Z548,Z548⟩,⟨(R u57 Z1244 57),(R (R Z5424 u48 48) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3326⟩,⟨⟨(R u7 Z725 7),Z4889,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5570 u48 48) u93 93),Z1585,Z1585⟩,⟨Z2401,(R (R Z7448 u28 28) u92 92),Z2401,Z2401⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,(R Z4937 u14 14),Z785,Z785⟩,⟨(R Z1654 u92 92),Z5620,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2497,(R (R Z7530 u28 28) u92 92),Z2497,Z2497⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4002,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z910,(R Z5044 u14 14),Z910,Z910⟩,⟨(R Z1839 u52 52),(R Z5826 u45 45),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2766 u125 125),(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨(R u7 Z1135 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z587,Z4804,Z587,Z587⟩,⟨(R (R Z1336 u92 92) u122 122),Z5479,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2232,(R (R Z7131 u28 28) u92 92),Z2232,Z2232⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z805,(R Z4960 u14 14),Z805,Z805⟩,⟨Z1706,Z5640,Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R (R Z7641 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4063 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z997 84),Z5203,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1868 u116 116),(R Z5845 u48 48),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2826,Z7799,Z2826,Z2826⟩⟩,⟨⟨(R Z488 u106 106),(R Z4668 u48 48),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u71 Z1174 71),Z5346,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z649 u93 93),Z4829,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1388 u92 92),(R (R Z5502 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u42 Z2257 42),(R (R Z7250 u28 28) u92 92),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3469⟩⟩,⟨⟨⟨Z87,Z3803,Z87,Z87⟩,⟨(R u65 Z849 65),(R (R Z4983 u14 14) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R Z5687 u48 48),Z1767,Z1767⟩,⟨Z2596,(R (R Z7690 u28 28) u92 92),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),Z4247,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,(R Z5230 u93 93),Z1050,Z1050⟩,⟨Z1914,(R (R Z5867 u63 63) u127 127),Z1914,Z1914⟩,⟨(R Z2873 u127 127),(R (R Z7835 u52 52) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z526,(R Z4736 u14 14),Z526,Z526⟩,⟨(R u84 Z1221 84),(R Z5398 u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2121 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z703 u110 110),Z4872,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5554 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2292 u106 106),(R (R Z7353 u28 28) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3521⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3862,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),(R Z5024 u14 14),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1813,(R Z5800 u48 48),Z1813,Z1813⟩,⟨(R Z2660 u116 116),(R (R Z7738 u28 28) u92 92),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5284 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6769 u28 28) u92 92),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R Z2925 u116 116)⟩,⟨⟨Z555,(R Z4776 u45 45),Z555,Z555⟩,⟨(R u57 Z1251 57),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z7027,Z2207,Z2207⟩,Z3335⟩,⟨⟨(R u71 Z740 71),Z4894,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5574 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2431,(R (R Z7452 u28 28) u92 92),Z2431,Z2431⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,(R (R Z4945 u14 14) u48 48),Z791,Z791⟩,⟨(R u1 Z1663 1),(R (R Z5624 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u110 110),(R (R Z7562 u52 52) u116 116),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u102 Z289 102),Z4027,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z935,(R (R (R Z5050 u14 14) u63 63) u127 127),Z935,Z935⟩,⟨Z1846,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1846,Z1846⟩,⟨(R Z2771 u125 125),(R (R Z7763 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4512 u63 63) u127 127),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u7 Z1145 7),Z5318,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R (R Z6842 u28 28) u92 92),Z2024,Z2024⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z595 u92 92),Z4809,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R Z5487 u45 45) u63 63) u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2237,(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),Z2237,Z2237⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z809,(R Z4964 u14 14),Z809,Z809⟩,⟨(R u42 Z1720 42),Z5647,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2544 121),(R (R Z7648 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4088 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5208 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5849 u48 48) u63 63) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2832,Z7808,Z2832,Z2832⟩⟩,⟨⟨(R Z492 u106 106),Z4687,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1197,(R (R Z5351 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u102 Z2070 102),Z6874,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z680,Z4833,Z680,Z680⟩,⟨(R Z1392 u92 92),(R (R Z5508 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z2274,Z2274⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4987 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R (R (R Z5692 u48 48) u63 63) u127 127),Z1787,Z1787⟩,⟨(R Z2611 u122 122),Z7708,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4306,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1070 u93 93),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1954 102),(R (R Z5872 u63 63) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2877 u127 127),(R (R Z7846 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z538,(R (R Z4743 u14 14) u45 45),Z538,Z538⟩,⟨(R u84 Z1225 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6987,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z710 7),(R Z4879 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1555,Z1555⟩,⟨Z2334,(R (R Z7401 u28 28) u92 92),Z2334,Z2334⟩,Z3528⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3868,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z894 84),(R (R (R Z5028 u14 14) u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,Z5804,Z1817,Z1817⟩,⟨(R Z2664 u116 116),(R (R Z7742 u28 28) u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4366 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1110,(R (R (R Z5291 u45 45) u63 63) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2929 u116 116)⟩,⟨⟨Z564,Z4780,Z564,Z564⟩,⟨(R u121 Z1271 121),Z5437,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R (R Z7043 u28 28) u92 92),Z2216,Z2216⟩,Z3351⟩,⟨⟨(R u71 Z748 71),Z4898,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z5578 u93 93),Z1614,Z1614⟩,⟨Z2440,Z7471,Z2440,Z2440⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33532 ok33532)
