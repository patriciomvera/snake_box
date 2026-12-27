import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21551 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026926280237154356) (lf 155653) (lf 155653)) (node (lf 15637815461) (lf 1130514568956166192) (lf 15637815461) (lf 15637815461)) (node (lf 186922681647172) (lf 7674638258362913259556) (lf 186922681647172) (lf 186922681647172)) (lf 3424567)) (node (node (lf 1269899) (lf 123159932780602) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1044909887320227848) (lf 12148170915) (lf 12148170915)) (lf 123709958095056) (lf 116557561364504)) (node (node (lf 46732801122309) (lf 16644784218) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953551024) (lf 1071933684510556172) (lf 12953551024) (lf 12953551024)) (lf 9224444023324234301610) (lf 1835147)) (node (node (lf 8117414155484147122316) (lf 134700241190934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8634058124478159274122) (lf 91269531746326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905708437736) (lf 2031640))) (node (node (node (lf 1335435) (lf 119858847760436) (lf 1335435) (lf 1335435)) (node (lf 1053937981860438154) (lf 1130534361105285182) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134423) (lf 114360350015526) (lf 14430134423) (lf 14430134423)) (lf 3195211)) (node (node (lf 7527046286980976582794) (lf 1835200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (lf 1603338648727339076) (lf 136349911965724)) (node (node (lf 84022336846697872777953286) (lf 1130488177992351752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289283) (lf 7010456383720266088468) (lf 117111747289283) (lf 117111747289283)) (lf 131407344681134) (lf 819749693805658136)) (node (node (lf 1335331) (lf 16845586458) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 130851950936086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3514795) (lf 954848888547131420))) (node (node (node (lf 9463472261) (lf 12886392886) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 5534653800828964536328) (lf 130304007577765) (lf 130304007577765)) (node (lf 136353804878024) (lf 909834881834975288) (lf 136353804878024) (lf 136353804878024)) (lf 3375461)) (node (node (lf 3288473613) (lf 1117019164847685704) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 6493929530858903093260) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892455) (lf 123157517230134)) (node (node (lf 31337759285257) (lf 1130488178260787212) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 765693304271880212) (lf 57729796874309) (lf 57729796874309)) (lf 1666396739890462770) (lf 12214255640)) (node (node (lf 55528894341157) (lf 138004682096672) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 8781415875692177211418) (lf 14966972619) (lf 14966972619)) (lf 3227927) (lf 126454307012636))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 5682272789415183171592) (lf 12819226791) (lf 12819226791)) (node (lf 15101305037) (lf 111063828348996) (lf 15101305037) (lf 15101305037)) (lf 3252619)) (node (node (lf 1812111379) (lf 1117018066141347924) (lf 1812111379) (lf 1812111379)) (node (lf 12685058205) (lf 882782497342226444) (lf 12685058205) (lf 12685058205)) (lf 16712016103) (lf 918844284475113544)) (node (node (lf 119857170497674) (lf 1130494775867523092) (lf 119857170497674) (lf 119857170497674)) (node (lf 58829979639883) (lf 693636808134836246) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056518695862450) (lf 954875276826345496)) (node (node (lf 1324087979878400006) (lf 1130514568285077542) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1008921229322158224) (lf 114354578456608) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195179) (lf 117659287601196)))) (node (node (node (node (lf 548883) (lf 7822338320538517733428) (lf 548883) (lf 548883)) (node (lf 127555161342116) (lf 138001460478008) (lf 127555161342116) (lf 127555161342116)) (node (lf 186922681532436) (lf 936838887815708708) (lf 186922681532436) (lf 186922681532436)) (lf 3309881)) (node (node (lf 42334217805837) (lf 15435874362) (lf 42334217805837) (lf 42334217805837)) (node (lf 819754100241744018) (lf 91268592222216) (lf 819754100241744018) (lf 819754100241744018)) (lf 7181492323) (lf 16644136984)) (node (node (lf 99516339626117) (lf 2031840) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235326147) (lf 675621310113693716) (lf 15235326147) (lf 15235326147)) (lf 15906726093) (lf 1053968765970890854)) (node (node (lf 4228128799) (lf 1130514567211335702) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 882787994900561942) (lf 42336231399437) (lf 42336231399437)) (lf 2056413) (lf 6715425576528734748700))) (node (node (node (lf 1597603) (lf 128654940913716) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 16443375696) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101255893) (lf 11408965674) (lf 15101255893) (lf 15101255893)) (lf 3293521)) (node (node (lf 1187975) (lf 15705047146) (lf 1187975) (lf 1187975)) (node (lf 65424767508503) (lf 130851011411976) (lf 65424767508503) (lf 65424767508503)) (lf 128108474425541) (lf 963864887586111532)) (node (node (lf 100065692762246) (lf 1130496974085505032) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377215173) (lf 738671705165398036) (lf 125908377215173) (lf 125908377215173)) (lf 7449944145) (lf 11543085080)) (node (node (lf 11208532131) (lf 1130534358689366042) (lf 11208532131) (lf 11208532131)) (node (lf 8707854107422429315212) (lf 738675003700281370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260681) (lf 981890282352754716))) (node (node (node (lf 10000375941) (lf 112162400469046) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 76974940848136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 13959299128) (lf 52232909840411) (lf 52232909840411)) (lf 3506533)) (node (node (lf 3288604689) (lf 1117009269511323724) (lf 3288604689) (lf 3288604689)) (node (lf 1405154423445291032) (lf 8191029985643268849676) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 9076870068535266394278) (lf 136351656763446)) (node (node (lf 50031738724379) (lf 1130496974353940492) (lf 50031738724379) (lf 50031738724379)) (node (lf 1477237857751474244) (lf 855765297222058004) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 2007251) (lf 109964048269336)) (node (node (lf 125905692565667) (lf 134701180715044) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448841) (lf 1044919782925074458) (lf 5436448841) (lf 5436448841)) (lf 3293467) (lf 864791195556429868))) (node (node (node (lf 9739988966106397196292) (lf 119859653066810) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 675614714654539784) (lf 1450033) (lf 1450033)) (node (lf 14832738461) (lf 127558247841886) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 12013707411) (lf 16644735060) (lf 12013707411) (lf 12013707411)) (node (lf 1432179320012849182) (lf 8560027917512914272268) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 16712016073) (lf 136352864755784)) (node (node (lf 15944730714125) (lf 1130507970007253012) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206509478091) (lf 7674539171474529533974) (lf 129206509478091) (lf 129206509478091)) (lf 2007221) (lf 136353669611544)) (node (node (lf 12282290339) (lf 1130500274902138922) (lf 12282290339) (lf 12282290339)) (node (lf 6107603027) (lf 13959299104) (lf 6107603027) (lf 6107603027)) (lf 3457325) (lf 126455380754476)))) (node (node (node (node (lf 1138821) (lf 112162266251316) (lf 1138821) (lf 1138821)) (node (lf 127555161325704) (lf 138002668585016) (lf 127555161325704) (lf 127555161325704)) (node (lf 14832803989) (lf 7674728330355460833316) (lf 14832803989) (lf 14832803989)) (lf 3473723)) (node (node (lf 81000834017453136398098442) (lf 13423345736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112869908) (lf 909801896486043656) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15369789603) (lf 819740903416971292)) (node (node (lf 810733704834072708) (lf 128658162139236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 82473304375316) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 136355146457194)) (node (node (lf 6375596059) (lf 137999044313114) (lf 6375596059) (lf 6375596059)) (node (lf 121510062301387) (lf 1071939182068695062) (lf 121510062301387) (lf 121510062301387)) (lf 1941693) (lf 1116991674103791644))) (node (node (node (lf 1409359877) (lf 981884780365168694) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458404) (lf 16846225512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16711950551) (lf 114360618450986) (lf 16711950551) (lf 16711950551)) (lf 3473749)) (node (node (lf 1695883) (lf 1117009269242888264) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 6051198665889813790732) (lf 105015642841255) (lf 105015642841255)) (lf 130307766132901) (lf 963869285364187188)) (node (node (lf 18143619768341) (lf 1130507969201946632) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182341) (lf 882786895388737556) (lf 125908377182341) (lf 125908377182341)) (lf 7449747505) (lf 954862082686615576)) (node (node (lf 11476983971) (lf 138000520839200) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 855768595756744730) (lf 6376005711) (lf 6376005711)) (lf 3244301) (lf 1008918477186629660))) (node (node (node (lf 13221666949) (lf 1117010367546572854) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 5534689829625983565832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224371956933029609626) (lf 936859778536783928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359083)) (node (node (lf 11879456909) (lf 125358016593996) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 693631312187310092) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1108016365720846502) (lf 116557561364538)) (node (node (lf 85232590831888008332066826) (lf 1130514566540247052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128106595131529) (lf 936830091722686484) (lf 128106595131529) (lf 128106595131529)) (lf 2023635) (lf 918844280247222296)) (node (node (lf 15369347237) (lf 1130514568150859812) (lf 15369347237) (lf 15369347237)) (node (lf 123709085573321) (lf 127553684439066) (lf 123709085573321) (lf 123709085573321)) (lf 3211553) (lf 12886310956))) (node (node (node (lf 13490004101) (lf 136352864206906) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 8559964864919107715080) (lf 12953460909) (lf 12953460909)) (lf 123710025195727) (lf 94567328481304)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (node (lf 12886466734) (lf 8560054939110678544396) (lf 12886466734) (lf 12886466734)) (lf 1630363545429098570) (lf 136353670062164)) (node (node (lf 86322065875085) (lf 1130525562193559572) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439491) (lf 882787994900365334) (lf 120410416439491) (lf 120410416439491)) (lf 7986667575) (lf 14630469656)) (node (node (lf 8486322024707295297670) (lf 1130514568553513002) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 1044949469739221024) (lf 14295916739) (lf 14295916739)) (lf 3244337) (lf 7822239241346715402292)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 1130514569895690302) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1761367) (lf 1044926379994841126) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 112711552966797) (lf 14362869846) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 1071931485487300616) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15772442819) (lf 954848892238331932)) (node (node (lf 7822230220957683957892) (lf 16644915306) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 46734143692805) (lf 6051225691885624573972) (lf 46734143692805) (lf 46734143692805)) (lf 131407411994799) (lf 85765799510040)) (node (node (lf 10625473221738958618640) (lf 1130500273828397082) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130306155323589) (lf 7674728322658879438870) (lf 130306155323589) (lf 130306155323589)) (lf 3195139) (lf 7822239228152575868956))) (node (node (node (lf 2483134469) (lf 900825490804768822) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1130525566220091472) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711852233) (lf 1071953475719856176) (lf 16711852233) (lf 16711852233)) (lf 3408215)) (node (node (lf 927837190414745734) (lf 15034024008) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 135802505322647) (lf 81373255860236) (lf 135802505322647) (lf 135802505322647)) (lf 9003074085041039229092) (lf 900819990092513334)) (node (node (lf 31338296188951) (lf 1130525561388253192) (lf 31338296188951) (lf 31338296188951)) (node (lf 8412670170696942895236) (lf 738671706507608084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 663601) (lf 1035926877187244056)) (node (node (lf 15235113123) (lf 2056224) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 90170288537626) (lf 7449862223) (lf 7449862223)) (lf 3244303) (lf 1117010365801742364))) (node (node (node (lf 73735) (lf 1035951071812173878) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 7231790284410349322248) (lf 16040468655) (lf 16040468655)) (node (lf 14832853205) (lf 1071984262045827128) (lf 14832853205) (lf 14832853205)) (lf 3482023)) (node (node (lf 14027202705) (lf 16644669516) (lf 14027202705) (lf 14027202705)) (node (lf 12953559221) (lf 738667307118886924) (lf 12953559221) (lf 12953559221)) (lf 7047274569) (lf 128652189450298)) (node (node (lf 120407060603027) (lf 1130485979774369812) (lf 120407060603027) (lf 120407060603027)) (node (lf 1044949476249731208) (lf 7674728321559367811092) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2056371) (lf 1026930672914726936)) (node (node (lf 125906229502117) (lf 1130500274633703462) (lf 125906229502117) (lf 125906229502117)) (node (lf 123709085524113) (lf 1044931877552914464) (lf 123709085524113) (lf 123709085524113)) (lf 3227943) (lf 1008922876306948140))) (node (node (node (lf 221195) (lf 13690830906) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 747672307484590088) (lf 3691421747) (lf 3691421747)) (lf 123160269340878) (lf 9328607256)) (node (node (lf 29139004497941) (lf 15034171482) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115624304816) (lf 9395699724) (lf 106115624304816) (lf 106115624304816)) (lf 131407411962027) (lf 136354072715354)) (node (node (lf 846763051944411276) (lf 1130493676490096662) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8043708269824413548682) (lf 1044917583901622294) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781975) (lf 15301640216)) (node (node (lf 11879637129) (lf 1130534359763107882) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 765702100364902436) (lf 14430134419) (lf 14430134419)) (lf 3473717) (lf 954862082686664756))))) (node (node (node (node (node (lf 286725) (lf 1053947878001426484) (lf 286725) (lf 286725)) (node (lf 15637717129) (lf 1130517867491098672) (lf 15637717129) (lf 15637717129)) (node (lf 186922681647124) (lf 8560081973902582349860) (lf 186922681647124) (lf 186922681647124)) (lf 3178809)) (node (node (lf 1400971) (lf 14630469690) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 7231862342004387381256) (lf 12148170899) (lf 12148170899)) (lf 1859683) (lf 15033491480)) (node (node (lf 99516339626131) (lf 15302656100) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033730115) (lf 114358605185036) (lf 5033730115) (lf 5033730115)) (lf 9224435015574619766954) (lf 136354743804004)) (node (node (lf 990895282651824268) (lf 137998776074262) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1679437) (lf 8560036930209727168534) (lf 1679437) (lf 1679437)) (lf 2056427) (lf 774704901707366428))) (node (node (node (lf 1597579) (lf 15033860148) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 16443277380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14967038103) (lf 122056931524646) (lf 14967038103) (lf 14967038103)) (lf 3457357)) (node (node (lf 7527046286980775231620) (lf 15302393956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930791) (lf 114358336749576) (lf 34638441930791) (lf 34638441930791)) (lf 1603338648727339044) (lf 10470121500)) (node (node (lf 84023517438318590189256710) (lf 137997836353544) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840311491) (lf 7231817312605183361044) (lf 125907840311491) (lf 125907840311491)) (lf 131407076245678) (lf 123156845395992)) (node (node (lf 2617548835) (lf 1130514567479771162) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 7674755344256643710998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761) (lf 981870486714007580))) (node (node (node (lf 10000343173) (lf 1117002670965063734) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 5682227753418909384712) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354475983048) (lf 936856480001851448) (lf 136354475983048) (lf 136354475983048)) (lf 3391845)) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 7231799293808627335180) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 61029942616103) (lf 123157517262902)) (node (node (lf 31338296188937) (lf 137998104789004) (lf 31338296188937) (lf 31338296188937)) (node (lf 44535120437257) (lf 7231889370199221420052) (lf 44535120437257) (lf 44535120437257)) (lf 2023669) (lf 116553870163992)) (node (node (lf 11611185315) (lf 1130494776941264932) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 882790193923817498) (lf 16040714443) (lf 16040714443)) (lf 3277079) (lf 128653330300956))) (node (node (node (lf 1368199) (lf 128655075131446) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 675614713043927048) (lf 16040452263) (lf 16040452263)) (node (lf 15101304989) (lf 114362363281476) (lf 15101304989) (lf 15101304989)) (lf 3449251)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 9395503116) (lf 12684992669) (lf 12684992669)) (lf 15638257865) (lf 963880280480464968)) (node (node (lf 1286173) (lf 1130496974890811412) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 6493947550754970746902) (lf 58829979607107) (lf 58829979607107)) (lf 2040053) (lf 123158993141784)) (node (node (lf 1324114368157466630) (lf 1130517866820010022) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1008921229187940496) (lf 127550328602656) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244331) (lf 1035951071141085228)))) (node (node (node (node (lf 548899) (lf 7896125296833490157620) (lf 548899) (lf 548899)) (node (lf 1044931881714614408) (lf 2007096) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295916741) (lf 1044925280483213348) (lf 14295916741) (lf 14295916741)) (lf 3359035)) (node (node (lf 80999653353768227677749252) (lf 15704342586) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 8781415865796572561416) (lf 1482805) (lf 1482805)) (lf 15504023779) (lf 1105944)) (node (node (lf 117108525670533) (lf 8634112179761805312100) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 6272568606372032331796) (lf 14161633475) (lf 14161633475)) (lf 15906726061) (lf 136354878021734)) (node (node (lf 6375612447) (lf 1130517865746268182) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 10066788374) (lf 44535388872717) (lf 44535388872717)) (lf 2056381) (lf 864790094971043868))) (node (node (node (lf 7158066364012550996100) (lf 16644472884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 16846028880) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150857) (lf 936842186350592042) (lf 14430150857) (lf 14430150857)) (lf 3375445)) (node (node (lf 1433745) (lf 2031808) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 7674755336560062316552) (lf 34638307581975) (lf 34638307581975)) (lf 128108474425509) (lf 1053936880133685292)) (node (node (lf 117657878806662) (lf 1130500272620437512) (lf 117657878806662) (lf 117657878806662)) (node (lf 125908377247941) (lf 765693303332274196) (lf 125908377247941) (lf 125908377247941)) (lf 7449944113) (lf 98959939239960)) (node (node (lf 11476967587) (lf 137999715434528) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898083468) (lf 747682203089240090) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293449) (lf 1053947876390813724))) (node (node (node (lf 11074117765) (lf 8486457137089800208438) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 7453115184498247565320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610245001371) (lf 14898937912) (lf 122610245001371) (lf 122610245001371)) (lf 3539301)) (node (node (lf 5436088337) (lf 1117010369022967884) (lf 5436088337) (lf 5436088337)) (node (lf 171527639580696) (lf 6051225687487578062860) (lf 171527639580696) (lf 171527639580696)) (lf 1071984270166999206) (lf 136351656796214)) (node (node (lf 50031738740763) (lf 1130500272888872972) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101532530700077006856) (lf 882786895388934164) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007219) (lf 125357211287576)) (node (node (lf 125906229436579) (lf 137999715598372) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396576851988690042896) (lf 107762474844186) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3440925) (lf 8486322023603420708908))) (node (node (node (lf 9740205138888510980100) (lf 128655746220090) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167129056116752) (lf 7231799291609604079624) (lf 167129056116752) (lf 167129056116752)) (node (lf 1826911) (lf 130856782774366) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (node (lf 174826577149982) (lf 747674507715854348) (lf 174826577149982) (lf 174826577149982)) (lf 1117020816129425608) (lf 13422878792)) (node (node (lf 18143888187405) (lf 16845537300) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 8781343815899115896854) (lf 120410282221763) (lf 120410282221763)) (lf 2023543) (lf 14227767320)) (node (node (lf 12282355879) (lf 138000118251562) (lf 12282355879) (lf 12282355879)) (node (lf 6107619411) (lf 14898937888) (lf 6107619411) (lf 6107619411)) (lf 3522861) (lf 128654404042796)))) (node (node (node (node (lf 1204357) (lf 7896161325630509187124) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 138003608223800) (lf 1400875) (lf 1400875)) (node (lf 14295802005) (lf 114360215797796) (lf 14295802005) (lf 14295802005)) (lf 3244351)) (node (node (lf 112709673787525) (lf 123158994092108) (lf 112709673787525) (lf 112709673787525)) (node (lf 1387137825643986964) (lf 936823494652919816) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772475619) (lf 85771235573788)) (node (node (lf 954848892909928580) (lf 16644866148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412161093) (lf 7674521155976508391444) (lf 46734412161093) (lf 46734412161093)) (lf 1067481769849749676) (lf 15704612970)) (node (node (lf 4228112407) (lf 1130493676758532122) (lf 4228112407) (lf 4228112407)) (node (lf 130306155323595) (lf 8560145016600784257046) (lf 130306155323595) (lf 130306155323595)) (lf 1810621) (lf 98966515908636))) (node (node (node (lf 2483101701) (lf 123157516599350) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 16846274670) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711868617) (lf 130853293113386) (lf 16711868617) (lf 16711868617)) (lf 3490133)) (node (node (lf 1433735) (lf 116561655005256) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 6272559594774731063308) (lf 105015642841239) (lf 105015642841239)) (lf 128108474179749) (lf 136351522545716)) (node (node (lf 13745439023113) (lf 16845438984) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172896167502018) (lf 9932374036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 860241) (lf 963869282075574296)) (node (node (lf 12013854883) (lf 16442130464) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 882790193923620890) (lf 7449747535) (lf 7449747535)) (lf 3293453) (lf 8412670146501176623132))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 5682263782215928414216) (lf 11879702699) (lf 11879702699)) (node (lf 9224362949183415074970) (lf 1071967769371164728) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3441003)) (node (node (lf 14026940557) (lf 1117019165116121164) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 7010456379322219577356) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1908841) (lf 117657073008698)) (node (node (lf 85232590957989897477251082) (lf 1130517865075179532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15638077641) (lf 1044916484390191124) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 954873077803057176)) (node (node (lf 12148056197) (lf 1130525563267301412) (lf 12148056197) (lf 12148056197)) (node (lf 123709085556937) (lf 91263223513120) (lf 123709085556937) (lf 123709085556937)) (lf 3244321) (lf 109962706092076))) (node (node (node (lf 13490069641) (lf 13422362682) (lf 13490069641) (lf 13490069641)) (node (lf 12953460881) (lf 8781325793804024987656) (lf 12953460881) (lf 12953460881)) (lf 123710025162959) (lf 98965106622488)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550638) (lf 792710503989641228) (lf 105565935550638) (lf 105565935550638)) (lf 1630363545429098538) (lf 14228185172)) (node (node (lf 103914386186389) (lf 1130534358286712852) (lf 103914386186389) (lf 103914386186389)) (node (lf 129206509461699) (lf 10066591766) (lf 129206509461699) (lf 129206509461699)) (lf 16712130791) (lf 1835032)) (node (node (lf 11879637157) (lf 1130517867088445482) (lf 11879637157) (lf 11879637157)) (node (lf 14295916691) (lf 1071971067906097184) (lf 14295916691) (lf 14295916691)) (lf 3375413) (lf 7896026217641687826484)))) (node (node (node (node (lf 1335431) (lf 8412679166894570913844) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1130517868430622782) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1540295950055694418) (lf 1071947978161717286) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3408201)) (node (node (lf 6346382602072256233604) (lf 123159933616218) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675319574676) (lf 104462731952136) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15772442787) (lf 963856091493089308)) (node (node (lf 954862087519248516) (lf 1130480481410842632) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 55531042086981) (lf 6125012668180596998164) (lf 55531042086981) (lf 55531042086981)) (lf 131407344877774) (lf 1026906483658555416)) (node (node (lf 10625473221738958618640) (lf 137999044509722) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724033677) (lf 114359276273686) (lf 114912724033677) (lf 114912724033677)) (lf 3252619) (lf 8486322014807327686684))) (node (node (node (lf 4630618117) (lf 918839889314283574) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 1130534362313244752) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711950537) (lf 7674728336952530599984) (lf 16711950537) (lf 16711950537)) (lf 3277151)) (node (node (lf 1187857) (lf 1117018065336041544) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 5682272791614206427148) (lf 855784546461073558) (lf 855784546461073558)) (lf 9003056068993060733092) (lf 918834388870463542)) (node (node (lf 31337759301641) (lf 1130534357481406472) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172895966150788) (lf 7231862348601457147924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 136351521865752)) (node (node (lf 8338730055520019054755) (lf 138002265882656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448523) (lf 91269800181786) (lf 14027448523) (lf 14027448523)) (lf 3260687) (lf 119857237147676))) (node (node (node (lf 188423) (lf 15033876534) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 81372987424776) (lf 11745452199) (lf 11745452199)) (node (lf 14832853197) (lf 107764890763326) (lf 14832853197) (lf 14832853197)) (lf 3359091)) (node (node (lf 936845489248239752) (lf 119860995244116) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953559213) (lf 765688905285763084) (lf 12953559213) (lf 12953559213)) (lf 7047258185) (lf 16644137018)) (node (node (lf 85772310036618) (lf 1130488178797658132) (lf 85772310036618) (lf 85772310036618)) (node (lf 1663051) (lf 114359142055956) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 1053952271081603096)) (node (node (lf 125905692565637) (lf 137999849816102) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229322191048) (lf 1071953475719790624) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260711) (lf 1117009267363840044))) (node (node (node (lf 352267) (lf 123159530078266) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 74770549047304) (lf 3959857203) (lf 3959857203)) (lf 122610177982670) (lf 109960223064088)) (node (node (lf 46731190542357) (lf 125358956118106) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953567420) (lf 909804095509299212) (lf 12953567420) (lf 12953567420)) (lf 129207851638955) (lf 125359359058020)) (node (node (lf 990878240020267148) (lf 1130494776001740822) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634004080183119200394) (lf 6272631657866327261206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781943) (lf 136354877718552)) (node (node (lf 15637815463) (lf 138000520904752) (lf 15637815463) (lf 15637815463)) (node (lf 14698569923) (lf 7674611236765148987428) (lf 14698569923) (lf 14698569923)) (lf 3506485) (lf 900825490670551092))))) (node (node (node (node (node (lf 548869) (lf 12886376500) (lf 548869) (lf 548869)) (node (lf 15637815433) (lf 1130525564072607792) (lf 15637815433) (lf 15637815433)) (node (lf 1531270608053633044) (lf 882795691481956388) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227961)) (node (node (lf 1663115) (lf 1835066) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 90169080578056) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 125353386082328)) (node (node (lf 117108525670547) (lf 15436873830) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 127552744914956) (lf 13624713411) (lf 13624713411)) (lf 9224444022773874507946) (lf 15301927012)) (node (node (lf 2214846491) (lf 1130507970141470742) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 6494019608349008805910) (lf 44535388921925) (lf 44535388921925)) (lf 2056411) (lf 1008900885000323100))) (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 16845930564) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577650839) (lf 792726996664057898) (lf 16577650839) (lf 16577650839)) (lf 3178833)) (node (node (lf 9961593097067841011718) (lf 15436611686) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638441930775) (lf 122054918258696) (lf 34638441930775) (lf 34638441930775)) (lf 1603336999258325028) (lf 819749699509993516)) (node (node (lf 84023517546408279781031942) (lf 1130493675550572552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182403) (lf 84672327663636) (lf 125908377182403) (lf 125908377182403)) (lf 1076488969238724782) (lf 1026915279751708696)) (node (node (lf 2885984291) (lf 1130517866014703642) (lf 2885984291) (lf 2885984291)) (node (lf 8707800064226900869260) (lf 8191291199919214952470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529) (lf 1053928081825677340))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 6124949611188743929864) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354475966664) (lf 1071964470836232248) (lf 136354475966664) (lf 136354475966664)) (lf 3424613)) (node (node (lf 3288473609) (lf 128656283091016) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 7453160222693544607756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400242012188368994) (lf 1026920779927552054)) (node (node (lf 1269787) (lf 1130493675819008012) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 792714902036152340) (lf 57729259970569) (lf 57729259970569)) (lf 2056437) (lf 16643473432)) (node (node (lf 12148056227) (lf 1130496975964553252) (lf 12148056227) (lf 12148056227)) (node (lf 16040845519) (lf 10335223834) (lf 16040845519) (lf 16040845519)) (lf 3293463) (lf 16644276252))) (node (node (node (lf 1122313) (lf 16644489270) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 6124994647185017716744) (lf 16040583343) (lf 16040583343)) (node (lf 14832804045) (lf 127556503011396) (lf 14832804045) (lf 14832804045)) (lf 3187075)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (node (lf 864795044384964764) (lf 738667308461096972) (lf 864795044384964764) (lf 864795044384964764)) (lf 16712016101) (lf 123158725189704)) (node (node (lf 18143888236565) (lf 1130500273425743892) (lf 18143888236565) (lf 18143888236565)) (node (lf 99739700883462732043010058) (lf 7010456384819777716246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007269) (lf 1026932871938015256)) (node (node (lf 1324114369164140550) (lf 1130525563401519142) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1728595) (lf 130849266139168) (lf 1728595) (lf 1728595)) (lf 3309867) (lf 15033794604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412634130898297126964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 2056248) (lf 127554490237064) (lf 127554490237064)) (node (lf 14295916693) (lf 1071946878650089508) (lf 14295916693) (lf 14295916693)) (lf 3391803)) (node (node (lf 81000833945388945089052676) (lf 2031674) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 882780298319167496) (lf 31339638464533) (lf 31339638464533)) (lf 15772459235) (lf 774704907143184412)) (node (node (lf 117110136348821) (lf 1117019166726733924) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 675621311724306452) (lf 15235375299) (lf 15235375299)) (lf 15906676941) (lf 15436144742)) (node (node (lf 2080595991) (lf 1130525562327777302) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104460) (lf 936831191234314262) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007229) (lf 7896017197248293535772))) (node (node (node (lf 1089541) (lf 105565330554934) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 16443490398) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711868629) (lf 1044928579018096682) (lf 16711868629) (lf 16711868629)) (lf 3391829)) (node (node (lf 1695889) (lf 1008918480139419720) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 8191291192222633558024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 125909316706469) (lf 136350985707564)) (node (node (lf 963870385950048390) (lf 134699301666824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747289221) (lf 81367618813972) (lf 117111747289221) (lf 117111747289221)) (lf 909393) (lf 900818886352863256)) (node (node (lf 12013838499) (lf 137999849668640) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 765696601867157530) (lf 1695823) (lf 1695823)) (lf 3178765) (lf 12886179868))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 7674476113383164837896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224371956933029675210) (lf 15570108472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359079)) (node (node (lf 5436219409) (lf 15034056780) (lf 5436219409) (lf 5436219409)) (node (lf 171527639564312) (lf 6125012663782550487052) (lf 171527639564312) (lf 171527639564312)) (lf 1108013067185963174) (lf 12214919222)) (node (node (lf 50031738707987) (lf 1130507969470382092) (lf 50031738707987) (lf 50031738707987)) (node (lf 114912455598217) (lf 9932570644) (lf 114912455598217) (lf 114912455598217)) (lf 2056439) (lf 126456722931736)) (node (node (lf 12148121765) (lf 1130507971080994852) (lf 12148121765) (lf 12148121765)) (node (lf 114912858317001) (lf 111061009776666) (lf 114912858317001) (lf 114912858317001)) (lf 3490077) (lf 105564659466284))) (node (node (node (lf 9740205143286557491204) (lf 1572922) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702701) (lf 82472499068936) (lf 11879702701) (lf 11879702701)) (node (lf 12913148743045081579550) (lf 130857453863016) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 85770966892568)) (node (node (lf 10403111059) (lf 15034138710) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372719) (lf 7674593209172499939340) (lf 106115691372719) (lf 106115691372719)) (lf 1925227) (lf 13422911560)) (node (node (lf 1279038238836817932) (lf 1130514567077117972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129206375243971) (lf 82467130441750) (lf 129206375243971) (lf 129206375243971)) (lf 7986798679) (lf 136353803845656)) (node (node (lf 15503581351) (lf 1130507971483648042) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 15570108448) (lf 14430150867) (lf 14430150867)) (lf 3178801) (lf 16644407340)))) (node (node (node (node (lf 1335429) (lf 8412670159695316156468) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 138004682096696) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 765703199876530214) (lf 121510330671253) (lf 121510330671253)) (lf 3277119)) (node (node (lf 112710479126669) (lf 13691781196) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387139475112755220) (lf 999873890375630856) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15504007363) (lf 105563585478663)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 55530505183301) (lf 8559964871516177481748) (lf 55530505183301) (lf 55530505183301)) (lf 7449960551) (lf 2031751)) (node (node (lf 6375596055) (lf 1130494776270176282) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082829) (lf 107762206408726) (lf 114912724082829) (lf 114912724082829)) (lf 1126034063100707004) (lf 7379517370382741323804))) (node (node (node (lf 4630585349) (lf 1053942375476838454) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 1130517869235929162) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101239497) (lf 11811618864) (lf 15101239497) (lf 15101239497)) (lf 3539285)) (node (node (lf 1695879) (lf 117661166649416) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 666609714423037964) (lf 105015642742935) (lf 105015642742935)) (lf 130307497435301) (lf 136351522578484)) (node (node (lf 31337759301653) (lf 1130514566271811592) (lf 31337759301653) (lf 31337759301653)) (node (lf 7822338331541218279556) (lf 1044916484389994516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 860209) (lf 123157382332440)) (node (node (lf 15235080355) (lf 16844783648) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 10335027226) (lf 6375989323) (lf 6375989323)) (lf 3162383) (lf 1117009266290098204))) (node (node (node (lf 7231862348606289805445) (lf 8486484158687564480566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 666607513789169672) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956382669815962) (lf 999913472794427448) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457387)) (node (node (lf 11879456905) (lf 126457528238156) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371814563866) (lf 7231817308207136849932) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 7047274597) (lf 15032860679)) (node (node (lf 85232590957988797898440714) (lf 1130525561656688652) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14027399305) (lf 1071938082557067284) (lf 14027399305) (lf 14027399305)) (lf 2056419) (lf 981894675969933336)) (node (node (lf 15369412773) (lf 1130534359360454692) (lf 15369412773) (lf 15369412773)) (node (lf 114912724066449) (lf 96760781733920) (lf 114912724066449) (lf 114912724066449)) (lf 3277089) (lf 1008918478260371500))) (node (node (node (lf 900799099506311300) (lf 123158993141818) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 693629111553441800) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610245099727) (lf 98965375057944)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819284142) (lf 8560081960708442816524) (lf 12819284142) (lf 12819284142)) (lf 131407546245347) (lf 123159664713814)) (node (node (lf 103914386186381) (lf 1130488178931875862) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314800843) (lf 936831191234117654) (lf 129207314800843) (lf 129207314800843)) (lf 16712130775) (lf 1035953265466703896)) (node (node (lf 11208532105) (lf 1130525563669954602) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 1071984262045827104) (lf 14698602707) (lf 14698602707)) (lf 3391797) (lf 8412535051706494795828)))) (node (node (node (node (lf 1597575) (lf 1117010367412355124) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 1130525565012131902) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1540295949585891350) (lf 8560145025396877279270) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3457353)) (node (node (lf 7526974222789667537028) (lf 14631305306) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 107761266884616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8634112179769926238370) (lf 1026906486276390940)) (node (node (lf 1237015) (lf 1130484879457419272) (lf 1237015) (lf 1237015)) (node (lf 112713432342723) (lf 6272586620770541846548) (lf 112713432342723) (lf 112713432342723)) (lf 131407344877742) (lf 136349911056408)) (node (node (lf 1297054836638056464) (lf 1130507970409906202) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 130306155323533) (lf 122055857782806) (lf 130306155323533) (lf 130306155323533)) (lf 3293443) (lf 105563585724444))) (node (node (node (lf 2483200005) (lf 1035933479626129462) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 1130534363252768862) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159665344712) (lf 1044939574134423608) (lf 123159665344712) (lf 123159665344712)) (lf 3318163)) (node (node (lf 1140957193) (lf 125357748158536) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 6051207673089068548108) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9003074083391570215076) (lf 954863185889493046)) (node (node (lf 18143619751945) (lf 1130484879725854732) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172896167501956) (lf 747678905762365460) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 12080021528)) (node (node (lf 1351717) (lf 138002668584992) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 765696602806763546) (lf 14966989007) (lf 14966989007)) (lf 3293455) (lf 15033663516))) (node (node (node (lf 319495) (lf 8486529194683838267446) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 7674512142180183867400) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 114361960628286) (lf 14832853149) (lf 14832853149)) (lf 3506547)) (node (node (lf 1204243) (lf 1026943874570682452) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 76969572302860) (lf 12953559197) (lf 12953559197)) (lf 15638257893) (lf 16644571275)) (node (node (lf 119857237680266) (lf 137998641659924) (lf 119857237680266) (lf 119857237680266)) (node (lf 50032947060803) (lf 127553281785876) (lf 50032947060803) (lf 50032947060803)) (lf 1859763) (lf 136352864206872)) (node (node (lf 125906229436549) (lf 1130507971215212582) (lf 125906229436549) (lf 125906229436549)) (node (lf 941365585509941392) (lf 107756703383584) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309863) (lf 116559775957036))) (node (node (node (lf 614411) (lf 136353669611578) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 9127067656) (lf 3959873587) (lf 3959873587)) (lf 15101321425) (lf 109960491499544)) (node (node (lf 46732801155093) (lf 126458467762266) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624304816) (lf 936825693676175372) (lf 106115624304816) (lf 106115624304816)) (lf 9224444023324234498250) (lf 16644833415)) (node (node (lf 990895282651873428) (lf 1130496975025029142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8634058124478226456714) (lf 6493992586751244533782) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16577650871) (lf 15435874328)) (node (node (lf 15637733513) (lf 1130507971886301232) (lf 15637733513) (lf 15637733513)) (node (lf 14698569875) (lf 8560054952304818077732) (lf 14698569875) (lf 14698569875)) (lf 3522869) (lf 954868686199095348))))) (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (node (lf 96768164659336) (lf 1130534360165761072) (lf 96768164659336) (lf 96768164659336)) (node (lf 1531270608053633044) (lf 11006312484) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277113)) (node (node (lf 1155085) (lf 15301640250) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 747672308692598792) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 16644104216)) (node (node (lf 117110136283283) (lf 15705309290) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161584323) (lf 5682272796012252938260) (lf 14161584323) (lf 14161584323)) (lf 15906726117) (lf 15301959780)) (node (node (lf 2214846487) (lf 16845553686) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 765694403783507990) (lf 44535388921869) (lf 44535388921869)) (lf 2056429) (lf 94568469331996))) (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 16845979722) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 8560081977201117233194) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244369)) (node (node (lf 1187979) (lf 136355146891370) (lf 1187979) (lf 1187979)) (node (lf 31339772698647) (lf 127552476479496) (lf 31339772698647) (lf 31339772698647)) (lf 1603338648727093284) (lf 954857688331354156)) (node (node (lf 118209782145171) (lf 1130494775062216712) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840344261) (lf 8781343814799604269076) (lf 125907840344261) (lf 125907840344261)) (lf 909417) (lf 136350984929304)) (node (node (lf 2886000675) (lf 1130525562596212762) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898132620) (lf 8781695096670051434518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913) (lf 10469457948))) (node (node (node (lf 13221568645) (lf 1117004869988352054) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 7231754255613330292744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 13556596792) (lf 1794139) (lf 1794139)) (lf 3457381)) (node (node (lf 5435957257) (lf 16644636744) (lf 5435957257) (lf 5435957257)) (node (lf 31339772813337) (lf 7674521151578461880332) (lf 31339772813337) (lf 31339772813337)) (lf 1108016365787996386) (lf 1053942377691824182)) (node (node (lf 50029725442067) (lf 1130494775330652172) (lf 50029725442067) (lf 50029725442067)) (node (lf 57729796874249) (lf 7231916391796985692180) (lf 57729796874249) (lf 57729796874249)) (lf 2007267) (lf 475160)) (node (node (lf 15369281699) (lf 1130500274499485732) (lf 15369281699) (lf 15369281699)) (node (lf 1712209) (lf 936833390257569818) (lf 1712209) (lf 1712209)) (lf 3195163) (lf 1116991675177533484))) (node (node (node (lf 40133852209157) (lf 112163071557690) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715651750) (lf 6272568599774962565128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832803997) (lf 127557308317776) (lf 14832803997) (lf 14832803997)) (lf 3219847)) (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 7674584201973245181964) (lf 1564735) (lf 1564735)) (lf 15638241481) (lf 136352864723016)) (node (node (lf 18143888236557) (lf 137998641856532) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410416455883) (lf 84672461881366) (lf 120410416455883) (lf 120410416455883)) (lf 2007253) (lf 1026937269984591896)) (node (node (lf 10847144912192639614982) (lf 1130534359494672422) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839167571) (lf 936856480001851424) (lf 5839167571) (lf 5839167571)) (lf 3375405) (lf 125355869110316)))) (node (node (node (node (lf 1106053) (lf 1117004869854134324) (lf 1106053) (lf 1106053)) (node (lf 127555161342088) (lf 138002265882680) (lf 127555161342088) (lf 127555161342088)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (lf 3440955)) (node (node (lf 81000834017446539126980612) (lf 954873085050912840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869924) (lf 9127264264) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15369789635) (lf 810733704162213916)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (node (lf 1017928978064244931) (lf 7231799298206673846292) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 15906676909) (lf 15436177510)) (node (node (lf 4228112411) (lf 1130534358420930582) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 1044917583901818902) (lf 114912724082885) (lf 114912724082885)) (lf 1941725) (lf 8412526031313100505116))) (node (node (node (lf 872488965) (lf 918834384642457654) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 16846143582) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255881) (lf 1071950177184972842) (lf 15101255881) (lf 15101255881)) (lf 3424597)) (node (node (lf 1433739) (lf 1117004871196311624) (lf 1433739) (lf 1433739)) (node (lf 93696104730989123407855638) (lf 5534689831825006821388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 130307766132933) (lf 954862086377865268)) (node (node (lf 117659959222406) (lf 137997836550152) (lf 117659959222406) (lf 117659959222406)) (node (lf 125907840311429) (lf 855765297221861396) (lf 125907840311429) (lf 125907840311429)) (lf 909361) (lf 918833285130780696)) (node (node (lf 15235063971) (lf 138000118136864) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 84666153697306) (lf 5436465227) (lf 5436465227)) (lf 3195149) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 8486466144289054965814) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8190984947447971807240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224371956933029675162) (lf 15972810808) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408231)) (node (node (lf 9731940489) (lf 1117018065604477004) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 6272586616372495335436) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365787996326) (lf 12885377031)) (node (node (lf 85231410240267290920763402) (lf 16845471756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490495625) (lf 909808493555810324) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 1572888)) (node (node (lf 11611185285) (lf 16845668388) (lf 11611185285) (lf 11611185285)) (node (lf 123709085573325) (lf 114359544709146) (lf 123709085573325) (lf 123709085573325)) (lf 3178785) (lf 136350985044012))) (node (node (node (lf 9731907717) (lf 123158724673594) (lf 9731907717) (lf 9731907717)) (node (lf 12953460911) (lf 7674521149379438624776) (lf 12953460911) (lf 12953460911)) (lf 123710025195735) (lf 85771235328024)) (node (node (lf 12013723795) (lf 1117018066275565654) (lf 12013723795) (lf 12013723795)) (node (lf 12886466742) (lf 765688906225369100) (lf 12886466742) (lf 12886466742)) (lf 61030076604459) (lf 123159530496084)) (node (node (lf 1279039888305586188) (lf 1130517865612050452) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129207314784459) (lf 855766396733489174) (lf 129207314784459) (lf 129207314784459)) (lf 7986798647) (lf 14362001432)) (node (node (lf 15503646887) (lf 16845717546) (lf 15503646887) (lf 15503646887)) (node (lf 14698586323) (lf 15972810784) (lf 14698586323) (lf 14698586323)) (lf 3211569) (lf 7379517383576880857140)))) (node (node (node (node (lf 1597573) (lf 1117009267900710964) (lf 1597573) (lf 1597573)) (node (lf 10994520700901422022666) (lf 16845881406) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9003002017000365523092) (lf 11140530214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309887)) (node (node (lf 112710479093893) (lf 14228652116) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1044909887320424456) (lf 99517816152213) (lf 99517816152213)) (lf 15504007331) (lf 900805696709787676)) (node (node (lf 954862087049461892) (lf 16644882534) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042054213) (lf 8781325800401094754324) (lf 55531042054213) (lf 55531042054213)) (lf 131407411994831) (lf 2031755)) (node (node (lf 6375858207) (lf 1130496975293464602) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 7453367393773962166294) (lf 112713566560397) (lf 112713566560397)) (lf 3187075) (lf 7527091322972686172188))) (node (node (node (lf 1409392645) (lf 136351656132662) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1130525565817438282) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950549) (lf 1044931877552980016) (lf 16711950549) (lf 16711950549)) (lf 3359063)) (node (node (lf 1695919) (lf 119860189937736) (lf 1695919) (lf 1695919)) (node (lf 135802505322663) (lf 7010429357724455305228) (lf 135802505322663) (lf 135802505322663)) (lf 9003074085041039229124) (lf 100064886734902)) (node (node (lf 18143619768329) (lf 1130517864806744072) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412634141899923931268) (lf 6493992585651732906004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047094321) (lf 1026919677798285336)) (node (node (lf 12013887651) (lf 138001460477984) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 738675005042491418) (lf 7449731147) (lf 7449731147)) (lf 3211535) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 119858981978166) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 666607515399782408) (lf 12819243183) (lf 12819243183)) (node (lf 15101305051) (lf 1044949469739221048) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 14026940553) (lf 128656551526476) (lf 14026940553) (lf 14026940553)) (node (lf 1414162721943142426) (lf 84671790792716) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 57731273498697) (lf 15033524282)) (node (node (lf 85232590957989897410068490) (lf 1130534357749841932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638012041) (lf 107762072190996) (lf 15638012041) (lf 15638012041)) (lf 2056403) (lf 123158724673560)) (node (node (lf 15369281669) (lf 1130496976098770982) (lf 15369281669) (lf 15369281669)) (node (lf 123709085556881) (lf 936845484885409824) (lf 123709085556881) (lf 123709085556881)) (lf 3211559) (lf 112161729380396))) (node (node (node (lf 106507) (lf 136353132675130) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 693629113164054536) (lf 1466419) (lf 1466419)) (lf 123160269373646) (lf 100064886702104)) (node (node (lf 1220629) (lf 16644751446) (lf 1220629) (lf 1220629)) (node (lf 106115691421873) (lf 882782497342423052) (lf 106115691421873) (lf 106115691421873)) (lf 131407546245323) (lf 14362402902)) (node (node (lf 103914386137229) (lf 137998775877654) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314768067) (lf 999881586956828694) (lf 129207314768067) (lf 129207314768067)) (lf 16712130743) (lf 136354743484440)) (node (node (lf 15637733541) (lf 1130531061228175402) (lf 15637733541) (lf 15637733541)) (node (lf 14430134467) (lf 747687701855387684) (lf 14430134467) (lf 14430134467)) (lf 3424565) (lf 8486322028001467220020)))) (node (node (node (node (lf 1204363) (lf 117659824472116) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1130531062570352702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967038163) (lf 107763280150566) (lf 14967038163) (lf 14967038163)) (lf 3490121)) (node (node (lf 7527046280383705464964) (lf 125359359524964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319459988) (lf 7453367386077380771848) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1876069) (lf 1053928084040663068)) (node (node (lf 47832447000599) (lf 1130485978969063432) (lf 47832447000599) (lf 47832447000599)) (node (lf 125907571876035) (lf 693635710233821204) (lf 125907571876035) (lf 125907571876035)) (lf 1076488969238724782) (lf 10469212184)) (node (node (lf 1297054836638023696) (lf 16442933274) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 130305886822541) (lf 127553416003606) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 918820090991296540))) (node (node (node (lf 4630814725) (lf 136352328237110) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1130534363923857512) (lf 97318390243469) (lf 97318390243469)) (node (lf 136354475983060) (lf 13153894456) (lf 136354475983060) (lf 136354475983060)) (lf 3514795)) (node (node (lf 2214731789) (lf 8634112164368642523208) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161174) (lf 6272568601973985820684) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9003074085041038983332) (lf 981884783653765174)) (node (node (lf 31338296188949) (lf 1130485979237498892) (lf 31338296188949) (lf 31338296188949)) (node (lf 1646665) (lf 7231871355800711905300) (lf 1646665) (lf 1646665)) (lf 679987) (lf 1026920777309929496)) (node (node (lf 29140078338053) (lf 138003608223776) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040730831) (lf 93468823470106) (lf 16040730831) (lf 16040730831)) (lf 3162391) (lf 125354795368476))) (node (node (node (lf 1122439) (lf 125356540198966) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8781316786604770230280) (lf 16040452267) (lf 16040452267)) (node (lf 15101305045) (lf 127556100358206) (lf 15101305045) (lf 15101305045)) (lf 3539315)) (node (node (lf 1543675923) (lf 15034122324) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 855760899175350284) (lf 12685058221) (lf 12685058221)) (lf 136904835915977) (lf 1573003)) (node (node (lf 981870491076804746) (lf 1130493676355878932) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 58829979623499) (lf 8781695095570539806740) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 13422362648)) (node (node (lf 8412526040113556504708) (lf 16845684774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1008921229322190992) (lf 458784) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162411) (lf 1117010366875484204))) (node (node (node (lf 1155211) (lf 14227767354) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 936823494652723208) (lf 12282405043) (lf 12282405043)) (lf 15101305041) (lf 116557292929048)) (node (node (lf 46732801187861) (lf 128657491050586) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953567408) (lf 1044912086343680012) (lf 12953567408) (lf 12953567408)) (lf 9224444023324234498218) (lf 1835143)) (node (node (lf 990895282651873420) (lf 1130500273559961622) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8634058123378647646346) (lf 747680005273993238) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130793) (lf 15704342552)) (node (node (lf 11879620745) (lf 16845766704) (lf 11879620745) (lf 11879620745)) (node (lf 8043744303020015894674) (lf 792723698129174564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3408183) (lf 963875885453852724))))))
set_option maxRecDepth 524288 in
private def p21551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32bc0738cc31ad2256409e89768b67179431e85b292d301fc068823f1a51256e0d8825b044922a631e859c8eff004c020818302bd18b632b85ba8c17267466189848c03260c661899a8bcf19a431645df84f60a42215c27b05a50ab62ef8c9704d505760ae82ad0b160be469842c980ba160c66281e11a1e265a156c96902bb05742c18d3104e21faa0aec15d19050aa633085d9198905762c585450ab215342c182c90c1619ac2f382ad1ada0aa46618ce11aa20b0414d81ef0c0202042c2815d1aaa35442c585890a8a15542c381f303f6060c25c80870b0620a448881c104690aa61568cbb0552162c2a285590a9a160c4cd88630efe22a44c88a21028604fc160892112b632d40ff804301ca0a6403a812b0856045a454c5830b160c04454477f8b061dfa510c58b0a8a15642aa85870b0625a40f981fb13260a646b749699ada33aa300c51d1a4d0b5613d828e855b0aa466982d513390aa666982c90c1e198c30082a104fa35dc6618ce1130a25a450482a91af20ab24b4c2a119c2330c4c282a71411229e50c83b71441200e04085831ae90ab61508ce10a8a15342c189dd055a200c4e681f70b02229a401ccaf0ab2162c2a281bd05320a84670858301ce25a414688029af30a846708cb29aef0a846698ce1133935d61118d73804a32ba6b8c2a513d50b2666982c89adf20a425c81c11221334e1738583115232ce2c582fa85ab330c2ac854d0b060afc43142c98b1615142ac858305a60b5413e827b10520a6c14c8d51133a35b465982c9124132ce6b6858b03fe32ca304c0cb0795176e040858501ce05c40af42c985e201644cd8cd31322030c0a182c90c12181c31e86570b56176c0348cc5006626540f989929adb09946b5c2571a4d355666185590a9a160c1348d2704ca0bd46aa82c09ad304dc099895c9acf160c1328d65877e14826b1c99709de268a63fcc7f124135861e285209abf038c69d4d5d877e28aa6adc5830a4135661df80b89aaf130428e4d5583de14726a9c0cf1a4935460738cae927b35446a9893d02ca25026a9c16b02ce256a6a8c95d132205a44a1495f92be04c44bc4d4f9376061c4c44d3784f634da697cd2f12ea06144bb4d3f935e06140c38997198625f24a2cd3f128a25226a6c08304ba160c110822719e1352e2c2858306fa34cc1c1802f0119352602e8cc513dd351e0528cff1989351633085d89a8725f44b189291a8304cc0904d3f845e08ac4e24d3d8ba6169e33085a69a77016c0528d01024934e606680a49a6f0a3c0da82d29a6b19ac3054a31898628c2699c5850b0602141be894f072a28aa698c583115134be0c3818d1321251611489449a5b15642a682c105e916be2d7808e9a570a846624cd58a8233543204d298096026a67fccff0bb1349e519852f13fd349603f80410135348e03080751a43162c2c48d1f8082010c0c04ccd8776333268ec0c9018a248a68dc3b7144d34662dc80a49a2f01744ef4d158a6228aa689c3c108f534460f18d0f83420892686c1a703c5342e06589b0999b01fc2c2858319993426012822499870204661459b81c6324a2cbc05b018a04ec05285b50b72165c2cd85a30b82000603480010241341e2778a0e8bdf022c13585af8b5e199c2f74d05810a0eec05c4c9399260292681c6610b8134062e08cff8cc216e2649c5bb1926048267eccfd134e06544ba4cfd831a06444c64cfb80f201ec4cb4cf984c233aa67bc05b051a04d416481210c0616fe33285be99eb016c01980c3026e32fe03480a5197e168a679c25704e20bc2678c05d198133be09c8a1499db06340904ceb8b1632ca674c6670b8d32d62c58cb499cf02e41d68199014a32fc2e74ce58b0a338e040815c99c3162c1778cdf85ea095c1804cbb8ab215340308063058232ea66ec5970b4601a266dc1e10b86195c2ed4cd9824201a466bc5bf0cca168a66ac66b0cb5334e2c5830099a3160c664c0831991333e0658a3a999b0e541be459f8b8a069c0f0859f0bb9332e2ee80a50b3e16f2661c5851985332612e8220998f02046614cc5834e0782661c0ed02c1330613580a50bda32fe33285b4997b08041804cbb81660bd265cc0ab05e932de2a6854509ca160265ac0ab01aa32ce18082f09963075464d4caf8b0a329e0408160836b329c30541b3836606d42b04cad812a0eaa2fac6690be932ae2b48caa883715b420d4cab84fe0a6a654c1ad0055329e33585f2855f047c157462f8cc618ba315c62b0c6f19ac31b45a18bf6168431984028bef31dc2b045cb8522172c33185f698ef0094013849c8a8f15542a38c76994b0b742ca4ca384ba087210fc25b043d0f8e284845b06de0e821edc3db015a0f8a650c3e70801327e0098027066908ee0d5823b0439327614b80e90221326e2b482d905313266072811091a7233c26a88d2992f19942f64c9585b61652649c6570b8506be05880b5005506b60d681af0ac132461aa8074991f0f1405c43ff81d60ffa646c461074d322e02f8c89869e01d2643c0e50225321623083aa9907160c4454c8184b2148a63fc935089224e263ec085060a31f21a6c05f01ae0d3403a4c7d871e0eec1bc4c7b83ba072c0154c7988d20b8c2ca4c7785ba31d6234859498e706c410e46438cd2190a1ecc4610b290f461e883d9017131c61f883f3005531be0d8825b03e1) (ReplayFast.packedGroup 6 0x349c05b82eb142e0bd415083ad00f201644dc8a0d030a050c0a382b50b36261a0a3c09105d6285c4dc8185016e0bd415083c1075a01e402c89df028e18960528cff1a910bae17585af818626e229cc06304aa02e2175c5af059e273c17580910782084c0a2858b0b12161c312835d13fe14e46998087045609344dc817f02ce1e0a312c3c1028a162c2c48a33076634cc0438d8702fe1e9a175c5850122273c1e08477010a160c1c0830506fa0e0c2d7818f00f2016405285b50cca16b43128a25006a0bac4ef8d3b13fe352c699822b011d352e1a183ca9a7702142c2858307020c1400e837d0b0e09541bf80b901a23212175c9cf0b0a02441e0847b08320bac2118986939f289c2d789cf059e0d841d68d3b06ba346a69dc2e70b16160c17e886a939f16bc4e78d85144d273e04885ed1466273c65ac5831a95273e04885ed0b5e01e40c7858313be069c51989538a3619a602c8d8e85d7063c03c82ea8bdb0f1451945af831e024403c85850b06254c04283c106fa0e041c18029060a17b44f78d91044a088c1298227146627fc51283b3006a34cc2d7826a8bdb16141e080850b060e0400e802900b227bc334822504a602942f689de92a7024469d8d1b12a6063c4f78147031e01e44ef8059014a273c05985ed810616e433085d90b6a19942f680590b0627fc1358227044600940d081e105420aac0948986939f020c2c18221044e16d433285ed04d627fa0a3c08300f20164052858304a632d411c8221044a089c0d08a270b6e199c2cc85b50cca16b403c8059139e253c01981469ad311f423b4d3b8b060f1469d8d4b84c6148269dcd4b1a75359e15585aa9a97289c4f783af1b1a28aa69dc3c5031e344603c80590b0602942dc86610bb227bc445825f1ad1222e02c858313be27bc041825f1a21185e1e2835d8b06185a175c0e3055634ea048c091145d08e61298238829706144df41479b3e022c1ae8147001902460a58d670122222c1758d4b018602f40638d7904c2368467c4d4b8122052c6b3888b05d6352c67c8a169a97052c1dc8d67111609546cd42eb832201e41678d4b04aa36241754d4b85d6031c0428063017602e41dd8a2a85d70ee402c80a50b76195c30a82ea9117052c0488d4b111635ac50b488b859e15342aa84d10b06222a6a5cd671b3a030c06280c71a9636861bf89bc9b3b052c693814b0772359c6cdc58906fe366c24088849b3701e40c88059014a05242da86650b9e366a1bfc0850b0a160c1bf4d9b833a26e2445c88b1465351e18280d107550dfe1dd80d91a8e0e02048c9531ace02142c28583012202dc1c0802913de094c111837f1b1303140638d4b9b363334501437f829615342c185851ace1554268808507020c141be83b9032228cc1bf83c7111601e402c80a50b6a19942d680850292352a1bfc5890b0e160c1d580991b42160c6ce40919ace0dfc048895399a627ba1bfc0850b0602ec06280bd018e3624112801b01720eec501823912a502460a5854d0b0616146b3855509a202141dc819100f228cc4f78221044a00a41bf80911b430524445c88b0a2a22226cfc02f011d02461c1822700b202942da86650b5a15342aa84d10b0602444a780991b3b1f0c28a87c09b2f030c4dd414d83f6131a0a5ca2f029a099450b814d04be098c05b8191029627bc02c8d9713bd366e06280bd1295365e0d385830a3613040f185d90cc2184c1754d9384561f320a6c14d1acf1124513414b829628ba6a3c01d0171052e6c9814b04ca285a0a5c14b029b0f0c6ad414b9b2611240a5814d0292360450c826505ea0a844ac89ba8297052c5174ceb947201e41d78ceb1a8e27d2675ca39075e01e42c18083044235341388a048297364c50b8d671b26285c1328449029601e42c18ceb1b3228d41d88d9699d7364c224814b19d627bc1d88d91146936661e185209b2f016450c8a3504ca031c17a82a1056a351c4f04d9584ca1482675c0610b1216142c385831b2a02141e1837d1b220e044f6830504ca0eac05c80d119d5365603c858313e2286451a808304ba19a411082f1018e27841138cf104e228026c9c449059e27bc5138d918106160c12f8225005216141e183809b1f13046654d8d877e362e2c1825f0a4135e650e8a1b129a11246bc4d8993ea25244f98449199a27c26c3ca331372346c1d981671a6536161678d838b06002a6c0c98d089226226bfc0a50b6a19942d1806a9afb26bc0b289629af705746b189a88f77161422487ba801713bc4454009859e0024005815706c6086a4acc13712b1346e68d8a329af3333450c47cd859e1f32665cccb03c535de1d780a49aeb069c1678227042d35c62c2889c9adf01646b742e9859e0ba26b7c03300d135a6260852499bb016466e4d559ae227b266cca19054a283a2d5c059000218f42ee81e1000e000c66c400180b216ac2e2800087730ee451941e599fe079269ec9af196a26aa66eccdd0b6934c61da80a49a5327f4155897e9a1f095c17a4cb5835632d22e4c18f00f2172211cc07f0b0608e4110461784b214822e4c2e9029e185c31e85c89a07038406f8995198625ea669c0830cd132d62c18083046e088a64bcd3d033128860718120930b01ec10b462d8c5a02924adccaf01ce060a334c58312b51836334860c92b3016406181870332048468185d28bcb)) (q (ReplayFast.packedGroup 6 0x19942d1805912a625ca092cd09198614e40488d090b0a02040b080e706fa330c6808001012234240408cc306fa16140b0802501ba039c09281970b3e0ed41db83af0c4a28ea2cfc80300fa1614040816101ce03741be8cc300b202942dc86610b82167c03e80590b87089c660459f80b225fc4b28d1113b1065e2c2808102c2039c06e8cc31926167a0a6cd3b131d04962c180b7044a065a047c2a3133500060a68cb51a12330c29c8091029a34240408cc306fa16140b080e71ab6097c06e8059000211ec20c812513ae25ec4b089e100f604cc09185c30cae16ec04780a4824b05342c1851b029a1614000847b08320244684808119860df40b080e71ab6097c06e80590982350c686807b034e1774334863d0b8a023c4c482ab0249023e048800502ba162c1b0808e8003277c048814d1a120204661837d0b0a05840738d5b04be350c4b58001144125ae2c1851a8003069c03d8059098219a468683b50bba26344b8863d055604cc00045af930e16bc4b54d4392c616bc4be4d0193c228864c4896d0b5f0aac09985aa8a73064c0c4897686fb030c06289b0829b001402c858501620eb41df83c5141a001c6848cc302c2039c513898712d601f40188133197d024650b85af0b1216142c38583012228846698255128605344d483c7010a0df41c08d470a71288604880050b0a160c5108085070226840138160944316bc048800502ba16146848081198605844a180dd01ce094c2cf8a21198627c44be81931925167e02c898f13f2279c0c982ab0b3e3402649c5850102058407380dd198600140ae805900fa0edc27789d712c625f409982ab0242170c32b85bb014a030c4d749438b1616242c28942935300146bd437f92fa25644d7414d800a05744d289a906fe358a048c005012202dc058815d0b0a160c6ae89a102c2009411289ef09de289c1bf8a2a812302dc05a80b10b5e16142aa854d012234246618161004a0532048c0050122001c6494091816e02c4002815d0bda0f0451080909927031c1d680b7016201642c285831a12330c0b0802501ba039c11289ef13be261c4b5807b055604cc6494197875a00140ae8059032e01ec05285b90cc2170468084ef13c22624688896c9a0301644c789731a22279a0cbc3ad016e02c402c8065032e275c4be807d055602946808d429a1300144d0414d829a34226a0c193131e262469dc4ef12f934461558d409a1315642a682bf03e116be2d78a169287020467281610032039c4a180b88b5f160c12c888b141a16bc2904a0d8186031c4de45af800a0f1400383ad016216bc03d8059014a16d433285a3000a01642c289a1198605844c380e712d6254e018813300d1250e068818291170efc1ae45af86ba09640588091800a16142c189a1012227ba0cbc0050b0a160c4d189f1012334240b040078326065c4c68cc3134d00162d780051a4e024400383ad1a9518962c28d6914790ec61d68d8a800f00140038d268123001404881578b16023e2c282f91139001e0028079028a001c13282f5054227fc0478cb5056a0f145068cfd0b2e261a047c00513fe352c13282f5054201e402c83c513be28bc0c88d4d0c49001e0488585000e334c6b540079af20ec403c8583000e27746c5808f13d9001e03c8059014a16dc33385c7076202442c1851b11160b3c0ab80070cd2277a445cd11076301e402c8583016e0f144a680a50b7219842ec8d5713be0164686888a811f069c4a94005800a09544a183ad0762356c1dc808f145d0ec61d68585075e0ec423b8d3b144d18862c286209abb35745194d33878a0efc51c4a2189de289a4a1c00504aa01e402c8d7505ce0bd469982a1056a02942da85b90cca19842e785c11286288409d81371369250e4bb8943130535f62c288829af3063c50b4d75800a334c04885851ad7285c31089ee929b063c0c88a1c800b00144a683ad1a7a0d746afc25714560dfc68d4d3d875a35e41d84a2580b228924a6c94d030a26e24a6c00513be095c17a82a100f2016405285b50b72199433085a30bb225345068a25828601a400181e0929b095c17a82a100b2078466281a31a7907960f280a4829706440a549438286067a047c585075a357a002c005011d1eee19f83e086cb059c3dd4005800a0d92310c2cf110500160028d5c8b37160c6ab43b3810a0df21d8c3b1145d0016002808f81220d740474005942e024402c800506cb0244047c5850aaa15342c18a3309a223fc004c51511f900160c783ad016e02c403c85830786289c4ef80a50b6a16dc33286670b5a171c2f0862107660d94002800913de08e4110894f044e023a1d9c0ad016201e41c18385070e28944a78239009a27bc6ba809e85d7253411c89ec828f02d4095818f016e02c403c8583004a0374072822502ae05441678d7c8123024417581470176030c06280bd018e26dc4d8894304ae01fc4de83bd0b35051e1d985850122051c6afc47708fa28aa6a4c5851ad10ece6b583b319f235221d9c2eb028e02442c2847b1ad632d451983b3083201e412a8d4905ea0a8415a8d331abe261a6b5c091028e35ac6a48d271af3161423d85590a9a095c17a8423058135ae0a38d491a97160c6ca4d4985d6285a699c145030a34bc4db8cff856a0bd24e7c2571b411e9e2c285830f0702141c0459b997602e20a3c091078a) (q (ReplayFast.packedGroup 6 0x1d2312c007077e16146b481568c2b01742c585890b0e09340bf86010c2a1894167863b0b12161c2c187cd10d625141af804510ce0d341d446258002364c48d4615859e26c44a581670f3918060c780790b0a160c4f48949135e059c0608197833a1eac3d485d506c218b20abc05d0b16001417e818f00f2160c4f782cf0c02055c22489bf019221ac1b080a50b76195c30a819705d118063008a048c43162c2c48587049a05fc31082cf0c4a18ec2248d9312a918ee2c288688c4b16144d8894b140a059c22487a28c4316144a489af13ea059c22487a88b8f00042c2892918fe053e1678868801718044f24007829e275c16780050016017c2c5858505fa001c067804110d211242e389e48c270ebc69c46018892055a0a7c0050016017c2c5858505fa001c0678041029e171e1e2847708f6054e2178074829f033c02e818f00f211b416781a70bda16dc33385c70bc2085c1138d250b5e058c0a9814f01c636022f6c5e5140626f451c80c91a6117961d780a5019a342a2d7c041019e01fc2c485871a4a027c691834f074111b62c484810b0a27d41bec4491135001e2c5800505fa16242c285590a9a161c1d3817f06fa0f1423d8423058a001a1bec5890b0a12041be82cf08da165e224888086fb1624240894913e60e1c449400b831e01e40008927126e24a4495805d019a0ebc05285bb0cae1854167818f0002161400583c508f60ba41558423123d0d9651d8957147e0e1c46942398002162c2c48c7f1272248c3108929047205fc1b2891a800f162c2c48587074e05fc2cb82cf000e16bc15589e3135a0df44a345af92ee262c1be893e8b2f27cc4d789d7129225f41c3816705561e5a236c955137e28e41bec167070e1e7a005c589090200042c28c7f1101001e2c28583106a20c41af882e800b268450b80050b06020c1298225003615642a68007058a002c2d18a270b0e162411c83a706fa165c4bd82a513b50df611c8a2b129e0e1c424400b944e00142c1808304a60884236835d0a9a08140038559058a16bc005837c8b5f15342aa84d113be16142d78855146228ca2d7c449147a28c443045a381b20ef405c4007800a160c0418253000e0892236c9a1000a289c30b85830106094c1108a2f08920df61388d70800f009400d85590a9a0df2002c005000e35e46bd400788da267430b800688db185c4a6400b8892360415589e4800b285c51389ef001635ec2ac854d000a0b14167846d0b2e167e6c289e68b2f0aac4c3446d8b06167c41a400b934200144f785590a9a0b1450b861711160b3c2c484811afa289c2248d8113ca0aac419400593de00140058d7a870309bc05c400b942e289c1678583001628ca1bec2bd02510d76000893285530aa4309400591160df44d28991019600141ae437d86ba222c4f783c5000a0dfc1c0837d137e032c6994381946a032c4dd437f9436032c4db437d88921882164c0011246032c49b41258aaa15342c18205011f133428e40059a2e0f141d68cfb014a0014659812505922674047899485930f1450b8d71028e11244f281978546284a0a3c9e10546283a092c3ad1a2e02942dc86610bb202c412c812505922652092c3ad1a2e02942dc86610bb20f1466289e113ca04762248d70800b16ec32b863b0b6e199c2e383ad13da27c44cb89f5089211b420c81468003000408e819704c20bd415082b5000a0494697837d0782250a092c125000b065c0008cf906fe00040cb826105ea0ad41508cd3128600142f6837c86ff00040cb826105ea0ad4669811d19fa02444d441979a12065c1bf8d26800b0474002815d1a7e13bc6a7437f8002330c1328d2c86fb1614040816101ba33940b18cc3023a0df44ac8195137d0df64bb818b13190476000837f19f204741be837f0b2e34221bec0010186031c4e7837c86ff04740cb8125824a349a0cbc001000a15642a6825705ea0b0466189a0823b0004002815d0b0a0474669826105ea0a8415a8381141a365c0cb808119ca05841be816301ba222c1bf859f89de28ca1c0c001023a0984178858b07020c042cbc5850102058406e8ce502c600046a8826105ea0ad41508cd300c601644a185e506fe02b41d6807b19ce02944ae803119b90e06000811d04c20bd415a82a119a600144d189a919f6266c4ba813b0b3e26641c085968b3f001402c888b132226941d780a50b6a19942e7819e823b00042ac854d023a065c661837d0a730b046874197818600144c8411d800204746b68cc31a5a000208ec11d000a26644d18995032e0e061d683b5075e269c6a489a4832f00144d1807d000201640528d4d0b7226a44cb866104ca176469582f4823b000400280590ab2153412b82f505420b0408e8cc30c02268c4ca899100fa065c05283ad1a7a356c6af41978b6a16e433286610b46176451240018002285a048c3c5196900060488001032e14e42c18585010a001451989ff1342058401383810776345229cc3c31969065e2c28001000a065c00383c108f6108c29c4197812216140008085000a27fc4d089df018a330c0b080e70b5d049600283c30f4e009c65789a0800300140ae8001024a334c4d48cc31a82289c000812519a626a42c2808102c2039c048837d1986016403e81971a3602920cbc00502ba334c0a680590b6a19942d1819709de254c4b141978b6a) (ReplayFast.packedGroup 6 0x173c0cc813112be08a44b1414d82a627644b289c71a52068c66d8120828f330c4bb897f12f206240648cc1044e08a4401897c824700044988cc3000224ac68e891f1246064c6a8891d01be04c40008cc3123e016c03e858519ca058c0cc85d30baa198432b85c10b76048c0528419075a0ed423d89388243037c0988120812302440fc835c800f001c4fa4125804e0cea048c0051986054c0a2815d000202443058931143227744db818700fa07fc1028a09139a287c15381a3024a084c12982eb017e006c51988a70986332a092c07d13ba27b466284ef0bba28cc31e888b0b7a286c1bf8d76812300140408583029e0242065c1571ae102460028091040a04940ff80d50196024406a81e300be3242065c58b05f600140a28cc30ab21534162815d0b0e065c12785db0196353c50789d11312051c4b680df19ed032e0a680cb034213bc67789c083c7010c040858b0b1216143bf40cb82a601f40a682170326032c2778973069a037c0f140cb8326275c4d789f913e627dc15580cb098607920f1c15300fa053410b80a50b7219842e081210556275c27789e6824b001404882590249065e2c582fb000a051466185590a9a0b140ae819713e2051c0f141978aaa15640dd8d7100be330c0a9814502ba02042c4858700fa0d841b1835f0342079c0c9819710760e9c1d085db008208e40d38cc50bba18f42ce8629043601d419f831d00560374006826312ba00f44d542638c1204e45084239832e064c4b089db1386340c67b421b8b7a1714052812101be2574065896e83cf25ec4c182a303c720b410a87c8834315142a6858113ae25f4155883e82af0d7c0ab883b032f0a9415589da82af25ec4c182a31075054e02d805d12f502460a2815d198602040008583124e24d4491891f03120aac048893b09de24a40a7c2531ae60892048c07d00ba00042c18259111624dc16483af014a16e433085d90122079c0d081a7044a24a2048c2590b350016000858b0b0e001466980911242265c0a7899903ea0be44c9824904521f420a7c091000a00040fc8920823b08a44e54091800a078c0488a19023a28cc4fe8001126207f42958a1e823b160c1318d650b12161465a83c50902287422488f88123162c0f182fd000a334c08e800503c6162c17e809102ae0d542c5800503c60bf4048814f02ae065c167815301ae018c03a419799a627a44fc81fd0a5627da0abc14f000a078c2c582fd0122334c0318157059e07f40fa8196842f0ebc1db8a3a832f162c2a28587049215342c081530aaa131c0cb80cf00fe16242c3809f19120e820cbc5550a8a161c25c8589074e360c1b24157876227a20a7c0050b06098c6b2814e82a716242c285870b06010c0208d21008e24f41d487a30f4a0d7c3cf414f800a098c0f1858b05fa02446698cfb00c632d405883c50c4211b431685890902334c0cb8239031e07d40a78153019a08a4660409199a6171c048815683c70014000821b000a000410b81e3000a07e4133434d999e2702133ccd3000224ec6c2892883c7001412a85831ac2078a11cc3af1455078e002800103c6086e0fc893083c7001400081e3042f07e449a41e3800a07e411c414f8b0a28e44f98449029d065e2c4848113de0b3c36a41538b0a27144e982cf0b2d001600289a08017011c1a64005800a285a003c4ef147900162c5800505fa001c0c7807900021614005893513c228044dd805d0192065c10b8a37043601040678153075a078a10dc9bb0b1616244a8817f02ce1eb210bc9bb031e01e42c283b9014a227443685b5029219942e7819c832f162c17e811d93e20b3c436400b8b16001417e8007001627fc08e8197137200042c28217124e0104067815313ce0ef429889e2842f03240c780790b0a28cc1db835d0082033c0a981e380ba020c2c180b70b8608820cbc58b0b1205fc4dc818f00f203240f1894702ce1a540cb41e3831e01e402e819702ce253a0cbc5850b06065a08ec0050b160bf408e8a2e811f01740f1400b8b16001417e8007031e01e4133808f0016055c02f837d00fe033c05c83bd1a2e0ec41678a2b0c2616dc33385e1042e069c2cf4217842e086c11484ef13aa080c29b8a3e876327e429889f286fb0014003858b05fa023c2c48587049a05fc1be86250b16001417e8615000a001c2c582fd011e16240bf837d034e01740c780790762199c2db85e514550ec616780790bc2361410b822b12ad0df64eb805d0c01055e0008583127624a427782cf10d5002e00281570015023e4f48d85140d006e2aa854d0b06023a003c00704be160c0418221044e00140c780790036278450089bb00ba03241d88cc08037001400385870b16160c041825f044208940d582510342006c113818f00f200041d8837d078a02e4067863b12550df62c582fd031e01e42c485850c5a18ec06780b9077e120468b85ed06fa27922f6c079031e17b42dc86610bb2160c6ab81e28c7700044938d1d19e118b600085890b0a24ac50280cf089202e41df8481113518966c98946800f00142c585590a9a001c4f882cf057a0be40a3882c82a711dc23d805f02a5001e00383bf000a063c03c80010b1616142c182fd0c4a249c4eb89d9135a017c06b82cf01921b3c435886906be0d842248867014a27942da84770cca0f4c2e7819d02ca059c4b089470092)))) (q (q (ReplayFast.packedGroup 6 0x3e4357466b8cde1a3c07e86988cd32c1c557816716110abe2b882ae8ccf0a44332c4b90c69198e1f7829e8cc319841558b0716c205ac55d466180fe02045d58b1b02d62b3232fc4190941194603f808301022b3c5d6816b1639193603f80810ca21934597816915bd19463288bb08cbb07fc180465b8ad2183a32cc19f00ef01dc2e9465787c20e9a32ac59306011946590816b15a519360b28167156d191e026809e836f06dc0dc856087bf03641ef423784a608dc0d5c1ab043901160228074894b121c2524645973e2e842618b808c87013c08b45b180ee16c231fc50905d1031606280688c7b08ac0d389848c77014c015463384fe0b840f2462f848618b6068809e8c530f146404625890a128a311c3e7080518861dc86408c3f0fd4162411b81ce056a08ac11b0026045219ec4a1097a194a199c333002e0cf230ec0d3013d18662a782fc851f12e414746178bce190c250853b080118561f7821a8c2715f421346118afa0afa307c2d90b29182e16c81e48c130cac11c4607836a177a302c62f0c1d180622d836f053517f6248802a8bdf042c10d45ed8922123c01545eb87de0a6a2f4c10d0539179606586108bc7123417e45ad84f60b5a090c27105f1022e22d829e80b7013404e4037806e016c05f808b024216fc2d6408b82d6022a2f0c49303cd177623181828bb703b404845d988ea0fd414d45d581da056a2e7c4930a411736079815a8b8f0fd422b846f05351676283859c828f126c0a345c5888e11ea0d2c1670349170e17081a08b83119c0bf45bd84fe06822ddc01f012116e628482ac8b6f123414c45b5854600222d9c0bd005e01a22d7c113023603a40d045a781ca04b21bcc02f02ce0de2071c2a701c50ae61e2858085670ae415985608b3f0994647459d891a0ab20d2c22d0349166e13d82d08b33158c2ca4597804a077a2c4c47d07c1160613285228a8b108c0974541855a123424d81de8a7311942ca4505835a077a035c5a700d5140e012812a849702dc17a4247849616441234501804a03bc0f281de829b0c9c2868547053101de2d38068800708ac03d80770006053210cc50b0499069601c81a5011616cc10c430985420bca183c309060e158227fc06919ae038a27ec5e31a8a0d92277c12b0afa0af2161c4bb0ba50aee15d85530585131e1ab820880ef01dc2f744bf830e33d2090c187024101ae02c806a80d30164034406d80b201b20f0c05d03c1086603d821882a301e40a8408b80ee022a046c0770119055603c8154897b198c32244bb8cc2181225cc6190bf912de30c85ea88db18fc31944558c7e187a229c63f0b99114632c8654889f1964311444d8cb2187220cc6590c8d0dee335837a882f19ac32843b98cd619321dbc6570c0d0ec632b85d4801b199c006437f8cbe15021bec65d0a810dee32d8540801b166400643798186052e02c814a86cb017466240e381c6016c676421f8106087a1b1c08319450d860278c9c8477020c11d434d810a0de2051c07f0145027e03f809e85fb159425c429d8ad20a72175c08506f50ba62c184fe83e3018c0f842258106089210ec0830439088604182208593020c63942238106088a162c585089d0ab62c1850285531614228429f8b0a114a14dc585089904be030812e80eb017c03a409d80fe027204dc07f0135028603f80a0825b0184096412b80c204aa14cc565096d099e2b284be84c7159425d42398aca12f210dc567082d085e2c185008427160c28241e78b0613f20f2c5690535078e2b4829e834315a414c41998ac616020adc08102b5057e040815e832f161422a400786b6001a0bdc06318dd05e6000893482c300044974157800224920a9c0011245053e000891c829b0ab410c414b992e01a20a3c499005504a60728090824714242ca411d8bf2032e32c85e8819314342ca40a582f6164c0bc409180c204a200dc47708f20fd4229400980ba063c15482e8800f00142ac854d000e330c29c4007800a095c17a800504ae0bc4048835d0b161624004817f000e05742c2858311fe320c2c181490f85002606a80050a9a15641608cbb04ae01fc05c800919e60012004c04100fe027c69285af079a348a003c0070c2e28cc27789ee800f1624002825705e2161c00389971af6250444583a7134a12041c38875042a09c43ea4007937200141ae82570a9a0a842c28555000e081400d84c9001228ca003c25702960bc422489e5000e255402e888b017e33aa048c27119a1001605280910b160be42ac854d000a330c15f898919b22102052ca17000a0244091807d028a05742c582f91ae20d840658cd303ea051c6578193028a15642a68cc3057e05742c582f901ba039c0a780a5136a26ac0a6895c814b064c02d80c9014a3304152811d1aa9053e0c989fb138e25940a6c2a519ed051e6618986819700142ac854d19860afc048858b05f2048c0a38203019502960648cc1014a20b42dc82150cc2258c2e081208197330c0a2815d0196078c02f80810b1616242a285850ab215542c38ce502c2009407381830536033c04c81df096e0c9c03a41478b160bf403e814502ba35c41b083631986054c0a380810b0a058406e80e7029a26b44d5895d0556068c01e81e1001a22a42ee414d8b0a02040b080e719ca058c0c98cc302a6053406480a5198216d411386651006) (q (ReplayFast.packedGroup 6 0xed621b868686a7156c10d400180021b920cac595016a02a40bbc39d07b90006360803500020d4c0308195076a1a1423f8bdf0186062c5a68b8b14161654368873705be05cc0bb814b178a059c57c47378032003c08846d180c22e2c061816302951a1605a83b501521eea1dac6c1068631220a5c13702950656360803506860d4c19f806100ae31245c58685032a311c3688bdf00fa0ed40618cbe8d831b0461f41e18bce10120d1c1a303c11b06360805f02c20cfc39b8b4c8f9b154c21347a794520d0c51146fd83820a543bf84a68cff0b8c13a41778152003c0bb45cf803a003c2b38565067105e60038178899f2aac1c48a4c86a71b941a98b4d00c2173c1a1867f086e1bf45cd84cf17d11bf623e8c4a8d0b02d4054839307b919fe1a18001067e02d40548061189211f423f8b9d17d628b409b87a70cfe165418b83dd0a1a1a122e7c353169a312c23e8001067e007400786fd0b9e310a37ec4130df91cde00e800f0dfb0ce419a850d0e6d0d4e1a986fc8b130cfc05a80a90b111cde00c800f022e044c2b48736899f04dc34344cb899e153c26547a9971204dc5ee417782ee026a2d8cc29045630d2046c02f0b62023237dc6fb176a05a457146fb82d6059456b46f58382129a377c5cf151d1b9602f8a8e86a70d4c3414623890a128220dc3e70835173e1a18c3e86a7006400783530d96173c08b86228cef0d0c5ab462380c2017c3d445cf816a10b423c87cc86a70d4c03085cf0c4619dc1a186e5028204ec588841317291b960308b8b187e04cc360c413169919de2e784390dc9188e2e7842d00c2017c36086f5023e29b22e7c5cf00c2017c00e800f1006139431184e906721b0437286ef0df60c5c54682a714d5188e2e7867706a6173c272801d001e10cc19c86eb068630fc00e800f0c4604ec0308b949007200c0318061105a2dfc09b8bd2905b018c030813b1701200e031805f00c22a1c532813914f1173e0cc85cf0f9b018402f8c4b154a04ec5ce47c98a1e16523e1c57503311eb607e84088d9715dc365428f851e18922e7c0b50aea11e2260c4cd0b9e133a1a9c68306a613023d4c6c70f521eb43d9ca57027229423d6c06100be04fc3d5c13114d11ea603086c700be298c52a813514f51e9e00c800f02260b8408b46c78d8e1e8e0a18137027a2c32363c6c7165a04ec58446c7826605045b644c1816a02a41f086c686a71a0c05a843308f20d4c26086910e19130605a80b300c613042918c2318d2130c635435380c2017c1a98c55174a04ec556478f8aee066239bc2e118e91b5e22e85948da703f41e586650bbd1b46030805f17162a3c09b8bde8d97018c030827f05811b1e030805f0d8e2e34549813717c11b1e030805f0d8e29bc09c8a7e8d8f050c09d8b748c4f122c266462389ca0ce21e5c0fd0c4501ae1e5806b0c4d1b1602080cf00e91b0e1308cfe86770144209833a8d7f116c1b385d88d6f0cc4027823882e705cc08d46a987ae1202353c2e302fe17740738ca6882f105c2f9469f8d3e1a9c38d80fd0f651a9e07c80ff0ecd1a7e39b878f01f6205234ec0610256007c05c43ed87da1a6e2be85608d330c5c34bc48709411a4e23184808d1f0fd4213468d8b0628cc132851c8cf316442c7817f02fa012404f433d890e0cf427846718506041c14e412580260492337c04d014519a624384a3051f0a3c32544df8ae6137c0cc41d980fe020c28781d9049d183e03f808304e2073412345bb8c1e16ec36d464d985a2bfc1158c368b77183c36b86b70b7601fc00f8011010219d421886930da610dc36881130cd219e2307c5bb0c1e1c0433a871708621934354868d00fe007c0088081086e044c35386710cd303ec08f86688c9b10c433a85bb0c9a1a6c347869f042a029c00f8011010610dc21d81130cde01d408f8b0b170e0504533468f88621a6c05380850046007c00880830b3a1a7421b843b0d32044c337869700ea0ce408f8317161e29ac0a08b888c9b1a3c33a84370c991af605880af010a020c2a785730f2d193600f8011022616ec05782f50c991aee07d86228b830b7403f80810b811a963528ac7070a2b0a352c38707122e621bcc18506f11a3e057802103e21a3c348c57303311a3e057802109c207c2340c4e90331183e30786c28cef13a421e460f8d961a9434085bb0d1e10dc33a869102921a94042807f0046004404180810d7a183c23086bb01122b3c10a86c70b3a1b1419d87a28c1f1af433a86910292158c35280a7003e0044040860f087619dc089807501f6294c09d8b068d1f19d434880af010a007c008808301021afc3318457053e0bd42ad81130d1e0bec2c882ac8c1f021403f8011010602045de8ad1042a022411686c70d762edc284860f0a811e96568822d176d194604280830b3a01fc01180110a1219423d1c31b15a91e7e236840086fb11b41be479d88d20e9a3cbc523042519865968b1f02ce2ad2328c3a9074e0f4c19c464d8ca2193416786608eff10642fc471383a2091a36ac27901f20a42367c279052119d616e807f010219d2357cb2902ce2ac2330c07f010219843264695890e128a347c651042a1c4a328c0830ca21a3c0b3816916551a3e328807f01062acc0b28ada8d0302bc04282f5000919d6231817e8cc7021404084590cc519ae335868f0cea03fc340468f81f6) (ReplayFast.packedGroup 6 0x33e067809e930b11744c242bf8aba153c15f498985ba17724c3c471090126162ec80b8919b0cc4466498387de0fcc65341c98922072417e497f830605fc073864292fb014408b497b850e329a4bcc3f7061d23062be88c084630854118497788de187a3d5cc0b15fe08b461644f38d8e29ec3d58a56882f105c2794975984a2fe41178aee8c4b189410e496f810a25ba4a3c159128d25ce129822092b7256c2ca401b80360aa24b8c25304390b4610a82d092b7256c0bf496f860a00aa4b6c25d04490c2e185834c8353086c21485510abe0fcc63881a9118b04ac160469b8aca1a6c2b285431189219e433829e892b0b3c24a496392c61fb234dc27f0d3513be27782ba92d70b044b2c0f10ac1258e48c8215111925861a38a8e8a8715f42a1495f820600aa4aec281050600aa466c2e1064a23324acc28512b1109621284210ac12566143802a919b0434338829d050200aa1afc8cd06be23e24abc10d03c525562be83f9050e15824a9c55f057925461e48348929f15dc4a540e981d203ac2b0494d8a16160c2ca494b850e0af24a4c45d0535251e1fe82c4928b142c171858308c6165249dc01f1275250e1c98594928310dc415493f841e0114104493d925e06822e4c31b0b9124ee00881170d9124e628a84c4894b129403b493783ee0b02490c921046924d64568806926702b423d48af99aa0b7a2e4c317115d0f5e1eb83cf0171125607085c882eb12540ba49318642086a497c1c503a600aa491c4e3099912f625e89229257236c3b888ad84f20b1c1e545ab86360c5c45644a58b561292494c14502f9249e22a8648924b134c3484923890e13ca490c4b70c9519a60e0866887ab00540128116879b0f341ea491f8c9211541a5491d863601dc48dc5ab094d24360be817f11a7012408b48c587ee31ea1d9c3c1076523061fb856091530eec1d948a7833215d421e489b8aa606621e5c0fd0795224e28a890491170f0417548818626328243ac48b04c521b600a8029066921ae24881c7047121a6273829890cf0f0423c465780fe021405380b10cad19ee000867a8dcf04ac15d46c9810201fc0c0466d8cda0ea2343c6e70d921a1c1638000899315ec0f7848b09ba132242ac4e10d2121266a98358907f0124068809a8b9705c410d416d84f203e416385cb02d920ee22c83ef106b014c419c04f04351e7e1f383170d321e7c32448318b260eaa417c469195920b607d873c90071b0432447bb8aee0af21bdc2790ade0dea2fec26705fa0cbc2fe42958efe0a523d3c1eb0575199e2bd82c08a7f15ec29f43cb8cce0f2a39bc04b01451b9626981988da30a4436085fa880f192432584b908da101c149453f83de1332124c1d10491101e29f84068d8311b420446a787760baa342c31b19411a0e1dd83e08b370b6c2cd466d8f060eec1d5439b810a00ac088839a8bdf119419685ee8ca70b6c2cc44bd8ca612f434b4651804e005c08b4625804a329a1eac3d50171166e1388250836b06d42cd45cf880e16ae23686488b4b0744133458984e20744128454981fe03f438f454387f2158228ec3f9024e184a28dc5430b29140628a88e486fb12242b6827b06f9096e18b8ca083b70cbc0ed8238836306c412d8224851f1354147406b818e01aa25fc4630d4d125e072850088ff0ef423c40038182000a200c3c70039003602e800c87db159c1f643b588c2194216fc4d50c49076616f81d88593096c16443b18096077a1d7c3b305d60fbc1cdc30504350e5e1e2825f017108ce0e0823286a315742664309891a141c17e42458abe0b0211ec0d30141087e26d84d91219066e46185151189065626a84db1181062e1f782c482eb125c015414b8362087a062c50909320db40f340318062031206fc1a903e102ce28d80b70a3902a6026809a811f011c1a88074811b11a40c1407d88ca086a03bc3e9080101a62eb808e80c711fc2ca401d803a0d0c1a28c66803b318c1a38c6480032f7c00e86e5018600040188061011a2e2a00ec00102c6018c0b5801d15f1015e22d83a6803b007402b86e500d202a4007809d0136144400c815f08b6017c1ae83970f4e1652034c0a9001e027404d85110032057c22d805f06ba0cfc1d085cf0b29018e0b28bc4803b015c372800101520184007801d00d2058c0b280770686018c37d8bcb013a026c1cb8245179a2ee403e83af097e2d9a03bcb0300ee2f3a046c187029501a63728001027a0074061803100c2018c03485a90762066c0c3818516cd018e03b8af8803b015c2c980b3090216443728001027a03dc19f801d0032003c043816b0cda0294653844b191a018c1a1808d076a0cd2046c16b027a030c63083870119018e0308063173502ce3728001027a1a0a031c0631842061c09e80c301660b746b385ab0612317205ac1870186052a03bc01902ea056a02bc057030e01840c585891739015e19f80b501520f843728001027a030c01880770dca000409e80c303360004372805702d62be202bc16502c602a400c800f013a11841cd839500ae037c0af80a9001e02741ca846100be0d740ca854908fa0a6a0cac0a9001e0274230833f0329037e02f835d067e267c0ca40578152058c007809b02ca04f4061803100c6018402b8019047a09140ad8bcd17722efc5e58bbb16ce0c0c6b780df0b4a003603d81a70019))) (q (ReplayFast.packedGroup 6 0x42c0828174855f273418a891e84fb09f41574a379466096a494c0f71251169619384e70b49274e27389d2910307bc15d444d91020c4c318844d069118ae315841c946b0c6c519868493ff071c4ff4a338cbe18c2262c48509ae1312124c50f05b609c41244a3186660ce40268c8c8eff128c3bf82de945f245c28a8918945b2f945c88137153128ae1df83e0945326141ba80b88e170ab40f3825f0a4508be209822e807700ec3858abe944f01442098c9f022d0b7e13d8292852b0a5416f4a2589ca1e3a511c207034f09840f8400d834e003234dc27f0d351ea628387a894430fd43004a1f85ba28761398300943710cc4844a1993f2127463b801502210dfe242856d06fd285e16c82fa93a70c9c4e94a1395420e1c54f4a118d4a2e5a117c0510ca20ce201dc0870e162dec1178b848073021c1158974805f00bc01c803b1505283600a8025022517f6012802910da17f419c4a0989c21e3a503c3bb069928160bf804902f9280e2858652843f039c0af4195843e0652500c4e304210316014821d0446097c06249219242128a4ffc5ed04c527f618d84a0865b0cb403e49fb85b2267c0278caa932f07bc4cb42cf987a30b41678bc88f070eac1d383050f0527e60138017022125964b28af515d208a457849f78b220be24fac9f516262e340a08a6e93eb27d452e813b16a127d609a8133152527ce2c982fa8f9315943e449f185ba056a4f7c493091a13aa4f6c1fb05f10b5e28883dc8467160c4e78a3282d309ec0e082d7042a08cc0b4829293af143c11c45e985c217a24e3c36f0b7127162ae854f057913ce08a84f292cb2594613822d18052596117822b17f9249616c8caa832b065445d482d8166148c1e182ac8f670da428485e08f53123411c425981b209623c9c78305d6116c16244ff827613fa12cc2591ab1132e10281f90995031e22f821a80b3031c02c463b81de2592183c3070c75181e303842a8e270684655804f022519864e286608e1f2cec5a18229168d037e06f82108e171c2c116822915811c2e55e822b16f91c0e2a4876a8df71ea40a1813b16e115262a4882d0f25006e23b801b01711be606b898e8de3196c16e81148d8f1b1c27987b314aa04d453146e5802a00a419c46ad821a1ab22d0c5a105251abe0f7820e8d5b0b8423386c88c1f1434307440387d203ec201460f88ca0cac4c645898a1e162210cc07f0106086200dc58501620214040801a898308b41158b36861b144463c42678c1e16ea127c3eb06f50076269801c849b1abc58c41d995b22ea40b48b28823b04741184119849a134c3c784c102321b9435689e10e221b6c10a89250e1613044f08711016202bc041851f03b10466492824d0982278405880af0106134c08c878f04e21c4438586db0a3e1ab410a81d98a2a30ca08cc925049a1304269878f0e16278438880b1015e029c03f801f0022020c040851f04ea076428789d703a2136428a86b50db6093c13386e90b260b8c1938329061a1a8408c86f10df203fc0a48b26849b1304126807f09a61c0c287858913ae153c37d4703815e029c2dd82748df7066436e45b18b622be236fc6fb138d093626086df00fe020c2dd850f05b60932372c07f01061c4a260c4c10dca1c0c4f686dc8e0702bc17a43518aa60d42372c6e50ae61c0a260c9ef09811c0e38784d50e0d1306269870309aa1c2c2bd81ef098127be269878e8f2f02c4057808501061e5a260c0b1015e13024f6c1210b752496492871693d32aa42618a8893cf04e453e45fd8a1a17f24f2c50d053119c616c867086a7119419583530c11278e1b384710535278604180850b3926d61ca80d313691ed63da80fd0f210b5e13d821505ad277e23289a2855730645c782ab18792776074802a93b7159c160896b07da04aa4ecc0490145275e0e882fd8a1e0bf22a1c54300550c2e1fa830a9273136449c4191831a06140c88b7693ab06340c28a62819f163c2c8817e80830104067461d809618724e7c3c51b2927164e789c502d22eba060c22f018235142f8826a93a7143413349d188ce086a4e7c16b138921a6283886892a715444a949cd862a12824e5c9cb02d2059457049cb95aa05ac5d949c7938e2ae20b3cb2302ce2cc24e3cb3302ce2c924e2cadd02ca2b424e1c7030d5a070435a49c1804a04424dfc023066d26f6074811093770b740bf49b9836e08724dbc1b706c526d61dd83dc831306245b249af802626ba4d8c27d05a51ece09f86c70f6526be0138336851300a40138289060d26b60238c8a935713a436240ed81da04aa4d4c043193101a60218116801b0034034412185b604824d3c6c5040d226e02981de83c318e418881e08c33075444d81a10b2218624d2c0fb081118ce0868632861b156c162829f061a222a4d1c5830a1216624d0c53b0839186630c8198933f0b642de499d86ee0a6a110c85509ca1e3c0bd820880b301646bf40e181c206140a841b9844208740dc81e68bc7141c27385e29337142c273848d03a20bf20c5c45903152666274878e932f138c265499588ce32924c9c55d0a9e0b0204ec09d04a1162616d858883b714440ed46098a1a18224bbc45712ed251e22e89468393143c0e4499181ca04aa1d2c2dd05f50e8e1d2858f0745263e0218074866b014419a498d80fe02141d4498b824e0b022a1c9590a85) (q (ReplayFast.packedGroup 6 0xa0c305487589ba21d2175c6ad116109b652382eb02362932104c26d04111d8618b83150ec1255e1eb848085c30b844ab49d193ce1c540f1432d8502279c19688ba8d730b642af83f307e21ae2316c1d1047f09c410841dd88c6262407389ba839709d454e4019821a00644e881dd0395070e11f862c813b00540e1809c953b037c1074a998b9a046c0f24a938212074c0e28a9282130b842e181e3021222ea549c2e10d6222ec0f2429d85020a72368c0ff0da1072e0e58704950f144429c4a83891629a2540c3250502279a00ec01d153a0d04551496192c2312253fc145010e26ea53dc1151571265613d899494e702ac0f6893e8e1b0c4c46844ad8aca12b438647c985c61f22538c30f115d29be074811294d7012c027818294d30cac4f24a67886a2422532c4631949298610a81491781283e138805e8c4f07bc313454383ae071c015449185da0aea247c48f0922279a191c3230a8525562b28583091a2552003c007141d1c3620585608d371c34247869a8e4b31dc074471b8e361d94044872494bb31dc4aa4a558026027a526c18b0782291a4deca1913792816502809f1375292e0dc8216948f0fbc22c8a399476039c14f4a1394260b0251bc7050ac1013602681829463159c2c283ef0ac128a6021821a942709fc09580e503c9279e08789e690770fbc41d49ff81da05f24f3c1070055273613982fe938f11c414d89e30d260dc41ba86a69077159c2c2883b0a09269e4b588c4932b0f9c07f85a08a8722bc2a1459b84e2269c2cd45198a2e146405c46a5806602d2345c567132918be5c8852d1719133e026862e8717051c10943898d4a133c09d838587120e2c1c3838515ed0e2e620838b15f5133e34584cf070a0e2c525438995fa31441c48c428303329c0c049b1994e26ea144c289066d2676106896f041126161068209008e25be06a807492bf1b142ee429d941a0a721c0c2730701257606880a0800300044e6439780020e5a1fec00107f9150e000854292b3000451c4175800205d249ec001145117f600085fc92730004682430780020c1a12cc00104b117b600085ec8037000400d438180020e02497c00113092336000896e835300040d4469b80021a6a45dc00112b922c600088cc87af00041eb48af800225621e6c00107991c56000892e873700041cd459f8002167a2d1c0010b451c360008c7a8173000405c43d180020f42015c00100551c160008c708dff0c6c3a846f7890a15b445746f383821dfa378c5110ca50dfe25c837e8dd70b7423489a28c0b0524201860513611b8e16c827106011ade19886b704351b36051866f00961ea21f1ca3107c50ae6284836f138e085c24982b8851f070414745c99162172445d46cb80020ff44ce802a828f00040a346b9800224f2359c5910de118f600089fe89fb13f431e46b1800204244af463b8c7604aa345ca13148d1a1e24489388cf729c40a18b788c9704e453945e993ce29b225ec13b02722a02030c50908c2196a02fc2dd0601006608685e90abe2742000c0010c961c52000c0010dfd003e10a84bc8003018402f8019001e000438a868b0d9a1b2c21b81170d8d000600087150dd610c437b88550c321c3438284d90ce610dc3794673862e121451b40018542000433d8673058e1a2a339c0010862018402f8019001e19cc358811f14da10dc0a08117162119ee34386b280031c54000867b08661baa33dc64b0cf6295400086e300c2293436586b9023e2e2a526c019001e045c5264a5588720004375461588b21852347c44706990946237868e81330b8c04c851104a1197e26a84850cbd294e08682e113a229462af81e4949b018402f86c70cf5284640184a693fb12141d042a3854a0a8c5c149d593fa3072194c32910d1192e21d86fe896f121426a84a082d319043258d35096e12e40b444018802319a438c1e7055a097c4dc440188022a9a126c54f04c5076604684690b220eaa0b2c165049905ae26d887082cb07640b58165159508a61148ae4939b31c410d45439182150a1fec3fd07f600aa352c6a514222b141c58ba284670b6c1804193846600120c7c48d139906364ea8a75030e29820c4c189031a061c0c98bb0831306240c2818f16dd06260c48b60947f0b2466482bc872f020c1cb422b97f62b9c1158c008a73159c29c49fd854e2e4a4eec05f008627724ebc49906ee084a260c4c115710e9e48b84d5122500c62d4803087430c6c40189fc81530e9c05483a0939b07444eb49bf89ae12144e641bb893606ea3c1c5930b221e0a3dbc011137d1c0e03f82468a93152438187b701f220623fcc01f022103d609380f48e5714642f047198ff21c6439547f981f203ec3fc481785b628fc45547b5949a1ed407d80f9102d29363b4871d01fe1cea51fc43105b622823d0c7a117ae14ac5f947a18a6e14a45ed4743886222822fbc5cd0bee056a38cc7430f4203f438c474381fe03e43a146658812199416f4a3d82b625da30fc4230baa187a51dc15b053d03ce079815e8ae315c44324a2b81b228aa2d2c5110b49280e2c18a029263119449849e388ae278a434c48d10d103860b280e08d53118435445eb88b217aa1aac3550df116de28385b68c33139430c41a988be06a24b5c28712d5125e00984969473013c654491f85ee1652122c55104891bbe3778c4882eb) (ReplayFast.packedGroup 6 0x200c007429d923a246c14e8053085215f413f899f05b206840f982c087271bbc1b9c5bf0bd1067e0cf8a1686a30b64531429d80a60b6414e899f04fe15f4484842d0f1e068449b429d853a242402985750802066214ec90900a610b416c81e30b5e004414e8aab04de09cc05c83458496285a099cc5b15360d0c62e413181c604cc53e813114b50cb633b8b5a826704cc3d18b32860f009c19c428b9a1e0e920cfc99f1a1d014e029819f00be0a2c4cf82010f1d0a2e029823f874a07b6687805e833f014c02f83a5088218cc687410f8d5a0434196410788f61202029c19f05b2014c50e89d080a7067c16c810709ee041c029819f03aa071408782670f6e249403085090829043e0f682d9033e041c0e2828b021e083c028823f00a6195c24c83070b6629cc0d582ad05ea27da183c0270b060b642b4827f0cb60c1a145c051010a0c1432b410f83aa0e4c0cf805303da041c0f9826f04e6043c305826705b20714028865706420a2c0ca8027118e08dc1c5841312c22a9c520878085170b641a8828a821f041c0cf84131249041e0f6839300a6067c16c8107133e326c0f18211041a099c2af8281118e043c13782730cae07c4301837306da0f7400e410783da014c2c1819f05b215a40e981c50986083c1a285b3124a09fc1d98107010a051c35c85610cb70adc17c43b38cb601fc05380b107660f7400e86ec8cb7249408382d90d72195c0a3830e868b07b426181c503a6014c1c9819f05b21abc13386b90cae180c1b9836d068a284a301c493061d130e02984c305b2067c0e281d3010a195c1b981ed06da09cc1ee801d0726231a261c1f3038a074c029819f05b2130c13386b90cae126418744c385b224943018107025609fc16082450a9e1e5c187865687671424261423f839a08fa1c9c1ed00a6067c16c875503320e4c0e981c50aa2153c35e882d0766195a0f6c1ed033e0b6420084f78826078a247c3c90ec507b6029819f091e27bc20087a909d60b6464d828103c6043c4cf82670cae154c2af85830822196c0f6830f09ee13420f6ca1d03f607b2247c053033e0b64200899f1936078c133855f0aba0a04087865715560ece137827314f20c3a1c9c2d90332154c145c41303c9014e0cf82d90dc61bec22f8053133e326c0f185bb0ab20a04087865b0cae0a2c1908a810a250a2e029828b040e09bc3388d990df61b8c029899f0b760b640cf81e3021e326c1408657143a0a2c103826f072619c4374845f041a10dc2ae855309a213ac24783b309011ba61b880b88ce3014c0cf8c9b05b21b8c0f1810f0abe267c2dd828111ba195a1c9c28b00a61bec0cf845f1936156432d820d0dc60e4a145c19f0df6014c21b82d9133e0a2c33882f904c20bd2338c1fb14250a2e37d8053193615643718281133e16ec16c856906020bec12a81a710ea018a0c6c2a701c72e540c68a6c80a7067c07186e30df6014c22f82d9082624940f285bb0ab222ec554865b064a144a071c6fb033e10dc2008a130dc610040cf86fb086e0b6422f867110f6041c2b4828b08fa0c0417d80d904ae2a6449c812b03aa07cc0bc806301c61ba243dc96906011bee55184428caf22ec43d4415882a0c8432b89e68ce3294410d44c388ca0ea225dc45f19290de616c865c868b28741ee419f923a09bc0cf899f14890b3642a84408587305c2618c4e833f2a2425d413b828604ec5b940e381c6067c2f48a8e833f1bec1a28191897a3132071c191151e0b3416180e283230de4338819f03222f2a1bcc34506f12a26100878f088107b60f68a890172092c4fb4aab90aa290a544c51903da178453cc373017120b63c788550b650e2e1ee83bf127202c41c5437997da2f441bc8b0485d320b4174425f84be087253ac2e9042e02140a3491d85b20c023aac1990aa6326a3a8c7590ea61d4448e875494c7326c1408a428cf72fdc575822d182912f625e867a8ba7174c5444a4585ea285a031c06307ae144a509c01d118d180e16c827f0af6284a2e9cc210686307a2d9c20f034e0be225dcd0f142d100616c8cbc833f0b3425d83b70ba616a42d98ae30186067a00ec01d080116fe09d8b95031b0d0c5cd40e3831a0b3430185bf14c6038c05f819e9487288c17c4a41828204ec588405180a2014c0f140e3948229140718a4294c7298c53c80e314e927460228075021e078a4b0c961189919c657b86fb17ba0de45e1439385b22aac23e8301040219c464d85bd0abe157414085cd04ce27440c5830f072622a2555c2d9082612bc65585130b762aa6209832d86420cb2552c50d0a7123ce28a88f295472a8c48dca1705b2337a46ec55d061d21ee4f381e48eeb13643ba42af87920aba401c31710061a623ecc24b08f1003e3ec88dd001e21ea0d0c1a103ca013c643425b862e246c12d4aa38f1e15dc13f899f05b207dc5094a9f881a15824fec803096d17b626c844d8792113226ac4d513f90fb62f688af07d92a0e0ac802a949b122c26e89e48daf161436b4a478896344a196c32d03c91ace09686c68c1309540f8401983aa0062247c6090c1e123c1a9432d8abe0cb22fec0210bf90bae2c586b280330bac356801880c3160c03046d5858e1b52498c3f112611c4e13f8712807309a401c45fd802a17f24dbccd1136d1a1e2b6868691631374541466d809219b2305c5a7025a))))) (q (q (q (ReplayFast.packedGroup 6 0xda452540f587f203d2301c985041a267402180c6841307ac1044099840a080c04c45c383de15ec2e141c38a32070a2e9c0830e0516e6012828503d223121cbc4870efd079e2fa860d0ba502562848c8d03ce16e404a839687c70dbc28483e286ef0ddc0f3408588ba251c04245f78d7e0e022f4ccdf05f50db6284836c8bb3176403a45cb88d20e7c2e545d981ae20ba28dc54d0a35174e2ef8929085517361f7852a82d305a434a4597809e165c08842e5902e0b922e4c7650ece0c4c3ac41cd8ec207322e1c881129604aa192c583064916ce00a85b285d7164c17545bf99ca17da2dec58310e114160298504869f0d3c4af45bb89b619ca042c0850d9516ce010863c8b5f058c38c45538d2e188c48a452b8cea118c4e380b88977159c2c1850b097513e6337823d13b2028430a84de89ef13e427b408581020214154437588e20dd42f5432593c21ea44aa832485e302dc17841b1836209221f6c0b909ee0f44349847109f10c96198832507d9123e1f78459091e28c2280c4670026042c0c044f9994e29540ee44f788c60b7450244f58af6137431344df88be12042148932883f09b430a42fd883e12020d8c1b105fa07244b689c483bb118c0ee89b084a3164418041278afa28f4093825089870b7436b423384e208ca252c2711a4d09b64fc826c891f173409d4427877e02a220ac457058910060a385091319028e051801302b5070e24984d08097012c0e143f78fbe022446543df8a5608c20b8c9990879022e1fe836b011625240b8847f0f390f360538074876728e4445811b058907560ea85c8875f07a40f5810283c7078c01543a98ab6126419b821a82cf272c0b38ab88713123c3ab4379878a12020f1c3fd03c503160a380c500550dde1e2870a824b142409243718e1a22f21b6c6bf06de1c2a145c8f70f02047c43241cd8ea61bfc3ac41a1931e097a087c04700e9014e0e680531122043c0d086190516014c21b8431114622940cf88970ce62262156c4930e5606ac15643598b2616441d583a901ae24e21a8c683075106be0a381af010629d21a2ca2d17de050c325431d863a2fd2145c05305150cee21888aa863b2e9c09c8c58861f02dc17942e1920a0b6628a8906853b157c46e41d38932031606281d2852f02ac0568522835f02cc0a384f909ea02bc0d7428b90aa22aa141c8f311e909fe28088e6831b1bbc0c685d284cf036413a41e386ee0c3a0eac1d503c6238212fc2110c1208320f2c5090b72097c0f341e386260c5c46741d5862a0c5c4644027926211640138a3b06e20eba0e6c10f087606820e2c45f0901048e2c181228343014c455419f914a135c45141258b0614e2013c02708b20ddc51d410f80a62282081c21d05d10186363878080a7018416c805303c624940f2800f0aa61a04217860b0f02197436340d184960bea030c2d900a62874007856901a207140e682971236018408183a500be19d4358842f05da07cc10081ff025602e41e882c10d2615341ac810f08e229943238ca7019d018616c891b033e1c4c00f8053143a034414b81a104fe0bb405c80eb024a278c230800f07a226640ea806110f606f414183a30622099a141c2d90e26007c00782ed07a20a061e08480824b0b6418080d103aa067c16c805312360a5c0d0827f001e1c4c092801f05da0f44140419f833e014a030c0d103aa014c030800f12360a5c16c84350e26068400f812504fe0bb41e88301050308040ff835884ff0be40f982ba84cf24644748901094a244a0cfc435001d034602982d9001e15a464d85bd0ab2154c2ae8435047e29bc038819f05b216f40078a0106a1014e00782d901a2014c0f241af893229d40d7852281a3003c0688241933224220e9c36d0b71065e28a890e8277219c16240d181a22472089c3750bb1034614580d0821f0c741e6835881a30b6408980d10fb20bea068c0d104020b640e281d304ce043c32b8113087e06642a7800f09be1c5407380eb039a075424b81ff046e0d14640819706b204ec19d4197990208dc10081ff07be04ee31f8793032e09040f981ff05f60b9c3b9827f13d204ec161427f9112239443088fd0c0a1f02120c1910ee5044e50d800e821f03440e980270226003c084c4391211034664d800f00a7154c3408908801f003c1bc82d90602003c16c81e3008625ba007c05305b215a414e800f133e27ec084867508c6017c1d282ed021e161c4ad80d1038602e41eb84730d25043e1d282ed00be19d4492810304fe267c16c856914ca1a6c1208a93143a230405c849908e6018c349410d8a120ba2084c00f053a18cc4cf844508021e3a007c29d001e017c1d2825700a619d416c8a93143a042401383f7017232c404884730f99042614e800f00be0e9412b8053085219d416c8a93143a009c1fb80b9012211cc349842707ae24e42a7833312f10066042807f0cfa0e24370400f84ce003c14e82d915260734138802905c20422007c00f0c320a7400780190889003e007891c82132aac2224051885a2422007c5bb001e014402982010f861112028c29d00a60b64233810d14a60794028810f066e0c1413782730506070c4978180801f0a742e1855305b2014c2dd82e10212078c222819904e609bc42a84d3050225c42ae855f01ee04a405c842707820f14109830f062222e448189071126) (q (ReplayFast.packedGroup 6 0x54e32d809300fa242442a89990f1e1bac119803189a6014c150815309a60f6c24f833300a6208c46f8167051a16ac07e861704020b2c1c487510c360edc1a580311875059e1ed849f0666208c46f828d0b5603f41c48c1082a7208c46f85ab081218c420c86f50c461f8a049c0931211053e143898a8127127c32d808b012621541fa857d0ac606b40a9807d13320ccc3c78053022a053c2a483db16b20e24598813902861ef45878a590baa26ac0b3415387ea116c300836d1406187c15f83630571042e1968a5a8127242403e8053022a022c32d849f10aa266411980930666054c4ae814f19c6042a0a9c49f0666014c08a82ff04a20bb46718029029e02b4050810b82ce1ef2049c50902a60bb43c784d31332014c0498593060209cc1c08369149628ac2a4811502160e8c04d801503ca120c5ab810d9046237c18b886f0c7a1dfa085c1d3093e0c4419c801503ca120c25086490d82237a049c50902a60bb43c7899910aa158c2c189a3123e024c082c0ad06d2109c52540938a12074c2698053022a127c29180b908ee292c0d781050a92024a082c9ab06b1024e02988230a121474150810b0ab613ec200861301260ad455c810d020a2cfc5a384fd168506be19c8c7d01b5054e3c7885505fe0bec090847903f60a143dd414f8b56237a086c82311be041418b886e8217142408683af0356081a082c483093606bc3bf81bd00a9022e03e8171087d01f632d849f0ace242442a8577085a01f4045810507de189c2df84c30a2609c412841058116196c484842d00fa15dc3c7849f020a0b74180827103f6144c2c282c10ab21a2a082c08b00fa196c4848855016610b42bb85b90f1e134c4cc856700a6127c082820503fa349c18083a906d6164c4c9810b13f22772085c1e304350416216849f0aee266442a856700a612641b9812b132231dc0a7408b921210b403e85770b7221542b3849f08ca04141f7808b0b7e189a082c4650cb624242bb842d0b72042c16e83210bde0c0413881050fc9042e03e865b1212215408580b3085a15dc2dc878f0ace014c24f834d093a1164102814f132224143b982d90689053e0a3863b02a6053c09f877288b3127c42a8577085a16e4029834d093a119405982ed0f1e159c6938251060218ec22c8147082603a4336811088b315dc4d581fd06b2011c4b5802a82172424085865a875304ac63b863a810b1e3c17f81fb02f101f62c189090aee196c21685b90f1e134c42a8053010a11944d185090de211e40db82ff05da040c241807d01ee208c3f281c10efe221203ec909085a266442a878f09a601f40f1c311117224140f188ec810b021448485770cb610b43c789990b96042c24f89990aee10b41d482ed0b721e3c42a805304a20c042c982db0bd606dc08180ad0aba116410d8991058207f41b94459811e12621d4c459091e189c08d815b00260ea22e5c053093e09c44ae81fb040a04ec671849906e6264436f87bc86e70f6c45c83730ee512664d78a270256051e36387728277116409d848e82171e3c08581fb05fd042e2168178810b24242bb865b085a1e3c4cc849f05ba119c3758a0309320c04026c46705ba160c2dc85670b9607ec07682c112f602140a3810b0099126616e878f13da05e21a6c9f9126100a62918a4b069a00a424c81028bd7164c2c8858114960d341828029002e27e400045cd86ee17aa2e5c27104e619e448f458588ce11fe663899102f90f3e13982b38a321342089c113070211fa0bcc94f0dcd025e21885770f1e21542b1805f074a287c13881fb040a0e040ee84f7079e025c34983c102f229941b5839f0566264c53882c08567158c0958c770565036e037809301b5151e2c2805f05ba09c41378063130e0e0209dc55b132603b409d41698fda24643e2882b02d222320bac05f074a287c138826f086a17340ee84c507ae1a4c4e78175145e06542758c6c82eb15ec0f784d10ab6151c0ba839f018d0c861f9840b081a172a082c78f09a62154029826903f60c840828ca71376021c4828823090a18ca190c2dd085a15dc49888af13fe0b02045c3ef0bde022c09d83211505172e0008097030114ae03a860c897714240568369079e02a20ddc12b08f61aa40dd80b888f309bc17b81fb138a040a1f1c65d07c511c6218878f00be287c13781fb09ee0dac29540958a12017c2a3826f07020f5c1b480950d250cde02f826f08e20e020ddc2ed0f4d049625d82dd024a13120dbc5830ab60ebc1b54085810a11e41e28147016e182c19b41ad8b060a140f481ad036e06ea296c4850de5131602f8a1f04de173427b447f85ba287c17c82ed127911563a78891114a225c2dd866f103d0ee634c86210d0d0dae2bb85630693156c2af89a6811718541f784590bde0414015836b011617ac14f85cb08fe0e8a0f1c6230c92115432083b90ada0d2429684c4828f18540858105028e078a32dc8ab0e8622ac029865b114210ec504874f114a19bc40385bb103d19be07e889111320c5c2e7c3e7096f173c25b465d88fa180232dc8ab114210dc44b4619850e039430c4169838205a232bc1c10ded192e242877e8c7b1f4c0e088068c670704490462788b20fbc09d447188c6271c23883f50d260f44220461983de199a306c1eb040d182e10e89d68c13096c43989950f5d181602781de87f3) (ReplayFast.packedGroup 6 0x27421d8142813b06a403b8179144a027423181e31155027603b817903762894455805b8a1e0b6c13882490b12048450e809d00b6063c4b641bb835205e403b84610376078e28781d10aca09242cd8cd3192905e60bc823300ed074e11282488353074c0d481ba83a706a400c889e8353090403b8271017a07441248221088505ae21a84f503ae071c1fe8457091a141c1ba85cd075e040c0b58381073602ac072893f096606a207ac28701e9044e24681130f5106de101823880ef01dc0db81bb944a22aa0dbc07702f30064451407782ce01dc0bc8127833610c427a84290f6a04540dd87c5024e06f455c86cd014628bc0598901036e2c9a0dec7ed011223620ddc19b09ea10a408a84310f6a049c0158a2f0166338c59389010f8a06de0a4888c805711842b2850d033615f42468955097600ac385886b035a0e3c17e417982ce05e403b419b8862017c50f842904de0e0419b847309ee0f5c34941798862050a092c2dd074a2894092817882eb04444c8802502d5021e0ba8087088101de0b38077033605362738435035e017c50f814d04de0fb20d7c9990f6a045427381af0fda1f1446c80891572354c4ae8737042106be1e9850d064e2124642419b80ee26640a141818b06141c53241438032244a03bc077144a110403b84f502ce28940a18125074a0b740bcc4c5145e1a34552414380ee2894415816700ee024c27c8a25118e1fb43c087c511b203e41e4808915722c0c1aa8ae302862922049ca2509ea1434195886b012628bc059822312c630ca049c50d065621ac24687a902d6075c4c881a880ef00644128179003201dc48980190f1e134c0c040878126021a0c0c8bd11e2238c22688d080ef05e40b38077012a021c2204077803205e40b389130032215403b88f111c61efc4438779121e24441f3837d0d7505e60b38019086e244a0bac437024a05d20b8c8690bc6255418f854282d70ebc248810282d31234174416782022422015c1d30056150c19787a882cb1dd43ac41578aee10b42dc836b03be226c41941538aee10b441d85b903be0ec428040c988d20322089c86d0205040600c8a25120502f600c8902812f264415d408b880e129a018c35107b500be3c185388033127c02980310022007c08c80190d121ad436e86db011619d4350811101f2008c16d82710ba608640de83970e21008e03f8011004202044e181df02c90066011843b0032014c504843708621152011c8a1003300c405880af014e008c00f801100a6127c1508855133201d40458675086210dc088869d067219ac00c8233015e02c428f849f00fe2ae4008802306720464010808103be00bc04b80bd0336200c13f40bd94be02f45938b1709fe297a04bc1190e121aac36c852d10510066053801100ea02bc00f8083076a0e2c085801881171c0401840878ac6118c04b40318cb600c4029808b0202017c1d2823304d20b9c16e846310561fb444681c104f6044c16f80f7131205f40438145046a179416941138bf217cc0658d35046a29fc21541018cb608cc080410d829210aa080c08b00a60404415810d10561fb40e0891902d2223416f85f9019614d411841018116014c4158101021b1e0407c87c48203014c32d8031011620ac3f6810d11d204042bd81ef0926248c0e088c7062e101c37a866502d50406029849f074e0402086c05310561fb40e08583021a15ec0f7849313b609dc14985f90832044c26984cc8227160c2bd81ef0926276c2af856712d610a42dc8053094e0c4406389f912b227741e78206821b10d4029849f032a040641587ed038222343258916811700c432d849f0ac6022c2318093012f151c04b40938466160c37584708117196c11980310cb610dc029807d8a9210dc3c784d30862266442a8053011601f404988291006201a049c07d0126040430488b5100623d2080c1c11052200c31e40938fa61fac3cf87e080ef15dc21885b90f1e21542b1810d00ed022e21b8053022a15dc21885b90f1e134c4cc88550ac6127c03e808b040225c408683330126257455c811302022cec18d881082270704116881106362d0a086c4610a1211e4091408b80a621544cc84310f1e134c21b807d022a127c03b833301160404408831b14210406080853b0a7a1682080c77f074221e2045c8550f1e134c04985770b72014c0de81c110220c6c1d0870f09060d8c4fb808a81271f5c1d084850fd1022e2bb85b910aa0ebc08182ed02f101de2b1846100ee048a03ec7dd1032070443f877f090a239203bc43110aa16440db85930aee16e421b899900a6074c25d83e308f606ec35480130172077c2954031806208cc32d403180622422036c1ef00a618643218069041900c6086808b0cb601f424f856310aa26643c7806d0a26130c018406d80fa022c32d810d05ba21544cc878f08d2024c07b81710ac6014c24f82a11046237c14680fd02020b2c1db85a900da17dc100820502ae2974653890c80db014c41184690f1e134c50f8855016626642b1849f05ba0be41768cc91a4e1ca405c8a5d0d7e06044d58077062e066c437875b00da085454540778dea192423680770ee1024e269805301250436045807d0cb62424029885513321e3c26982330a92024e46f8093081218c420c85528127043418b8487090a22fa045c08b0cb6024c0a9845d0225))) (q (ReplayFast.packedGroup 6 0x110a001c01900062664017805d00c6002408a82eb012e283c19b805f08c6287c27b82ed08fe07741c083d1012a234c02486931992009406e82870c32167c1e081df0582146c1cf803d040a28bc60d8c59181a314c6228c2f05860c0c01f800c807b013c3c0400980c6017401780031332006402c807300120bb41e880b900de09c40ff820505ee01c419b846309ee1a4c0be89ad012a167c1e08ca70c4a265c06e8a2f18362d5462c8c0d18a6311461782c3007a0c0c0064071800601744cc80190f6a2d32037c99900be006415087b5167a2d145a880cd00de089c13585f11a8a068c29b8b3904062d4a037c019168a2cf46a98ab900de0064150820300d72ce406081a280130164031805d000626641d2812100d61ed415d80ed0012140c4b8406b80e2048415d812b004a077c263405980c601740178003133201ec04182f700b20cdc231847f00c10166001802f00ba018c03d808307020bdc13882ed07a226641d6833f00321ed452b8b51165a01644c984f300d615ec4914059803203b40958497163e2ce403c818500660162041c05d0032017c2a48b4c80f726641d282bb01da01ec04187b5001300641508b3d16922c7c0048b40810704844b88025050a13ba03dc121010e0aea031c05d005e000c4cc801903d207ac0f78063022a19441758163141e0cdc02f8463074a287c30283ff03f211fc15882b703ba0fb4469809518ee15844e4892d13661a944c0406383d6266400c806303f207f402f83d10f6a01be5a28b510a6e2d4a035c7b50ef61da43a287770e761db41f3827b06fe177a031c06313321b0c030406382420e944e681eb133200643da8a5705fe07ec0f98b53167200cc19f83d107022d441d6806b0706028455c8529070e2d541e18b4e80bb00bc21a8002809f28bc516404d8aa20d22017c2410005009e00c82a1187a30b45a984951791000e02e81ef009e000c139820500ea004c09589930a7d000e027808300ba15ec2dc804d04660d8c0f7802f0602164c0018667048a110402f802700ee24fa013c28700de035c26f88af0222009a001c3010b26017c36282330af616e40f78019054203b409589910cc2004c06e807503be035c2408933088e1e1c33d89750f4a13041b285d719d20554070821515ba000c5ea404f810601742bd804d046607bc176802f009e09cc17b8381038601ec33389930a96023c22080630389023e1e284d080f70174017804f010604ac02682f701e203b44c8802f003211042b3845f018e247c0be89af073e19843e2404f846615ec2dc81ef00320c0402f820703be0ec4009804f025627c436386610e390176041802f00320a84119805d0d8a01ec13981ff040a065403a8be315fe0054009804306c604ac5a987ab006e2e3a03dc05d011e00642758195127e30dc14b80d718b214c462b405d811e006415080a7070213ac0ca83ad1832083454b8be300ba08dc0618c2d00f60d946a28d19030e06145c780ed1791029e275820e811f006404781fd032a3132047c6c30032023c0fd81f3032a2f8c54b8b8f0322302c0618033030e1962047c23305921b0c0f4801909d606541088191076219343944087840e04ac042c0250026077a041c02f0b8613ac0ca8019189901f65e4800918590136221802f805e021c21b8115003208cc026869f1699013621b807c805f15dc42a878f0ac610f4042808306d600bc3458467143e01dc02683a910aa02cc3c7843d08ce287c03b8019011d013616e843d0aee1e3c375850b02a60134103402f810615dc042856310aa029c1d480b30f1e00640178205011f1dcc1708a2c805f021404180a706d610f43c780af0602164c03b80ad005d01de03a808f145100be04283010b2609443c789ab010615dc2b18855014e0ea416082870b7210f409d836b05da134c05c806f01ae22bc1cd802f00ee0a72057c5770ac621541d482c1040e0d840a340a7846610f42bb82ed0b7221543c7801906c602bc0ab82f7040a277c0534157887a15dc09d8ce310aa1e3c00c82071356094417489931352041633087bc815f15dc2dc815703be163c00982e90aba2312041c78f03f6017c2bb856310aa0214158878f03f607f436182ed087a020c057814714322a7a057c3010b2609441198019020a029e1ed84990dde22e2041c0850f1e07ec0fe86c305da215429180190ee628b42978c3480ef0c44481890706be224c19e4019810601dc00c8a250db9020e0418077003213244f080b1015e1482041c05300ee020400c808304922894053816712ee19d44f08083010202f2083ca251211029e03b8019144a007c00880a7022219d448440a7803201dc05889e1015e14945128119014e139c48484350cea19ac5178b5e814f01dc00c8a250886110405380b10c1e198c22f83dd020d006603b80190e0d01de0298076829f1e845f88bf50a622f6205eca2f01661fb43e2888d12322984480409d8aca032203bc09d017a10c403b814f141e22aa0a7c14f013a0cec05e414f813a01dc0bc810180b607444e9850f0b3609240f481eb044a15942c1848d031e076c19140bd80ee027405e814f020222aa0a7c14f03a205c427381b0829f143c0e8859b03d209c41248221088a092413881d1064a25b417f41438afa053a04ec0770352027421d814303a2266c27381c90412074c45541438352) (q (ReplayFast.packedGroup 6 0x15c2b9843b01360b8c13380190176035c03a801503e224fa04dc0190042025c4558057033215cc04d80d901ae2a7204dc01908c6008404b88ab0876015c0cc851b0ae60b5c0bb818306aa072a04bc05f0cea0e04010c019016e008417a83a4804300841de8463077622ac0cc8551053615cc00c830f000a025c05680b7153a09d41718599048612fa04bc021077a02dc05883d1077602b423186c500ea263c00989891156066405285510536329a010c097015e06642b9854f01360064218812f087602b405b8071017626b401040bb80322a72010c3a5003a1d3c022898f04c6008204bc0af033215cc2a6809b074a0064218812f086e10ec2b1846300a602ec2c8807b012e1d3a05dc0ad016e19fc2ca40af803208fc455409b8032092a03dc6c5009d015e00c805703da0bba02bc3a508620064097874f086210ec21b819900f6015c04bc3a50d261b1c23580f71132229444b889107ce106c0f0801c80af066421d843700f610c40b18019025e015c4c78693015602ec06a8933143e014c29182f3088e01a406e815903121d3c0a78139033a1744674815116d62d8c2988b6880af10c400c843b025e1b140cc843700f6262404b8311069e164434989ad014a11ac05589330a46112c02b886d03e2026c3a740a789b21d3204dc899114a225c1f3841b0c7219142f381350809025e21d86c5131210c400c812f033210dc03d854f0136164414c88910e9e00860108135114a228c26b8096813710ec4af4097962a2cd409c874e812b218428a88628127014c000812e810f0d5c3624083823a0b52040c8550166129203dc5730af21102015c565030100a62b78864804f104c4be4021973e2e6c1a08b94803f00544e0401785560a8c4ea400d80a6160c00c801f000210c4006827304e2066c0138429022a005c00f80530b0600040068271024d00360298583003e000401082ed00be10a4006848d0a0e05c427a810105d200ac0d58112801b014c02f8583003e000421481150862006400682db143a005c013c57d005100360298583003e00042be800d004e00a624981ef0565009e00f80530b06000402f84290862045400c80178a9210bc013400d80a6017c2c1801f000210a408a857d086200841768019143a16342c9800d09020bf4217846f035a338c07a801701b6031200bc115066601ea006c0ad0afa10c4029801907ae0f4406b8017040e07bc00640178b1a16442c1823b002e15041858504802f004c00b815b12ee00a450382ac80f707543da8b4a803f19d40088053003e044403f8081003219843514021804201ea03ec25906f101ee02985830002007c09582bf11021e5a013c4eb032a2d4a010c021004e273417d82ff0b2609bc49c82810171008602980210242278400881df003e10c41d28019085219ac08889c31671009e2e3857d086204844e683a500a600641508429022a01ec2af854b0aba0a1407985bd0a0e27dc4b88213085e146401384eb032a306403e8c3c80f7014c1d28429022a04842e3857d0c220af466382c90b3a0bfc013c1ef0862014c00c81fb085e06545a982cf0b5e009a03cc01910860b1c3ae407180e21d7c00c82c7108901c6038800f100d01ce231897e80e3014c3fd801910720b1c3a4406f842a018e0da85de80bb13940cc405b842a105c2ef405580220f32027c18302fe039c034404d95222a542248a76805f159401740498722250a01ec013060d00be28683d8801b13ac0ca8a9716a62f8c09e878080130efc2914003914200060018001020e053450785a500b500060018565005e01340048019144a110422f81e3000213d40068603024a011406b829709be313c0b58a2e801b000c27a8565005e01340048a250002117c3628205040601dc0f1805f015602b450e80d7052e164426f848101261f14006804f04d9003600c82a1018e1984254844b0e1606e45178c1b185e30e46068b0101820d92000c0030aca00bc0268a250032002422f81e30002083c106827304de075c27a812501361f1401e804f001900f622f8565009a006406384b500790006001802f0012289422f81e30aca013426e812501261f1402481c703ae12ac25884b30002046c0ba89f904460152024c4dd024a13e4512845f0aca0134103826f0092013c4b98062809f123428381030d6e2702024c45f0aca013400c80c7095e00f648f82bb01da1982017c003005e07e40fa804913a600f4027805f00b606ba024c1fd03ea0c240f786c50b12052c1848589144a00640598a2f12c630ba017c003144a1594017804909ce18b401e811505d610fc19b8a1d019213da024c003144a11040f780030012117c0f181250006002422f81e30592289401781ef009201740f983090126018e136821f01790176001802f009207a410881d70e0a002422f81e3023627e41648a2503de07ac049805500b3141c0b4404993f2002422f81e3059228940f781f70126046c0248331081e12bc254817500ab0ecc05e40498f52107c05e402f800600bc273862d00920534027ca25087d0126001802f007b2894533402f8006289422080030012117c0f181ef024a000c004845f03c607bc0f48a25003200bc17f82b1056e00f410881d7095a000201ec45f0aca07dc1a984f9007a12a41988a36807b0154000402f83f607cc184800d816628bc6274009944a) (ReplayFast.packedGroup 6 0x255a038c13502f20602033c06700e1062e1a3807083130c64038418789b601c20c2c447194d057e223815e81c30b140704181855203820bfc29f01c105ee1b380e082f30dbc070417788ea03820bac45701c105c61fa80e0817f02fc0d240cf860a033a03cc50900f10406246810082071234081416b8dde01c203ec0b100f901de1ab8076825b127c0e640bb817601c426984db14d2244a012c025003e04b4030416984f609e441b4167915a2192088c94701c10426088810882b30fbc070413f94420382099c61501c104c614d80e0824b062c070401d80e216442c78587086e19d409283a500be01ec00e825707ad04ae189807081e7232c43b884701e6203a085c15500d103ee2ac8583003228fc4f540e38a22118409f401d886e00743498053022a042a00ec0fb01c6007207dc54500321bba071c43701f61bbc1c980e3141a014c085c5490215038e00c84e10e82038c0c682a5034e04ca07dc6ef01c60e4c00c8741031a0a940fd813300be0bba057c43b00e2004c09581310dde03ec085828d015d044e089894482af044c4de415582261c920a9c1130511012608980488247044c0914151822610920a7c11314b905360898a648297044c4db4147822626e20a0c113061903a608980e8827f044c64a413d822606ca05ec113017904ee0298020818f223441589130fda031c48c40d983820a52065c0d91039031e24385df0bf2032c13d81c1018e19a209cc99102560fcc10d413588b60382093c113106a1412092c113016e299204ec2dd196e0272090c3c900e1047618b80708227282c2b480210ac61e02088c515122104260cb890a80e3231c42a88c31172231c0388a25118e10c445a875f086e014c084407180a6224411988bd118e01c445c88070c7a10dc14a875f01fa22ca084c8b3126a2112083c637023e107206cc8510fbe0364477403992ea00e41148af28207141c0db85b68203141c2db8201047103fe01386b281c3014c41080ff10ae240407088b7086610e449588ea81ff014c410890101c222dc00c84390866220c46d88eb0da61dc2070c90100a61dc40108821067e038447580ff11b60f9c07e889d10aa10f447e81010bea177c44141018ada18e4327841d0d0e047c47f800d10ad03fe21b88f881c31dc421680e111f6014c41088db062e1eb442a86310cbe23f2070c57500b900e64ba8039045a2ffa067c38f0669031e1ef805a818b203c3c880890f8d02de2c8839f019e060c0738026812b22a435383fb082901e605b83f8802300443fc40218136008416380a7104610c427484e500e201e404a88010ffe10dc2dd87fc812b025401082c7014e026c272882500f2121404d8021058e029c274882308620314375843700e2134c06385bb1031031e40980e10f19031601082c7014e208c21b809b09d201c427284d30862031440d8815089a2032062c021058e029c411843700f2026c27480710862121406388131016031426a40c78b76031c404409580420b1c0538823086e026c03c84e900e2139426984311052209440f83b9103101e604d8021058e029c27088268043025c04a84e10042006442c8021012a03fc0818079012e134c00c8431086e040427284e1109e217412d81c104661f2a081c0970032138441e410189c2212a03cc02101fe025c080891709c601e2080c09709d201c2070c31714662692063c315137e249c0634021812a008404b801909ca217c04b84e900e210c400c843701c2214a07fc097003204043fb80ff0fde13a4053410190aa029a07fc019012e208c05384e508621fd421b87f30b761fc207dcc0f150a0d0c60940518852014207ac57111ed03ce13e81e70bfd03c61cc83da81c316ec426400180a60002062c1410189037600c81608103118439485110e9e020432940db88c61f2206cc279051d02062c18080819b00942d940c98a2e1eca063c4d912a1031626d82ae81870fdc3dc40c18e4e1f1c07e87da817b0b6c4a640bb886a0422057c73b0e5e02ec39c80af0e6902ee42a873a815f10dc21d84310e621cb42f68732814f014c415409b812e026c16380170ee5026e00b80531045025e00b80218032216a00bc021002e1c7c04b80530042005c04d8437022a06642b9843b0efa1dac03884d901fe2d7204dc0210e79025e3c0802180a6008404b84311055025e0108431058e025202bc7b514f50086029802100ae0b1c41540958032219202bc01910ca00860108017003210ec21b8691001e045402b80950f2a1e6c3cc878901fa025a04ac0190d22015c4308019087600840078017086e045402b8071012a025e26c8b5c812b03ec07c87f080af0b1c010843b001e207c08f8017086e008421d800f022a00640978b11027e2dca010c017115610dc0cc856b00a6008400c884080430b1c3c587fd0ffe0f9c35d811f0c55005e00c8097115610c421d8437002e22d4029888f0ff61d244568838802f025c00b8053100a00641638840802f025c4558431087606642b9809b003204bc0558017008a029c25e874e802f025c45581990032026c0558021087615cc2a78057002e24fc108817b0d8a002c123826300e2067c4b287d0802f025c45581990862006404d812f0156008421d85730a9e015c12b82531902095403883dd130a18fc131819f002e025418e874e8137025c45581990042)))) (q (q (ReplayFast.packedGroup 6 0x16e626818b1891006e00684e100a215fc2c3846705ba104c364840b0872003c50f8001021e016c02f801a80c71c840e0873e80bf060c05b84ce80b70034028858708ce0b7420986c9000212bc2bf840b0872003c09381cf150e054a00dc01b14850166033809e80af1384006402f82f21424038817f0ab60dda015c1790e1500a66258bc50892311a012c17f11160382011cc4918ba30842da8c30803704f4103400d92120014455400782ee006a002c00505ce001c17f4005814e00bc02f806d00a61e040108029014e0074006805f00da08cc0178025000a05d4015802300ae028c08d8ab880af05d40c08095090100ae48c80530f02008413d860700c6051410a812501c21f6c0b883cb11ed00a606085f31a6a0434446401d805e014c4158233005e1e0402f800d004a014c010801d10ca01b4230802900a60084002886504f2031c4588a4d11d20c443684029800a1b3c2f98919122e12241bd83e50bf2114451784f106b604c412783e900b623da00ec461005e003448c805f00da014c11980250f020084002801d145e02cc5aa8a15002204542148000803b07bc00287ed018222342f982151a6a018c2d682e7028a05244a980e0801b014c017882b00ae0034230805f00da014c119802f004a1e04010800500b205a42fc85f3083218dc432801d01ea00a448b849311ee0f2c08f88e91162244c0c780bb1342128a014c02911ed00760028461085201f40bc801c805300a40b483cb11d200ac0bc818c80af0034017806f10ca00bc119805f047a029c03680530f02008400286cf0bf6114c46c81bd02de014c01787810042017c00286cf0bf2113c1e3806d004a05b402b8ab9071a051421484350b4e049437c8449149e04dc564406f80be00bc3c0802500da0034029848108be05d4415806f0daa219203ec02100b201be47485fb08da100a02fc00700bd01b601787c480b710a44744025800e009417f405982d20a42012c053000e00bc012805b00b220aa02dc46101c602f44e78d2680b30094017800700be1e040298021000a016417382f502d2099412e82910be634d444687ed0f8a0b4408689190a1205e410b405985ce001400689190fda01bc4464025805e1e0400380530042001401280ab04660bfc173882b0fda223417a8063001a085448c4025846600bc02987810042001c02f80a10fda1f1446c808915f1008e02c87ce800f014c017882b005e001c138802504de09a402987810042008c150800704de014c017878100421c5c2d1838108e60f14097828b0c5d008e3f68865001a223448c8d61010613240e08912800f008c214802f11d2001c01788d9000a00bc3c0802300a610bc02d863509720084060882a80b704ac2044023800e0094139827100a600bc3c08021000a008c02d845f09020f741dd80b100fa132c0b08001012617a43638591144e1784063848b09ba0a6202dc02f0881008e0128053005e1e040108005086a138c011806d12ce2d4c08c80008047001c1398271005e014c11f80a10f02015c47480c502ce030a003c02504de014c01787810042016c0118675070204d40458d0f078207bc00380008047016c13782f5004a014c0178781004207bc011814302b6022c03f86a100221982045c26f070211cc09a4023804a15ec0f7826f04e200bc02984f500460e0409a80010aaa023a011c6a10022008a02dc46104de00bc38b83d709020094029802f0e2e0e04064846104de09cc13880050b460f041d28781004202a428680c680b3022443b402b87d6041a012c08b005e09bc139827100a6016c22f80cb01a628bc0158329001a040402c810f085200944b840d3805e1e040298021189d032e31480090901016e045802f00a61e04010800500b600ac030405b805e28bc48c89170912029c1388053005e1e0401080050fda016c44640c1800a177c44640a7805e029a045c02f122e014c489882b04e2014c01787810042001406c87ec805f014c01780210e7a10dc00b84e509a610ec00280c10ef21dac08e808a8183014c01780210e7a005c27282330ef2070439440af825a1722017c431087610dc029802f08c60b7433a807b00be0e940b080011a1d027e5ef80b51715018608a8b4c805f10dc0298115169a00160c88053000a152200ec1710261001607b8989141e118c00e848101a60b740be8005029a00bc1ce842f0862010404f89b500260b740be8061030a10840984005828a160c2a6815d199a001467082ed003203ec6b28d07142900be33a8001047d007607b846305ba05f40a2802f003a0e92017ca0f0cea006402f8381078211cc000854d02ba064c68380fa803b0b9c02980f708c60b740be8a0f1312064467085db029a00743c0802f008211f44fa80af085e030407e88e88183048440740af81ee118c670814d003a1e04507898905ce00bc057819108820b74020813b05ce014c65c82f501e6027c1308a6b0416134c27384e31226245c0658485146a23a2017c0f7029a00743c0813b00a6283c0c880c108c60b740be8145005e244c41581c101fa34dc43e40af8cea092c1c0401d80a6283c4c4843b0862017c50f801d08fa1b14025809f0c8e02ba0c8c43701ee10d40c884370852117c4c482dd0d8a05f4076806083231e040c880f9086e1f120c8c0531281063e0e087ec831b0564098413588c2) (q (ReplayFast.packedGroup 6 0x41ae8003001a014c0138024801b018c0008003002e016c23e8009000e058c00780530d8e03fc06780e7022201640264003802a0024000835d08c6058c0078053001a005c02a816b0a9e008401a80030d8e0f54302825e806b279413182990c3a16444bf40038012005c61f8003152e00d404f40218012003c06d8113028230fc01080ae807f047461f400d80020034012c6c700c5003600a8001003a0d740b1800f00a603dc1ea801f187e003401081130c0a301c01f8023813e2a3a010c00f001202cc01d8a2c801b003c02983d500121cf40578141001a181460381c10ef1007e00780070012014c010806d000a010c1f3811d096e0172000c05300020084031400b80121b140078053001608bc0208332800300243628463001e014c000810f0156035402782e300ee16c400f821c802b003c003800905990006004800f000207fc1028023010230fa000c0090d8a0194231800f00a6000406b804f00ea0114171801500ee00e4111810301020024045400180121b14231800f000e014c000898f00d20f5432880ab015a039c0758693009e17141718047004a08740818085007201da000c0090d8a076400486c5000e1a4c0528a47070a000202dc00900b5022e61f810f151d007e372801d038e007a040c005023a012a006c0810019000600088948113000417840838f1e003203fc00105c901f6512800c80f72824006407780021f42039c433001901c62bb800c80df15d4006406d80022262031c0010e9d0176000874c80ab0664006404b8002228a023c591106100ae284802a808700043a5404183b20234023803d0dca1644466879c8077042408e827e804f009c117800d0afe12a4074403381ca01a40288990805b0004450401b80022012007c4370019002621d800c800f10c40064005912e0006006801b0066001407e802d09d2001c0298001022a00845a9800f0a6a149c2998b4516aa2d441378008800b00143b9402d801a00cc0028001114e139400380530a9200ec01689028077001400789048067000400288de806300a40c0402d823a27f200ec4e50019004632b8778800f0b74180801d000e012c00882dd00a600040394011801a0b74180801d0022000410088a6803b0b741808271001a004400382dd0602000400e804101aa263c2ee8205114d008e006824d0331007e2fe80cc803b003400f8011000e00141ed816300a6000445384e50666007408b80e502d600841c480af00622a840198c10803f00340088007000a0f6c0b18053000200b445384e5066600740118129003e00c60008333000a0f6c1c480af15422f9c05a8b98804700340088001000e1394199800507b600640b5401d87b6014c00e801f804205aa00ec3db003600041c480af18862d641468c1080230b7417d830104ae0042003c2dd05f60c0412b8007002300344cc82f4800f11a416e82fb00a6000403d8011001a027450f88550002007421e857500a60b74234893b0dd60bec18082570062007c0118185000d00c600686eb08d20b74029800102fa0554486402385f60c0412b80b9003e06140b8817b0261007e0a785e88037014c002882280230374670400f90aa0032000c00d004610e400780210002104c00d843700dd000e0c381648003003400d8439001e10dc028806d0afe138400080550d8a08141018655002216442c582db0062000c0fe812f00ba05640998077003e1be402189cd06c60eac0ab811b09da01c401c803b00421cf41c4822b00c60704153871b15d901c603e807100421c8a03ec1210fa901c65f08bc715fa302405f8c2a80bb00340368011086e10e4000800f05b6006c10286550406008c02e821b07e20fcc0af82ff00421b143308785007209741b18359002a0f6c03a80ad0d1e0e143d8405d801a00442c58439001e0004028843700aa000c4c780ab05ea2732018c00d00da15fc02e401180da000410283008003003421c843700a2000400883db08ca04e43638023801a10dc3b94011801a10e4007843700cd00060068439001e006c0088051004603740004023801a10e4007801b00da08cc272859709c21044206801f0afe10dc03881fb04e609bc41f807d05f616442c580310756051c0b58021071205cc0118bce80fb003403682330036138421c800f003e13942cb8d0f00e3288c17f406d801a006c21c800f0f1e21540cc85510a9e08cc036825105fe195414c821b1972165c00f81a080db003400d8439001e10dc139806d131e1dcc010806f969a208c07c87bc80db0034036878f1a1d01b600682330332153c2a888550f1e006c21c800f05f627cc2c8821b0532007c2cb825e80cf017c0b5401b801a006c16e878f0bd1006e006846705ba10e450f801b00ee01d44c18d1e8037003450f82dd087210dc033801b01a20f8200dc00d0872006c036816a80cf019c02885c1000101b600c823e80cf003400d84670872003c21b85570436287c4c780668037003423382dd0872003c21b801b0b32287c087806782c2017e010877280370034233805105ba006c3c7812f082610e400784370d22287c08780f100ce017c17c81f300da016e02d8a8e80db003421c800f0042025c39e806d00de062c5ad828d182501be5cf82a518bd017e130805f01bd01b604b8a6d054a2a6a033c00d0872006c50f846705ba104c007805f127d) (ReplayFast.packedGroup 4 0x1d1c1f3827b002100ae016800100f600a403e800700561fa43f085cf0fcd00ae000807d0106134c00c86fd009500a6029801a8007009c03c8509005a1184000807b000e05e4015802f149615740768002804f00040418019006a009c04c8028804f00b4000807b006a044c059800500fa020c2698007001200dc01381090aa61924236803d0d0a0a0a01ec8d50a2a235a01bc11d06e100d6000802d001e014c2a48115006300645a6402982c20502013c001001e002400c8a15188a05041994005805a003c0024025800200640038991013d008600080530106002400c86c5040a080c0fe8039182e0074019800100320a845a2806b1571007e0448580803b0004038824502960aea00bc00100320a845c48b4b15ee00dc5ee4015800200641508b9116aa2f9401b8b00801b000400c80308007000403881eb0581000600a8017000200342ed842300e6001c028800300a6015c048812901de00f400e83db003e05840a88c77027e00a41ca8049014a01fa00fc053001a001c02f401d80a6019a00bc00d00de007402a4003800204bc00180010bb6014c0198087025e001c052805f02090056001800d825e0002001c06f00a9000601680150002003c029800d0a92000a006c00f00a600042a48053001e000403040038136007400f40018012))) (q (ReplayFast.packedGroup 3 0x640958c05003601dc01081bf004a2a32006c00500a6018c07e801a801700c40004003806a0004016807d00f6020c00681fd0016004c15d801f00060042009c0090d8a001c029803301da0292008c001003200b4007807b001201f404181fd04060814362802700e2014c00e8d270072042c000802d00fa01ec0078009002e00ec00a4003805a000403e800d0016002436284610246142400180470bb20d5400981850149003601684610002002400c8011062205ac0008019005a0024002818902c6008c016800908fa001c076800d136a26440524011804e0014000802d00fa01ec0038029005603f43be876f0e52) (q (ReplayFast.packedGroup 1 0x3c004801900fa00140018333007e001c000807d00062342003c001005a01f4029800700e216e4013800d0016181401a8163000600240078333000a) (ReplayFast.packedGroup 0 0x1005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21551 : (runProg 6 (evenMask 217) (s21551,get4 s21551 0) p21551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u60 := (R u64 (R u62 (R u56 Z3275 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s21551 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5346 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),Z6512,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7517,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3575⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5559 u48 48) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),(R Z6791 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2504 u80 80) u128 128),(R Z4012 u76 76)⟩,⟨⟨Z460,(R (R (R Z5837 u60 60) u63 63) u127 127),Z460,Z460⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z7000 u92 92),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,Z2769,(R (R (R Z4672 u48 48) u63 63) u127 127)⟩,⟨⟨Z703,(R Z6194 u92 92),Z703,Z703⟩,⟨Z1923,(R (R Z7220 u35 35) u99 99),Z1923,Z1923⟩,(R (R Z3119 u92 92) u128 128),(R (R (R (R Z4903 u60 60) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5396 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u93 93),Z6600,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u108 Z2219 108),(R (R Z7613 u35 35) u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3663⟩,⟨⟨Z297,(R (R (R (R Z5637 u32 32) u48 48) u63 63) u127 127),Z297,Z297⟩,⟨Z1341,Z6858,Z1341,Z1341⟩,(R (R Z2581 u54 54) u58 58),(R Z4116 u60 60)⟩,⟨⟨Z514,Z5968,Z514,Z514⟩,⟨Z1743,Z7059,Z1743,Z1743⟩,(R (R Z2875 u120 120) u127 127),(R Z4769 u76 76)⟩,⟨⟨Z811,(R (R Z6268 u35 35) u99 99),Z811,Z811⟩,⟨Z1971,(R (R Z7277 u35 35) u99 99),Z1971,Z1971⟩,Z3337,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5442 u32 32) u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z6714,Z1115,Z1115⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z7742 u92 92),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3775⟩,⟨⟨(R u7 Z337 7),(R Z5700 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),Z6906,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2613,(R Z4342 u48 48)⟩,⟨⟨Z560,Z6040,Z560,Z560⟩,⟨Z1830,(R Z7108 u92 92),Z1830,Z1830⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z882,(R Z6348 u80 80),Z882,Z882⟩,⟨(R u71 Z2018 71),Z7342,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5502 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z6748,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2388 126),(R (R Z7797 u35 35) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3854⟩,⟨⟨(R u1 Z392 1),(R Z5777 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1545 126),(R Z6938 u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u84 Z2701 84),Z4472⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6120,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1885,(R Z7173 u80 80),Z1885,Z1885⟩,(R u121 Z2964 121),(R Z4849 u76 76)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6428,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R Z2081 u120 120),(R (R Z7448 u80 80) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3519,(R (R Z5284 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5363,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z6536 u92 92),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7526 u92 92),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3586⟩,⟨⟨Z267,(R (R (R Z5580 u63 63) u93 93) u127 127),Z267,Z267⟩,⟨(R Z1282 u93 93),(R (R Z6811 u35 35) u99 99),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u57 Z2518 57),(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z483,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z483,Z483⟩,⟨(R u65 Z1695 65),(R Z7038 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2806 126),Z4696⟩,⟨⟨(R u7 Z713 7),Z6212,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z7249 u92 92),Z1931,Z1931⟩,(R u126 Z3198 126),Z4937⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5414 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z6634 u35 35) u99 99),Z1077,Z1077⟩,⟨(R u108 Z2269 108),(R (R (R Z7645 u35 35) u92 92) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3694⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5649 u32 32) u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1351,(R (R Z6868 u35 35) u99 99),Z1351,Z1351⟩,Z2589,Z4220⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5984,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1752,(R Z7068 u80 80),Z1752,Z1752⟩,(R u56 Z2884 56),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6292,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1975,(R Z7293 u80 80),Z1975,Z1975⟩,Z3355,(R Z4983 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5463 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z6724 u35 35) u99 99),Z1124,Z1124⟩,⟨Z2310,(R (R (R Z7749 u35 35) u92 92) u99 99),Z2310,Z2310⟩,Z3782⟩,⟨⟨(R u7 Z342 7),(R Z5715 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6914,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,Z2661,(R Z4362 u60 60)⟩,⟨⟨Z609,Z6056,Z609,Z609⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z7128 u92 92),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u121 Z2952 121),(R (R Z4826 u32 32) u76 76)⟩,⟨⟨Z897,(R Z6362 u92 92),Z897,Z897⟩,⟨(R u56 Z2042 56),(R Z7360 u92 92),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3447,(R Z5209 u32 32)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5513 u32 32) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,(R Z6754 u92 92),Z1182,Z1182⟩,⟨(R u126 Z2394 126),(R (R Z7830 u35 35) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3875⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6957,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,(R u84 Z2712 84),(R Z4508 u60 60)⟩,⟨⟨Z657,Z6136,Z657,Z657⟩,⟨Z1900,Z7183,Z1900,Z1900⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4866 u60 60) u76 76)⟩,⟨⟨(R u84 Z945 84),Z6452,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2089 57),(R (R (R Z7469 u35 35) u80 80) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3531,(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5372 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z6552 u92 92),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u108 Z2175 108),Z7541,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3594⟩,⟨⟨Z271,(R (R (R Z5597 u32 32) u63 63) u127 127),Z271,Z271⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6842 u92 92),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2542 121),Z4064⟩,⟨⟨(R Z487 u76 76),(R (R Z5859 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1712,(R (R Z7046 u35 35) u99 99),Z1712,Z1712⟩,(R u126 Z2818 126),(R Z4716 u60 60)⟩,⟨⟨(R u7 Z720 7),(R Z6236 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1952,(R Z7256 u92 92),Z1952,Z1952⟩,(R u126 Z3208 126),(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5423 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6648 u35 35) u99 99),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2274 108),(R (R Z7668 u35 35) u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3712⟩,⟨⟨(R u71 Z326 71),(R Z5670 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z6887,Z1378,Z1378⟩,Z2599,Z4278⟩,⟨⟨Z547,Z5996,Z547,Z547⟩,⟨Z1758,(R Z7074 u80 80),Z1758,Z1758⟩,(R u56 Z2888 56),(R Z4789 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6308 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z7298 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375,(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5479 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z6731,Z1128,Z1128⟩,⟨Z2345,(R Z7754 u92 92),Z2345,Z2345⟩,Z3801⟩,⟨⟨(R u71 Z363 71),(R (R Z5742 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6922 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2665 u99 99),(R Z4384 u93 93)⟩,⟨⟨Z621,Z6080,Z621,Z621⟩,⟨Z1860,(R Z7132 u92 92),Z1860,Z1860⟩,(R u121 Z2956 121),(R Z4838 u76 76)⟩,⟨⟨(R u84 Z903 84),Z6380,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2061,(R (R Z7381 u35 35) u99 99),Z2061,Z2061⟩,Z3470,(R (R (R Z5246 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5530 u60 60) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),Z6762,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2429,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z428 65),(R (R Z5806 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6980,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R (R Z2740 u54 54) u61 61),(R Z4584 u60 60)⟩,⟨⟨Z683,Z6160,Z683,Z683⟩,⟨Z1908,(R Z7194 u80 80),Z1908,Z1908⟩,(R u57 Z3034 57),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨Z969,Z6472,Z969,Z969⟩,⟨(R u121 Z2117 121),(R Z7481 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3547,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5381 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u23 23),Z6580,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2189,(R Z7595 u92 92),Z2189,Z2189⟩,Z3620⟩,⟨⟨Z293,(R (R (R Z5624 u32 32) u63 63) u127 127),Z293,Z293⟩,⟨(R Z1336 u92 92),(R Z6847 u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u121 Z2550 121),Z4084⟩,⟨⟨Z491,(R (R (R Z5871 u60 60) u63 63) u127 127),Z491,Z491⟩,⟨Z1727,Z7054,Z1727,Z1727⟩,Z2864,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z779 u32 32),Z6252,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1962,Z7267,Z1962,Z1962⟩,Z3319,Z4956⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5431 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z6680,Z1105,Z1105⟩,⟨(R u108 Z2282 108),(R Z7696 u92 92),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3718⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z5692 u48 48) u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1386,(R (R Z6894 u35 35) u99 99),Z1386,Z1386⟩,Z2608,Z4322⟩,⟨⟨Z552,Z6020,Z552,Z552⟩,⟨Z1762,(R Z7085 u92 92),Z1762,Z1762⟩,(R u64 (R u56 Z2898 56) 64),(R Z4794 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z6324 u35 35) u80 80) u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R (R Z7313 u35 35) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3385,(R Z5027 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5489 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z6740,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2380 126),(R Z7768 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3830⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5752 u60 60) u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1539 126),(R Z6932 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u56 Z2672 56),(R Z4408 u93 93)⟩,⟨⟨Z632,Z6104,Z632,Z632⟩,⟨(R Z1867 u99 99),Z7147,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u121 Z2960 121),(R Z4843 u76 76)⟩,⟨⟨Z908,Z6408,Z908,Z908⟩,⟨Z2074,(R Z7442 u80 80),Z2074,Z2074⟩,Z3501,(R Z5270 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6780 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2452 u79 79) u127 127),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z452,(R (R (R Z5822 u48 48) u63 63) u127 127),Z452,Z452⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R (R Z6994 u35 35) u92 92) u99 99),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,Z2758,(R Z4644 u60 60)⟩,⟨⟨(R Z699 u80 80),Z6180,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1919,(R Z7200 u80 80),Z1919,Z1919⟩,(R u121 Z3058 121),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1002 84),Z6492,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),(R Z7502 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3568,(R Z5330 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5348 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1012 84),Z6516,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7520,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3581⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z6798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2507,(R (R Z4022 u48 48) u76 76)⟩,⟨⟨Z472,(R (R (R Z5842 u48 48) u63 63) u127 127),Z472,Z472⟩,⟨(R u1 Z1666 1),(R (R Z7017 u35 35) u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2770,(R Z4688 u60 60)⟩,⟨⟨(R Z704 u80 80),(R Z6196 u92 92),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1924,Z7225,Z1924,Z1924⟩,(R u126 (R u121 Z3155 121) 126),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u93 93),(R (R Z6602 u35 35) u99 99),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u108 Z2222 108),(R (R Z7615 u35 35) u99 99),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3675⟩,⟨⟨Z298,(R (R (R Z5642 u32 32) u63 63) u127 127),Z298,Z298⟩,⟨Z1346,(R (R Z6864 u35 35) u99 99),Z1346,Z1346⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z515,(R Z5972 u80 80),Z515,Z515⟩,⟨Z1744,Z7060,Z1744,Z1744⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4777 u48 48) u76 76)⟩,⟨⟨(R u1 Z814 1),Z6272,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,Z7278,Z1972,Z1972⟩,Z3351,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5452 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,Z6715,Z1118,Z1118⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z7743 u92 92),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3776⟩,⟨⟨(R u7 Z339 7),(R (R Z5701 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),Z6909,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2620,(R Z4344 u48 48)⟩,⟨⟨Z563,(R Z6044 u80 80),Z563,Z563⟩,⟨Z1831,Z7110,Z1831,Z1831⟩,(R u121 Z2949 121),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u84 Z891 84),Z6352,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2019 71),(R Z7354 u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5505 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6749 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2390 126),(R (R Z7798 u35 35) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3861⟩,⟨⟨(R u1 Z398 1),(R (R Z5778 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R (R (R Z6939 u35 35) u80 80) u99 99),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u84 Z2702 84),Z4478⟩,⟨⟨Z652,Z6124,Z652,Z652⟩,⟨Z1888,Z7177,Z1888,Z1888⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4852 u48 48) u76 76)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6432,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z2082 u120 120),(R (R Z7451 u80 80) u92 92),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3521,(R Z5293 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5364,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z6542 u35 35) u92 92) u99 99),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z2164 108),(R Z7529 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3589⟩,⟨⟨Z268,(R (R (R Z5583 u63 63) u93 93) u127 127),Z268,Z268⟩,⟨Z1288,Z6828,Z1288,Z1288⟩,(R u121 Z2535 121),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z484,Z5853,Z484,Z484⟩,⟨(R u65 Z1703 65),Z7041,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2807 126),(R Z4704 u60 60)⟩,⟨⟨(R u7 Z714 7),Z6216,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R (R (R Z7250 u35 35) u92 92) u99 99),Z1937,Z1937⟩,(R u126 Z3199 126),(R Z4939 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5417 u60 60) u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z6636 u35 35) u99 99),Z1079,Z1079⟩,⟨(R u108 Z2270 108),(R Z7647 u92 92),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3707⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5652 u32 32) u60 60) u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z6869,Z1358,Z1358⟩,Z2590,Z4240⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5988,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1755,(R Z7070 u80 80),Z1755,Z1755⟩,(R u56 Z2885 56),(R (R Z4785 u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6296 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1976,(R Z7294 u80 80),Z1976,Z1976⟩,Z3357,(R Z4987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z6725,Z1125,Z1125⟩,⟨Z2336,(R (R (R Z7751 u35 35) u92 92) u99 99),Z2336,Z2336⟩,Z3783⟩,⟨⟨(R u7 Z343 7),(R Z5723 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z6918,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,(R Z2662 u99 99),(R Z4364 u60 60)⟩,⟨⟨Z615,Z6060,Z615,Z615⟩,⟨(R Z1844 u44 44),(R Z7129 u92 92),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2953 121),(R (R Z4832 u32 32) u76 76)⟩,⟨⟨Z899,(R Z6364 u92 92),Z899,Z899⟩,⟨(R Z2052 u48 48),(R (R Z7370 u35 35) u99 99),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3454,Z5217⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5517 u32 32) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6756,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2401,(R (R Z7831 u35 35) u99 99),Z2401,Z2401⟩,Z3881⟩,⟨⟨(R u65 Z422 65),(R (R Z5795 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),(R Z6961 u92 92),(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,(R Z2713 u120 120),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z663,(R (R Z6144 u35 35) u99 99),Z663,Z663⟩,⟨Z1902,Z7187,Z1902,Z1902⟩,Z3018,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z948 84),(R Z6456 u92 92),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2095 57),(R (R (R Z7471 u35 35) u80 80) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3534,(R (R Z5309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z6560 u92 92),Z1023,Z1023⟩,⟨(R u108 Z2177 108),(R (R Z7547 u35 35) u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3609⟩,⟨⟨Z286,(R (R Z5601 u32 32) u48 48),Z286,Z286⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6843 u92 92),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2544 121),(R Z4068 u93 93)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5862 u60 60) u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1723,Z7048,Z1723,Z1723⟩,(R Z2821 u120 120),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1953,Z7263,Z1953,Z1953⟩,(R u126 Z3209 126),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5424 u48 48) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z6652 u35 35) u99 99),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2276 108),(R (R Z7672 u35 35) u99 99),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3713⟩,⟨⟨(R u71 Z328 71),(R (R Z5671 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,Z6889,Z1379,Z1379⟩,Z2602,(R Z4306 u60 60)⟩,⟨⟨Z548,(R (R Z6004 u35 35) u99 99),Z548,Z548⟩,⟨Z1759,(R (R (R Z7075 u35 35) u80 80) u99 99),Z1759,Z1759⟩,(R u64 (R u56 Z2895 56) 64),(R Z4790 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z6310 u80 80) u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z7299 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3378,Z5015⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5480 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z6732,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2346,(R Z7758 u92 92),Z2346,Z2346⟩,Z3805⟩,⟨⟨(R u71 Z364 71),(R Z5745 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6923,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2666,(R Z4388 u93 93)⟩,⟨⟨Z623,Z6084,Z623,Z623⟩,⟨(R u108 Z1861 108),(R Z7135 u92 92),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u121 Z2957 121),(R Z4839 u76 76)⟩,⟨⟨(R u84 Z904 84),Z6392,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2067,(R (R Z7413 u80 80) u92 92),Z2067,Z2067⟩,Z3471,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1225 84),Z6763,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2432,(R Z3986 u76 76)⟩,⟨⟨(R u65 Z430 65),(R (R Z5810 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6982 u92 92),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z684,Z6168,Z684,Z684⟩,⟨Z1909,(R (R (R Z7195 u35 35) u80 80) u99 99),Z1909,Z1909⟩,(R u121 Z3046 121),(R (R (R (R Z4888 u48 48) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z997 84),Z6476,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2119 121),(R Z7482 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3563,Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u23 23),Z6584,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z7596 u92 92),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3653⟩,⟨⟨Z294,(R (R Z5625 u32 32) u48 48),Z294,Z294⟩,⟨(R Z1337 u92 92),(R (R Z6849 u35 35) u99 99),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u121 Z2551 121),Z4088⟩,⟨⟨(R Z492 u76 76),Z5956,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1729,Z7055,Z1729,Z1729⟩,(R (R Z2872 u120 120) u127 127),(R Z4745 u76 76)⟩,⟨⟨(R Z780 u48 48),(R Z6256 u92 92),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1963,(R (R Z7273 u35 35) u99 99),Z1963,Z1963⟩,Z3322,Z4961⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5432 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z6688,Z1107,Z1107⟩,⟨(R u108 Z2285 108),Z7707,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3754⟩,⟨⟨Z334,(R Z5696 u60 60),Z334,Z334⟩,⟨(R Z1388 u92 92),Z6901,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2610,Z4328⟩,⟨⟨Z554,Z6028,Z554,Z554⟩,⟨Z1763,Z7087,Z1763,Z1763⟩,(R u57 Z2945 57),(R (R Z4797 u60 60) u76 76)⟩,⟨⟨Z859,(R Z6328 u80 80),Z859,Z859⟩,⟨(R u71 Z2007 71),(R (R Z7325 u35 35) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3386,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6741 u35 35) u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2382 126),(R (R Z7769 u35 35) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3833⟩,⟨⟨(R Z386 u80 80),(R (R Z5767 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1541 126),(R Z6934 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u56 Z2678 56),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6108,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1871,(R (R Z7153 u35 35) u99 99),Z1871,Z1871⟩,(R u121 Z2961 121),(R Z4845 u76 76)⟩,⟨⟨Z909,(R Z6412 u92 92),Z909,Z909⟩,⟨(R Z2077 u120 120),(R Z7443 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3503,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5544 u48 48) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z6783 u80 80) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2453 u79 79) u127 127),(R Z4002 u76 76)⟩,⟨⟨Z453,(R (R Z5827 u63 63) u127 127),Z453,Z453⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z6995 u92 92),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,Z2764,(R Z4650 u48 48)⟩,⟨⟨(R Z700 u80 80),Z6184,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1920,Z7203,Z1920,Z1920⟩,(R u121 Z3059 121),(R (R Z4896 u60 60) u76 76)⟩,⟨⟨(R u84 Z1003 84),(R Z6496 u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2126 121),Z7507,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569,(R Z5340 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5351 u32 32) u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1015 84),Z6524,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7523 u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3583⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z6799 u35 35) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),(R Z4026 u76 76)⟩,⟨⟨Z473,(R (R (R Z5846 u48 48) u63 63) u127 127),Z473,Z473⟩,⟨(R u65 Z1692 65),(R (R Z7020 u35 35) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2771,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,Z7227,Z1925,Z1925⟩,(R u126 (R u121 Z3156 121) 126),(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5407 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u93 93),(R (R Z6604 u35 35) u99 99),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2225 108),(R Z7633 u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3689⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5646 u32 32) u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1347,(R (R Z6866 u35 35) u99 99),Z1347,Z1347⟩,(R (R Z2585 u54 54) u58 58),Z4196⟩,⟨⟨Z519,Z5976,Z519,Z519⟩,⟨Z1746,(R (R Z7061 u35 35) u99 99),Z1746,Z1746⟩,(R Z2877 u127 127),(R Z4778 u76 76)⟩,⟨⟨(R u1 Z817 1),Z6276,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1973,Z7284,Z1973,Z1973⟩,Z3352,(R Z4975 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5453 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,Z6718,Z1119,Z1119⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7747 u92 92),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3778⟩,⟨⟨(R u7 Z340 7),(R (R Z5704 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,Z6911,Z1393,Z1393⟩,(R Z2634 u35 35),Z4348⟩,⟨⟨Z599,Z6048,Z599,Z599⟩,⟨Z1834,(R Z7118 u92 92),Z1834,Z1834⟩,(R u121 Z2950 121),(R (R (R Z4824 u60 60) u76 76) u93 93)⟩,⟨⟨(R u84 Z892 84),Z6356,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z7355 u35 35) u92 92) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3428,(R (R (R Z5056 u60 60) u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5508 u60 60) u63 63) u127 127),Z141,Z141⟩,⟨(R u71 Z1175 71),Z6751,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2391 126),(R (R Z7801 u35 35) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3866⟩,⟨⟨(R u65 Z415 65),(R (R Z5782 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1547 u93 93),(R Z6949 u92 92),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u84 Z2707 84),(R Z4486 u48 48)⟩,⟨⟨Z653,Z6128,Z653,Z653⟩,⟨Z1893,Z7179,Z1893,Z1893⟩,(R u126 (R u121 Z2996 121) 126),(R Z4853 u76 76)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6440,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2083,(R (R Z7452 u80 80) u92 92),Z2083,Z2083⟩,Z3524,(R (R (R Z5297 u48 48) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5367,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R Z6544 u35 35) u92 92) u99 99),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u108 Z2166 108),(R Z7530 u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3591⟩,⟨⟨Z269,(R (R (R (R Z5586 u60 60) u63 63) u93 93) u127 127),Z269,Z269⟩,⟨Z1302,(R Z6840 u92 92),Z1302,Z1302⟩,(R u121 Z2538 121),Z4056⟩,⟨⟨Z485,(R Z5855 u60 60),Z485,Z485⟩,⟨(R u65 Z1704 65),(R Z7043 u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2815 126),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6224,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7252 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3206 126),Z4943⟩⟩,⟨⟨⟨Z35,(R (R Z5418 u32 32) u93 93),Z35,Z35⟩,⟨Z1082,(R (R Z6642 u35 35) u99 99),Z1082,Z1082⟩,⟨(R u108 Z2271 108),(R Z7650 u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3708⟩,⟨⟨(R u71 Z322 71),(R Z5656 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,Z6875,Z1363,Z1363⟩,Z2596,(R Z4248 u60 60)⟩,⟨⟨(R Z543 u76 76),(R Z5990 u92 92),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1756,(R (R Z7072 u80 80) u92 92),Z1756,Z1756⟩,(R u64 (R u56 Z2886 56) 64),(R Z4787 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6300 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z7295 u80 80),Z1977,Z1977⟩,Z3372,(R (R (R Z4990 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5472 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z6726,Z1126,Z1126⟩,⟨Z2342,(R (R (R Z7752 u35 35) u92 92) u99 99),Z2342,Z2342⟩,Z3784⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1420 u20 20) u32 32) u60 60),Z6919,(R (R (R Z1420 u20 20) u32 32) u60 60),(R (R (R Z1420 u20 20) u32 32) u60 60)⟩,(R Z2663 u99 99),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z618,Z6068,Z618,Z618⟩,⟨Z1857,(R (R (R Z7130 u35 35) u92 92) u99 99),Z1857,Z1857⟩,(R u121 Z2954 121),(R (R Z4833 u32 32) u76 76)⟩,⟨⟨(R u84 Z901 84),Z6368,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2057,(R (R Z7377 u35 35) u99 99),Z2057,Z2057⟩,Z3456,(R (R Z5222 u32 32) u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z5520 u32 32) u63 63) u93 93) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1209 84),(R (R Z6757 u35 35) u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2423 u48 48),(R (R Z7832 u35 35) u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1584,Z6966,Z1584,Z1584⟩,Z2719,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6148,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1903,(R (R Z7192 u80 80) u92 92),Z1903,Z1903⟩,(R u57 Z3032 57),(R (R Z4874 u60 60) u76 76)⟩,⟨⟨(R u84 Z950 84),Z6460,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2112 121),(R (R (R Z7472 u35 35) u80 80) u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3545,(R (R (R Z5312 u60 60) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z6568 u92 92),Z1032,Z1032⟩,⟨Z2180,(R Z7568 u92 92),Z2180,Z2180⟩,Z3610⟩,⟨⟨Z288,(R (R (R Z5607 u32 32) u63 63) u127 127),Z288,Z288⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6845 u92 92),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2547 121),(R Z4069 u32 32)⟩,⟨⟨(R Z489 u76 76),(R (R Z5865 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1724,Z7051,Z1724,Z1724⟩,(R u56 Z2826 56),(R (R (R Z4730 u60 60) u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6244,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1954,(R (R Z7265 u35 35) u99 99),Z1954,Z1954⟩,(R (R u126 Z3210 126) u128 128),Z4954⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5427 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6656,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2279 108),(R (R (R Z7690 u35 35) u92 92) u99 99),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3715⟩,⟨⟨(R u71 Z329 71),(R (R Z5679 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z6891 u92 92),Z1384,Z1384⟩,Z2605,(R Z4308 u60 60)⟩,⟨⟨Z549,Z6008,Z549,Z549⟩,⟨Z1760,(R Z7080 u80 80),Z1760,Z1760⟩,(R u64 (R u56 Z2896 56) 64),(R (R Z4792 u48 48) u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z6312 u80 80) u92 92),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R (R (R Z7300 u35 35) u80 80) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382,(R Z5019 u60 60)⟩⟩,⟨⟨⟨Z87,Z5483,Z87,Z87⟩,⟨(R u71 Z1161 71),(R Z6733 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2347,(R Z7760 u92 92),Z2347,Z2347⟩,Z3806⟩,⟨⟨(R u71 Z366 71),(R (R Z5746 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6924,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u56 Z2667 56),(R (R Z4393 u48 48) u93 93)⟩,⟨⟨Z624,Z6092,Z624,Z624⟩,⟨(R u108 Z1862 108),(R Z7136 u92 92),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2958 121),(R Z4841 u76 76)⟩,⟨⟨(R u84 Z905 84),Z6400,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2069,(R (R Z7434 u80 80) u92 92),Z2069,Z2069⟩,Z3472,(R Z5261 u48 48)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5535 u48 48) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1232 u120 120),(R Z6764 u80 80),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2438,(R Z3988 u76 76)⟩,⟨⟨Z436,(R (R Z5813 u63 63) u127 127),Z436,Z436⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6990,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2746,(R Z4594 u48 48)⟩,⟨⟨Z686,Z6172,Z686,Z686⟩,⟨Z1911,(R Z7197 u80 80),Z1911,Z1911⟩,(R u121 Z3047 121),(R Z4889 u76 76)⟩,⟨⟨(R u84 Z999 84),Z6484,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2121 121),(R Z7488 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3564,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5388 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u93 93),Z6592,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2213 u35 35) u44 44),Z7603,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3656⟩,⟨⟨Z295,(R (R (R Z5631 u32 32) u63 63) u127 127),Z295,Z295⟩,⟨Z1339,(R (R Z6856 u35 35) u99 99),Z1339,Z1339⟩,Z2556,Z4100⟩,⟨⟨Z493,Z5960,Z493,Z493⟩,⟨Z1739,Z7056,Z1739,Z1739⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z6260,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1966,(R (R Z7275 u35 35) u99 99),Z1966,Z1966⟩,Z3325,(R (R Z4966 u32 32) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5438 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,Z6708,Z1110,Z1110⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z7739 u92 92),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,Z3756⟩,⟨⟨(R u7 Z335 7),(R (R Z5697 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),Z6903,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2611,Z4332⟩,⟨⟨Z557,Z6032,Z557,Z557⟩,⟨Z1764,(R Z7097 u92 92),Z1764,Z1764⟩,(R u57 Z2946 57),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨Z864,(R Z6332 u80 80),Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z7333 u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388,(R (R (R Z5041 u48 48) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z6743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),(R (R Z7777 u35 35) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3840⟩,⟨⟨Z387,(R Z5768 u48 48),Z387,Z387⟩,⟨(R u126 Z1542 126),(R (R Z6936 u80 80) u92 92),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u84 Z2696 84),(R (R Z4464 u32 32) u60 60)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z6112 u80 80),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1876,(R (R Z7156 u35 35) u99 99),Z1876,Z1876⟩,(R u121 Z2962 121),(R (R Z4847 u60 60) u76 76)⟩,⟨⟨Z910,Z6416,Z910,Z910⟩,⟨(R Z2079 u120 120),(R (R Z7445 u80 80) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3505,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5549 u60 60) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z6786 u35 35) u80 80) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2485 108),(R Z4004 u76 76)⟩,⟨⟨Z456,(R (R Z5831 u63 63) u127 127),Z456,Z456⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6996 u92 92),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2766,(R (R Z4666 u48 48) u60 60)⟩,⟨⟨(R Z701 u80 80),Z6188,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1921,Z7204,Z1921,Z1921⟩,(R u121 Z3060 121),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1006 84),Z6500,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2128 121),Z7510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570,(R Z5342 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5362 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6532,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z7524 u35 35) u92 92) u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3585⟩,⟨⟨Z247,(R (R (R Z5576 u63 63) u93 93) u127 127),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z6808 u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z476,(R (R (R Z5849 u48 48) u63 63) u127 127),Z476,Z476⟩,⟨(R u65 Z1694 65),Z7037,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2803 126),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z6208 u35 35) u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,(R Z7228 u92 92),Z1928,Z1928⟩,(R u126 Z3197 126),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5411 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z6632 u35 35) u99 99),Z1076,Z1076⟩,⟨(R Z2241 u99 99),Z7641,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3691⟩,⟨⟨(R u71 Z318 71),(R (R Z5648 u32 32) u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1349,(R (R Z6867 u35 35) u99 99),Z1349,Z1349⟩,(R (R Z2586 u54 54) u58 58),Z4216⟩,⟨⟨Z535,Z5980,Z535,Z535⟩,⟨Z1750,Z7067,Z1750,Z1750⟩,(R u64 (R u56 Z2883 56) 64),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6284,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1974,Z7292,Z1974,Z1974⟩,Z3353,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5462 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,Z6723,Z1123,Z1123⟩,⟨Z2295,(R (R (R Z7748 u35 35) u92 92) u99 99),Z2295,Z2295⟩,Z3780⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5707 u60 60) u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1397,Z6912,Z1397,Z1397⟩,(R Z2660 u99 99),Z4356⟩,⟨⟨Z606,Z6052,Z606,Z606⟩,⟨Z1837,Z7120,Z1837,Z1837⟩,(R u121 Z2951 121),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127)⟩,⟨⟨(R u84 Z894 84),Z6360,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2030,(R Z7357 u92 92),Z2030,Z2030⟩,Z3443,(R Z5206 u60 60)⟩⟩,⟨⟨⟨Z156,(R (R Z5510 u32 32) u93 93),Z156,Z156⟩,⟨Z1177,Z6752,Z1177,Z1177⟩,⟨(R u126 Z2393 126),(R (R Z7825 u35 35) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3868⟩,⟨⟨(R u65 Z418 65),(R (R Z5785 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z6954,Z1553,Z1553⟩,(R u84 Z2708 84),(R Z4506 u60 60)⟩,⟨⟨Z654,(R Z6132 u92 92),Z654,Z654⟩,⟨Z1899,(R (R Z7181 u35 35) u99 99),Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126),(R Z4862 u76 76)⟩,⟨⟨(R Z943 u23 23),Z6448,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2086 57),(R Z7463 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3527,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5371 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z6548 u92 92),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2171,(R (R Z7539 u35 35) u99 99),Z2171,Z2171⟩,Z3593⟩,⟨⟨Z270,(R Z5588 u32 32),Z270,Z270⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z6841 u35 35) u92 92) u99 99),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2541 121),Z4060⟩,⟨⟨Z486,(R (R Z5856 u63 63) u127 127),Z486,Z486⟩,⟨(R Z1706 u99 99),Z7045,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 Z2816 126),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6232,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,(R Z7255 u92 92),Z1951,Z1951⟩,(R u126 Z3207 126),Z4946⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5420 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z6644 u35 35) u99 99),Z1088,Z1088⟩,⟨(R u108 Z2273 108),(R Z7651 u92 92),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3710⟩,⟨⟨(R u71 Z325 71),(R Z5661 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1364,Z6884,Z1364,Z1364⟩,Z2598,Z4276⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5992 u92 92),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1757,(R Z7073 u80 80),Z1757,Z1757⟩,(R u64 (R u56 Z2887 56) 64),(R Z4788 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6304 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R (R Z7297 u80 80) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3373,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5476,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z6728,Z1127,Z1127⟩,⟨Z2344,(R (R (R Z7753 u35 35) u92 92) u99 99),Z2344,Z2344⟩,Z3786⟩,⟨⟨(R u71 Z361 71),(R Z5741 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z6920,Z1461,Z1461⟩,(R Z2664 u99 99),(R (R Z4369 u32 32) u93 93)⟩,⟨⟨Z620,(R (R Z6076 u35 35) u99 99),Z620,Z620⟩,⟨(R u108 Z1859 108),(R Z7131 u92 92),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2955 121),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z902 84),(R (R Z6376 u35 35) u99 99),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2058,(R (R Z7378 u35 35) u99 99),Z2058,Z2058⟩,Z3469,(R (R Z5233 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5525 u48 48) u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1213 84),Z6759,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2428,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z427 65),(R Z5805 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z6972 u92 92),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2735,(R Z4562 u48 48)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6152,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1905,(R Z7193 u80 80),Z1905,Z1905⟩,(R u57 Z3033 57),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z952 84),(R (R Z6468 u35 35) u99 99),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2115 121),(R (R (R Z7473 u35 35) u80 80) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3546,Z5315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5380 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u23 23),(R (R Z6576 u35 35) u99 99),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2187,(R (R (R Z7590 u35 35) u92 92) u99 99),Z2187,Z2187⟩,Z3611⟩,⟨⟨Z291,(R (R (R Z5616 u32 32) u63 63) u127 127),Z291,Z291⟩,⟨Z1322,(R Z6846 u92 92),Z1322,Z1322⟩,(R u121 Z2548 121),Z4076⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5868 u60 60) u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1726,Z7052,Z1726,Z1726⟩,Z2863,(R (R (R Z4732 u60 60) u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6248,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,Z7266,Z1957,Z1957⟩,Z3318,Z4955⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5429 u60 60) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z6664,Z1103,Z1103⟩,⟨(R u108 Z2280 108),(R Z7695 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3716⟩,⟨⟨(R u71 Z332 71),(R (R Z5686 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1385,Z6892,Z1385,Z1385⟩,Z2607,(R Z4316 u93 93)⟩,⟨⟨Z551,Z6012,Z551,Z551⟩,⟨Z1761,Z7084,Z1761,Z1761⟩,(R u56 Z2897 56),(R Z4793 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6316 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z7310 u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3384,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5487 u63 63) u127 127),Z88,Z88⟩,⟨(R u71 Z1163 71),(R Z6738 u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2377 126),(R Z7761 u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823⟩,⟨⟨(R u71 Z367 71),(R (R Z5749 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6925 u35 35) u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2669,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z625,Z6100,Z625,Z625⟩,⟨(R u108 Z1864 108),(R (R Z7145 u35 35) u99 99),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u121 Z2959 121),(R (R Z4842 u48 48) u76 76)⟩,⟨⟨(R u84 Z906 84),Z6404,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2071,(R Z7439 u80 80),Z2071,Z2071⟩,Z3500,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5540 u60 60) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z6769 u92 92),Z1235,Z1235⟩,(R (R Z2451 u79 79) u127 127),(R Z3992 u76 76)⟩,⟨⟨Z440,(R (R (R Z5816 u60 60) u63 63) u127 127),Z440,Z440⟩,⟨Z1634,(R Z6993 u92 92),Z1634,Z1634⟩,Z2748,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z695,(R Z6176 u80 80),Z695,Z695⟩,⟨Z1914,(R Z7199 u80 80),Z1914,Z1914⟩,(R u121 Z3048 121),(R (R Z4892 u60 60) u76 76)⟩,⟨⟨(R u84 Z1000 84),Z6488,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2123 121),(R Z7491 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3566,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5389 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z6596,Z1072,Z1072⟩,⟨(R u108 Z2216 108),(R (R Z7605 u35 35) u99 99),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3658⟩,⟨⟨Z296,(R (R Z5632 u32 32) u48 48),Z296,Z296⟩,⟨(R Z1340 u92 92),Z6857,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2560,Z4108⟩,⟨⟨Z503,Z5964,Z503,Z503⟩,⟨Z1741,(R Z7058 u92 92),Z1741,Z1741⟩,(R Z2874 u120 120),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z6266 u35 35) u99 99),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1969,(R (R Z7276 u35 35) u99 99),Z1969,Z1969⟩,Z3326,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5441 u32 32) u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6712,Z1114,Z1114⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R (R Z7741 u35 35) u92 92) u99 99),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3763⟩,⟨⟨(R u7 Z336 7),Z5698,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1390 u92 92),Z6905,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2612,Z4340⟩,⟨⟨Z558,Z6036,Z558,Z558⟩,⟨Z1818,Z7099,Z1818,Z1818⟩,(R u57 Z2947 57),(R Z4807 u76 76)⟩,⟨⟨Z881,(R Z6340 u80 80),Z881,Z881⟩,⟨(R u71 Z2013 71),(R (R Z7336 u35 35) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3422,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5498 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z6747,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2386 126),(R (R Z7780 u35 35) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3841⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),(R Z6937 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2700,(R (R (R Z4468 u32 32) u63 63) u127 127)⟩,⟨⟨(R Z650 u93 93),Z6116,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1879,Z7172,Z1879,Z1879⟩,(R u121 Z2963 121),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨Z915,(R (R Z6424 u35 35) u99 99),Z915,Z915⟩,⟨(R Z2080 u120 120),(R (R (R (R Z7446 u35 35) u80 80) u92 92) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3517,(R Z5283 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),(R Z6788 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u108 Z2491 108),(R Z4010 u76 76)⟩,⟨⟨Z459,(R (R Z5834 u63 63) u127 127),Z459,Z459⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z6999 u92 92),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,Z2767,(R (R (R Z4670 u48 48) u63 63) u127 127)⟩,⟨⟨(R Z702 u80 80),Z6192,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1922,(R Z7217 u92 92),Z1922,Z1922⟩,(R u108 Z3105 108),(R (R (R Z4900 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R (R Z6508 u35 35) u99 99),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2131,(R Z7512 u92 92),Z2131,Z2131⟩,Z3574,(R Z5343 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21551 ok21551)
