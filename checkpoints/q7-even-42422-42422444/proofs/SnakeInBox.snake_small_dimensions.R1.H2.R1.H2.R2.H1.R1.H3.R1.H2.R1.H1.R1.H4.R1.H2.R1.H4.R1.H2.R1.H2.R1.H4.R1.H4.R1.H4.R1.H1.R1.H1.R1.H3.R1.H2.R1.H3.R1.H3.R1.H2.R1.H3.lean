import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s42683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 7231979435594699227144) (lf 57349)) (node (lf 99517413499043) (lf 8265060162915189489688) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853827) (lf 7822284280641524072506) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214430625952) (lf 1103489669972656136) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9887797121270329483274) (lf 3539321) (lf 7453205266386399789082) (lf 9887797121270329483274)) (node (lf 3020251173) (lf 8412553061706957799468) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 918839884214009920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 1130494776001740822) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256632912558071889926) (lf 1026926274868150283) (lf 891817186803892286) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 1144008871808679980) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 1026930673317609544) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 1103489671851704356) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805747853) (lf 7822194189957278826520) (lf 10805747853) (lf 10805747853)) (node (lf 1548461) (lf 8412553067204515938358) (lf 1548461) (lf 1548461)) (node (lf 12691900401952093700120) (lf 981902373625217110) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3260685) (lf 134704134553680) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597573) (lf 3162443) (lf 6493920523659648335884) (lf 1597573)) (node (lf 56628540203047) (lf 8486466127796380549144) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 8043699252721969889338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531981545509) (lf 1130485979237498892) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288473613) (lf 1026904284635267083) (lf 7010510433512864399392) (lf 3288473613)) (node (lf 3154468903) (lf 7822320301741961707564) (lf 3154468903) (lf 3154468903)) (node (lf 13691871426) (lf 981890278997311552) (lf 13691871426) (lf 13691871426)) (node (lf 15973613744) (lf 1130534358420930582) (lf 15973613744) (lf 15973613744))) (node (node (lf 1253401) (lf 112157300195339) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 864790091615698996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 8412679180088710447180) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 1130507971215212582) (lf 2105533) (lf 2105533))) (node (node (lf 1826977) (lf 8486313005409049673752) (lf 1826977) (lf 1826977)) (node (lf 12953575611) (lf 7527172402059630149686) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956382669815962) (lf 1008926170412744794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 138001460822078) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 7010528436916257636364) (lf 9463472261)) (node (lf 12416508041) (lf 9150611964845915668504) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 1130512367516958732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 855785095410728998) (lf 12013707411)) (node (lf 12953460909) (lf 9371864818334892130348) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 1130525562596212762) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462601) (lf 1117010363385823243) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 7896161325630509187124) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 1035940071595622476) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067233) (lf 1130507971483648042) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843361) (lf 7084387477402337886232) (lf 1843361) (lf 1843361)) (node (lf 7121298999747529801888) (lf 8265096208204882935862) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 52232909938767) (lf 1144037459111002208) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 1130534361642156102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760533807327459983364) (lf 3441003) (lf 936849887495585812) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 7379517379178834346028) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259986953) (lf 1144016568390074426) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 1103478675661520916) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 1144014369366392843) (lf 855785096081817648) (lf 14295408787)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 7449862223) (lf 8043744296414825070664) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1130512368859136032) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426299748362) (lf 125351439925259) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911211163) (lf 1008905279691817012) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272537) (lf 8412724220483030745172) (lf 6510272537) (lf 6510272537)) (node (lf 3293443) (lf 1130511270421233712) (lf 3293443) (lf 3293443))) (node (node (lf 15235063971) (lf 8486367048604578218008) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9371927874227233570870) (lf 14161600707) (lf 14161600707)) (node (lf 17114587351) (lf 1130485978969063432) (lf 17114587351) (lf 17114587351)) (node (lf 3506485) (lf 7010438362724686807048) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548869) (lf 3547567) (lf 7305793433487435923464) (lf 548869)) (node (lf 11611185285) (lf 9150503878454858579992) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182403) (lf 8412580091001303466042) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1103492968507588616) (lf 7181492323) (lf 7181492323))) (node (node (lf 112161729912964) (lf 3359103) (lf 7674611231267590848538) (lf 112161729912964)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 134702523662358) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044238822162438) (lf 1144019866924613643) (lf 891820485338775620) (lf 10256777044238822162438)) (node (lf 11437512780695877238806) (lf 819754095341912116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 9371981927318366765128) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 1103492970386636836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832377997) (lf 8412490000317058220056) (lf 14832377997) (lf 14832377997)) (node (lf 69823350956091) (lf 9371783759039157452854) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275530) (lf 8486511197877514797142) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 16443179112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106663500726404) (lf 3211601) (lf 7305577262904345001996) (lf 106663500726404)) (node (lf 10847144912193109417990) (lf 8265123213309972791320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 9371864826031473524794) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134550210374361710628) (lf 1130493675819008012) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 999900283084193824) (lf 5435957257)) (node (lf 7449468967) (lf 8486403088396713525292) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 1008911876761583680) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 1130496975293464602) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 1026937269984591879) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 8412697194487219961932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058959936684220) (lf 1130512369261789222) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1564823) (lf 6863008534118911098904) (lf 1564823) (lf 1564823)) (node (lf 12819325111) (lf 8412616117599299239990) (lf 12819325111) (lf 12819325111)) (node (lf 1810651) (lf 9150612001129799385178) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 1103496271069052996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 765688909446594572) (lf 10000375941)) (node (lf 12416589961) (lf 1143997876692402200) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129735) (lf 981886980462428218) (lf 126458200129735) (lf 126458200129735)) (node (lf 135805726941351) (lf 1130525561656688652) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 864790088797028363) (lf 936849888703545382) (lf 14161207443)) (node (lf 3959857203) (lf 8486457131592242069548) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989769868) (lf 8486421118188385828936) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056371) (lf 1130493677161185312) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 1026940568519524363) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184537) (lf 9150539922645040398388) (lf 136902151184537) (lf 136902151184537)) (node (lf 1108007568553951430) (lf 8043744303011894837332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018049) (lf 1130512369530224682) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329817) (lf 7896044216647034552344) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933327044768) (lf 9150539923744552026166) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12913153249393756520526) (lf 9371981942711529554020) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326247) (lf 1130534361910591562) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3342703) (lf 7010483406417541988374) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 8043600165833586163756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 7896107289032050409536) (lf 7047028805) (lf 7047028805)) (node (lf 7449960523) (lf 1130507970007253012) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295441557) (lf 954865381221548043) (lf 999903583229689918) (lf 14295441557)) (node (lf 169328347856932) (lf 8412724198492798189612) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396576851988690042896) (lf 963880278534307912) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 1103503965234642976) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 126450951569419) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1026919678201331764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510256201) (lf 9371954912317672259668) (lf 6510256201) (lf 6510256201)) (node (lf 3449251) (lf 1103503966308384816) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 7527172385566955733016) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 9150593966940080570422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338081) (lf 1103472077786349576) (lf 6510338081) (lf 6510338081)) (node (lf 3473719) (lf 828750301493461000) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 891787499989942280) (lf 286731)) (node (lf 15369281669) (lf 8412670144302153367576) (lf 15369281669) (lf 15369281669)) (node (lf 125908377215173) (lf 9371810782835944980538) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 1103503963624030216) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3506559) (lf 855785094605422618) (lf 647185)) (node (lf 792728653582860428) (lf 8043645201829859950636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979639883) (lf 8043744292016778559552) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718439) (lf 1103489670912180246) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282175639) (lf 1035937872303685643) (lf 8781650087062056714310) (lf 12282175639)) (node (lf 105015777091735) (lf 7822257255745224917044) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 7896161338824648720460) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 134701181108260) (lf 2089211) (lf 2089211))) (node (node (lf 990879889287708812) (lf 9371720692151699734552) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705591) (lf 7896071254737473241142) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765570287405265141786) (lf 8486529212276024311894) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 1103489673596534846) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 666609717644263436) (lf 2483101701)) (node (lf 15503646887) (lf 9371927857734559154200) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 1103478675124649996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1204243) (lf 963864884028997639) (lf 855771897110446112) (lf 1204243)) (node (lf 35737416605713) (lf 7822338316140471222316) (lf 35737416605713) (lf 35737416605713)) (node (lf 5167996941) (lf 1026926275271098432) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 138001058578458) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797333) (lf 116555346771979) (lf 2214797333) (lf 2214797333)) (node (lf 12953526455) (lf 9371846808334429126708) (lf 12953526455) (lf 12953526455)) (node (lf 5839151127) (lf 8412724216084984234060) (lf 5839151127) (lf 5839151127)) (node (lf 1720444884563640382) (lf 134701315325990) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7822338321638029361206) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1144034160576118874) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 1130534361507938372) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7453340366678639755276) (lf 13221666949)) (node (lf 101166211170440) (lf 7527082324569524437036) (lf 101166211170440) (lf 101166211170440)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 1103464382010146836) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801155093) (lf 1116991671687872523) (lf 8191210143922015158310) (lf 46732801155093)) (node (lf 12282405043) (lf 8043744281021662281772) (lf 12282405043) (lf 12282405043)) (node (lf 5436465223) (lf 7896161336625625464904) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 1103478676466827296) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 1144034160575987723) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576050203) (lf 963869283418030132) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553853078) (lf 963886875604074580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 134701583761450) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 9150422813661565763608) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 1117019159479009382) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 1130534362313244752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3424627) (lf 936849887629803542) (lf 106507)) (node (lf 12483657899) (lf 9150404810258172526636) (lf 12483657899) (lf 12483657899)) (node (lf 5436416009) (lf 9150485886046581620800) (lf 5436416009) (lf 5436416009)) (node (lf 13355938164155175485482) (lf 1130525562193559572) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295408773) (lf 102261695397895) (lf 108864000032838) (lf 14295408773)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 8412697192288196706376) (lf 14027432137) (lf 14027432137)) (node (lf 16712130791) (lf 1130534359092019232) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 139646433312779) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1144013269855191092) (lf 12685107381) (lf 12685107381)) (node (lf 5704851481) (lf 9371972926716181774420) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 1130534360165761072) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 8412616101106624823320) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 9371972910223507357750) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 1103475376321282056) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440955) (lf 828753600028393480) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 5903624713299868942348) (lf 548899)) (node (lf 125906229436549) (lf 9371900836136794882072) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 8412616119798322495546) (lf 117111747289221) (lf 117111747289221)) (node (lf 1035953273856082082) (lf 1103512759717183496) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647215) (lf 864774695634010123) (lf 7453340374375221149722) (lf 647215)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385855918090) (lf 9150548936441364922432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040730801) (lf 1130517865746268182) (lf 16040730801) (lf 16040730801))) (node (node (lf 14429642899) (lf 981896874993221643) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 7896071253637961613364) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 1130500274633703462) (lf 2056413) (lf 2056413))) (node (node (lf 990895282853150860) (lf 7822230218754297856024) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11732696719620923932718) (lf 8486367065097252634678) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 9224371956933029675210) (lf 1035945569153761366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 1130517868430622782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 6272586616372495335436) (lf 4630618117)) (node (lf 12416508069) (lf 9150593950447406153752) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 8043744288718243676218) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 1130507969470382092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 1026915279751708679) (lf 101166076461092) (lf 1812127763)) (node (lf 1369129474381430800) (lf 8412634126500250615852) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724082829) (lf 9371981922920320254016) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 1130511268944838682) (lf 2007251) (lf 2007251))) (node (node (lf 84122774184073) (lf 1008923970718318603) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622839) (lf 8265060178308352278580) (lf 16711622839) (lf 16711622839)) (node (lf 5839052823) (lf 9371954907919625748556) (lf 5839052823) (lf 5839052823)) (node (lf 9445881521099734106302) (lf 1103478677137915946) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089471455625232) (lf 8486322012608304431128) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 175926222913568) (lf 918834386655871030) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034775) (lf 9150612004428334268512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 1130525565549002822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3457383) (lf 828750302298767380) (lf 319495)) (node (lf 32438747504683) (lf 810742498040643628) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 9371972912422530613306) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 1103472078591655956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268876947) (lf 954863182198259723) (lf 828759099868315690) (lf 10268876947)) (node (lf 12550856883) (lf 963864885371519020) (lf 12550856883) (lf 12550856883)) (node (lf 6375989323) (lf 8486457146985404858440) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 1103486373048336416) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 123152416636939) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814563866) (lf 8412697181293080428596) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120885333) (lf 8412697198885266473044) (lf 8120885333) (lf 8120885333)) (node (lf 3227907) (lf 138001058758704) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 7896071238244798824472) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8265123229802647207990) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 1130480481410842632) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 138004682096744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 3408249) (lf 891795196571336726) (lf 1155085)) (node (lf 26941055131685) (lf 7527109346167288709164) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8043699256020504772672) (lf 110514274869385) (lf 110514274869385)) (node (lf 827469) (lf 1103469879702585366) (lf 827469) (lf 827469))) (node (node (lf 1237015) (lf 954868679756480523) (lf 130854232637544) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9371972904725949218860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1008916274808094792) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1130500274499485732) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 6862963498122637312024) (lf 10403094669) (lf 10403094669)) (node (lf 12953559213) (lf 7822257256844736544822) (lf 12953559213) (lf 12953559213)) (node (lf 8120967193) (lf 1144030862041235540) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 138001864130628) (lf 3326217) (lf 3326217))) (node (node (lf 10773348923200854310916) (lf 9371846792941266337816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 1144014369366818870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 134702523547656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 936849886690279432) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 7305766411889671651336) (lf 90117)) (node (lf 125905692565667) (lf 8412634115505134338072) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 7896071256936496496698) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 1130511267736879112) (lf 1859683) (lf 1859683))) (node (node (lf 11610988677) (lf 3187075) (lf 828753601236353050) (lf 11610988677)) (node (lf 26941055082509) (lf 8486340038001930223660) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 9371864829330008408128) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076833871) (lf 1130496975025029142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256777027746147745798) (lf 1035933474257109003) (lf 8191291221909447508030) (lf 10256777027746147745798)) (node (lf 11437260579116744491030) (lf 9372062976718496792620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151171) (lf 9150611991234194735176) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 1130511269615927332) (lf 2039929) (lf 2039929))) (node (node (lf 12684894357) (lf 7895981166252251250712) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 8486340043499488362550) (lf 1564735) (lf 1564735)) (node (lf 12691900407449651839000) (lf 9150566962934502342742) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3293453) (lf 138002669437008) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3195211) (lf 828743704692031500) (lf 1335443)) (node (lf 10846928735012479320070) (lf 963853890255241240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 8265060181606887161914) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1130488178260787212) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957261) (lf 1035911484024225803) (lf 828755800662294560) (lf 5435957261)) (node (lf 4228243499) (lf 7896107278036934131756) (lf 4228243499) (lf 4228243499)) (node (lf 14631403723) (lf 9371927879724791709760) (lf 14631403723) (lf 14631403723)) (node (lf 140753461969072) (lf 1130491477735243802) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 18143619768341) (lf 1117004865827602443) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 7527172400960118521908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 8486466156383682871372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 1103489671985922086) (lf 2007261) (lf 2007261))) (node (node (lf 1269911) (lf 810731502924365848) (lf 1269911) (lf 1269911)) (node (lf 140200686117051) (lf 7822320307239519846454) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 1130534361105285182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 7305676342096147333132) (lf 10000343173)) (node (lf 12416589989) (lf 9371972893730832941080) (lf 12416589989) (lf 12416589989)) (node (lf 117661167575234) (lf 8265123232001670463546) (lf 117661167575234) (lf 117661167575234)) (node (lf 108203214755541699262988326) (lf 1130514566540247052) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 882806693175001126) (lf 14161191059)) (node (lf 1581233) (lf 7896161321232462676012) (lf 1581233) (lf 1581233)) (node (lf 121510062301325) (lf 7896125307828606435400) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 137999044902938) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 1144031961552699403) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622837) (lf 8265096207105371308084) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9150621000632472748108) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249067201) (lf 1103489672254357546) (lf 17249067201) (lf 17249067201))) (node (node (lf 12953329817) (lf 7379535382582227583000) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595545776) (lf 8412670160794827784246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825364451415) (lf 9372063005305799114848) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 1130517869235929162) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3211631) (lf 855765300040679444) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 7527091331768779194412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416069) (lf 9372062984415078187066) (lf 5436416069) (lf 5436416069)) (node (lf 1621353597059760200) (lf 1130500273425743892) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136283283) (lf 864793387331960843) (lf 101166881767472) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 981879283881033772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 8265105225299742343240) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 1103492970118201376) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 1117018059967332359) (lf 1269907) (lf 1269907)) (node (lf 102816351084699) (lf 9150593965840568942644) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120885321) (lf 8486511196778003169364) (lf 8120885321) (lf 8120885321)) (node (lf 3318163) (lf 1130512369932877872) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 864774698452910104) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479638) (lf 1130488177992351752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3359031) (lf 7305586267904576503816) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 7674728314962298044424) (lf 155655)) (node (lf 15369347237) (lf 7896161310237346398232) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 8486367067296275890234) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024067) (lf 1130514566271811592) (lf 6913024067) (lf 6913024067))) (node (node (lf 139275) (lf 3383707) (lf 8191120065332397817882) (lf 139275)) (node (lf 95119232770189) (lf 7527136367765052981292) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 954868681233039424) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291503) (lf 138001058545686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 954873077803057159) (lf 936856481612562500) (lf 10268893331)) (node (lf 11437512784544503480342) (lf 9150404814656219037748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916691) (lf 1117002666804592712) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 1130514568150859812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684796045) (lf 8486276976612030644248) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211759) (lf 7379562420672666271798) (lf 35738356211759) (lf 35738356211759)) (node (lf 1558297154224275482) (lf 1008923971389489238) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 16845832296) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3244369) (lf 7453151215494289850380) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8412697165899917639704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 1130494775330652172) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 819749693805658123) (lf 7305766425083811184672) (lf 3288604689)) (node (lf 7449600047) (lf 900814490588217388) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 9150593972437638709312) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1103478676064174106) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1026937269984591883) (lf 2214797335) (lf 2214797335)) (node (lf 12416639157) (lf 8412616116499787612212) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653250196) (lf 981896876067078220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089087) (lf 1130514568285077542) (lf 2089087) (lf 2089087))) (node (node (lf 1826967) (lf 7084369463003828371480) (lf 1826967) (lf 1826967)) (node (lf 17114325179) (lf 900819988146356278) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 9371972930014716657754) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1103503967650562116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 909828289194442764) (lf 11074117765)) (node (lf 828759099600830600) (lf 9372062965723380514840) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126458200121538) (lf 9371927876426256826426) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143297191) (lf 134699570495500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 918833285130780683) (lf 999900283486847014) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 954857686116761644) (lf 3959873587) (lf 3959873587)) (node (lf 990904631520952460) (lf 918844282260521032) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 1103473178908606496) (lf 1859795) (lf 1859795))) (node (node (lf 6789122479188201341064) (lf 1035947767908483083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 8043744285419708792884) (lf 16711622809) (lf 16711622809)) (node (lf 999917328870719638) (lf 8265105231896812109908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105569) (lf 1130514568553513002) (lf 2105569) (lf 2105569))) (node (node (lf 15100813465) (lf 8264979098121896673304) (lf 15100813465) (lf 15100813465)) (node (lf 9445602263833815416992) (lf 8043744286519220420662) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913288357932669026382) (lf 1117018059967381604) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195179) (lf 1130525566220091472) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 720658410730946582) (lf 110511187370117)) (node (lf 102815948431523) (lf 8412535047308448284716) (lf 102815948431523) (lf 102815948431523)) (node (lf 4899512329) (lf 8265042170506912530496) (lf 4899512329) (lf 4899512329)) (node (lf 7449960491) (lf 1103489670777962516) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 963872580610506763) (lf 104465953521726) (lf 117108257235077)) (node (lf 169328347856916) (lf 8486511174787770613804) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396644407632502292496) (lf 9150548940839411433544) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 1130525562998865952) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1117019159478976523) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 9150611980239078457396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120967253) (lf 8486529211176512684116) (lf 8120967253) (lf 8120967253)) (node (lf 3547567) (lf 1130525564072607792) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 7822320290746845429784) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1130493675550572552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 7010483398720960593928) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 936823496263729160) (lf 548875)) (node (lf 99517413499013) (lf 8486457120597125791768) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 7822320309438543102010) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1130525561388253192) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 3539327) (lf 909828290133966874) (lf 385035)) (node (lf 846773498580123788) (lf 8265006130714777223212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 58829979607107) (lf 8265105220901695832128) (lf 58829979607107) (lf 58829979607107)) (node (lf 17047609574) (lf 1130511268676403222) (lf 17047609574) (lf 17047609574))) (node (node (lf 14429659287) (lf 109958276907015) (lf 1071978764487688286) (lf 14429659287)) (node (lf 135802505339063) (lf 837768493851426868) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 8265096220299510841420) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1130534359360454692) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200020) (lf 7084360455804573614104) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705583) (lf 8043645207327418089526) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1026938369899003990) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 1130511271360757822) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 8781316788803793485836) (lf 4630585349)) (node (lf 127005875298467) (lf 8412724187497681911832) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 954865382698156090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 1130500272888872972) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 828753601907441700) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 7896125292435443646508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 9150611986836148224064) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 1103486372645683226) (lf 2023669) (lf 2023669))) (node (node (lf 1677893641) (lf 1117009263874179083) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 7822338320538517733428) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054855) (lf 8486511192379956658252) (lf 6376054855) (lf 6376054855)) (node (lf 1720444884563509310) (lf 137999850209318) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 53330676293657) (lf 7896026202248525037592) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 9372063002007264231514) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 1130514570432561222) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 8191264172823892541452) (lf 13221798021)) (node (lf 101166882275464) (lf 8043591158634331406380) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 9371954898024021098554) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071983720075411622) (lf 1130485979774369812) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801122309) (lf 1144013269854748683) (lf 8191246172719034187814) (lf 46732801122309)) (node (lf 12550840499) (lf 8265105209906579554348) (lf 12550840499) (lf 12550840499)) (node (lf 6376005711) (lf 8043735289215570313288) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 1130500274231050272) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635278472) (lf 1026943867054456839) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 32439015923739) (lf 9150548929844295155764) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 9150548947436481200212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 138000118644778) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 9371783742546483036184) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 963870382929657910) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 1144040757645885542) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 134705073422430) (lf 3211569) (lf 3211569)))) (node (node (node (lf 221195) (lf 3539315) (lf 101165136936982) (lf 221195)) (node (lf 102266125508770) (lf 9371765739143089799212) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 876645) (lf 134700107366420) (lf 876645) (lf 876645))) (node (node (lf 14295670933) (lf 102261695397899) (lf 1071965575314260038) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 8486529189186280128556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 9371927884122838220872) (lf 15101206733) (lf 15101206733)) (node (lf 16712130775) (lf 1103475378200330276) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797013) (lf 1144050653250650123) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 7084387493895012302902) (lf 12685107373) (lf 12685107373)) (node (lf 8120868889) (lf 1035944469642133588) (lf 8120868889) (lf 8120868889)) (node (lf 3227913) (lf 134702926594110) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338053) (lf 8486403077401597247512) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 1035927976967716918) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490641) (lf 1130496974085505032) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 828755799051681800) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 6051198665889813790732) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8043744270026546003992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 900822187169611834) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105863934033926) (lf 954846689523597323) (lf 8191210137324945391642) (lf 9961593105863934033926)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385788735498) (lf 9371909865326282195008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248690353) (lf 1130525562327777302) (lf 17248690353) (lf 17248690353))) (node (node (lf 118209782145171) (lf 1026932871938015243) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 8043645206227906461748) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933397) (lf 9371900864724097204300) (lf 5704933397) (lf 5704933397)) (node (lf 2056381) (lf 134702523793446) (lf 2056381) (lf 2056381))) (node (node (lf 1319067) (lf 7896017195049270280216) (lf 1319067) (lf 1319067)) (node (lf 11732696719620923899950) (lf 864791191127326774) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 9224371956933029675162) (lf 1117010363385987158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 1103503967247908926) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3342681) (lf 7010456379322219577356) (lf 2483200005)) (node (lf 11208532105) (lf 9371954879332323426328) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497987) (lf 8265105217603160948794) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 1103489670241091596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 8191210142822503530532) (lf 5570224147)) (node (lf 1369129474381414416) (lf 8486421102795223040044) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121509793849541) (lf 1116998268758081600) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 1130512368456482842) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462613) (lf 1026938369496236043) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297241) (lf 8412634130898297126964) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232641470487) (lf 1026932872340865100) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445881521099733975230) (lf 1130500274902138922) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516176400) (lf 819738702179123224) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691389105) (lf 9371864823832450269238) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 134703462809670) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3539303) (lf 8191093040436098662420) (lf 581639)) (node (lf 58827026571307) (lf 9150395803058917769260) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120453641) (lf 1035930175990972474) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 1130493676355878932) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190675) (lf 1026920777309929483) (lf 855785095679164458) (lf 99516071190675)) (node (lf 12282388643) (lf 9150548925446248644652) (lf 12282388643) (lf 12282388643)) (node (lf 7449731147) (lf 954873079279550536) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1130507970812559392) (lf 2023543) (lf 2023543))) (node (node (lf 1270046982567772170) (lf 1117015860944044043) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1414162721943142426) (lf 981883681927544884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5839167513) (lf 981901274113589332) (lf 5839167513) (lf 5839167513)) (node (lf 3252619) (lf 1103486374122078256) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 8043645190834743672856) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8412697182392592056374) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 1103463281693196296) (lf 17114603743) (lf 17114603743)) (node (lf 3375413) (lf 5460866824533992112136) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9887652990688889487364) (lf 3424633) (lf 6272613645666841002010) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 7822257251347178405932) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 8265060184905422045248) (lf 114912455614601) (lf 114912455614601)) (node (lf 827437) (lf 1130491477466808342) (lf 827437) (lf 827437))) (node (node (lf 30238247673875) (lf 963875879145439243) (lf 7305793463174249873470) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 1035922479409578028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 134702523777060) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 7084324427007554584600) (lf 12684845205) (lf 12684845205)) (node (lf 1581245) (lf 7896044233139708969014) (lf 1581245) (lf 1581245)) (node (lf 8120770585) (lf 9372062998708729348180) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 134703463465030) (lf 3178765) (lf 3178765))) (node (node (lf 11611185315) (lf 7822338305145354944536) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115941660810297348) (lf 9372062982216054931510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 138001058430984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277119) (lf 999900281473581064) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 8191210127429340741640) (lf 155653)) (node (lf 125906229436579) (lf 8486421091800106762264) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 8043645209526441345082) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1103490769484300296) (lf 6913040483) (lf 6913040483))) (node (node (lf 13758472325) (lf 3219847) (lf 828755800259641370) (lf 13758472325)) (node (lf 3288703013) (lf 837764095804915756) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 7896161332227578953792) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438324303) (lf 1103478675795738646) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777044238889312274) (lf 105560230330375) (lf 999903577860980798) (lf 10256777044238889312274)) (node (lf 11437512784544503578662) (lf 8043600170231632674868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150867) (lf 9371972920119112007752) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 1103490771363348516) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14832378005) (lf 8043555118842196099096) (lf 14832378005) (lf 14832378005)) (node (lf 35738356244535) (lf 837769593363054646) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 9371927891819419615318) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 134705074077790) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260747) (lf 7010429357724455305228) (lf 1597587)) (node (lf 10847144907794593103878) (lf 9150548914451132366872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 8412634134196832010298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1130491476795719692) (lf 7047258149) (lf 7047258149))) (node (node (lf 2214731785) (lf 1116976278524854283) (lf 855785095008075808) (lf 2214731785)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 119860459299010) (lf 8412724209487914467392) (lf 119860459299010) (lf 119860459299010)) (node (lf 17181573296) (lf 1130493676758532122) (lf 17181573296) (lf 17181573296))) (node (node (lf 13745439023113) (lf 1144026463994478603) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7822320306140008218676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 963882477557563468) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007229) (lf 1130511269750145062) (lf 2007229) (lf 2007229))) (node (node (lf 1564827) (lf 9150395792063801491480) (lf 1564827) (lf 1564827)) (node (lf 140200686117047) (lf 7896107283534492270646) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853205) (lf 9371954915616207143002) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 1103490773510832196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 7453250294686092181516) (lf 11074084997)) (node (lf 11879620745) (lf 9371981900930087698456) (lf 11879620745) (lf 11879620745)) (node (lf 126457260597442) (lf 8412697184591615311930) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143526567) (lf 1103496267310956556) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403111059) (lf 819754091852234763) (lf 891813892429758502) (lf 10403111059)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 8043699260418551283784) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349909) (lf 1008926169741606919) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 8412670159695316156468) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 1117004865827848268) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 1130511270018580522) (lf 2105593) (lf 2105593))) (node (node (lf 15100813465) (lf 7527109335172172431384) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595545760) (lf 8486457137089800208438) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69825364451407) (lf 1035953265735155812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 1130525565817438282) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 7674755343157132083220) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361843598311496) (lf 134702523645972) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10268876933) (lf 900822184887795723) (lf 8191210149419573297200) (lf 10268876933)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 8412679177889687191624) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 1130514567882424352) (lf 8523800663) (lf 8523800663))) (node (node (lf 1532059) (lf 1117018059967332363) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 9371954894725486215220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5839069209) (lf 1008922871877861460) (lf 5839069209) (lf 5839069209)) (node (lf 3326211) (lf 1130514568956166192) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 9150449835259330035736) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1103469878763061256) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 675614717875765256) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 882780300735184904) (lf 286727)) (node (lf 12148056197) (lf 8043735262827291246616) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 864793390150582330) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459523) (lf 1103496267042521096) (lf 7181459523) (lf 7181459523))) (node (node (lf 139271) (lf 3408255) (lf 828759098794573850) (lf 139271)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 9150539929242110165056) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1103486372377247766) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615582834835) (lf 1026930672914726919) (lf 936857581124190278) (lf 100615582834835)) (node (lf 101717107957927) (lf 7084387492795500675124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 1144024264971468872) (lf 14698602707) (lf 14698602707)) (node (lf 136905708437688) (lf 1103503965503078436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14832279693) (lf 774702705905336344) (lf 14832279693) (lf 14832279693)) (node (lf 69823350956087) (lf 7527136373262611120182) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 9150593984532266614870) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 134706147819630) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7674512144379207122956) (lf 872488965)) (node (lf 12282290339) (lf 8486484142194890063896) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 8043735281518988918842) (lf 47834058006599) (lf 47834058006599)) (node (lf 134155788370116) (lf 1103475376589717516) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 5436088337) (lf 837764092583575559) (lf 7674701306558673305632) (lf 5436088337)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 9371954901322555981888) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1130500273828397082) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 1035944469373550603) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 900818888634728500) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 9150566957436944203852) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 1130517866820010022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1827007) (lf 7379517368183718068248) (lf 1827007) (lf 1827007)) (node (lf 17114325175) (lf 9150485880549023481910) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 9371981937213971415130) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 1130525565414785092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 999900281742016524) (lf 13221601413)) (node (lf 101166882275492) (lf 6715425585324827770924) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 137998105378828) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 101166210678822) (lf 1220629)) (node (lf 3959840803) (lf 9150539918246993887276) (lf 3959840803) (lf 3959840803)) (node (lf 990906280989720716) (lf 9150503904843137646664) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859763) (lf 1130494776672829472) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 119853881704459) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9150449853405433594008) (lf 8265105214304626065460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1108007568553951382) (lf 8412679184486756958292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105537) (lf 1130517867088445482) (lf 2105537) (lf 2105537))) (node (node (lf 15101075617) (lf 8412553050711841521688) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 12913288357932668993614) (lf 1144039658134257764) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244331) (lf 134704133898320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490135177) (lf 3359091) (lf 828753600967917590) (lf 13490135177)) (node (lf 102266125508770) (lf 8486322023603420708908) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729259970569) (lf 8412616123096857378880) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1103490770289606676) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136316053) (lf 1026922976333217803) (lf 107764488405060) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 1008900881645305900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396644407632502259728) (lf 9371909869724328706120) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 134700912672800) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 1144040757645852683) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9371972909123995729972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510256153) (lf 1026937270387376212) (lf 6510256153) (lf 6510256153)) (node (lf 3383707) (lf 134701986414640) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 7896107267041817853976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1026920777712959542) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 1103473177297993736) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 720650714149552136) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 5534689831825006821388) (lf 286739)) (node (lf 125906229502117) (lf 954846691000483864) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 7896107285733515526202) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 134699302060040) (lf 15504007363) (lf 15504007363))) (node (node (lf 647179) (lf 774702701744422923) (lf 936849887898239002) (lf 647179)) (node (lf 846771849111306380) (lf 8412580083304722071596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99739700883462732043010058) (lf 8412679173491640680512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936145) (lf 1130512368188047382) (lf 17248936145) (lf 17248936145))) (node (node (lf 118209782161559) (lf 1144024264971190283) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 7379562419573154644020) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 8412670172889455689804) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 1130496976098770982) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853200012) (lf 7379508360984463310872) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216672815) (lf 8265006136212335362102) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066955) (lf 9150611998930776129622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 1130512370872401982) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 6272568601973985820684) (lf 1409392645)) (node (lf 126456052375714) (lf 8486511163792654336024) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821732469624815622) (lf 9150539925943575281722) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 134702523580428) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 981879282806915079) (lf 8191147092427720228900) (lf 1812111379)) (node (lf 1369121227842879504) (lf 8043699245025388494892) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5167947789) (lf 9371972915721065496640) (lf 5167947789) (lf 5167947789)) (node (lf 2056437) (lf 1130507970409906202) (lf 2056437) (lf 2056437))) (node (node (lf 2214797321) (lf 1144030862041055243) (lf 2214797321) (lf 2214797321)) (node (lf 136902151184567) (lf 7896125296833490157620) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986733143) (lf 1008918473831350348) (lf 7986733143) (lf 7986733143)) (node (lf 1720444884026638398) (lf 1103512761730449446) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 53330676293649) (lf 8264961083723387158552) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 8265060179407863906358) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810637) (lf 8486529217773582450784) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 1103496271203270726) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3408231) (lf 909804097522712588) (lf 73735)) (node (lf 101166882259080) (lf 8264952087519248678956) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 1026922976736215098) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 1103469879568367636) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182836929063844724740) (lf 837769590141796363) (lf 999890383721447462) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 7449747535) (lf 8265096218100487585864) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 134702523744288) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635262088) (lf 1026943867054456843) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1414164371814629418) (lf 9371909858729212428340) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510272597) (lf 9371909876321398472788) (lf 6510272597) (lf 6510272597)) (node (lf 3195139) (lf 1130534359763107882) (lf 3195139) (lf 3195139))) (node (node (lf 2885984291) (lf 7379562404179991855128) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 9150548930943806783542) (lf 5570617411) (lf 5570617411)) (node (lf 15101321435) (lf 1144050653250650218) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 138003608305758) (lf 3244337) (lf 3244337)))) (node (node (node (lf 352267) (lf 3252619) (lf 7305766419586253045782) (lf 352267)) (node (lf 12483649698) (lf 7084387488397454164012) (lf 12483649698) (lf 12483649698)) (node (lf 7047028745) (lf 7822338327135587500096) (lf 7047028745) (lf 7047028745)) (node (lf 876621) (lf 137998642249748) (lf 876621) (lf 876621))) (node (node (lf 117110136283269) (lf 1116994970222805003) (lf 936859785516154954) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1026915280154820652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 8412724213885960978504) (lf 15101206729) (lf 15101206729)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805797005) (lf 6641602569237720039448) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 7379535399074901999670) (lf 1548475) (lf 1548475)) (node (lf 8120967241) (lf 9371981933915436531796) (lf 8120967241) (lf 8120967241)) (node (lf 3260681) (lf 138001461477438) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 900803495471939608) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 9371981917422762115126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123710025113761) (lf 1103478674856214536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 855785093397463048) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 6124985642184786214924) (lf 1204357)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 9371846811632964010042) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139264549) (lf 1103463281961631756) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1140957193) (lf 981868287690473479) (lf 8191093047033168429088) (lf 1140957193)) (node (lf 4228259887) (lf 9371810775139363586092) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181819088) (lf 134700241584150) (lf 17181819088) (lf 17181819088))) (node (node (lf 14429905047) (lf 1035940071326973963) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 8265006135112823734324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704818709) (lf 8043744298613848326220) (lf 5704818709) (lf 5704818709)) (node (lf 2105589) (lf 138001058676774) (lf 2105589) (lf 2105589))) (node (node (lf 1319063) (lf 8264952076524132401176) (lf 1319063) (lf 1319063)) (node (lf 11732696719070832541742) (lf 9150449851752004452406) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9224371956933029609626) (lf 9372062999808240975958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 1130525565012131902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 12416589991) (lf 8486529178191163850776) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 8412679170193105797178) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808365607) (lf 1130511268005314572) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10134659219) (lf 1035922479140667403) (lf 828755801064947750) (lf 10134659219)) (node (lf 12953460909) (lf 918828889097732140) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 1144019866924957760) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1130514567479771162) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929289) (lf 1035945568885194763) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 918833287144243252) (lf 12953526453) (lf 12953526453)) (node (lf 47834326425623) (lf 9150611993433217990732) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067257) (lf 138001058709546) (lf 17249067257) (lf 17249067257))) (node (node (lf 1319065) (lf 9150404799263056248856) (lf 1319065) (lf 1319065)) (node (lf 106115691389089) (lf 7896161326730020814902) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701911) (lf 9371981940512506298464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 138001997692998) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3309929) (lf 828753600833699860) (lf 1122313)) (node (lf 58827831877675) (lf 6863008545114027376684) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028807) (lf 9371981919621785370682) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 1130494775867523092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108257235091) (lf 1035927976698888203) (lf 101166479114282) (lf 117108257235091)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 6375989319) (lf 9150539933640156676168) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1103489671583268896) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270064574753816586) (lf 1144037459110920203) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916399583387) (lf 9371927873127721943092) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510272585) (lf 9150566961834990714964) (lf 6510272585) (lf 6510272585)) (node (lf 3260675) (lf 1130507971886301232) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 8265006119719660945432) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 8486484158687564480566) (lf 15235326147) (lf 15235326147)) (node (lf 14967070935) (lf 1130484879457419272) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 828743704423596040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9887797105876965343236) (lf 3449251) (lf 828750302701420570) (lf 9887797105876965343236)) (node (lf 3288703019) (lf 8043618180232095678508) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 8412634137495366893632) (lf 114912455598217) (lf 114912455598217)) (node (lf 630829) (lf 1103472078725873686) (lf 630829) (lf 630829))) (node (node (lf 47832447000599) (lf 981890277923356683) (lf 7674728344649111994430) (lf 47832447000599)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 9371954905720602493000) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 138001058660388) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 7379472332187444281368) (lf 12684845197) (lf 12684845197)) (node (lf 12685058221) (lf 8043618185729653817398) (lf 12685058221) (lf 12685058221)) (node (lf 12691900407449786155080) (lf 8265123247394833252438) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3195149) (lf 138001998348358) (lf 3195149) (lf 3195149))) (node (node (lf 12148056227) (lf 7896125281440327368728) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115943860034904068) (lf 7379562422871689527354) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746397716005126304) (lf 1103486371437723656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309887) (lf 101164197412872) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 855758702970912776) (lf 286725)) (node (lf 12148121765) (lf 918817893981454360) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 8265006138411358617658) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 1130512367248523272) (lf 7181475939) (lf 7181475939))) (node (node (lf 13758734477) (lf 3416479) (lf 7453250302382673575962) (lf 13758734477)) (node (lf 97318390292645) (lf 9150422824656682041388) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699776136) (lf 8265096213702441074752) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324271) (lf 1130500273559961622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238889312262) (lf 105560230330379) (lf 7674737355146901635140) (lf 10256777044238889312262)) (node (lf 11437512784544503578646) (lf 8264961099116549947444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 1035937872572366920) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 1130512369127571492) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12684894349) (lf 8264916047727113371672) (lf 12684894349) (lf 12684894349)) (node (lf 35738356244527) (lf 9150422830154240180278) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 8412724221582542372950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 138003608961118) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3178833) (lf 7231790286609372577804) (lf 1597603)) (node (lf 10847144912192639614982) (lf 9371909843336049639448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 918836585679126586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1103472078054785036) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473609) (lf 1143997876691730443) (lf 936849888300892192) (lf 3288473609)) (node (lf 4228243495) (lf 8412616112101741101100) (lf 4228243495) (lf 4228243495)) (node (lf 14631395522) (lf 8486511185782886891584) (lf 14631395522) (lf 14631395522)) (node (lf 974947) (lf 1130494776270176282) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 963886874261880843) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 9150548943038434689100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 1103490771497566246) (lf 1810621) (lf 1810621))) (node (node (lf 1826971) (lf 9371756720948718764056) (lf 1826971) (lf 1826971)) (node (lf 17114341567) (lf 8265042165009354391606) (lf 17114341567) (lf 17114341567)) (node (lf 14832853197) (lf 1026940568922259546) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1130512371275055172) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 8191120057635816423436) (lf 13221568645)) (node (lf 12416491657) (lf 1116976278525526040) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575462789314) (lf 8486484160886587736122) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 127008828350631) (lf 1130517865075179532) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013723795) (lf 837768490630152203) (lf 909828290939273254) (lf 12013723795)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 936861435992506508) (lf 8412634141893413404744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056403) (lf 1103472079396962336) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 1008926169741606923) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 954862084163272756) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 1144026463994724428) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018081) (lf 1103490771766001706) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075617) (lf 7822257240352062128152) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 954863183674900534) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825364418639) (lf 9150621013826612281444) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309863) (lf 138002266128458) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143287027277830) (lf 3309935) (lf 828750302432985110) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 7896026213243641315372) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 7822320312737077985344) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598295112) (lf 138001058529300) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 12147957909) (lf 918836583665713163) (lf 882809992917844030) (lf 12147957909)) (node (lf 29140480991253) (lf 9371927868729675431980) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553310987325458780586000) (lf 8486466154184659615816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 1130517866417356832) (lf 8523800631) (lf 8523800631))) (node (node (lf 1794203) (lf 1144039658134208523) (lf 1794203) (lf 1794203)) (node (lf 9224227824150620029082) (lf 8486529193584326639668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120885273) (lf 9150593983432754987092) (lf 8120885273) (lf 8120885273)) (node (lf 3350935) (lf 1130517867491098672) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 9371810764144247308312) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1130491476527284232) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 828747002958528520) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 7674737322161552801800) (lf 155659)) (node (lf 15369412773) (lf 8265096191712208519192) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 9150449853951027707962) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 1130517864806744072) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3441023) (lf 7453277323980437848090) (lf 385041)) (node (lf 846773498580123812) (lf 7896071249239915102252) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 58829979623499) (lf 9371900858127027437632) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 1130507970141470742) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 118207768879251) (lf 1026930672914726923) (lf 999907975907491910) (lf 118207768879251)) (node (lf 105015777091751) (lf 7379535397975390371892) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 9372062992111659581512) (lf 14430134467) (lf 14430134467)) (node (lf 140754200461496) (lf 1130525563267301412) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 846764701211852940) (lf 9150359763266782461976) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 7822284278442500816950) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558295504352788506) (lf 9371954913417183887446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 138004682702958) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8191020978444014092300) (lf 1409359877)) (node (lf 15503515811) (lf 981868288764755992) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 8265096210403906191418) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788370084) (lf 1130496974353940492) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5436219409) (lf 837764092583575563) (lf 8191210140623480274976) (lf 5436219409)) (node (lf 35737416622125) (lf 9371846803936382615596) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 8486529200181396406336) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 134702523695130) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 116555346771975) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 5839151175) (lf 9371927886321861476428) (lf 5839151175) (lf 5839151175)) (node (lf 1720444884563640414) (lf 1130525563401519142) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 999903581619568790) (lf 7527091320773662916632) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1144019871287689398) (lf 9371846809433940754486) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843421) (lf 1117012562409242714) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 134703328591940) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 101164465848332) (lf 11074183301)) (node (lf 96768164659336) (lf 7379508371979579588652) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 1008908578226700346) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 1130534357749841932) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 1071957877524906022) (lf 46732801122323)) (node (lf 3959840787) (lf 9371900847131911159852) (lf 3959840787) (lf 3959840787)) (node (lf 5436465227) (lf 9371864833728054919240) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1130496975696117792) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278484) (lf 1117012562409111563) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 8412679166894570913844) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 8486466160781729382484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248821441) (lf 1130525563669954602) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454617) (lf 837753100688637976) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382577635406) (lf 9372063007504822370404) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3309867) (lf 138002668781648) (lf 3309867) (lf 3309867)))) (node (node (node (lf 109961364447364) (lf 3391859) (lf 855785094336987158) (lf 109961364447364)) (node (lf 11544125602) (lf 819749697295401004) (lf 11544125602) (lf 11544125602)) (node (lf 7047094345) (lf 900825485704495168) (lf 7047094345) (lf 7047094345)) (node (lf 61030076604459) (lf 1130517865612050452) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925125) (lf 1035930175722176523) (lf 936857586492899398) (lf 12147925125)) (node (lf 169328347742228) (lf 9150593961442522431532) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556937) (lf 8265123239698251857992) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114800375) (lf 137999447556128) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 136347495776267) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 1116991671688314932) (lf 12953559227) (lf 12953559227)) (node (lf 8120868937) (lf 9150611997831264501844) (lf 8120868937) (lf 8120868937)) (node (lf 3178761) (lf 138000521297968) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 9150611981338590085174) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457250336) (lf 1130494775062216712) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 8191093033839028895752) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 5682263784414951669772) (lf 548883)) (node (lf 125905692565637) (lf 9150539907251877609496) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 8265042167208377647162) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 137997836943368) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 837753097467133963) (lf 101165405372442) (lf 385031)) (node (lf 846773498580074636) (lf 8486367059599694495788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291179273090748661770) (lf 963875880487796800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936113) (lf 1130514567211335702) (lf 17248936113) (lf 17248936113))) (node (node (lf 12282159251) (lf 954875276826345483) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 7822284277342989189172) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 954875278302806092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105595) (lf 1103478676869480486) (lf 2105595) (lf 2105595))) (node (node (lf 990895282450497676) (lf 7527082313574408159256) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11732417495893935570990) (lf 8412580088802280210486) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610245001371) (lf 9371972927815693402198) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 1130514569895690302) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3227993) (lf 7453160222693544607756) (lf 2483134469)) (node (lf 11879637157) (lf 1008889886529028120) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768226848774) (lf 9371900854828492554298) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 1103486371706159116) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5570207763) (lf 1008900880973791243) (lf 855785095276511268) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 8265060173910305767468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 1035933474525855808) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 1103489671180615706) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 1008923970718318599) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 8043699249423435006004) (lf 12416639129) (lf 12416639129)) (node (lf 6376054807) (lf 9150593979034708475980) (lf 6376054807) (lf 6376054807)) (node (lf 9445881521099734106334) (lf 1130534359494672422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1297071879269580816) (lf 8412535036313332006936) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 175926223028256) (lf 8412634131997808754742) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 1026943867457142880) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 1130517868967493702) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3424615) (lf 828744804740546580) (lf 188423)) (node (lf 1400875) (lf 8412526040109193527340) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9150611983537613340730) (lf 5436416071) (lf 5436416071)) (node (lf 1108016365720617126) (lf 1130491477332590612) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10182981044251920580612) (lf 864791188308672523) (lf 8781650069469870669862) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 5302214727) (lf 8412670170690432434248) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 138001058627616) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629402) (lf 8265123228703135580212) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5839167561) (lf 8265123246295321624660) (lf 5839167561) (lf 5839167561)) (node (lf 3219847) (lf 134702523875376) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9371909859828724056118) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 1103458883646619656) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260721) (lf 1130534363252768862) (lf 3260721) (lf 3260721)))) (node (node (node (lf 614411) (lf 3375481) (lf 855766399552307222) (lf 614411)) (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7896125303430559924288) (lf 114912455614661) (lf 114912455614661)) (node (lf 876589) (lf 1130488178931875862) (lf 876589) (lf 876589))) (node (node (lf 7822230218758660702340) (lf 1144016568389681163) (lf 999913478834339920) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 9150611975841031946284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 8486511190180933402696) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783975) (lf 1103478676735262756) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894363) (lf 6715389545532692463640) (lf 12684894363) (lf 12684894363)) (node (lf 12953559221) (lf 7527109351664846848054) (lf 12953559221) (lf 12953559221)) (node (lf 6510157849) (lf 1117009263874359380) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 134703329247300) (lf 3293449) (lf 3293449))) (node (node (lf 55528894275589) (lf 9150485864056349065240) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 1116992771199942710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1130500272620437512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162431) (lf 891813890416492552) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 6272559594774731063308) (lf 1335429)) (node (lf 56628540137507) (lf 8412679151501408124952) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167502018) (lf 7822338323837052616762) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806309) (lf 1130484879725854732) (lf 6778806309) (lf 6778806309))) (node (node (lf 2214731789) (lf 1026904284635267079) (lf 828753601639006240) (lf 2214731789)) (node (lf 7449485359) (lf 7527172396562072010796) (lf 7449485359) (lf 7449485359)) (node (lf 119860459299010) (lf 8412697187890150195264) (lf 119860459299010) (lf 119860459299010)) (node (lf 17181819056) (lf 137998776467478) (lf 17181819056) (lf 17181819056))) (node (node (lf 963870386017198226) (lf 112157300195335) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 8412580087702768582708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 8265105227498765598796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 1103486373450989606) (lf 2105565) (lf 2105565))) (node (node (lf 1564833) (lf 8412526029114077249560) (lf 1564833) (lf 1564833)) (node (lf 106115691405495) (lf 9371810780636921724982) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224362949183415074970) (lf 8412724223781565628506) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 134702925938750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 828753600296828940) (lf 4630814725)) (node (lf 11879637129) (lf 1026904285038542872) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 963872581952913466) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 1103490769752735756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 94565113888779) (lf 828759099599880230) (lf 10403094675)) (node (lf 1450157) (lf 9150503889449974857772) (lf 1450157) (lf 1450157)) (node (lf 121510062301381) (lf 9372062987713613070400) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 1130517866014703642) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349911) (lf 117654858416139) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703129) (lf 9150503893848021368884) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232641372183) (lf 9371972922318135263308) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105599) (lf 1103486373719425066) (lf 2105599) (lf 2105599))) (node (node (lf 1581217) (lf 9371765728147973521432) (lf 1581217) (lf 1581217)) (node (lf 106115288670369) (lf 8043735279319965663286) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701903) (lf 1117015860944126048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 1103512763877933126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 828759098391920660) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 7084369473998944649260) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899528713) (lf 1116994970223198266) (lf 4899528713) (lf 4899528713)) (node (lf 66527500755017) (lf 1130496974890811412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147925139) (lf 1116992771199516683) (lf 909820590197129258) (lf 12147925139)) (node (lf 12550824099) (lf 8265123224305089069100) (lf 12550824099) (lf 12550824099)) (node (lf 7449731143) (lf 9371900862525073948744) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130511269347491872) (lf 8121147495) (lf 8121147495))) (node (node (lf 1270064576834265098) (lf 1035953265466703883) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911276715) (lf 8412724202890844700724) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967255) (lf 9371927890719907987540) (lf 8120967255) (lf 8120967255)) (node (lf 3285391) (lf 1103489672657010736) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 981884781439172662) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1103464381204840456) (lf 17114587355) (lf 17114587355)) (node (lf 3424565) (lf 828744803935240200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 7010483408616565243930) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 8264979109117012951084) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699792580) (lf 8486421113790339317824) (lf 114362699792580) (lf 114362699792580)) (node (lf 1957999) (lf 1130493676490096662) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 1008911876090232843) (lf 882809987549134910) (lf 47832446984211)) (node (lf 30239992635415) (lf 1116987273641803820) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 8486529204579442917448) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 1130507971080994852) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832328845) (lf 7527046284777389129752) (lf 14832328845) (lf 14832328845)) (node (lf 1548469) (lf 8264979114614571089974) (lf 1548469) (lf 1548469)) (node (lf 12691792315561036808216) (lf 8412697199984778100822) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244301) (lf 138002266783818) (lf 3244301) (lf 3244301))) (node (node (lf 15369281699) (lf 8043699234030272217112) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342723) (lf 7527136375461634375738) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564843680) (lf 1130507969201946632) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 1071957875511640072) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p42683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c412876e8f5f21943d751f58e2e1a7a781cf031bd6115478351d58e2a48aa3afc71b0e2a1d7c8ea91f5245248b6147922b83c609d2914d1f524323e3a913c4770845489631a8438a44748443d952198e2a1c441dd830f861e0eba8facf3724463dc4912875f24320a247aa82a100ea016438a8711035a3f5c8ee809b0f161d6c3e191e105fa47d2912d2231ee2067c77887150e22029470d81a9244a47d68fa83aea44b1b2435e82490645488e8ea8f131e6e074c3af8277034a3b140399225244602ac0cf8ef0a44b47740d68fd6a4470a6c02c87150e22026c8ef878b07621d6c1d787c305fa088a8ead2190ebe09dc38a871105160a347aa8f7100ea0a640d681a9033e3f5c7508ef123ba015c055809b0f161d6c3e191d51e6e477c8f0922187620bf41d751d5a4321d7c1458f5500ea0a347b88299035a3f5c8ee81a91d42015c0cf8ef10156026c3c387530fa209dc15987150e220ec48ea83aea3f747ec3df51e3a3be47748f1521d91061efa90cce4f0ebe48640cf8ef1013e01c438d921d1eaa0a540d681a9034a3f5c7508ec5244604a4910522380ae47743ab809b054208dc79b5221848a386a90fc8850f554876727875f2432067c778809f00e209dc38a8713050e09d47898027006e0694762807b0ef61d4c3d481ad0352129c7eb8ea11f9202e490dc58702b9486638d8715242f0a4c90ac2972427077413a521191062052907c4d100b6026c3c3878b0ea61d6c413881909ce16e4218520d8f56482e44287888ebf1d7c7c752098f6606e23abc0b900ae1d5a3afd1f11eaa1c54388819f1de21d7c7b883bb075e0bf4188830f1d423cdc02b81d70542090c12482231e26386c3df8031014a04a4903c7530ede017a3afd1f11eaa1d7c13c8f131de2091c70d805501560a6403a81ad035206947eb8ea11d8a477409492058172026c3abc7870f121e2c3a987570eb61ecc3d587a1037205742dc8102a407088c900c7a310ca1f128ffc10100be47f63ce91fb91061dba8f9c7b523d722143ca475fa3d61c4c45a91f11eaa1b1c35e81ad035206940cf8fd71d423b1405c875f1f9245b48f951f988f615228fbc2c3079547ce7e085530a7e2b428f5d1eb0e261c4436386bd035a06a40d28fd71d423b142c38fc922da47cc7e051f587763e3a8f9c5530a7e2b728f8c71504e147be25c84a2a3db1d8c3e351eb8e361c6438b87130d8e1af40d681a9034a067c7eb8ec50b8616ec2c38fc922da128c2a98ad3032a12e42fe51e9a2da154a8f3c7c723cb026c3b1878ea3c706847eb51e183ae088a8efc2b301361f44412c8830f0d1d7e7628ef123ba01cc38d87190e2a1c4c2c38ae314fa097c0ae819503261eac3d7804901121d5c3af84a90f12209424a809b07a202b47d884c11fa1477638984dd09b2476e7e0916d1f91475e38c86c70d6a475a8ecc9830ac625f28ebc4110a45448e36e9122a3ab0c3c7c751d38e221a4a8e8c6930d3d473e39f86910e711fae36b840b0b62148a3b5c76b0fd5473636b80cd0b6614928cbd1970fd9472e377918ca3930b0c8e3c74d0d49471608a8322a3871b743995189a3121fb28e0c2eb237f21e48dec8870fb91da643d8769100a0ed28ddc753104e13a28dcc745236f1bd48c343358dea1b4c3a483350e151c2636987450e1146d636987450e0d46ce35782eaa363077c01451af8eda20028d3c6d30a0a469a8d6c4fd0b1546ae3738732a35306cc1db51a781e614928d2c76d10020eda8d1c3b7060e468640087e391161f8a8cfc6d306961c2a8cec0e90325466e36b85050b6603a429247df8fbe0edc3b48804a33322248cbc88b0fb546562d98728a3270b1c175519181fa0c1a8c7c6f3231b1d2436983470e1521c643886b0906321f4418518b908221443f95189911621da8c3c6d30e0d46163b487e7060d460e358883f10fa21c28c0c71506ce0da416f826ea2ff21f43ef517d83d609ba895c6c50d6e44aa8bdc37b0e5145e636a862ca2ef1b9c1c68304a2eb00740128420a2e745648b8c1dd04dd45162689144a2df0f7c24f516d87be129a8b5c6d9067a0ddc179470f8e8e1c3a808d011202611748075169800e000414d822522cf0ad43df88830fa10dae38a837306d5456638a836a8e1b456438647f7853a0adc1cc87d111061fda8b2c3790e51404623784572021458e22286fd088545860a1806ea2bf206c8aec8650f45456e1b882d305e5077e0ef81e10da1456637786f30bc5455e38386f10de6112a8aac5ad09914516004800108b210c48a284e8a2a71d2438751518de21c328a7cdc30df236322f7c5bb0bdd21160d091428b9b134c27585cd104e220c422514d8b5a13328a5c6d30e1d452636986ef0e15451e388871518c1451640a8c3f9106209a2a8c6bd0a9a30fa2a5c5510d82152a2f9c5f30be21ca28a1ce0b0b0e384a8a0c6d9041e18ca61fc715187d44fe2a6854b0dfa44f289ac3d9226944f623b913b87ae111289cc47b088944de23e806ea26b12dc24f513388f6110a898c219040a00a2897c5b507021ca2896c6c70d7244ae1bd91298b6a1ca2136c1e304d9214e4438852a24f16b439451258c96446a891c7050e6221dc890c88b1111447e284850b00514476165838506a9446e0f18234a23316e42808588a22f445c2af856318d5445e6348575192544562af8563174d) (q (ReplayFast.packedGroup 6 0x4ba41c192e703464bda590c6b50d8a4b74198832b16420ba40f7862f25f94b7635a86c517364b7417481ef25d92c2697483830d921af458452df8d921af496f838325d20d6c1658b0985924bdc0d192e707122c24977823925ba0c9c5cd4b098d921af497c92dd22d60c8458452f98e361ad43648b2117360cac17952f784ee1c541388ea8a5d3096497492f925ee0e249808eb125ca08e41218de31d4e3ab402a80a723c21d4e3a987bea6033a9475892ff8d6a1b1431792fd17362fb40fa92dca5fb0cc41958b2103ea32c297bc3830d6a1b143888bf925ce4bf475292ff06564bda97fc71b0d6a1b24362871105e64bda97eceb10e22090c1988ead197a0ecc97dc19d1d454be697483830e361c4438b8391070a32f497c8eb10472090c75383c70602067473b52f98d6a1b2436287111d4a45ac97bcb7125eb07d43178dcca5d30e0c38d87110e2e4ba41c88385197a066c979c2c3078d4bc612b83bf02ea38a4719827f1df1370638d871725d61c6c388871704860d1c1a283c71baa29240e685791b814ba60d183830e361b2435e871725ce0e2497492ef0472090c1938b9b068e0d141e38bf7137607342bc8be6a5df068c38d86c90d7a1c5c97752e983461c6c36486bd0e2e4ba4977c32117364bae16183c2a5d31b24974832b22d62e6a974c1a30d6a1b149748b0917360d1c1a28bf713764bac976c1f50c5e2fb2975c7190d6a1af43638e7f0ace2f4c2b9812d0af6153c5e38deb175611e429152e98d6a1b14198862f0cf632c2973c6b50d921b1435e871117f20c8419382390c5e19ec6e652df86ae0d6416782cb059209643cac79525be06946f18eb125cb09241238ead04f23a92971c0ad01354b7e75a8dff03463a3c96f8e3902f205d47348edb0246068c74781791cd2015c080879d0f46220c43287930f8a03548f0803b1e4208ec77f52df84fe09ec77f82451eb91e5696f8eb50f2a066c76d479583463a3c052812925c2015402f876f0ee2220c44287bf0f2a478479080d51c7209fc13d8eff046e3d7206ac17901aa39a2970c02d005e38e40bc8e68a5bf015403a81a5035206b40cf8e771d823a8c052812902021e743d1888310ca1dbc3c6809b09ba136426992bf1d794b76198833d16114b6e165839106ad4b6626080889113222c44491c2a5af1e544428770a5ab3aa43378ebca287450c6f1527da4fa0ab438d87110e2e1c5496a92c5075d4b5693e92cb0d921af4969c1a906454b4636286bd0e224b3e32a8692a59b0a6414d8f14a4cb499478a8f49045218ec7a952cb855a47d438d871725864b160cf83caa5871c4438a83af0462474a93ed1f1055a1c4438b871524fa47d40cf81a9034a06b434992350d4a138c96182410462192c94a83af07620aec3ea88750ee64b2c7418de11cf63a6c14c8055258a494a965d29500ae4b1c7678eeb1dc20a6426e9252a58f015c964829924a64b147dc8e13258e3f52964c0571be63d4c7a492c78252118403352c589ba136470392bf1f654b0e38986c50d7a3a0478a8ecd1e5e195402b8299015645b492984d91e554a9e26e84d9254d49f694992c52582067c10e91f10d8a1af438892c3014202bc05586931c4a3b9c93e86549cb7396c0918e7ea58b4b040cf91f1252a4b0e14d821d00b21b1435e8711035a1a4c0d28655246a10ac9619253257613647a752c38536016438886930c6a459c93052c1855a47d294fc2c9253d4ac602c878d0f8a026c344822aa417099404d920b0f9538a69588e291c5d4afe389916d252e3a5401692bd8252017a95dc7131e9645b47a452b98e26128c94b84a9256f00b403e52b590ea1f0a959c0a701423762958c28304f63bd2957c7b7255b21d43b952ab8e26382c8b68e06a51b016494652a9825206da953cf2b22da3ca2952c057013648fc084529981724a62951c09b25431e1c3a9c7530fa20ae294fc2e9232e0d5a94ec88b0fd94a6e31c863f1f794a660d28ea6a52f1c4c8b684a31c8212e47db52958156029c6f352938e2a1c441a28337075d4a468df8704a48b1f2c92282b4a51f14dc6c04e2984f238a28b0c04322c14a36017805ea3834704382528b8156494a944cf2b0c7e3eca943c8850ef94a163898ea71d7a18fc8b68ebaa50702ac0d08ecc8edb1db44448732a50311ec93947c180ea01640eb926104ca1f0493fc8850f9549f6020847b00dd48f691e87c2a4f707341e5527980b2498293bc09b00fa49d63c388830ef549ce38d871924e201bc09e8139032549c638d87190082010c0cb4767903e026c3b38790a4df1e2c04d475b81361e1c3c587530eb61dbc40c9239a472018a936c09b08661e2c935c875103149a63e3884b1039499e3b182b4a4cb016402d8f28a4c7074413a526183ae089292fc71323dd497638d87170e2a1c4436486bd06460f2c1d7525b87a614fc21c52598c7e10ca92bc71309b6137c7b2916d1ec5495633783d30b0e126a929c09b0f0e1d4c3e882b4a4a345b47dc524f8f420402926c0b9034a3aa2925cebb22da3af2924c05f000a0402923c66f1efd491644287d2a48748fc04d523ba476026a920c8750f4148fe3d0923d90ea1e2a91dc78d22ba04023b1c7630fb148e60048432a46f19bc74b523580e601d475452339dfa09e479e523191061e72902c057240948be02b8031014a04a4914c05f104b) (ReplayFast.packedGroup 6 0x27403d8061261f4ab43bf530d81720402985c5b91b754c2638d8719009e012c983c19b03314c161c483b4a6071e3c3c1809b09a6136426e92b91dc94c0644687ef910e1fba97fc055014a06dc08092fda4821eda97dc12f1cf54b2e38c86bd0e2e1b1c96552f9905a1ffc3c252f790961e0a97ac87b10094bc63e7801b10961d82977c04103314bb69768e7b026a3782976c12d0256379a972c7110e2a0eec1d752df8dba1c12965c5e90a6e16dc2a685fb1b154696446883d910e20f23f6d1a50fd921ee43e887a97bf1e3c04d4b219d6a068c747482f910e20ba3cac12305d5096616482ea81ab1c4c38a80d504b22c845ef81a30f2a3d74747805703363b6c05581a71f3a4b2c7a0827523aa009c79084a705363e5c03b84d924a54b2e055871100ea0a649658fa30d2618d492987c109ba3c843258f94a597138496552dd894e3e5a965c29900ea4a2a961c2391ee92e6e13a8f408f2b068c38d87170f2a2e6c8b5819b078d2e6e38d86c90d7a0c9c19091d504720cc41478cbc8f2b1c6c36486bd076232f417f8327064247543ca42ff87621c545cd82ff228d45ae38a92c2997b1c4438a8a8516020e2454c4bdf96423ad412c80d50e361c5c8b58ea7197a0f0c1e3833117bd45ae75a871b0e221c5c38a91d522d64b2c5428b0107122a6419883c2a5971c6c965516b9d6a1c6c8b592cb851e08e475852c3973630328b5c7110e2a45ac5424bdf8e261c440ce81a1038e39dc760830117f22f7c2dd8be6a35f016438a91e10446498c7544cbd964246bc65e92faa35f3a9c75a86c90d7a1c5473b832706022e6c5c24cbd9d4e016412c8ead16423ad414e80d50e261b2435e87110e2a0ecc0558c0d120e328465e8b9b23be0c9c2e281ab1d812c8612c80d50e221c548fa81a51d5a2c847538059053646bc1d791d305fa067c31a8ea3045202ac8b351af84b203540d28ead164247d41d88ea705360164389819f035a3a8c9688ec1015645b475e807709b2477a590d27d0e364754965879584720a3a12cc0d504b2069406a82590e221c543ca83af07763ac23cac2c301aa09640cf8ea30d921af40d48e770f2a0c8c94982491bc604a415f898c8f2b06b476081a91cee067c7518237047e4b0c8ea8ea51bc61d7c754923509c20a949174259857e1e5475a82590e222c041c482c315311e5612c86c90d7a1c440d18795047a0c9c5908b9b057a45ae580839114dd2e6e3888b9b070a0e4465e4b9b8e222fe41c48b9a96431b1435a8795048618bc0d186c90d7a08f41938eff1f4245ac590862517d92c8612c82ad05962c841ab516b85860afc54c4b21876a2c4e8d787ec8f2b068c12c86c90d7a1c441908795057a2c045898a6e8f2b1b2435e832104b21c443ca8b9b197a2c4e1c88f748f2b1b2435e832104b21c447ba8389070a2fe212cc715057e2a1206ac0d5034a035459082591d62067c7518715252609240d48795139d03565908259228e1ad436486c50e2a035475a8eb104863a943178c5503ea2c4c8b5832b181a0bfe1c68b8481ab451c36486bd0e2a068c06a8321170a0b0c9728c0c81ab068c15691470d921af438a823d064e2e1406a82c31819035613b91f103460e341da8e8f1e823c8440182a105fe46f406a4b2184b2451c35a86c90d8a1af438a8b2125be068c97692dd1eba4bbc606838d170a0c9c195823916263be431781f518a94bbe13b91f11e76068c7438f5d25da1c6c38b871506620f1c5c292f1060208e478c52dda5da1c5438d871725ba30341a38345078e317c4e781cd0af2313a96ed2ed0346451c36486bd0e221c5c38a92dd071a2e14193823123a14b7615882af04ee47c40d1871511e623c47478f4125ba09e413d8f211dfe38e40eb824702f209a46ff8e690f9a4b8409288750ee6017a976c1a3228e1c6c36486bd0e2e1c541e18321181a2e14972c38d1ee94b7e7588ead04b22c8475a829d0e2a096447988f1228e09dc1388ea904f24b947528de30472029c75381d704d21f343e58875110a1f0c3e991e1071a0ae2590c2770e2a47c40d28ea91d624a4c0cf81a925ca273c75187959cee04a46f142598f2a069412c8eb096131b942de873284b31e5413b91f116424b7c3f6888b0fb61c4c3889293033e06a40d281ad1d4639dc75492351d8209649728de3025229244dd8a2f065617144d1922f25d11e565908b0925be1fb444588010f2a3d7497682431dfe0ed497f52ed96123dd23cacb2116123ad40d18e8f04ee47c47a0825925be1fb444587db04f209ec71c81791cd202cc3ca92e985920ba2590cb0925be1fb444587db04ee0b2c59081a523e23d0412c80d51e423dd496ec239047a3bfc13c8f5c81ab069413b91f11e8201d40d18e8f1eea035413c827f1eba09246ff81a703363e7476d922f09b2137426992971f2d4a367cb84db1f4503567ba82770e2a3bfc1748247048637fc7ae80d51c7209ec7a08dc183ba09ca06ac0a725c2068c74781791cd202cc092928d25ae0352590c2cb05fa2c2496f87ed11161f6c13b87110e2a3ad48f883af1d5206a40cf8e771d463ac4949833d07764b947568de304f204a417489a296131c449748b0907220e1465e8711070609dc36487151b8245ac5b882710d6a1b1438892f51de92c2697492df0fda222c3ed82770e2a2c2496e838916424b9e1388f3ca5bb))) (q (ReplayFast.packedGroup 6 0x12dc34c802d1f4e3d8c236827b262139a63fd819b034a0154781881511061dbc73480311e264af476d4f139cd200c4781881511061dbc8ea87fb033601547898ecf257b029495e52c785563d52789cf03103221d43c5819b00aa017403a82a3269a026c05292951e0f08f47694ef58cde1a647784e699e06206443a878b0336069402a8e6904723bd477f8ec900ea0a8c9844e699e06206443a878b23aa066c0d28f3d1cd201d49a68efe9cd306943fd91d51e7a3c0c40d88650f46206443a878b102a220c3b7877b05fa055c06a819b034e068c02e871703b608d411b8f071efe01dc3378f130c961a94271934d1db639a47ae80a504b64b1a9a6c05505463b5c984c0a501354ade8ea87170d3e192c7a48f631dc23e5415180a7244b0ecc15c4f078ff6055c06a81a70346017438986bd0e2e1b1c8b684a30aa612a43528f0724be14fc7208071013a4ada783c7170d4a1ad4984819b03461c6c38c87130d8a1c54251925f096e0a4c316821b0332039c97689c91306097479e4f0385fa1fec02a8713269a489478181db047208d47bf863522da129c7c58f7d079a11842194f0380aa01743898f0b22da129c78383cd07b214fc78184309deb475479e82391de948963fd8055034a0bf49a6922523aa1c4c9ab8f4b2576129c29f8f53079a4d52912c7131f2e45b42538f95004e0f3429f922504694d5e03a934d0ff6066c02a8713054648bc772916d094e3bbc77083cd0a7e4d562308430a69b47543fd815701aa066c0d28077269a19bc7a08ecf05563cf411c922f1de94d3617e87fb00aa4d349aa863524b63c4c3258f0704723df2789cf1304723e3a9aac711046a1a4c0ed8f12a69b01dc8ea87fb0336069438893550d2601dc8ea80550c6a496c3258f951dc24d347a453559f463bc47aa934d854648ba3fdd30302ae03540cd81a7034a068c02a8e811cf63a3c74d91d5014a4cdc74180750546026c3c3878b110621d43b788190ff60bf49a68e970cde48e4750534d80aa1c4c8b684a71d2a009c1e683d9046a3a4c31a933b88aa10ca3fdc1a3034e3a6c99b81a51d1e4c0c74091d51d060a8c0cd8e7b014a015403a809b0f1a21943fd878b10ea20643c388830ede48e4750872d07360ecc745823d1d0d48e602a87110d26192c31a8e951d3e118491c53358bd613b2981c19b034e06940d18055266a4c0c73d8e8f1d3602941539337269a4cec04d878b10ea1f0c931c71523c2088c9318e82a69b068c0d293031d1e0a9c0cd8e7b014a4cd436486bd043a0c9c02a871b0e2e0f1c74383b311ae4d02981c19b00ba4d34981934b814a4a547695303a66a066c0d381a300aa4d2c15391ff25f604a472b8eeb02f2389403893510f8e212c98153518e2a47841119249a4c63b3a8ffc0552492212c3e38223002a001c8ff534da66a066c0d380550e2a4d2c1539351269a3bac094924910961f1c8f0822326a7498c7a7524980aa1ddc3d29248a6a34d2c153933503360154052809d1c4a05e498f8e571d9e049405991e1240204029a6d34b054e4cd402a8711269a21943c687c5044608a4008863501361a4c9a7c4e123b94d369a593350346069436486bd043a0c9c0ab80d503364d349a2934f057e4d4291ed23d04514d463888715171247c4539825d1d9d4d3e99a81a3034a1b2435e821d064e066c0d387190d8a1c4438b872d0b8616ec77886930d323bbc32a8ee70bfa11cc5e6843f174d4d369a593350346069436486bd043a0c9c389934905862e4a9a5d3350346069436486bd043a0c9c0cd81a700aa1c4c38892e11db63e74052812900be1dbc3b98775110621d4432879d0f6e4d140838be10b7a06e29a4c7130e221c545f0838916f94d1e772916d1dc14d163dc87a300aa04a408385b903714d0e04d839b0f1a21943fd533d9d9e09cc7645335a66a066c0d281a300aa1c6c38887170e2a39ec74780a5054e4cf41e3933307664d04471839112114d060d1819b1cf6069474783b3034e3a6c99b92a2a67b068c0d38e9b266e069474782a7033639ec052815701aa0154389933b01361e1c441877b267a3884016807d00f612a413b84a323e23a5c74184ad0cde4cfe74c86991d41481e9038786a67b068c0d38e9b266e069474782a7033639ec05280552676026c3c388830ede05e4729802f025e017a99dc07500e23a0c99cd31f1c414cde38984d909ba3a5c8b68e94a66b066c0d2805506024b8476d80a50252017c3b78771110622143c3879d0efa39a4049829b05423d747a091f1263e09dc03d8e389cd306940cd8edb025202940d38f9d00aa1c4c99a8e690166040c29f8f9522da3e5c03b84d901354cd60d2819b1db602940d38f9d00aa05e471c80710136136426984dd25723e5a999cf5d06023a1a998c0b900ea0d44180815b261a4cbe92087aca65b0bfc60647cf8f1e098c42587cea6571c5477c92131e754ca618892e4a64f4c9c762427383ba09ca993c3511ea94c962538f64901f21d4407532383ba0a4a990c791086e207e3ff881ea63f1c5414482708ffb1ff442587b0a4eb49d404d531d8f12026a906c09b241a056a61fc09b09da30fc3c3531b814a027476681751c554c6605a80b31d4e068c74053179e760d447ae430f8e221c541875131880644c2139c715050e09ca97dc12525f54c5695781b6a6270d440ad531180aa) (q (ReplayFast.packedGroup 6 0x2940d880f900aa4974799875708ea019a3abc76f0ee6220c43a879d0f6e040c3ab81ba844f06b409480a500aa089c970931b0f6e1ee443a88650ee61e843e187d700be04a402a8005020614b409480a500aa019c226931926563dac15092610a7e18d42248f62a633029498c531b825202940db531985360ae2970c129014a4c5472e47578e261c442dc85bd252628c2113c22705fa06b409480a501fe01549728eb11f0e02e43ab8efd1cba1dbc441879d0a6e040a3abc0ff1d6201cc09480a500aa09cc79e81b70eae0a843dc809b10ca134c26c84dd0f024ae47bf4e5d80aa3972216c25f025203fc216931925c23ad298cc42d263204a405282a723fd4c6621680ff04be04a475392e181724bfa216c1b101f203fc0d7825f085a4b847905311a55a1f52970d2e11c5603fc753825f0252029402a8715036e3bd43dc838f06a2219478a87d704e24c7c13b82b31e314b8607f8ea700e6097c09480a500aa1c540db8ef50f720d444328f150f0209c413b87fa9deb02e4039924f02b510b60d880ff0252029402a871b0e321c5c1808eb51eea2e6c03980b9032a4b840db83c70f6e1ee498f887510ca3d043ac87730f421e341508103013614b477a80610036113421683cd08863e5277ac03104863bfa12fc3b104be4b8477a52fb81fe3ad405c81b101f206bc09480a500aa1c6438987110e2e01843b788830f3a040c29686010bc52e6e38a81d103ae2e6a970c0ff0e2a1c4417e83af06023ad405c8129014a015497d81b90f6e21d43b987a125c2040c226852d0a7211ac7ca8f9326070f5c22152fb8e361c640d880ff032a1c5438882fd075e0c0475a80b901f206bc09480550e2617942f1852d02061e74441876f25c211342f285ed1f3211ac27b84c11f254b8609492bd814a4a9e02a8066a49f1c4c38887ad0f5621d444287a10f6a040c903c1b91e0f14b42f285e29deb0ec438a871104be0bf41d78129014a06c407f80550e361c647538f2100e602e41c2838d13a6064c0ad80e90f5a1eac61b8875110a1e843da81030aaa06e272ec03100bd1fee016807a8ea318d434943878d263dc212fc25f044f1c6c38c81b101fe065402a8129070e4c343ce88830ede1e8c43287c50252029402a871123fe017c14d82a10552001c018932b044e4c7c31a86931ea90e1e09480a501fe47fc14d82a11d5a4c7c754425f8e361c640d880ff032a04a405280f900aa1c4c753807301724c343ce87a30f42220c43288750ede1e343d6815b02ba097c795916d0946497c25e8f291e5a3c9422d803300c1097e03986c90d7a161c79781ad064e3c8417f83870922026a07fc7130d921af438a81a3034a069c0cd93030ff603fc12f832726363c847978ecd254e4af478a91f104ea09dc01384a71e5601dc3a883b326923c649a2931f10ca38ac3c0807a8ea304a4953931b036e4bfc3dc931910ca39743c0817900f638aa12fc7fb0336069c0d281a30e361c4c388871723aa1d441c9825f09b2138426984dd23ba4aec349864b1f7a3b847ca8fb71f661a64251929724be12dc1e382931ec613c47d383b304f611b454443938e321c4c35e87170d8e01d403880771d9e38bc7a592bb22da497c29f85530bfa3d342f5893884bf1d448ea80ff0ff6066c0d381a50346015412f8f411d9e0294094839301361e2c77a8875000a493a1c9d1d51d9e1c6435e87110e2e1c5436382ab053a3d5479d86930d32192c2fe8f4d0aa63d242f5853f1b1e0e4c61d4ef58ff6066c8ea8ecf02520294903425f8ff6066c0d281a300aa3bd412f92fb02523b5c76d922f054600b404d878711061dec03d827b1e0d097e77a80ff0ff6069402a825f000a4b8408082a324853bd60cd805d014a4a5404e8ef51da5097e0cd805d04be4d2c0d2825f1cd24aa602a92289cd30a8c14c8f5c84bf1d443fd815701aa066c0d381a50346015438c86bd0e221c5c38a86c71cd23bd4903809b05460a9412f8edb1f461a4c34c864b0bfa3e642a98f950bd614fc61d520780aa481a917ce2502f2395a77ac15701aa066c05280a91dce389492f8ef51dc939a60ab80d500aa0274734825b245139a604e875101fe1fec0d2805500f64c443bf877d089a21d444287a10f12041c04d852d0a7e0a8c1528f951f46192c2244751a3aa1fec0cd81a7034a01547ce8eeb1e9e029403a82a30ea2026c3c388830f664aa41d98f87047a3daa3a8d1d5034e3d3c03a87fb03363bac094871326ae3f148b684a71f720f6426884df1f5a3f2c7eb803308aa497c7248699262209ec7b540ff8ff64c0c0cd81a7034a015438982fd1cd23cbc7ce8eeb23aa02940948f4f1f0e01d415182391e1e00c40ea922f00be1dbc44188150ea24d5c7e2916d094e3ee401383cd07b208d400d8fad0c6a03fc22a8434a6af1c4426b84db1f723f5c9aac64b0d254c263378fc49cd31fec981819b034a015438987151cd24c6c7908ecd02523c0c95392bd1e2a47c413a8277004e129c7958077261222143be807b1c564c7c78c83b3269b0a748ef53098f121ed404d838b036d4af698192a71e061fec0cd8ecd02520694790931b00aa01d41519228a54f00b40178e2b02f23972789c055006611b40304f038e264a9a734c7fb03361c4c38891d51cd2025426c84e109a613748ee92bb0d26192c7d98fbd1dc23edc25192970252) (ReplayFast.packedGroup 6 0x3a6c99b8e81073203fc73b807300aa1c4415083971d421a4c31a82250f8e212c3c7809b0d07029c0548e870d323a621cbc2271d020a8412f8e9b266e0e6407f8e7700e601543898711072e3a5c2c3866f1b621cb4747819f1cf6029404d8789110a1f2c411839b84ca19f424c4397873203fc73b807300aa1c4c8b684a71d2a0f341ec863f1d2600cc22a8433102e206444288750eaa1e2c00d809b016a029404e8e531cf60604710425f844e06ac740839901fe39dc03981ad1d1e0a9c0d08e7b014a1b2435e832700aa1c4c362871104be0ecc17f879d1d0e0e5c75086930c6a1a6411286551d321f1c8b6884b1d2e1e3c267809a872f0e6407f8e7700e60a9c0528055072e1f1c425878f0eee026c24884d509be4afc74b4397854e089431c8e9e84bf089c0d58e81073203fc73b8073035a3a3c15381a11cf6029436486bd064e0154389871104be089431a839b0d263a1c750863f1d2a45b474b84db01361e1c3c48883110a1dec3e583971d060d44337826887370e6407f8e7700e639ec0528e8f00aa1c6c38b82ad078e45ac97f8ea10d064c6a1ccc71503a2075c13a8e8284bf015411381ab035a3a3c07f8e771d02068473d80a504be0a9c3df88830fa20e6415c9332873306ac11381a11cf6029407f8e7700e63a040d68e8f054e01543e3884b0f1e026c3e188750ff21f343c187130d8a1af438883971d06075c1a8839904d21a1475086930d32195474c916d099e3a5a1cbc0ff035639dc03981a11cf6029438a8271263e09dc3fd8e2084bf01cc15387130e2a498c3e387bf0f86212c44188750f1e1f443fc809b072e0d44741827504e2009c13b84a705663a5c74384db099e4cfa113c6c90d7a03e4113825f172649241c18301064e3b0c8d7925d06020e0c07c80ff035e478c05c8301054e015438887150fae0d440e38229044618d40e8869304ea3d5439681bf173d071e38987c70f86212c43a87a50ff204241cd85bd0b8610b40e38bd8a5331c4c26d84df268d478e1c180ff0e2a06bc7c38f6b077e4b845b951af844e097c5c99249060203e436486bd07060c9c76182a700aa029c3a991af24ba478c7eb525d86024a6476151e380e60a9c38987110e2a478c7a7835116fa2e2497b8b84a3c71c4c38a827504e2009c13b84a723be136c7e251af80aa0a9c18080a70ea63b0c03980ff24ba1f5c8d7872d09c24d0a8d7c71523c64c9c13b82708ea71c4434986350ea608a2761c2a701fe47a48d787c70f7e1f0c425888310ea1e3c3bb87d10ff20e6c3968ec51d863ab405382b89d8703fc02a86991d7e3b0c05484d308e6026c00180628faf1c4c38a87d716f9492607f92491d6a089c76d825f173603e49a48e711726015497281bf26963e8c9ac9333014e4bfa9acc7110d261c4c36286bd0e2a19548b68f970b0e301465082bf04e22a4412e8f40a69703fc75a8073173603e402a87130552138498d9333269608943e3884b0f1e207404d9359013a3e5c71c8587263e32843378f40a6370aa402a80a725454bfe14d87110d2618d43a98224a493089c5c9825f01fe067c75192ff24920a6c1508ed31d9e0b048f8524980aa1c4438a8ed707763b4c053931b1de21a4c31a82b90faa21d43e1822524c249229adc2751d9d4c6e33f91f49727089c07f8b9326924c6c75a819f1d454d260d081ad1db54c6e07c8227172639c41d8825f0e2a4bfc972934905360a8498d9332a437486c7cb534d888a11340315349973602e402a934d044a1f1c425881d26b23e5c2c39348a6b31c4c8b684a71f2a0f3429f84dd08714d3638886350d263e8c9a5c6391f414d2603987b102b921be443886f0d614b965cd80552692088c3e3884b25c94d2638a934585360a847ae931b9e824c6615f8270a5ff097c11387110e2a067c1d782fd24ba0a6c1508ed31d9e4bb615f91f0a4bb015407c805d24b939c67ce819f1dd52e4e12f822701f203fc02a871b0d921af4388871507060a9c180832726920bfc5c991e900e64a640d792ed1ed6029c8ff81251ce24bdc5c483511e9e09d4138818103ba0a5a97bc71325ee08a43e3884b0f1e026c24886851f8a3f5c8b692d0a5ef1c4497b52ed86020a9c02a87110e2a4b845c492ed10961f1c11492f78c6a1a043498fd6a5db0154972c7a5025a4c32970c073054e015438a83511e9e09d4138931f03a209dc7248223013a00b403d92f70f8d4a6618082a701f2015402e81a124bb4bb498687a310ca1f149a851e99d8206847514b9386020e0c07c80ff0b6e06bc9a486bd0e221b1c3eb838903822fac2dc854d17ad1f5e2db80f90d7a1c4438a86c71712170c2a68b7a84bf089c07c80ff0e261b2435e87110e2a1b1c7538ecd033e06841938f211e5e097c3ce85871e5645b42538f290aa6009c29f82751e2a0d445bd838d18811e7638987110e2a4d241c2838d1895097e1138ecd03423cbc78180f9033e3c8436486bd064e03fc753807300aa1c4c38a825f1e2a09d4138802704ee129c7958587085a0b0478c80a7269910b638987110e2a2e4c65183911809097e1138ecd03423cbc07c819f1e4203fc75387130d7a1c4438a86c706a2097c6088c050b0e170c79591e91805097e11381bf1d99089e12f842d044e1e743eb82fd25ca3c723ebc25f085a089c94c812925fd1e7621681ad04be089c79792990252)))) (q (q (ReplayFast.packedGroup 6 0x1a7c07f822723aa48d402a830f0736026c1cb878711061f4491292c2873739a414e8f40872f026c929878711061f449128f4104f23bfa187c2270e221a4c32580ff23aa48d402a8397061e0ec41cd829925450e6e113830f076206a48ea805500ba3a0c92681290eae4b221cbc2270e2206a40d891d50e361c5c38a83cb075e0bf41cb82991e790e5e07f822723aa48d402a809b0f0e1e2c44188750ede20643d0923902524c34758425fa3aa3d4c14c809b0f0e220c3e8922505723e841d8830f1f15089e07f805504be0e5c0d4819d0ff6089c7538ecd1e423cbc7818073014a026c3c388830fa20e6c9128f1887370e5c0ce82271d9a029407f8ea700e61fec02a825f1e5e3c0c04d87871106209c1cd86991e663cb45cdc5eb08e613b2113c7fb0e220e6c3498635072e067412f80ff00aa1c541138b9b1d823bac03980a523ce483c7b583b325fe07440eb91e2a41f1c4434987130d8a1af434c86551f9645b42678fc4a3cf026c3c588750f861c543aa926126a5478e13a8f4e97371fec388839b0d2618d41cb819d01fe0154389871517363a8c0528fb1235e09d401381d1094e1d5403b8ebca35f48d475481d70ea93ec638984d909ba492a5cdc7fb0e220e6c3498635072e067402a871300e62e6c7928fad0eaa136426e93469f5b029c0548ed30d323b9a792c71503a2075c9ad4b9b80e6089c3fd871107361a4c31a80550e261b1435e8715014a1954215916d1736074400a81d704ea4aec26c858701361e2444287ab02b92e6e3aa822509a613643df8fc311061a643e892251ec92c8604d83b32541089e3fd871107361a4c31a8397033a06a412f822700aa2c8476d8b9b1f3a01cc052875519471c4c26c84dd1f2e45b47ca47fb872e06a438a87fb054e4d123fdc39703521c5479082a3053a3c5498c8f1887370e5c0d4839b0faf1f5c15482ab1e411f5e79b82a71f450e6e3eb8397033a06a412f80ff00aa1c6c38987170e2a0e6c79b8ec51f463f5c8ee807301361e2c43a87c30ff63d5413a802703a2129c7e4858704460bf43ce92f308591fee07f8ec500e601548ee809b0f1222143d5871306a2056c0af8017000a161c7e4916d0946129c7e084a907b249dc7d88e4f08aa497c9078fd087371f5c1cb81a904be03fc389839b1e5e3e7476087fb1e9e0d4465184db09be3b0e9288fc499471fec7a781d701fe3b0403980550e26026c3c4878b110a21d43e5881904d219bc7e2916d094e3ee41e683d90c7e2e4e99d8fac8ff703fc760807300aa1c4c38a8275004e07440ee84a71e1e3f1401884db0eaa026c31a863f0f0e3ee44418ec287371f5c1cb819d0352015438d87130e221c5c27087fb078e0e6c792807301361e2c43a8819172646bc7668f211e563c643968ca2a35f46bc38b871b035206741e387130e221c540e881d3173609d4995872d1d9e3d2c651c3b30b0e328a8d7c4e100aa01cc04d878b10ea1f0c3c388830fa21c5c38d81a9033a0f1c11182fd23ce1cb48f191af1dca161c3ce51e78e2a3d047ae827104ee0ad28f1c72d235e0ecc8b5879ca35f01cc27087130e22328c98d916b8b0e3d92792c7170e360e5c0d4819d078e138407f87111d4e3ad47518ead0e5a0ecc484931a87370e5c0d4819d0ff6138407f807507363a9c75a8ea31d5a0ecc98d47fb89c21f5c07f80550e261fec06a8ea71e4a48d475492d5013619bc8b684a70f164a1475d83cd07b221d475c881926753c9607f80550e2a09d498f802703a2388c038802d01361d543c386350c7e220c75d8ec38ede4d323fdc4e10fae0e5c0ce81a900aa1c54039809b0f0e1e2c3c6888310ea21943b788190f8621241cd8b930ff63b3476d8ee51d9e4cf4396858704ea39742e7802326a2048429682fd023d1fee27087d700aa01cc04d878b10ea20641cd8b930f1a2194424878711061dec1cb81a90e2a3b0c3968e770b0e3d2c138931f04ee1fec7214ec380e61c547a08271263e09dc3fd8e389cef17a42e54e53a63e0652715c66909352e7e38987111e823d2c39685871b592e4e02a87130e2a12242538027079a0f6413a8f451e2a2e7c95d439b89c21f5c02a807301361e2c43a87c30f12221441187cb0f0e220c3bd839703521c4c36286bd073645b425184a70cb212a45c983d909c6497c7158e53257138ae0398f251c5600cc03e4e5380aa18fc9304b9f8c7e4cea5c9c713072e06a40ce84e100aa01cc04d8789110a1f2c411839b094e0f348b6878b10ea20645c98ecd1dce3b8422d92589727097c1cb819d0e2e1c642fe87130352138402a807301361e2444287cb10460e6c25184a922da1e1c44188270ef61c4438a8b930e5a0d4462e8c530bd64ae431f8f2c97273e647ca85eb08b6139a1cdc07309c22e4c7908b9b1f2e161c337839a97271c4438a872d06a219ac63043998e261c541cc8eda8ff319bc62447d7872e06740d4825f01fe1c4c38a80a5014e02740548ea31db63bac7788ed31c4a3b9c98f925f1d9e0e6677283510cde161c624439784be089c07f80550e2a39dc7408e9b00e60e6499b83971d0609d401387d71d420aa43fc8755014e027499c8e868ff31af436386350c7e3a542a6844a8faf089c07f8e7704be3a6c38a83971d063a041389337073201cc02a87110d2618d4341875505360afc7434755a3ce08921cbc22704be) (q (ReplayFast.packedGroup 6 0x6b40d58ee71f323a641a8838f82523bd21c3c02b0e221a643498635044e03fc8ea923500aa1c4c1c3838f1ea63f3c151845b01362e4c3c584e910ea12a440c84a308660f4c7e3438f870e00ac38886990d2618d407f822723aa48d402a871308c22e4c3ad87fb071e10dc219853f079a0f4c2538e97033a3b921c7d2350e261c4438a8819103621d4432878b0f46026c1518ecf1d523d340ce84e91d0612a405c853f094604247a58395071e161c62547fb80aa089c8ea80ff246a1c443498635070e11845c9802b0d3230fc0d08f4f0ff63f2a61fc75b00aa089c8ea80ff246a1c443498635070e11845c9802b0d323b3c77387fb854613b404d85e50f22207c3fd475b80aa089c8ea80ff246a1c443498635070e11845c98713187e1d6c27685e50ff6206440d887510ca1e2c3d1809b05463aa47a781ab0bc63a0c29681290172040a3fdc0550e261c4421b84330a5a0f4c2f187fa8eb711841c3802b0e221a64349863501fe089c8ea92350eb530fe02a822723aa03fc91a87110d2618d41c38461172600ac34c93350eb73d34151875a97271c4c415882d10ea1ffc40c87910866026c1e683d30546129c7a548158bd630fa1c3c02b044e03fc1c38eb524323ac21c3c02b0e221a643498635102a3e847e7819f035206b422d8eef1d3e0e1c7ea481580561c4434c86930c6a03fc11391d5246a01543898461172639047268edb1f32067474780b90a7e10dc40a88171106221441387ab09d212a4251921a9c9b00ac1139219033e3b5a720d3491ce12e4e230802b0e221a64349863500aa1c4c5c985b7035a019c7cc81290172390421988151036220c43288270f4613b478381029c83002497d4b938056089c5c98f9d24323e1a5c9c46100561c4434c86930c6a015472081a917260e1e05c83869c831c4c7cc85eb09da20ac43a881908660f341e992dc972706c4015822701fe06bc54ed2191d150e5e956882a870f015409483968057089c07f80550e2200ac75683871eba067c0d481ad23ea3b4c7438f6b0d2629dc09480b90c6a3dbc7b1846109ba0e5e29f810322be10da1c3c227005603fc38d87190e2e0e1c92b8f7114ee1a947b184dd09ae3dac7b281a1072d0e1e11391d500563cec15180ff1d5a0d4491a80550e26026c3c488850f561f2c41183871ec645b47b28a5f14ee3dc4337826784ce19f424b4a778e224d5252fc2a306a2005c00c8161092609a21c3c0ff044e475491a802b1e760a8c02a809b0f1621d440c87131ede11841c38433079a0f4c99243878e2218d431b8386887314fc3968c40805703fc11391d5246a015438987110e2e00ac8fa86930c6a192c35284e314be0a745c9819d034229dc04d878b10ea206454e8e411faa3a7c92d853f1f8e10e41e684a69c8311843ad4a9d81fe089c8ea9235053a015404d8789110a1eac75d8fb91e923a541a880b902c2494c2c3827b252e3eca53bc7170d4a138c11391d501fe1c6c3898715153a3aec7dc8f491f7a13641a88fb309464a5c92f913509e209ec1498fa708da29da54ec7170d4a089c8ea80ff0e361c4c38a84dd09ae47a47a78fd51f8a0d4423084a324be13c4724829315392e4e52f829d0e2e1c448fa82270d4a1a4c3258635005603fc8ea92350e361c4c38a8ea31d9e3bbc770835108c21d6c26b8ee50946497c27882931c4a2a7613d8a768eb701543ad4a5fa3ea089c38886930c9618d401580ff23aa48d402a934914be3b3c76d8eef1dc23bac14c81a908c2137473d809b0a7e4c8252fc02b269247d411387110d26192c31a80ff23aa48d402a819d033e3a3c1cd8fa11f2a3e74230853f09ba1d9c21b430f89b60c3a3fdc0550e263f148b684a71f720f341ec8b92861f1c4c94c84e109be0684761425fa2da3f12015c71700561a7a033cf9d03563a3a015c30f01fe089c8ea923500aa1c4438b86930c961a943fd827714be0a6413c827b00ce097c0d68fd51c9200ac92f876f1f8a220c9ab87738f0e026a033c22700ce06ac78782391f0d097e3fd8a5f04f609dc38b82270d4a1c44349864b01fe475491a80550ee600ac7de825f1c9a135c92f8fc68ee71fec52f827b05321c5c11386a50e221a4c0d880ff23aa48d402a876f0ee6220c43a87870faa026c95b922509ae38e453ad25f1f2d019e0948e7f04723a2a015c05500ce3c4c02f84611f4e00ac96c8e4094bf089c38886930c960c3c8ea805d1e9e06b40d5839b1e823a0c912931125911fee38b82270d4a1c44349864b061e03fc8ea923500aa1c6c52f829324be1fec7a78f491e9606b426b839b24a51fee38b82270d4a1c6c8ea8a5f0526497c38886930c960c3c07f923500aa0a6454e81ad0ff629d41d98ebb1d7a135c8ef4a9d844e1c44349864b01fe475491a80551f723f1426b925294eb0a6438b82270d4a1c6c8ea8a5f0526497c38886930c960c3c0d880ff246a01543898715078e1fec1d9835123be0adc6028c0d0faa1f4c2488875110a3f1c7d987730f961184131800700c5297e11387110d260c3c0d891d50e361c5c38a927d078e0e6c3fd83b314ea2a741c8823114bd1fee11387110d26192c02a8f9d1f423e540d584611d1e0ad409487d900ce212c3bb475787660d4453a430f8362089c07f871b0e321c4438b830f09c2136426e91dd0d26192c3528fb3072f497c0ca430f8e2e) (ReplayFast.packedGroup 6 0x126a3c8c2270eb629dc75c475b844e47543c8875b070e38f43af82a50056486479e47918eb6089c015838704be019c07f91d5246a015404d8791243206a43af80ff044e475491a805501361e24442882300ce1c4c5c98b9b22da39dc00b80b909363a5a73bcb9b17263b5c389916d01fe089c8ea923500aa026c3c588750f421e2444288230f0e220c3b780671d1630fc094852d1cee126c7bf4e7780aa0f340048443089a01825cdc3871ef92e4e11391d51e791e463c4888510461eac91a871302be057400b879106a23e547d1916d09363e5a3c8c78d10ca21247a08ecf1e9e3d543968e768eb7089c015838704be03fc8ea923500aa1d6c5cd882d03521ffc71e830f8f22026a033c387005603fc11391d5246a01543898067033e06843438e3d0b9e097c04d8789110a1eac3e58823061e2e4c8b687a306a23c4c7e2872d0cd6451a789c35104cf19bc52f82669c573a6c2c38e968f473f5c2c387a2972708f47be430f81fe089c8ea9235070e019c0cf8e3d00aa00ac0d0825f01361e1c44188270e2629dc34c8fbd1f723edc239858709d238ac7d94067870e089c3898b93035a06ac71e80671e263ae48b68a77251a0d447a2838f061d3d1675084db1d2d0e3e02a838e9d7306ac0d6838701fe089c8ea923500aa3b8474a8eb9017204a49274f13a3aa3d2453b8e929c7b38f415182a51f2a29dc7d14e3da3aa3d047a48a771c79019e5c981ab035a0e1c07f822723aa48d402a871301361e2444287ab0f963ae48b68a771c9a019c0ad8015017209a491b8ea080cf2e4c726878b10ea1e843c388830f6606b42db87130e2205641a880671db539363c588750f421e1c44187b3035a089c8ea8f411c9a3b3a75cce951e923e5405c9312861f0c3c7784e93a576136c7aa4e419c7a3d125c9c387005603fc11391d5246a015438887150b9e097c5c981af17361d7c152809b0f0e1e2c44188750f661e847208e9b1d263baa720c22723aa0e1c2e780ff172606bc5cd875f054a00ac12f92350e26161c75c916d1dca390474b4eb9870e03fc11391d5246a3b8474a8e41825248125cdc02b044e03fc0d79219070e29dc7be4b93844e00ac1c3825f23aa173c07f923500aa1c4c0d4868706a20a8c04d87870f12220c44288270f561f2c3ad815b000a00541348b931f723f5c8b69308972703fc11391d5246a015404d878f1096219c3c388830ede0e1c01586b50d8a1c4438a85870f461cb411b8f1300c618bc347865d18b1097e3898b93269e3ee49ab825e972729dc34c8fb909a63eda3d1c71323b51d6e1c3802b044e29dc34c8fb91dc23ef45cd8fb68d0f1c4c7ca8f9d22da161c7cb45cfa576161c7a7438781fe089c8ea923500aa0e1c3ad85cf1d8a3aa475c82a50135173e2e78387044e475438987151c823f543d18c490d0e06b47a08fa31ee22a763378f968d0f39043d18fa70eb60e1c07f822723aa48d402a8687153a026a3d1ce411faa3e9c2e780550f4606b49a4838f1d1d1e8e7208fa70eb60e1c07f822723aa48d402a81af0ebe2e4c04d82a50f4602e47414b93972639067d385cf070e10ac11391d50e261af436381b1033e06847208f411f463dc474785530a7e3e5c33785871b013f567d385cf0eb60e1c07f822723aa48d402a8fd5153a026c8ee868788561c4c35e87110d8e154c0d786870ebd2a767d385cf005603fc11391d5246a1e2444287ab02ba02e454e8e8e9fab3e9c2e7875b070e03fc11391d5246a01540ac8fd501361e8c8eec1ad1e8b3d041528fa28f47089c8ea80ff00aa1c4c0d7875f054a3b3c7418f4f0a7e161c61f8f4b0f46129c43283cd07b2206c21884551e893f562e787130e221e1c3c5888310ea1ecc3d08b930b6e06b49a4806780ce04a49038c3e97271e2c43a87a10f0e220c3d98fa70056089c07f80550e221c540d792191dae2e4c749c129036e48849864b939f4e1c4c74d85871d2e129c5c983d91d253e9e2e7875b070e03fc11391d5246a015407c81a900ce3d047d182a501361e2444288231ee249547cb4f7181fe089c8ea92350eb601542e783871f463d04152809b0e26129c5c983d91f251a1e1528e831e9e14fc6c086871b09173e1c385cf1ea71c5c34e4f0381361e1c441876f00c53ae61c380ff0e263a7c2538b9307b23ae2715c4a9094530fe02a81290205173e07f822723aa48d43ad8055070e38f404d878d10ca21243c588750f421e2444288230f0e220c3d98c3f1d3e3c0c7aa8f4b07a6173c7678e4d1e9e161c7154f03870e30fc74f8351044e00ac78184611e2708f47c54f0381fe089c8ea92350eb601541c38e3d01361e2444287ab0f0e220c3b78063000a056a77ac6c70b6e1af421585530e261c4438a8c4b1882161c29f8e969d3f089c8ea80ff1ce3035496a8ec4893719bc24d4e4d81fe089c8ea8ea900aa06ac7418129261a3bd41c281b68b9f06740d08e831e9e14fc39685870b9d38f615192c6987f1d6c1c380ff044e475491a80550e26128c25b925f095230fc7aa8f4505562e4c04d4c3f8eb603fc11391d5246a0154151809b172638f4016927697271e1c441876f00aa00cc22a80628ff71c6c38c81948eb70e1c11391d501fe015426f84dd1d8a3d543af8fd71f4606840d583511de20e3c75043878056089c8ea80ff00aa1a641c384dd09a23f2c7a68ebf0342))) (q (ReplayFast.packedGroup 6 0x3e3a715c5871c560c047974ef19de237fa24cc71506023a547508f130931316e01587151bde378462d8e1a9f5b1c4c3888f4f0b9e3e9e3968be09deb3d5436286bd1e92196477a8bf38cd22fca778c2491ee93a4e056920c988f1b2435e832700561c4c38a8def1bc237fc8a18e9289373f5c38c8717188d12361a887110e2a12343378c610e5a126a246c6bd0d8a19647e08fd70b0e1232623c5fd1fa21c4c38a83511896310c2f58ef0891b1c4c38a8351189612346234fa384920c7a7ccc0ad0ea93e567e180ad1dc93dc60158de7015a383a5cfcf550d8a1af47a486591dea2e7a761cec305460a847904ec39d863d027b1c5871f0d098e131801503ae058479585871e5d1e6643287989e8b0ecc0db4f139e263a82734c4f50d490e6e734839b1e753b9e35e86c5085619647a78ef51dcd3c4e3378e829deb3d5431f8f149dcf1c447aa8f151d061cb41808bf49dc31b2435e8235047a0c82761c2a71e293aee908876e9d73026c8dd8786891b123479b4e9f8766301274dc27b14f910b63ce842c9d330ecc2164e9386a20c045be4e7784e23d026d6c72d0c7e36b2625c7130e221c541a8872d18951fe638987151f723d3c7eb916d06a21fe47e24e4fa5fa06ea61cc7130e221c546258c430b7a30e2726d23d0135391e09a81b89c7b0b041384823910a208a71cc71309a6133c7614e2180aa026c3c388830ede018c00387549b03026c91f810298b70c045cdc66f1709099e3d587cb1046099a5c9c46709cd2a761c1871b0e2e1c547b181a11dc20f1c53ac3b31819297e27986a48d0f01cc343426786a20a8c03982668f230c048ff475b8eb6019c7a4475b8856135c0338f4a8eaf0a741538f188d0f02e418092a48aa318dc62d449b9e5e3f5c36286bd0e2a3ee432c84998c7e316a246c63b1fb110e63af8fa287333f2436286bd0e221c5432c928918b90c6638b86a485ff390c149825f84f61d5a113c3190ca9057e38a8275004e03fe38984a680cf1b1435e871123aa4b3a015c0ff0056029c04e80a900ce3ab47118ebf24be1a6474f4067805602a404e80a7044e1c4c38a8067033e06840af929704be0bfc21c83991f3a3f147eb83510ff10e6621c825f00560274054815f252e019c0cf87130e221c542468c4918960e643968a9c8733097c38a8713091a089c01580a70152057c17f8067033a3a841cc85371871123621c82270056029c054815f05fe097c04e929700ce06840cf819d0e261af436383511d1e3e8c7cb866f0a9a4a3a21cc2270056029c054815f05fe097c03381a1033e06748ea87130e223d047418f4f1eaa1cb41cc85371b090e6603381a1033a1af4363854c85ff29dc7b186991f6d097e015809d0152057c94b80670342067c0ce80a7044e475435e87110e2a1b1c34385cf07320d4412f87a305fe3f14396854d0a6e310217fc15f00ce0684113802b014e0274054825f0f4647542e7819f0d0e0d440ce83990d921af438a86c70cde154409689cf038607146068c4f05fe157c190833b18bd097e53b838f1f6d057e03381a1033e067401580a9013a089c8ea87130d7a1c4438a86c70856154c12f815f091a126c1a88c491872312c341866f0e5a126421c8e9a8d073f5c29f8ea089371b1c35e842b0aa61c4c7ce8e8f1f463e6471c853f24be2a746c0448d8d8e1af421585530e261c447a08e831e9e3d5429f872d1b09057e12f86c700ce068435e819d0856154c0cf802b01520274053822723aa0e1c1cc848d06a210e424c858702be3daa21cc49b0872392492f8fca88731c4438a84388937393c92f8fd089333f247e2872d1de9057e11391d500560274054806703420e1c0cf848d06a206741cc80b904be023c07f923507a6161c7eb866f02be08dc787448d9f3a3e6471c858714e90e667158e2124be3a621c3cf4f1c5e3d342c3925f1e95097e363806703421af40ce842b0aa6067c01580a9014e089c8ea87130e2a1a0c12f8387091a1a6498b83991ed5123638987151f323f2c1a883998a7e30e21c3c22723aa00ac05380a904be019c0d0819f013a0e3c7cc8351070d0e3e34c8e331ed6497c8b5438780ce067401586830d8e068435e842b0aa602a404e805d0e261c547e58e471f9e161c29f84611f86305425184bd0901097e79d86991e99019e01580a7014a089c769806724323b5a033c02b014a027471280a91dce497c772822723aa3b3c0338ef10cde1c4c38a8edb04be0d441e88c491dbe12342608c2684bf00ac052809d1c4a02a4773925f1dca089c8ea8ecf00ce3bc433780a71da6023c07f92351db60e641a88eeb035639ec05c815f046e3b220afc05500620754978826880cf00ac0528fac8057089c07f8713070e00ac75d916d14ee3a7a015c387005603fc11391d5246a0154033815f033a067c0d08e3d04be026c3c488850f561f2c411875b14ee1c4c3ad916d0f220e3c52f80b902c20d447cb866f0936126400c867d04c90e3e750838f1f451e4638987111e824aec7a78f550e5a19a46d8475b9d2a3d247ca838f81720d440b0415f80ce0e1c07f822723aa48d402a87130e221c543ad81ad035638f43c88eb922da2e4c0af87ab110a1e2404d8f45251a0d446258c49071e1a14778415f82ba057c05c83511d1d2e4e1138387035a38f407f91d5246a01547498e4d0135297e7478e9714be) (q (ReplayFast.packedGroup 6 0x49843e387c3109621d43c787cd04d2124404d80ab266239ea3ebc7571e323a1c999805924c24804986468380561c546f78df71bce37841d9830116e512660d587571e763c547678e8300b20ecc05583010ea5097e38d8293005637cc12f8df684c71c5c38d8399078e1a0c3fd849906a21a941318b851e5e161c5be44998e2e1c6c1cc83c71e2a098c24c47cf8e261c54602871118221c6438b8fc50b7617ec60342ff9e963d9438d871505fd1f2e1a883990eae01cc38d87130e2a0a4c3e587d704f6028453e88ad150a161c2488f2f0136075c3e747cb80561c4c38a91431d3637623d5c3510e260684015871b0e2a1b1c6fb8f6b0b0e1e8c0a48247051e3be453e827f1c660104044818100de44dc3f58e631ec21474616425f80561c546f3825f1bb11e363c6809a84c7016438b871b07320f1c3ab80730e2a1a0c3fd87f906a22e145be85871dd60ecc0558c0d0922026c3c488850f561f2c13182791e1e091c7c34b7d80821c5c38d83c70d6a1c4c36486c50d7a1c543d1842d180a0c9c1d98141226e091c3188edf1d922df47774b8580821ad438986c90d8a1af438a8f6b0b0e1e8c2168327028244dc1238f610c623be47b78b7d8c4e31123fcc04100f21c5c38d83c709c61d5c03986c90d7a3cec7678f4f070e02ac74c84d90f46026c17e83270f16050443a806f0f8611ec932468380561c4c38a8df31bee379c8a183511d3d126e38d87190e261c5414984c909360d443eb86831ece3f2c13d858714f91f5e38d82930e261c547198e490b0e29f471482470f471c6c36486bd0e2e0c7c1e1842c8d071c4c38a84ad14f2308413d85871ed5126e38d82930e261b2435e87110e2a3cec7178f4f1e9a161c2568ab5184234bc7148391048e0c7c5d944998e2e1c642fe87131e763b3c7a78f4d0766161c2f58c9c87331c541cc8eb509324c6473844999d4e0a9c02c8ebd00ee1c4438a86990d263afc31a84cf09364c7c13a8e2303a2126224dcebd0d323afc26787110d2618d49688ea70056378c36486c50d8e1a0c05180ad1c463a8c020819d09351a0e1538059235d0e661cc848c893706f40c0806f048a032c21e81ed00511266051875487330e640158e0b04923dfa1ccc71b0e321a0c0d08e530d06068436486bd09360c9c24c83990e361c5c38a8bdd1ea611ec3fd804100de048412483c51e7a0d443d1866f26591e8e79b8ea100b24cc2341c6c90d7a126c1938499073210ac3628715035e1a0c13a80271ea61e8c32891388f4700ac38987111bde378470d91431c260c047d346838f460d443fc86828f473d5478a8e8306023eb224dc499073206740d5849b2502173a341c7130e2a2e145be866f0f45173e015871b0e32386c8a18e131896394c6f9449b8356067424c87d7073210ac38d87190b9e2e7c72980730e2a1a0c1a8849b1fae3bac7e584db0cde099c05688850f1223c404d449b8b0e312c24d4b9f8d921af47d145cf8e2e1c642fe802b0e261c4470d91431c26383c6f3872d0bd6369224cc39900e61c4434c86930c6a12647958fc700b20a9c2e78e9701720c045cf835103ae08ac3e3884b0f62056a5cfc71526323d2a5c4c30101720a9c02c87130e221c541a881d716fa2e2411585c31f721f1a2e7cfc3085606740d58ee51f2a3f1471c809b0f0e220c413846f2669126638a93190d921af424c83270e221a4c31a8699073201cc76185cf03421fec5cf835117e63a047968ecd00ae02e42678e9297e706840158bf306023edc6f04bf383ae016438886930c6a1a6438c86b50e261b1438a8551170a2df411584c509221f1c1eb804d10961e3c04d8f7108f201bc1228443233618bc2124b9f834201cc7a68ecf1e2a3a0c26780ad173701641808e4c8b9f1b2435e8499064e1a641cc842b00561c6436381af037e10b48a185cf1c560d442a884c508f20f5c2a6844289331c5498c81ab0d3206741cc842b00e63b0c24c868306a219645cf8f2f03ae2e6a5cfc19d0e361c5c2c3842d04920f125cdc0590356067438886930c6a1a649078eeb1f323f2a341c7170e3217f438987110e2a3d3476785cf1e9e17ac5ec8da50722310a32cc7170e3217f401587130e2a450c7098e0f1bce17ac62145518e261c545c28b7d091e2dda24cc1ab0d321c5c38c819d0bfa1b2435e811d063e092401591431c2637cc1a88c3887330e64246c02b1de10e6635e92d10d8a196436487110e2a12347958fc925122fcc9688fc90e361c640ce81ab1f8a1cb41cc83511ca63d2a246d2d10d7a1c6c38c86c918b60c9c24681a10d06394c35e86c50cb21c545cd84991e523c5479983510cde1542341c6bd0d8a196438d87190e2a3cdc7508fc106023f6431d8b831ca64c9a246c6c90d7a316c19392d10e2a12345cf868304e1316e35e92d10e361b2438b819d035636b4124831f078a3d8c2164bf3864e3a5c1808b8317ea0d441c48f4b1c7a2e6224cc30109320d447414b9b8e2a3bd41a88b9a97bb00ac6f9835118b52e7e5cf8f4e8d071a0c7158fce8d071af436286590e261a0c79b8f291e5e3ccc2c3863717b91a0e36386bd0aa61c4c5f98bdd17964a6c3418fc097e7161c7eb929b17e536b635e86c50cb200ac38987111bde386c70391431b5a384a7e7c2bd085901fe93a807e9f73212c3d281089f6f092474547f99c561fe42168c4b077e) (ReplayFast.packedGroup 6 0x153c7bf87130e22099c27785e3073219bc7c7443780861c6c38c92ee87333b9c7a44267885a3c4c247826706023c543378f36871f04140d186c90d7a0c9c11286990492091415f91f1070f1c6c38b83c5020a068c36486bd064e3b0c7bf86c50d9207b421681a304be055c06a871900ee1244249848f1e7a3a2c17f8267099213140bc80411e3a075c8f087c710961e3c3b08387024201bc1ff80290162006c1c78e5700763b221c7d2e31f050e1e3c787a5013604040598e57015a39ba18cc48f1d16099c17fc3011e39099e24d8b8c84bf015c02c8e80844b055c06a81a300561c4c3888def1c16379c6f08059054e01dc18081c71c36136c3378df323e209cc98f82771bd6376404f803700fe123c0d38be10e5a384a0e3c07700b200ac38a86991c1e3dc4267809b0f1621d43e181c7045607440eb82751be5071e3888750820b00ac08281c71bc6090475841c7820a00ac11281c7020a475438d825f04ce0bfc120823b051e3dfc0d083510e261c547ac8f870b0e29f413c8efc85ff099c1a8825f038e04148ea802b05fe0c6411c8dfa863300ac6fb871b0e261c546f5828f09310bfe015884484cf04148ea802b1be6090479e425f820a08fc015823d1bf5071e0e38105005608966ff82411ee9071e38b871b044a0f1c08291d50056071c7058f651dca3d2c17f83b306a21f3c34f804123aa1c6c53b8319073208ec14741c7844a47d408282250e2e1c6c1e381c723aa0e6c91a871114ee097c3498267070e0d449388231048208ec216828f086e138c1cc838f0aa23b4c0508e248aa302ac04f8e3287330224278839889c7135c2488a9c886f016c7be43998e261af438886c7011249cc279862c871f026c3c388830ef60e3c77c8e33006e09fc03d438f9c52494a1c3cf3b1d9e1d6c7a480ab00b62c82133c7110d26138c38b871b078e475438a87fb00f206bc118842d0b0e0e1c1c78eeb06a20ecc606848f17fe13c4939425f844a0c620e3d1d500561c4c38a8df31bee379c12f8351038e0ecc53b8c0d180a0c64703848f17fe385c27884c117fa114c7014225820a00ac2a8810500560e6421b8225020a475491a823f04cd18b62a785e28b9f10fc2a74267a3aa390401586b50d8a1c5470d8df309b619bc1a888f104ce22143c4886301363dc40d585cf1c0e1a3470b86351dc244f40ed8e030c5a37ac3138c548b9f136c015868d0c6e385a21bc105005615440828711044a1a4c31a8a770d32475491a87130b9e3d2c7e18f951f663f1c151805b09a2116404d87870f16220c43a8827103213b478384368b9f041438886930c6a29dc34c91d5246a08fc0158df31ee2383c7038e170546133c02d83d308b249b2112c105005608942a8c23f1bfd0e6611f8e0a844b0414112823f0b9d089608291d50d3208fc0158df306a21962082c225034208940828ebd00ee0e648fa8eb506323ac47538ead1d823ec40158de30eae05241238ea50aa20284711804100de11ec968455183a61542112c1051d4e016475e807707323ad43ab8ead0e361c5c1e38ea30156089476284db164108960558eb507663a9c02c80d5044a124474c82fd0ea5089603b80ab00b22c82082c399020a3e5c11291f503421e722a8c0590aa11e767ce85871eea00ac6ff86b50d8a1c540a4824706321a0c7c986310f3a019c13a847b0f47007c037479d9dfe3d7438d87131e820a3c13c8ae10c4e3e82341c047226d0896082839923ea3dd47ae8edb01563c8414d8059005637fc3888715048e3bfc0e986930c6a08943df88830fa20ad413b82791ced154638887510ea9126e388855107122eea24cc27914f904161cc810523e909a602c822484c71c6c38a921504e1071e01587151c3637cc6f3866f06a229d2082c39904c61c5413a810503a2009c3ab86c90d8a1af438887170d8e06740d08693064e18d40e386a50caa153489941c7834206740158def2286384c6f080590f3a089405c8301038d0416131871504ea07441cc810504d23caa082c7170e360e64131871504e209d40ee829703a2009c13b86c50d7a1c4434984990356041424d86a50caa11ec89985d9010e13da24dc02b1bde379c94a805907664bfa082c63503a2009c00f875700561b1435e87171bee3c64743933300b202e411586a50caa1f1c23d9133109601bc29687a50242041224cc7170e360f1c013801f0eae01cc36286bd035e126c24c86a50caa11ec899811300dd12660158e1309b2126224dc02700561b1435e87171bee3dac2c386a50caa10b408e9132893300ac6f78de7252a01641d991de84c70e6436486bd0e221a4c31a82631e563d2c24c819d03420c9c74b8b891f8912667a581d704d301647b28ee5076602ac97f42638e221a4c1cc86c90d8a1af438b87150d8e098c0ce81a1064e09a424c8351188e0104352865508f646d42a6806f038607142168e2b170e44545bd44998342067431a87571e2a3d3c74180590b0e02e4180879d038e08a2134c39904d21f2c62387ab093509a638d82930d921af4193802b0e2637cc79d8f151e9e3a0c2c383010f4629a41238e2884c71c44349863507321d5c039871b0d921b1435e87170e2a0f1c13181ab064e10b43fd849906a21a0c02086a50caa11ec03781210fae09a476692831d020ecc9128057181a1f6424891e484d30d44039805903ae))))) (q (q (q (ReplayFast.packedGroup 6 0x175c38348398fc61f6a41bc29904f207549228264905b1d148a548218f7a1f3215bc0a105360ada40cd28700f50c960948756863b0c743618324902749a4219475580b21d52406c05925fd202615492b08933010c24c480781522e4a3ffc4d326690e4e2db83928ff70a749124687854e1a1a3fcc0af22891fd636991568e1b1b4c38647c185421f02015c02b2285018e02a806280bf015402f406580aa0192030c05500c1056e039815a84470164111426580ea09920aec07302b905860398160886b016c21a443380b610ca03dc07100f5125e03b84968863016c218422b80b208aa114c0590451042602b81088207015c081410780ae041a24ac077092901f6038807c810301c404042ff8da60bfa3f3c87d10e11f7643e88568fb321f43f3475990ea1d623ebc875106d1ef643a87bc8f2f21d43cb477391061dca3e7c88310411f2e40488068f8f20243fa47c390a2213a3dfc85110811ee643588588ebb222c3ae47ab8ffe21a23d4c7ff10bd1e863ff884c8f3b1ffc41d478f8ffe20b23c5c7ff10251e2642588668f0f212c42e478390ca21223bec86510711d9643287b88ec3221440646b190e61ac23aec86d0d61006e3b2801a8eb71d7400d47598eb2006a0c8c0a500aa06423abc0b90203015c08047538de2461a3a8c5b3234d1cee38891ce8e1f1b4c38747398da6454239bc6d322a518be36a862e85ef1b6417b42f98db20be2385c7110e710d9e38a83668e0f1c4439b46b58e221cea292c6d70a49166e389859a8b3b1c4c2ce459f8e26167a2ccc7130b3118ce36a86328c631b54318452b8dae14aa293c6d70a4d148e36b85228a531b5c29442f58db20bd217dc6d905f50bce36c82f28cdb1b4c385436d8e2a0db21b4c71506d10d9638a83648b431c4c2d0409b8912026a32cc02b255518b637891b48aa31b648ad44e387be110a24dc02b1c25124e0158e0a892300ac7014439805637da216c02b1be50f260158dee878300ac6f5439b8056379a1ccc02b1bc10e3e0158dfe870f00ac70b43538e821ca20c8d31500bd063e0c88727031d0bfe379870684cf0a740558266856f01640e9828322ce088a139c05906024c32133c3b3056d098e38f87270785071e1e487210781026e03f81a500fe026c388871505860eba082c5bd15a1026e03f86bd0d924b4c03f819f00ee06b404d81c704920412112c4f10989041617e810501aa026c03f8715077606b40cf82ad070600ac3898de7228637cc6508c4906a60ed440188870fba4a4c1958a2f0f2a2d6a082c09b00fe06b40cf8077020a071e139931f23e209dc124802b1bc6379c8a18deb1bb202e401b809f00f605743bd81b791061ea2082c07f033e09240158def1be60a8433781c71c35026e03f9329005609246f0407f836e3dfc082819b036e3dd40828225036e0c6403b81570d921af40d1832101aa1c5c38d83c3085a124403f91d504760e6c04d839b1eb23b5c02b80ab076648cc8ef409b80ee068c73d8e8709c60ecc24d407f820a055c36486bd034606dc19080d50e2e089438d83c3085a124418c80770e2a097c17f875704ce01fc0d383871eb2098c76b92130e2a02ac1d991df01362dcc3c5825d10ea397c3d0838e84c71b2435e8105034606dc19082250e321b1c0bc82630992132c34180e70732153496883d722650e1e0d18e7b1d0e02ac9a041b7844a04140d1802b036e382c7cb8f651d2e0904123875700ae3cac785830103a6088c3e3884b0f060e1c0ba8e43086f01c40508283006e01ea1c3c105044a06dc0158e0b04823cac1238f0b03a63e5c3ab81a31d2e015c18082230f7e220c3e886c90d7a0c9c7b2815701aa1c6c38b8715078e3b9405583b316e60acc12e827723e23d2a0dbc4370482091c0cd81a304be01dc388807f1e423b6c7ae8fa11dfe0a6c05581d3034e3e7465187550c6a18e4349843880ff1c5c38d83c70346097c36486bd064e01dc0ab80d50eae10b42488493091e138c03f8ed31d9a3b241808f2526a21f1c425878f0ec2026c050922f01660e1a03fc7570346097c03f8179036d01fe2a8826300fe0ecc71491de80ff38cc77c8f3b04fe00dc03f41b78c5a02ac1d9809b23be1e1c13b888323e21ecc0db81231cb609e472f462d84be3c647318ef92666074c901838e89c7068c73d8e871cfe02ac1d991df04ee09e48f88e82886f01dc0ab80d5034600ac38d86c90d7a1c5c6ff8df71bc2138c14e8057078e4a546f38437076647c48ea8277064e477c2488e9889c701dc0b98175034600ac6fb8de1256637646ee829d00ae00d4271807b0efa22143c4809b09b2068470944e3805609dc13d91f11be5126e8ea805b120a3a5453b8f12886f01dc0d1802b1bee4a546f08de700ae0ecc21b8ddd0166048c0d38e1309b2026c3c3878b110621d43d987a10376040408182fd0b7210b221bc02b1be637dc38d81791bb20a4c13d866d19790e3e0598123020108960158225047a08fc6fd43878076006a112c1050336089217fc2ff1d150c660158dfa844b00ac77892ed0449099e18c842c844b1ad438b810503461b2435e8327044a09241c7871b048a0bcc1e283870732053c13343998d7a1b14328843702ae03540d186c7017e069c24c806d0a9a11241cc92471f1d126638c86b50d8e1a0c29180f684cf10dc0ab80d503461af4363806f08f6) (q (ReplayFast.packedGroup 6 0x10540144f6f871a0eda608cc1100c53dae86e904f04f6438a39dc6f70e753d9e28285d70df215320e7c1cf07953d9627786009ec7123c88c4f618b6a13227aec20f0c5d173e37e85ce9eb321e48de92e89eab123c2c44f538dda46427a6c5070b3d3d263a28f2c9e8346144474f3d860e1dac4404f3b8bae17ea79bc5bb0b153cce37082cb05d620e41834f2f8dc20b2c1c291a29e5b1bcc3364f2b8fce223a4b5c37912d53ca63a4866c9e4b013404441e983d207ac3684f218e421c7438b82df0da207ac8ac4f198702022278ac0b91b013c4e25084a70b4e1642787c2a724dd3c2e14480889e0f1b8c3984eff808a01ba444c88910ed3bf621d80289cbf143472f4de78b5e14146f34ef9895a12ac81345ff8bfe10c277ac12d20291aae8d2858a86171e743bc430386061aac1854ef18b0e1252777c04f01ed3bae32582349dcf1d1c3944ee58e7a461a435c03d10d5061e0c481868f331e6406b4edf88d6147476f80609dc302cc05c90169dbf4b5c06b481980be20643b84d8180ae36020adc15b265e040a76dc05300513b5e3798ed38e8e461a767c6150dfe1b42766c4df0c6e10ca764d243020d3b16168837f05e90cbe37a832f0cd93b0e8bf88049c1f16d404381989bf72234304886e92db16bc2fd496b857a0f2a4b4c3470e6d255e07382f49297081c179493d81da0cfc17a492d8b561ca248ec5ab0a45237637a87088b2314342cd4429881a45e2194c42912ae16bc194896b0e8e24744a586d312d225b4039807705fe461c49e86bd0dea14042e188dd0b22210c3e38dfa88530ca44b58429125a1d14194896b05fe155449e44298b66383c2148eb588223ac62918e038d9645e26ffc5070fd5247670185a90e260ca44b589118da63b0a214c32912d61d1421448bd87be1112214c91108523ac42d9892c8853244475a8dff117a0e04214832912d61b4c29186c70e5110a648e8429125a105c70748a3810e0a5a214c9111d8a0ca44b587471145107e20f802108513b162b489569d871d143944ec1809a12f475fc3d908413ae68c386bf0c5d3ad649688a3865225ac2ab893d0ae21bcc8cf88a29d6315a42d789569d5b169428385249d4f072c74043298652383a752c5c30b213a8e1c483589207085417c432986522444481857512ad3a8638085529d3f1c041904e9b8e9a0b0c34f43299206255c194856b0abe24b449e8e9988223a5e28285269d2710442954903920616bc74089030b5e3a4a74ac74f0bed3a4e3a584f51d1706842fb4e8780da0552740c74b09ea180273dc2c7071a0c1a481c9031221398e365862f22f2014c1ed842092070ca42b78563125a24f4477c5ab119f14142924831882e18c2194c0cd1cc6255c481894b1cf6233c41888ef0652257e3f8917f04b120c62d7871506ea20c449686d71c1520c64b4896d0dba01cc03b858f09fa20fc8bf887b10620bbc382851f03de18941f5863312bd39fe3808115064139ee07980e7125a15cc45149039206141c286892d0ab224f2705c74b0e51240e73189570b461c4c2ea859b1c16257c36a874b02f61ca2194c96912da01cc03a835b25b60d6416488dd07060e24467890306520dfc3a781cd078939de1c183669cc7398c2b5892c9ce316a472f4e6f8e0204542a64e6381d215e44514e5f82da166a72dc41122f1395e30980289ca71c8434e4e4d8b66148a2c6c5bb0b19392603684869c831d348fb4e3d8e9a1ca24b4c73f12d138e607885289c67184c30880289c571b543944e2986e61ca2712d2f5076d388e27985f69bf737ec3944e1b81e60be26fdc37b06ea37ec481838511dd385e07485249c27083c1794e078822148a4b4ce070b6a247648e867512d1381e7038e0f92be382e33989689c0f1c4436a87291c070e0445e8dff8cee25a26fdc07300ea0dd41ac88ee9bef0b241ad4df3857a0f0a6f7c3751bd716a43944de781e614922c7c4fd0b1d207602c881d24d647b4937801104d1136e03b84db0ee50e7639384c486a30d441ce4de38946129c1ec914c9bc34a1c40b4ddd8066029c2368062920b16bc0cc45ff9d7601822fcc5ff0e3e17e203dc07b120a06e26ecc6d103be00a4308821a83230ecc0c84dad8602040265ec3d70a8e110a651d2670f49061e0c3872898b714dc0844c4b8c321b42623c6d90e510f8e1f183e10da1310e1bf82f2987316b42624c11a3f609a2139c30104e648041114c0d90921082602c5050a452fce35f866c97c30b441794bdd8df21d042eb86b4976700b423384b3173f01845c9d30f00f91a5e34b872889ab135475c469b8d361ca25c4c58502c12e162d8872896fb0d440ad482183aa099441081f896e714143f54b218bda139a54ec3cf086129d60dc807d120b4a1c3da48f18f2e1dfa426d2ad0f2e49044268060915b0b241aa488b896601f2443c2e9237a200c1da48858bda06e23adc10322ba1d6a441c3d7084121f6013842290eb11c42f692a710e71dd43b281b890e317a429b81b925fa040a436c29b0c72459c1344869815a21a2435c51d01ad21a62f688678ee64822432c103265e0572431c3d70895217e0ef821a90bb1b64369834c90b313c43524857881a44ac8bc46b18ed61ac2428c3d70849213e9338776909b035c2ab810290971f2c1db484987ba0f6c368484580be47f43ab48418e7a452241dc7410df2) (ReplayFast.packedGroup 6 0x1b9c1c68730a6771b8438253358462194a992c715010e0e042da84a707b246ec34a872902ca1aec992819496b70f9c5ad52cb819a055c0cb43e7a59645e41f384a6a597101c2534b5b8e2a021c1c085b525962d6c99d8673269a2db44888b6b0dba4cd42b58b5f26df13cc9b6c74b0d394cd6244867f266a2d7c9a085bb0f7e2244397533b8e2a4cea9a3c4f30e964d1a71ec5b502ca38f299dc087070216d4488933526754d361c085b526652d6e9a68b5aa40f182436f9206a32f465c456536b8b5a388e3a58e22a3130e2496f91891159462e8c5858ea37f09648df92dea6d307ac13a5367894e4d961f383d922f107ae0f581dd0c5d4d8e13a9361804e129a989d313111d4d7e2888028a6bb04542a5535b8ad615bc67c5359821e00a29abd1990e614d4e2068f94a30718248c153518fbe464a9a7c8790e094d363398b58a697091c1248296a69316ec2de8d48a5bb15b496e5347857e1a8a9a2c55f0aea33429a1c65710f14d0627e8f82a67f00a4170933d8a221b4299dcb610ad62dba750c51102363a8299ccdbf0b7636ba999c71507564cca99bc67319494cd62798de2a6671cfc35a93318d661ca2997c67316bd38f638a8e3d0d760e848a1532d870206940df8194a657059c99380870702169c0cb81950b36030c995801f04e94cae0de80f6a65337dc8cb92e8a64f021c1c085a702da06542cd86cf264b067c8a15321885e190298fc6090d0219c298dc38918ad4c660ee8630a62f0af414b4e3d86f238f298ac41b042e18c2989c87b25bd4c460f782eea61f197c6da4ec980ae3b22986c389253d4c261058632a5ff15a42b58d02a5fb15a42b58d0aa5f7082c31752f78ce6291a979cc8925e319cc64552ef8ce633a2976c6990ca14b96036814ca5c71bbc35a52e18ad215ac2aa8ceaa5bb15a42aa89eca5af157c50552d59ac219cc6b252d187224b6c967d3010e614b2e5a28673168d4b262b4856b165d4b1e2b5856d134901ee04f807a90eb02a443a51538152454a787c0591e1d391e0528e4686a30a8c1a84273854e09ca961c0f9259545f6366917ca48f02d4923510988be44227d3c6d71f4d4afe0e5896c9117028c4454f3b8e823cea0adc0b902b53a962808ea49cd31d2c7344bb381462eca95dc0ad0ffd0e4e07c83928ff702ac3fd470d8e1e1c32950c5a5254149ce267927292af0dfc4ab524d806a49328ddc5b5237524f61bb893c9d7b0e348d54e5f8b52397a754c07300ee3af403a815f1d513f2e3a18fcaa5731d1c796432d81ce0cb27d6c73f1f594ade025821aa5674aac47652b182da166c3679158a55701cc03a8df6a54716344a652a182da49da94dc2d9063d4a66378918ca52f1b048c34fcb874a3f2a8bec36706da0dcc8be5293884a47a4211528f8d9a1952946c12923f54a263678322a50b47f40305283825e06460178190a5030b4c1b88366a4fb09e413352798e821ad2886c5ab0a494046808845f221920660168818a4ef141c2cd52758c2e00a2939c3d10956125240cc09d103100fe01f84650c4e0fe2938c5af0702382a934c1db0469499e0e4837b0e860f12932c55b0ac2159c6b352638c0a196c903d2070e09445631f9114a4c316d40cc525d8b6214a2275c1b90f761e3c275525b8156360292cc5871f6d495e29f8102a4ab12dc89a92519d5a1082927c46d1f49493604f807ca4971c0419352498b66233a923c03501ad49163cb87aca48712bc03e48f1806a027c478523fa2f248f63658528a4731d2c2fe52378b921e843d3523583a6088a919c25d223948be36786c30aa548960cf807ea1df11c4877510988d611d4884522183ae1d5290dc2a124f1222644492dea4331b8490ad2912325026e04d8492a41f05b416c8366a41b21cc72e510d88e211d488652078eba21da902c81b24d64574937800f0205480e307862ea3ff1b2c35f854ea2531b6489451fb854e1e428fbc74d1f61195e8de82ee8ca7195c35f8652a3d316c446751e788be43c28f2c69b04a5478e39f8728a3c31cfc71551dd8dba1cba8edc301054e3b228e7c74d22f546ee04384cca2a3074c8a851af8712470a8d3d1bd05d123c603e88f101ad459e1ba9166a34700cc03083f90ec21dc26f0cde100f9444e1a5882c910f0b1c4434ee58dde3b92888c12b1fbd443e0918fdea1af435c094812f20ad435e82c812520cd042611592010211435634c8252a1a7443c86a90d30c6e435a887d113221e18e488851138c7618fc889519f871a46ac8c8c3b522d71f2c4494e0f8702383a8b3c5a902da064a8b2c1ef055a093a8adc3710e5144a61bf9128a2af183c32a51538eea206c22d8431001201828a8c29b0ea9451e8d083b6a28b1b2c36781eca2870dcc1b35137879e1144218511983a6445615482689fb3393407b4fd7808201ba7eac021004e447c2934fd1897a127e1ec849e9f9f02d40ae4fcb8df61c2a7e4c37522513f1e02b8bde9f8b143c7e1c3e70da13ee614481e383c609ba7dbc0b9024621927b3c7411e7606747b34fb383823e5a7d8c71506de1ca27d6c6910dee1c1a7d3c5050e021b427d1c74f22c93e8622584829f3b14242114f998e0215327cbc5af0bf90cb61968ec49f2b183c8bc4ebf8c5e45e40298ebe9f271c042a44f8f85ae038c17c4f878052447c07085249f0716ec2c44f7d8702021c1494f718806))) (q (ReplayFast.packedGroup 6 0x506633d8a98a80b1c54a0254178c2645e2996c5bb26594dde2d89377094d50561c68b08a827170c2dd8d8ca82316c404284190999503e1379158a81b12942d99377804e00849bb523f81d248faa05d19b19c950262d884171d61501616c8fa6a7e7170c6c353eb8ac6361a9f3c05108454ebe0669192a5434a8405753a98c2607fc31753678a0e169429153658dfa1b42958c67319652ede33a8bb69cef19d46904abd80a620fe0278528815f4ac49b380ae8ed316ec41f888f0b1a0f9e8e181571ced02be55e83e71ada02bc33d8aca87cf4ac49b3876927520f9c3a286d30b6a38a298cc3470586093268ad31904dd1da655e93ae881f1da438243e7a562103c1f38d14a6c319dc5664d15a6ca1292207c673081d1a8e33f82ad0d45103e20792b127ea1d2c55e867527ce3452207c673081d221e1c688868fc31f842a4440fa5622af49d1916d1ade358433b8ac726c2103a1dcc2ad07714ea695884a2957b4ac49f58abca74f501c6d34abda5624d9c9d493a725624fcc3a593f527ce2af29f9d405274f4ea495880af26ce4e9a98cc61326314e9e9f9856b274d02be95880af0945501e33c8d2aa7534ea495893eb8e8a1b4c2518fc98e2a3f229d4d2b126ce4ac49f593f5280e1d2c9f393a8a80f4faca02d2b1094613cc0438de2a8070afc734540180a610929f5d2b126ce4faa9ffc5b523ed4ff633b8a52a7f31a04371872e87cf4ac41f353eba7f24fac2b58673277d2b9633b8ae4a7f719d459b53f9815e4e5c2b58d30a7ef19d469440af815e0afc7be53f589e6128a9f9caff0cf6372a9f8c67916d14fbe33c8d46a7db15ac5f153eb8ce64f129f4c67715f14f9e2d685f6a7cb19cc33a8d3ea7c71acc35b864ea7ab14fc81753b189ea17e29d6c609058e1bac3ae52b1a75a4ac49ea93b0a64318243409320a7c319dc6bc53df99162a3633b8a8c9caf18cc317841b1cad4f7615686a4a7634ac49d893dba7b64ebc33d8d6ca7b72b1c9ecc67315954ec695893ad27aa4ec29ebd3bb050a0ed29eac3750b4e05b42cd86cb0d9e45cc1b38631097a4f4e0cf8194a7a31b348b953cf9baa19dc58153cd8c0607bc31753cb8de646d29e3c6cd22f14ec69d893ad0b4e4ac438a93c727960dd4488867b15fd4f2e38a8dcb06ea24429e3d3b1275a169c95886730e2a0dd448893c4a7634eb42d393c72762397c9e4c5590ad6362a9e3d3ad0b4e4f1c9d8c74b0e2a4ec29e3c6731cbe4eda9d8c37502da4ec22fec4f30bf94f1633b8af6a77f19dc5744a59a77e296433d8b68877306c41dc53c38dfa10fc2a453c189e21a729dfc6730cee295a9dec1f527770b1c174518d8d8646327e1c3e51f854ee633a8677157d4ede2ac856b1b0d4ed60fa82eea76719dc33a8a50a763166c35c8728a75f19cc33b8ac6a75b4ac49c98d3ba7522af669d867b0cf22af269dcaf50cfa34ea9d5caff0cfa35129d4c6750ce619dc55c53a79b6e4e9633d8aeca6b3296433e8b3ca5634ac49ac4c758cea31d29d1c6750ce634529d0c2bf051d4e7e156828ea73b19d463d5333857e4cca9a8c38d26a14e6e6988db70cf234d2698c6750ce634c29ccd3891b954e5e33a86731a794e5633a867318f94e4e9b284a0a7231a043984b3b967619d45b451b3a366147a9c7c6791a2d4e3668a86751ad94e2e15f86a4a71319e46a253878dfa193a9c2c3df09414e0e6c593818ce6361a9bfc47f008e12129acc5a902da166c1f284a0a5630dcc2d380af2561212e4258892a667082c147532b89fa481a357c6731b7117be2ac8d8a89ab19cc5a240afa6560f9c995936326560e042da80af04d64ccc9ac84d50bde1abc9bf5359929a4d64498537f8ce624aa9bec6d51c154dee2d884b70a46142428384a69c531c547145379a23e148a98bc379262d4dde88f85230a4a0f649bac0e100513b9e2d88ee6a6e74dcc67a857b14654dce2ba857913e14d0606e8028a65b16f46bf532582ce166a71cc5b1083238e2971c5750ac6362a7c1c73d25c53b9e20b85229c7b033412c4df782ae37da711c025004203da057d32b015e4d8a6d0c087070216d4160874d265a06fc1e34b5b83620eda497c6d31dcd1f86365864e8f87143c01440afa65609ac1c085b522da0f9c99980af09aa17bc3578673081e388c6b0440f8aea15e42af8cd714223534278840e8d5f45b42b586730ae616d47118a330ab2361c089854a8bdf0e042da8715122217bc35786731add1abe71e93250e2a19cc1c085b5122245b424486af26de36e2357ccb30b764d043df88911d7a2fbc2b6855514824d746ca45ef8ce6373a26ad32507ce13542f786731ab117be9a386730ad6367a26ac3810b6a1c5448886731b5102be99593250b6a0e04043933304d60f9c38a891116b645b42448da126b235e46bb8e3d1ada16d425492f3015e388c6b240af8dba24bc2dd93730b1a3e0c0ab86af032e065406681b105d61f6c3f091bd22421f0c40185ef077215d405784d4a6e720fc3df887b11224b7c75e865b178e4cd46b953598b6a45b471193730ad64d6c2ac857309e2362c51b840fa376152c1ec840f26b14dce27e83810b6a1c5448884891b7e37542dd8f831c7a1efc65d88911d7a4dcc5fb44d58e661cbc15584d4a6e715b42aa8a4726ba366a6d0d3250b6a0e0438a89111ab636bc2b593471b414dc615f8296a69b) (q (ReplayFast.packedGroup 6 0x530e27891c8a5d71d3497554c18abe15ac56154bfa23e1492a5ec1fd041a00a2a5dc6ff04621854a5cc43d0ca952a6a4181eb295252baa5bc2c70dce1f9aa5ac3451c8152ce21f847ea8f31c04a3c51a58a1e18549b24f378b763cdc8d291aaa96319dc65854af95ee19dc6e554ada5f2139aa55c1ad1f59529e33d94a6a95319eca4194a78ce62bfaa52c67317cd528e35d94a2a7b319ec9ec54a382da0dd41d58366a94315cc2ac8a1ca93f091c17c549d8dce1bb46c7549b90720baa9dfd3bf1b6d4e9633993a4a9330e0c35554978f1a1e0c2e446ab8dca14042e186ab0e6552565ec838d1b49524e2e18ebca4c302149305491858e03441754a5794ae19dc5b453e9a7d23732a46c1570325520e0f594831a7552162d98c04a8e70d2c38441058b760412a27cebd23324eeaa18c5bb0b7a286aa07d1a9278f3b0c17553b3827604fc0c9534588165092988cfc3094d3d362d9816d1e99472e1a18840a3071a941228480a2e70f8c225513183260654709c04901ed37ee122862e866b0cd4668856113d534566fd8ce30ab627ba527c57719b9255e0d989848193032408f41eba8e607aa102c34112ad07ae68a81eb1c2608145278b60840b34548988e132756345410281eb0e8a0bfc5278b470aaa2d42709cd151c2644c620693449c274eac0f593b306ea0b4c7094a4f86ea0b4c10c8a4f262245e4898862e9c270d0c709513182d244c2794c50f0da134568b983750e2a52040f58d1526b137ee2ab8571143934561ba82d3040a059468a43358aba15dc505421981de086417c41eb840a0dd417291731bf61d24a1881eb02da16a4794940f289e007c011833501ed3ca62d4816d06ea1b3c36182e10b3e3ca41a484a1004203dca3541eb83d608148b98dfb0e9250c4a42918305fe19f4a36855515b1460e33a81eb840a45cc6fd948523961d24a1881eb1a2e0bfca46433586921cda0f5c74928620dd40f581570c5a0cd4a1d93c728da51c433b8f3709fa1b9c16391831575523e02681969bf737ec7729172a91b15546924dfba2e60dd438a8dfb291716a448853cd9ee245e26fdd1730c5a1c541ba9173122216d49e69485040a46e4a1d93c728da51c433a86770b7613f416386e715162aec6fd8ebca79b52148b9820506ea1c5448885b5237250ec9e3946d284251c427e85bb058e1b9c75e888d237a21bc9e693baa9131b8c6735487882a18c28c6c6c10b3d07ae8c681eaa90b507c8b9948386ea1c54a40c5b51221345668a9158a8ff12842cf53878c1e4e1a988c1eb26220b7c1708f70a2e745cca3993aaa8fb10fc242547b845e1952a3cc337238951ce8b994730ad6507aa3bc60f0c614e1e21f9386a8eb1bfc21f8654a4cf0d149335473840a51b2a38d4710cfa19d45375471977251be33b8a62a8db51b433e8675159551b668b867715614d669d99358a8d702240cb4d159a2a09bca1ac01f004e10829e3d3c70cea19dc55a4f3789fa3cdaa0fd435283d51a61088632a8cf101c3185461a8c250e2a32c56b0ade15cc4f754638aea358aa30c56d0ae233eaa2fcd690aea337aa2ecd690af22862a2ccbe90ad22eb2572cae51b5d515e16386e1060945ce1ba934502ca516431791730d9e1b0c20d840728ad516e0ce913ea8b31b34309940ea8ab515464354578daa1c54a2186d0a6c34d846bb52c9a5922cbc5b1856916914b26a2b92c90aea2c92a2bcb290ade2d0aa2ac57518cd511e5e0856f174d50e651c89f70ad2285a9a2c37502ca4c42970d44725c24d14a1c5447a8ae5154a2354579a96359c2b18cd4a8ab15642b78ce2a88f33ec2ab8d8ca873354c2ae8cdca7a31b7437086df17e9293e3098611288d081638a83750b6624449e8841d08120dd452782d301e60be41029446a30315e42ba8994949f46049e88411082e515c8cd94552872293c2ba8577134950e6a1c8b3ea8af46049e88411082e515ca2a41eba81e07ac8ac4a4f8cfa293aa2bd4570aea15745a95457965e2d762af8b2696ab2d544ca8561164d2d562bb855d13352d2e5a58b5d0b722d525a5c5bd0b762d2aa2acb390cea2d82a28d451133a159c5a65453878a090c1e354518af2157c4cd544f86ea503c0cb801f01115136a218366a897263c2b08adaa89315e42af857513d9511e1ba9443005205a4a075445a88a159c2bd8ce2a88b27bc2b18a1ca15b42b488185ed215d42b62f485e72159510e16f82e10051123e511848f13f9510625384caa87f035c8f981b8a87b0f64250543ba87619d433b8ac0a8772c0433e8d46a30346042d983750e2a4f4420b8411287624449d5543ba77219d4a1cc55f0af215d4661919b13d14ee62bc85752836466c4fa53aba7724eaaa12c5b3284950de37f82310c1e19429e8c5b31d614f1e571867d1a5546468c88730a62345e49e88632a54303349885181a3024f1c95094358cee19d455b5433888619529e3c2e5278d4a861728aed25424f1e20b93c70b660dd436a8715082e132c04291790c661b2c35f917302d237628c0c3752866069c0d69180a8670b9405754318daa3f22a17d34d071a4642a16c4111f2950ae14293baa54319f469a40af815e4a84251542997da509e33c8bb8a6ef349433c8d92815f02bc9509376a84b03a429554238cf236daa10cc810cfa2a62a0fcd350cfa2bb2a0ec41722f1506e2af857519d1) (ReplayFast.packedGroup 6 0xb0c36a92030c5e1b1436686bf0c26303411a804700a20944349834d2a7a560627b8e52aaff1c7cab395c70e3e5604108862b046e10841eb957f0d26572637f8654ab8f1c7cab395c7055a572421086110c5e57360f795cba59232aca2f888716f957261089581a4061a4c38f9580ab8f1c7cae2c2c32acd570e36a95c1ab3e07aaadfc11302a52df65be9454ab7b184c101862eab77030c0cb55b98d9a1afc96955b78332065405f8eeea8c313dca304da380a203da6c1d4131b06368aab8c6930d3932feab88cbeab6b072c70581950e260694ad055b38c2618baad8c0292b5f05a4a264f298e023ca2ad6c275052956ae07481cb2b37566c2fd535787124d5c97455a98af2344a0bbc5d1289605dc2fd5511aa22569e2ac856f18d1512e2e88590a21f512c57750d7a1ae3fa48878fdcab4b47cc06b55a38cea2a2aad0c4a300fd567e38a83751c1556760748eacab37069c0c7559984f20ed2acbc67d0cee309a53cca850cea29e2acac2791159564e33e867719014cf637e933cab231c840cc558f835a0d9aac6c38906ad54ae0b5952aab17014c8bc488b8072222aac4c18f2b0f068c0a65585832a0664a2380bf034a014403f958387b200a2609cc13182e15bc6174c138ad6304aac0c5b52aff13dc34e557d8166040aabdc9cb2af315ac4e355778cde0992ab4c4450a9d511e01381a501ff03fc03f4b7da88e15d4ab447df8fbe0ba23fec11d06450d4605a8b7d0ffa0d42abac163032606740655561aac22c0aab9c6e71cf555c6631838517f555be2a592e0aadb0e241db556b893a1312a3fc5a90a2a05aca3f4839a77620e473d556997462e9c2b58bacaacf13dc352556584ba54baa24cd0b0cea33325cec6ff2aa21b425c3cb8717392dd61c48b74a88b5124a224c138aea304aab1cc8d071230d2ab0cdd504ba318aaafc7012679557631786cd0c22184c17c955b81be00a2aaccaa50ad62a82aabc2d505ae00a2aa8c2db2aa14b6602692d88ad32ab45778569159955560d58152aa631434a985553aa3a293aaa8c2dd0051518634986a0a8731d2c70591d3a3a61a7aa18d43113d615e466a54318ae615ac4f7416782ce167a607c13510e92e7660783911739360e2de8d82a6934d24a184a4fa8c250e45278d66a5a74b4c18f554f833e06940c9554d87121ccc9808358aa4b54942f14f8f9f1e0be416a8028aa4b059c0de8192aa0f541ca92554b82c603640de818eaa931c0428882dd0da154fe2d98f869c1716bc705553d837a0662a2fd53f2a7a517a925c1ad0bc606ac925554782220532aa2c1bd035d471638091c49ec3021c7b05543822a0c72aa0c0e705f55166367831e96f70e241c68b7aa8ab51645e44b798ad62de2655d45518e232342b48caaa8ab51542b7856b18d554fe6878d7b0ad2370aa9ec56f0ad633f2a9dc38906a9274e1c289d2a863352c2e18d56a5bb50c451485c314390cd696e8334aa7328c42dc8a26971f30041c88b8e970f0e341c48b86aa6f06b40d5831c8e6b0e241aa93010e6954d63ec888e925f16bc49740c18182030c36855338b6a132aa98c5a90b3154be9748389232d54b616482c716fd3d667ac92de8d531aa42c4552b8a2a166a989d31323b954a6518857119e5542ea94950b0ae2155c51355299aaa28642b28cdeaa2b54a4a8a85710aae2762a94cc8518ce15944eb5525aa4a3232a83d5070ab2541c2b989d8aa4f15642b3867513f554564ea855b18d1542e676855b13f15426a8a85590ae6288aa83cc850ace275aa82d50b2a114556a8395050ae2156c6754de39bc64552a92cc990ab62792a91c1eb2a4316bca8fc74b09e653f2a8ed51d0ade15cc4be551d954215ec4c0551baa3615bc2b989f4aa37336c2bd8a14aa3315bc2bd8a0aaa2f545c2ac85731305545e5618567130154566a885671429544ea89856f0ab233a2a89ccdb0ac63542a88cc670ac632126a4cd490ade15646704d499a92158c669550f838217e2a80cdff2a01542ea858a230aae27d2a86c6fd0ca1542e2b8855b19d154266a88a150aca336aa83cd53142e159466e550593ee155c5124adb959a2b6c2ad898eaa07153c0d58548aa0316bc20584ef0fd6142425384c4a9ff05b42cf43538b5e0dd41a954fd83821802a7dc3d7088d53e61298eff049953de123814c86a71c541a954f5867a3902a79c5b71d7953c627a94b2988f07ac3a583750b5e1c5462354efa97a0bcaa76c38d0769537e1f994dea9d7223c9a654e98ba2397aa73d16b0e61212e1c6884b269953963788ed2a9c70dd41d5816506cd537e1f88ccca9b707ac1ba85af0e2a24baa41c5b30a492b1e519898d8ace361a0f5c98d03d64efc4c6948303d62b1c6e5856b0abe15e46b68d93233628faa6ac55f29b52b1ea6f94d5131a07ac563919b0cee15e44c44ac7a9aa26340f586770ad62b1aa70c5791421537ea6a898d03d619dca6ec55f15a9536e2bc8a1ea9b34edca6bc55f1a9953560f5898d29064f12a69c67915692cde33c8b36a9a319e456054cf8dfa1b4493ac61524e908962058224a8f7185ca3d53a58ab2363a4c6c98d274952a60b6836695b3159c51d498da952157c2bc856b0ce619ec56c898d23362b2aa66c37529970724a5a54c98f1e1eea2c5c9a323362d1a1f3c4fd10f221dc41e912107ce162aa63c6d70b6647daa62c33125d5)))) (q (q (ReplayFast.packedGroup 6 0x49de2d29276abf31d0cafbc37b2beb1b5c8ca55f38dca3d0458455f1a3320962af7d16b2ad957b60b695eb86ea0d9a409c4df03a6204aaf4c7ef2bcf0b241ab55e58b62148aaf1c74d05821a92af0c0050205577e2dd83e6abbb1b3435f8322abb70b243ae55d985960e1418255d78e9a0b0434f55d5a47a18c28a9c4d122a54b0e0d892c2aba3048cabe5533810e54caaa0c37f2a8153d61bb94f4aa5716a4a7f42258b62089210cc37f0431478638891e0a8971d1442c52bf8e8e4afa91dc5a328953f062d4952a9ecf16ac7b3475f8e263f043af916d00fd2136093884ca3b701648ed520d80ae48ea902c0a52419445602b9204902718fc4099114ab97119c01980608bff04a48a9845b22ba30fc00b80050bfd3c560398f14ab3713cc2505471808a46c28a4c5ab0c0120ee3a0883b0382566a41dd5cb229220ec2eb84a91f5a1a6433c947117da1b54a1cc3812871452627a914917a615945d554ab808601ba4a5c37d129545268a494aaab6b06b42fd5149a2920d2c4dd5149a29252ae5fb95b509ea2eac0e085630ade2f4c5e385ab1e751ceea55873aab9b45e49d48f70ab9713cc5dc51498e824522ae3c37d0e5156e60288420ab6b07043a0959b8b5e1802712ce250e0956063a087110e514f1e9e3956c9ebb183c7ae556980da04540a8535ba6b6336c2ba8d64aa3f16ec8d5550b809a01440c7410b821654161bf820f0c5e1b3410c955c8217076c0858e178702021c10593708217076c2da951f0215058e3a594fc8217076c20d85b52752042c20b95048217076c0858f9508364b849d491790c2200a4222811923fd042e08581db2a16106c9d4840702c6183c31586bf0d9600a49708e17023655a270bc2351c2d557e9648cab28be513c5be555382360c8a0b1c62f03de042c0ed81eb2a16058a91fc32104720c9a731d5512abd058e9648cab28be293caa9951b2aca304a085c1db0b6a042c20b923e8217076c20d93a902c645e436586cd0c2256040b191790c221b3436593a903b6106c01480d9021603648bc86110b6a510431980c502ea398aac0c02901b205ac085c10b0195058eac0862b03b6101c72b80d90d9a1b2c970810f02c6032aac2c10d0645560697081db08364ea4203862f005256040de810f01b2053aac0c247037a549e08780d90299106e20d9468aa1716d436a837b0e9a0b0c89587290d4a45e426084b72a15076e9d486d503b60e0410582bf0c6618bc14b86c50d9a1afc308804d2a7e3032a8ac6ff046250caa30c611081245e29e8c37b039a39027c3c6330c5e184421041dba8c2076a75fc40929ee37669d4953e83b7076c9e88ebe83b74ea436a81db0b664f44ab3871729ee447c7c3863322f214a436686bf01c23762a7bc41d28d14f469e89461a40607fc7ca8f879f0e076a9e8d5c304e24f44a30861303fe08b416d81eca8c34f44a7b81db083a10249ba9460aa174894ac25461a7a253dca30874b1e4a5732a7bc63322f208dc12195b8a8c34f44ae1827103b6102420e94f72a160384aa894610051542e20e85b328d5518630981ff045a07b27c3c5b3083a10247c353d1a7a207fc10881db0b665184a82d1790d9618449ba8528a9ef1a4cac0546b81124c1ca35546183b610249e881ff042254fa9e8c2c303b618cc317841d0d96184c11a88831c2f0d340378250910716cc70b41db83b63e544418ebf27a1282e505857b19a129e6acb8a78a7a3076c7ca888328c13afe3a591d09cc753dc0a74bd1869a53e2441c1db22f21afc3668633046e090c969888305860ab40ed91790c221b1431981ef1f2a51a436a95cb0b5e1d2c7058e63019a03dc05e81830bf611142db91ff2a0a4554a8a950b27a2467cae895270d022f42731c1db22f21b1436a8e6328d23e5431981ef0c220ab416195cb1c161d2c44180890d7e566c75f950522aa19dca8e4ebf9d7e11142fa85489d7f1a4c7294dfba43e1dc2441c1db0c66090c11b91790d7e1b3444181110645220e0ed86330486091416182ad03de571cae541db9d7e1d2c6fd869f03b6220c34951758ae615bc4f641db9d7e1d2c6fd86a525b21a7cae1939322ea398c36a95b51b461a0cae783af069a01fc129825503b618ac17186932ba7192436855cf86f6073448255b59d7e1d2c6fd86a525b21a7c33f95c30b5e45d473186d52b6a072c38d85fb0b6e573c06680510842009c30882e30c5e1b440f786db28765746397888d237a0bbc9ac55cf83961d2cacd557f8b6e17ea6fdcebf22ea55fc7928dfb1b461d2cae64dfb866e573c21086111bf6571aae7c1cb008e0144088814aaaff3c9475f874b22ea55fc12282432b8e368cae6c1c12b3716bcacd55c78e9616bc0e581532b1306ac2fd49a9871226a2abfcf2505863afc36a92030c5e1b1436686bf0c26303411a804700a209441a681cb2b1155be38081150a9d3afe75f88832afe3c94ab74883a406183c11895c90422220aab7ce632ade084421083d725c21c0408e854eaadf1b5431786c50d9a1afc60680510d2613dc729953da60e065a75fd1751cc6570c36a953d2b8e0ebcae681ef042218ac0ff84211d7e0b8c1eb807f0da21b6c9648cab28be2df4a2788390b6e03e4ab755cd8daa480c31786c50d9a1afc3098c0d008e08d412755c78e9a559aa9ec2ad05865734a9e459f834e167aa9ed57f1e4a) (q (ReplayFast.packedGroup 6 0x5a4c2fd8edd0a8e574474856858e461c947eb953ca8ab1b5436b856f2d2d3ea636a86d30dae5a1422e846f08ea11a47d49455149e13cc20f8e011fae5a4c066872512095156b4094549f531b5436b8fa91c1a3ed4b4cc04710a1515606686b30da61b5c35c968300d25a64b4d969f2d3a15340a78e91066e0904a2a8f23060206b47c8569f82923ddab4ec1411eed5a6e36a86d710a15a6635986b90a9e05047bd5681819a1c8c38e9680ad0b033436986d70db2337459780d113ee59feb4281bd2cfd5a5e2bd866114215a5636986d9134a15c4597567d96a659f4b4986b30d72540c06687230d761c9436b86d92d2a151c0d380cb22615a56b4986b30d721c8c39286d70db215340d1811922615a4e35986b9034206742a654e18daa538474585730ad65a3432d8a32a9c31b5436b8e8b2d22196ca708d60ad23358c2bc8a12ad1f26940fa8a40ad1b15ac2b98a34ad171acc35c843f2a055a2633c8d32aad30cdcab45687871a3d02b41c6b30d72044cb41854cacfb2d4cb3e96858d661ae4089854cacfb59f403680cd0a8e5a0e0d0814cacfb1ae4359950296a7033436986d70db259f45a98d5301a22894b41806d037a561ab41c6d30e461c7436b92e12d03072c2fd967f834e5952b3ec7230daa1c7436986d72cfa15bc2b9967f13da4b8467281cb0c0213cc33c8cc2acff59f42b9856b2cfe06f47458a1cacff15ac06687231d0252840369587ab0e5952b3ec6d50e3a1b5c6a6866119a259f435282bf27b159f636b86d51a9a13c433c8d109d171c8c38e84f51d163a02b3dc573143d54e696e9539147559e637f8326867b0cf49755677868e37ca9cfc385223a0ed412b939ea32b1b5c1c091948b2b0f942ca84a6aceb09ac1b5487d803e21f2b39c215240559c639e8752acdf03344674e639cc600a2b36c6f90bc21ad2b35c24d049e01b41a6558f834e563a7f1c05500ae016c7f156698a0a55baa1fc0b3287d4de62d99378accf0104044566580960222b31c0ff07b201fab30c8ef0b56597e0288522acbb0e441658354acb714047aa56598faa0ad2b2bc4b9009202225f0c32b17c130e62798c38acab1c943918192aca70ecca835651854e08a2a2cc6c128b1593e37e947b2c4600a2b26ccb918160e445cc564b8a725742b24c5b10a553dbe8b58f6ea22304d488856478172040ab22c1b11d01590e05c815cac830dec0ca563f8b5617eab1ec27b05320acab1dc477260558e60168060ac6f0b2c1ab56358ec61fea88cc07500e640e2727c027004a0b8c42441019c9e04023c2c78b0f0922160568884903b06740c947a9808603da3aacdb51ad615ac6e3466387be112a219c63922321f243d4866280332074219801300321d52590c457164158ce02b8059061158c61bc82bd051d092e7eb824aac571a0c3524503a4821d64281957cac4b0de41a292eaac4304ec9a0c0bd023d2aee08a81529573029c4278062956f16cc2954ab3839a0d32528c1c906f652d21eec3dd1566294455f85591562157c55b85ab0ace25fc2b18ea7153d0f765288abf07ba1afc37e8abb0cb6197c55c8a9f22f257343178411156215ac2b98ab712fe39a4036810f048607140a94a8bac4655448e243dd95160f745288abf153e198455c865f15761cec0ed4a8b94a22afc5458abb0cb62ae4b10962b156e4d0474c856b15614d06b1096250876294455f8a8b1576196c55c93a92c622ac4a7b9340ac63294455f8a8b1576196c55c96212c5615ac55b562b80da4ea4b0f8f710a22043cb13c5d90a9958865288abf15162aec32d8ab912fe58845288abf0a0a104448e8579156d58965288abf15162aec32d8ab927520f74b12897f2c4e2ac4282841129ee153c29380bd1fb1589e5288573157d589603684831ee21444b134a8b951634eaa4dc1ab0a9d2b06029821a9517294455f8f95082258ac5584a51a9362acc76b8ab7105a0f74528834b06720d1c4bf8a6315160b1c7728ac1071a503c06680d124922ac2a4dc82d29362ac41a5855b12fd526e41683dd14a2589455b8747230e3b9436086db0dea2b048868a63019a0b1c1a5834712fe2a2c07e949b1cf5589641683dd14a23b9456091b914c60b1c1a5834712fe2a2c07e838d2be50f761ee8abf0e8a0f7455f834322952fce1a1820f2c4a0bcc3908bf30c5d5896366862e87bb589455d865b0cbe2ae454f820f228218bc20886cd156215cc4bf834107b958beaab802901b60bd29b6c4f526d958b61b882f8ac5715ac2ac8573156e2acc4bf84f52c5301b4a3e5627821e153ab12cf5d1a75588e30a84410ca958862b98ab0ac3f13d4243561d81da149a1eec20f2752450431782f707ba014406d8028ac3703cc762472f8dbe1a043974f2b9e561ccaa45c7132915586636786c30a99585e0798eacac2b545c4c3856b13012bbe5668aef0ada263aa8bc5790ae62b1256dd51715b5211e2e4815d243e211ab09c5b109995846161874d24064742b07c37905821d341e3560da89a031401448398dce20e2b05c5872105582631f863921e13d063738f4123554e669cb93988037207c00d4f0380aa3c0a6fdc02f016a02940ae8dfb00c100fe255803eac0f14dcabe560589ba44dab01c4d10a7244dab00c4d707a610c2affc47719792e7e23584af173d57f62f48e469dbf00bc76f55fb8a3a0fdaaf4d5e91005) (ReplayFast.packedGroup 6 0x4d5439f864b1dd6079c00f92690352067c2e6806d02a608f442c862f0522022478c828e85230a4469d4875994a15ac64445cd88764d5439f864b0b9a08fc89c86a48b9b3bac011801f01ee0c349aa83a7069a10ec0d281ad1e261cac325852d0352067c4df90d70d320afc0c780890952416443a8fe9214e42a405485e70b9921d643a90f5212a41c492c90f690eb02b42f688750b9a3fea82cd0611fba21d482c430d8c960c3433190a586a21a4a851d31b19654236644838918612fd6b268c5d070a2fd283ecbf1196a0e1462c4c09a0fa2e5c1c88c08a0fb0e341c48b80970759341c683891705274e4d489d313cd26fe9348254935326a44df50679fd204b48334cbfa22242925c3cb87197d2e3e5c38b79971e0e245bf838d16f12e3e5c7856b20df2e541c88c0696072c0c578856b159d417e2ee8a7693570dcc4d54ff39bea0ecc6fe4abf8cf22afa577d61515dd3f9e08e8f9894ef16a499243518e7e59b2186c64b0d261cfcb57864b0896009c11a84490d261bec35a81ab03420c34036833702a50c36b57864b0d26112c01382350df61ad40d081a703561cac8dc82fd07c20084012844910c629dc1868fe710b2022478c8e8b051e08e41a84fe78d320afc0448fd98b6a13121a8c6a510b211ec0448fd9232a435c0e3907d06a243847fa909120de439c05396b286a30d44b29905e86a33f9c1a890d925063fca7f3d08d25063f9a83ed05920fa428c1a890a4861b5abc32586930896009c11a86fb0d6a06840d381ab10c60f840108025061a48fc1688fd9031d0c36b57864b0d26112c01382350df61ad40d081a706195ace0198844a0cb5acc83284af20595ace25984ab20550c36325844b004e08d4224886314ee0c3434c823f090d0c361f08021004a1a9423d8255061a0cac1f18fd92ca95abe32596af2d631cfc34956af8c9659b434956ad815620da766c3cf1d995aae29c8106ad5313442f6845709d95a9e02984269f7f0aa47104f35815211c4276839700c13c9e79386390c763efa793cf350c6e3c9a97cd2f909d15a6e026969a90a7214c22c84731c095a96ac780aead430f64212569f9b024454b4bc017086126ae1b581a506c907160e285fa935326a44d54c9b898613da5bfc389071a2dfa620c62719ad2dd61c68b7497af31045eb838519355a5633e8aaea9131b94a44568ba97a0bdaae7c47722f13a9e2d78ea6ab0316bcac0556388223012a8bc5ab1d253dbe7b78ebca9cf0afc34f53c78d861b34327534385924f1a97bc24f240608d2947c6c3251d4b1e80d8627204d37ce1bc8df2a5231c849c55263a6864b7a91ec027004a0b8a3d1c231057e093412783371fae0a443d18274a34f081caa051758b62105c91e88309f3f101424e84ca9e631c543898c489d170df4103828e9cf70e24a73956c90a738544298fcc95671c74352485388b63eea314c853234e1ab431441d983a6076417442e78dc24a449dd42b7a42220d2069c2b701a63e7c55980d11e6215ac8ba856b0ade034428d851d0daa1b5c1738e8b2d1650c473d96969d1715bcb468e8b13e50b9e36a82e714661b5474589f0a2eb287474591749d773aecb004f318da61b5497b8a409cf713cc20f8fae96c719e45044ab38da61b649638ab32d2a3a2c5b14ab38db21b4c963856f0ae6498c4ca42b79f3e1b4c36b86d9056e26645a485790af65a8215bc0d30da61b5c15b8e7b026215e45598d529cf739ec15b8f9f0daa1c7436986d71422285c2ba89eb10b25a7a73dc2b71f3e034c36a86d7057e39ec508867b130139ee15f85e50daa1b4c36b81330af235bc57781f51c2a09147884ab3ad263bb215bc6d70daa0adc6b08f9f0da6359c507857b28621c7433d95170cf2344c505c2bf10b10ade7cf8e8b14165a9415b86d30dae285c36a8a11062319cca8d42b79f3e034c06686bb0e4a1b4c36b8127026204cc73d8d7b056e3f5c6fc8de51bbe2acc198817506220d9cab18dfc856f1c8c39286d30db2573c0cb82b705fa5a9a73dc133024e034c06686d70af6337c36e92df10ee1f8c79895cf056e39ec6334f318dae1b5466b867b1542021c33c8cc094171b4c36b8a0b1aa50ade7c48e150492091c1208f6d1e22392c15b8f30ad4f0d340d18e8895671b4c36c8df915663792b52c7232d263ceab51c1cd0bf55a865928e8b1685498e745899c85cf181436f870524c621e417388530c515a7e33c89fa9bc3028cb0084ad1bc1572e05495caad0319cc6a84f9fad023e7ab4ec5db24f156d638e869eab0f0cdc7c454b5838a56d27cfc0d32b0e3e7aa2ac6e11c493e7e36b86d325c203343929693296a3bb465586b30d7251540898f6d0a9a0ecc0d68f9eab0f034c090844d00da385401780650ede48c4ac3819d2afa3a72ac3c06d019a561ab41c6d90da61b5c96486d50ad207d4b3fcd6f25fe36e27d4c56f1f5159f667a92ff19ad2d4e339935a81a72d4c06980cd2cfd515608996832d2609240a74fa98aea3582069cb532cfa3ea435986d70d725154a1880d3085617642a440d396a659f47d49455019a1c9436b969701a614744f5813102665a4c4828fd71bc95a5e391871d29f95a160d0860081a72d4cb3e86d50dae13cc20f8fa501a604c4b498edc81a72d4cb3e8fa90dae1b54279841f28aa0334391871d0db226544f580d32d0a3804032876f2462))) (q (q (ReplayFast.packedGroup 6 0xc480e8059033a406405681a9204a0a9c0d5902f089a205204cc019202a06a48128007205a134498d4019800e40b42688031203a14e400c90190212066c0cf8fdb202e409405486868033001c81680ad00321e9c3c796a8803304ac018901d2d56439c1c540078032408400390f51fb5006681880071fb6316c80c8031203a0a6c0558107089a11ec23e9029204e18ec1e78019013213743e4902f103e06ac21a85392029041e0038fdb18b640640558031203a0a6c81880592152406c11581d3020e1a0c03792c70c66008448782730faa1f4495a877304d2026431a9139205109ce80c87fb204a06940c74107806240740038fdb206242a480d81d3055a093462d901901560a6c02c81210282405413987d50ff640940d281ad202e40bc039853724de041c04c84d904d240a48158635117909ce018901d0536490495a822304d20c0431a863b204a40a40d284491dc214b4081422ba062001c7ed822b04e6480c89e845d205109ce023845d20524c0c1eb9292845740c42349026800f40c4018901d0566029480c819d0336067c80a9017204a0c0477a822b04e61e948ae800723da1dd418a86352ca10ace1598031203a1a3c814863b08c200641539025108a439c5c4d1fd254d1a3e77a868e908b067c0d4901902524052347c68f205601dc15987c5806240742e0902f08ea4a9c3b792ad24623c3c81281a9034a405429b8ee102051a3e018901d05661a3c2268477204e00cc3e2903304520a6c34c902084533bd4018901d00b248a403990170346069411447c585523042347c3df006240742e08e1f1c3a22f427191630c6a1a3c813803308da018c3b7921d2436407c8b68f130a1a05c43c8c1e904e91a3e25b9384856702442e0902f09ba1364814902b07be0acc226846d204e12dcacd84f6856702442e0902f09ba40a4159876f1dea4a9a2e0c031203a06ac0d681a1202a170481242298f22409204cc0990062407431d84dd045240bc0d581ad202a0e2e1809024856748740db9231013200c480e82b30c6a486c1348229203e074400a838b202a0c04812819f035a4064952902e8717068c0d59017205e136481583df04ea129c1a78b88856748c40488031203a0e2c81282b3205e06ac0d090150b834a3480c438b833e06a40d281ad20324054770902f187e1364296866320550ace0488099006240742db84d920560f7c331879103463c4a018c7c51dea00c2133c4b709ed00c695480310156029c0b0d01918b63f6a018d023048208e47ed901b108a1ddc3b1838b204a00c480a819d203249f4133901f04ee078a018d02304820e2c812829d1fb621143bb876326aa40bc9568055006208e480d9095036e48c43478e5d206640640cd81611dc20acc92b82792052449480f438ba12a48c401881a9034a439c80a8ee120521a3c081903324b23baa0b0c19d0336067c1159015202e3b84812838b070a040c03981610b8249ba873c1a9034a06b480a8ee124ae40ba84ac76f0f8a211681892a9014e11d49534031a12a00c218ac05f00ca02a42368461205a409c89e90288063406c01892a8845706740cd90150eae405a018c22b1fb600c417e80a700be1dbc918932520460c5480a88451cba439c80b5325833e06a40d29019264a40529aac1ad0342397480c531b9dea3f6c62d90190256405481181a3048209241239017203a408480d807300b20a9c1d980ab050a477a77acef5026a067480c468f8d1e067c80c931b02521f161158fda8d1f08ac7ed868f00e6405c0cd901902523972347cfdb204a0aac3e281292046406411e823903424084818901b205e029c01884e10e5a3f1c781878908c211b4239868f2052409c816863522791f167ed90250556397480c819b0342405c81784e126aa00c480d82370f8a029c8105355834240bc27082ab00ae48a405392a9a552408298dc22b035a40bc27081a5202e3f6c052931b1e294c9619290169cbb3f6c0529025255240843fd87d5212a4ab472e901aa55308f481147c580e61f14954531b9fb6023c155829f204a40840cf81a9034a06b480c90151dc240bc0948237203600c402f876f24624a9629b8c3e9e2b14dc78a5259a54a192c92c9028a54b14b4013844b0a7240a291ac64b08951f1601887c498b70424115c2412045042680e819f204a067415381a10336405481783011dc2316c3d291ed246a4c6a008c0570602004493792a5256a00541154011801e0044084481589a620523e2d0230472406a083c7c522ba041c08183011dc20694812531ba152406a899c3e322654a0e1ef91329db7212476d5259835a4f52910c015044543de81090f58492408a2c9c6930942128c39f80270b2609d4714826ea1cf066c80c50d982220c8286bc07524413efe25b943c982318e46088fbea153091c8114c118006004460850a78b2e129a3c8d0151dea1e4284ac239204541c64af95e6949f293c186d43128ca15ec2ba8a0e8523192c186829120e2112a148d09527960a4284ac30d0c961114838c02720e208d2148c30d0c960a44838c3ad0d25416682c89890cfa280a830c67b29a1416633d8fe98cf225fa148c30d035a06a49aa86f905223a2e282854c85234d5439f864b1dd6079493482911d1608f46214e8b8c96173477581e724d221643178d3a937f15cc2bc8d608b9b0afc7454291861a) (ReplayFast.packedGroup 6 0xd962088e030a4d0bb635f8e5a85671b0417687d10566159c44186210cf628ca159c7d10d820bb415985671106261a159c7d10d821b0c37e838b089e0bb415983750b66159c37b88830a4610042098a292a7e09ac8ac836502ae52623e8c6fd0d820bb42d987d087170bb42d986fd0d820e2c3e8c6f70a461fac20887839a3e19e46c346f791065112272c37f1c350e2e17686c109ca393462784e505da1bdc378838b0f051e9636088828f0719cc62644e585da139415986fd0dee1b042b3878311061e923e4c79701ad1e961c885b32a7246ac44691bd0a4a0334079825913391e0e27282b307220bb42d986fd0d821e0c8d5888d237a220c29296171c7a51423c1c4e505660e4417685b30dfa1b0429b88830a4a585ca2880cd1e6518862d985631106148c20889ee85db0bb437e86210d1f4edc6b046218c421bf437892e10ab24d4c689822b0cfa2b12227c375089d188637e82ed1b0e362c11585c58cee2b4a176c4e505661bf436d86c30d8218d417687e51006223431089391a9652841028b4d058e171461d8391060a1cc48d582a909c21a3c5288c928d1f4c14ab680ab22a2435ca9745c5840a2d341638939126e0dd42278d7d2996324c1c68ebd22ee4d341db83b50b8a0aa433d928a8c431b6c36185590ace283c1028b43058e147c1c8838d185e5334643451f860e14dc8d542ed89ca0acc37e86f70cf61a3c2ac84e50566147c1c882cb0dee1bf433d868f0fde1bc436d86c115a60bb46be85a90f06048496d81570b3618842db8f408c4302e443242eda94213f441e82ec8a3f1bdc37e82b309ca19ec347883d0de21b6c3e487a50ab22b4c6be84fd05db4b8417687d10cf2347a176c82f237a0334073851f169a0b1c437862105d91f4604385b50702065c0ab858f09e212247b047a58dfa1b0c36085590f491f2637b86fd0566139433d87830d1d1f163398c4e8f4b2b4c61d8381089d1e0e37e94a08d1f352c56283810d1e355c9a487830ace283a3c1c78307060e34b128c868f07140436191ab111e08145a194b70c0e3592347cd4b0fde46f436186c10b52113c61783910ace283c3478b4304b2579c06681572a4a166a347c6c304091a1e12e965c89cb1bfc27286f70de2042c37f86fd179a1b042ac8bc10b66381a326c679176917065e6855917811396a528be2898f4d4c08542b38d821bdc37e82b31b1d113eac78e708717104408543178cf236ea18ac67b15e10ace2ac85671ad2220c51d42a58052447c150c4050a4d0a1e2d980850832132a139c3750e2a57d2115c20b240508a64d489d3071a0e444e0422386f60f1a0f2c71f2b21078e25c8089004212820ddc2d32c59004e2af856b1909001e268812b08ae14e400380132d3d001e09584570a72001a0b0c1e5062e08d2089cb89020504261808222820f129c25085a70b35040613a914304dd024e323864d0da100fe32295d28063450c0f1836c8033179c2698f348023029409a8060801f0a94abb4007a22a10c2001c031203a001c8168107000600fc7ed8c5b2032004481781ab035a069c80a9025202e3b84153830100e6006490684e5001d0066008902f0356405401f8fdb18b604ac80c4011807e3f6c001844d000e40b4008812100de011c813846520610046003902d007e3f6c62d90190bd6134c0838031203a016400890150352068c8129017054e01cc3c68765012606ea008c007205a134c001844d020e00648148031203a04040d29025054e0c040088635089222f4296902b00ee3b22080c03f1fb600c480e8101053643da080d017000e40b426981071e2900fe001800708e240b2001c007205a041c00184d3205e00fc2e08fda807f00c480e8007205a000c269902f035a40940d590150602068480c81a71dc2041c2f6812b001f024c0804003800e40b408381092032000c81281a9034a06b480a8ee1205e04ac29b81030f4e1e3c3ff4003800e40b4083803f00063f6c0078109203200c480e8059054e1e343b28011202a06ac81785eb01264c6c0dd4093876643da008c031203a001c8168107001e0a9c5cd400f800e40b40838031203a01cc0499017034606940d39015204a40bc29b80108007042480c8007205a041c018901d022601cc001800f202e068c0d29015204a04a49428dac8227042480c8007205a041c01f8031203a1704710902f054e409442292a70ef21e3c95d4109800e40b4083803f00624074084819b033e3f6c80b902500e60a9c7104107815202b40b0403f8c6a00648148007205a00c480e82291fb6316c80c811308f240c481386390bda40cc08380192052001c8168031203a016401f86630a5a08ac3c687730f06209c27384a922de16142ee85c9205d08ae00c902907be00c480e82a7204a06940d68f12807f001c8168031203a0164815906507a2139c4158827101e1dcc01f82a10536406c80f902103ba0a1c1374113803240a4003902d006240742228449117a00841eb83e10a5a40ac263806f00ee3be40908113202a476c81281a5035a405c2d0902f0b0e3312114c229006240741538221204a21145c4932484533bd481887c5000608a2083c07700e640ac80b8663034a429200cc107003102662278a9c8033001c8168019202a067480c81ab205e17ac2fc809908ae14cc4f7811319c5041e003902d003240540d1901700e6)) (q (ReplayFast.packedGroup 6 0x3b12a5ec6cf0a12142ca5e84e4a99751145128ceb0aee3632a53c6c30d9a1942a52c08728812afe55f8d3d0cfa2bda55fc67b157d5286a5394aea93319ec33c83dc90633b9c3658830a8af055ca2b5027a04e0edaa46c25706b1521e1c287ed263551ce2828523227659a2a32c505119e59a407583d70a45516e5ba8c1ca5eb0e2497a5033815640caa2bd5e9076d328e1c282cb1e660bac3ed91bd0fc64a7440194572c6e0edc1da829b017204ac0558ca302054d469a8919303621f6c2fd912129e550d637c85d70d6a067c79d54318bb23f9a97ac3b725ea4b7a9e0d3c122f1506662b867318bd4fc622291fea7ab19cc0ed53c19c66085c319537183f6082401453558a0a247299ac1b12afd4c968d7930124014c6e1c296369847307c2b58c22a61b15ccad452d7946619cc51b4f2d86723cb2963c6731a8d3ede1c282cb1f6e3af2961c5d126d54abe120832685470a9c15190bca5531b0c2a752a5abe246ba949c1ef2619208614c8820a0fb44f48ff4c09981241f2900c3892bcd1e4636186bb0f210d56b1b83552c8e480490d528d8d861e4636486cf0f214a2e1c88b08a5130e448d5528599ea49f63398cf8a4cb360c6d940eb81ba03ac0144f1580663c52084c2a70211001e0568006a4b304acb554f9f8b4a3e7a64dc0a12c792da61bc967682ef16bc0bb48dd8e9e2da219dc33b11b9026626880988c2b1bf430a45f18be2326a8d3c341234d491604e9638a44b1bf4b115119824e581a3afc5332c0910b6038911887371414b3043998d8a1af432787170d3a11ec32887110e264f04251807f035213d421f85e3093648941cd842b0cb21d7c8ea842d0cde4b0c1cc523786fe5572426c0b3109948a61ba95b0a44f16bcad541778e4205da8aac5a72ad5283e50791549ecb16b47b24cef8e8a4f02670cce119e616f46775221a46e55f2906c47709ed482e7e79245248d46c602791b0a3e7027c0dc431b86360f8a8f6c1472955478e92092b5244236b2883c04f00523bbc10d840926f121c609588709d9b114c766500f8d824a22804d00908be115c228900aa01340242358463201d402688384712011445607880e124e92dbe2d684ef16c3103426247a587ae489a2c5d11506c9076e3d28b6f03b62d842af856b0af2162a5a8c38521e92d1e3f586c12369268e3ec83048f4b1e949e58b508f4b076c5b08561134615545a387a523691d0e19883c58e860f127e5c6911f95476e0df83a72c1d466607e9198a38b1c448f151a1890e218c242519987220b2caf95151870224428a1c0eb2273104c2935127881a392288ac41101ba03ac888ce3322f143de11981eca1eb0b2c7a950e78dca0e24982916b0e65435e066948ca1531bf43f0c43f0fc1419e206930896d316bcb514b3d8b5a38a2596c34b0e1d076e59e81db1dca2dba0edc1db167a2da4596874b20ce17ec854856316a142a60cf8bdc967b42a459e8b6ea15342a488989a2a1532cf45b78b69165a159476b8b50967b42a459e8b690e06042c9f850a983b64daa833cb69165a16ac2b78b4696d313d40ed950e925b1b5c49645fd8e9616b42fe41db96d2419c27a84f3167a176c0ed93f08b17162c5a850678b5e1d2cb424b71882e3e525b4cb691dca2dc25b4c74b0e56419c5b490a59d7220b485282430d3d42963168692a12b1d2c27a9570a0cf1d2c33c8b3d0b5a13ccb4250658ce6506282bc20b24061a4a720c18d0c41352e1bc92eb1a2b067c7204a0f941e158ca8c4a0f941e159c2b98cd0941f27ac2ac89ec866b0cd468a8cd5141e15946a5503380ea482a818c5f728b617ea6f5c7131bd540be3799472a05b19cc555502b8b6e49da1e2c3c50d6940a628288cf0a46014421183d72a05409e8d083049cff0e7c16c8e7e9d0f039c743478580720fdc3c2807c9f6f3d044468893237a1fbc3e582592ada3edcac6476780b61d9a812c3891611408e6878cfd0abe33b22ffc4d10bfd40860988884a03f04c44354dfb825e37ea80ec6cd05ba0b6c9e6501b8e8a539a80cc3a706a1405e20686329dfb3e647c9811b1df90f163a181a1078940560288e2308493f7e1f184429caf008c01394351cae10927eec0ef01be49d27d8c74f1f611f5e2bf88350fae48443db8431012206e215bc4dd0bd214cc21882b70afd3f6e1c2839118e53c562358f0fabfa4abc0084ef9826222148f9886a9dbf02d476f4ef189b23bc277ac1950092064a770c22d23891f0e06187c29d930d042d580ed0a4a1b3c284850b2d15373633c86751b9939768dc8bea97232dec5c84e5b8cfa19e45704e3d9b06370a3b3cecd09be1d9a710c3412a81387e3a59126925b1d2c4964d2b8cf219cc69549a981de26a270ec20926e1386e28285092a29381eae693a91c663dc4a344d57a77646649a64cc586fa555c17c4c858832497262dc60f290d30fe1c08192982310fc99a4b9b8ce636c25c4c32b1885185630a84410c9d2a7621f9156942f08c496949d386fa081c5f049c187b2129a4d4c2130375243e932890f0ae615e46a54937ad1a5a42487d2651b1a49942b68d5290cb219451c8a170aaa2892481c90320ae04cc7ef4903825a049c7ee486590ca528450748658ad64b5a422c9fb140215ac504482780e20a6413d92528fff444483347d18a0a3b9a37bc37d05ae037c48146218db2571a1c5c40b2c91) (ReplayFast.packedGroup 6 0xc4258ac74d0586088a4e1c31111ba187616181ad17450d560e5890524e2387cb324311ac9a2dd498383111662270c1aa861d18d6157c634919b0af2275230ec2cb0dc2593458a8c1d01d2466c4418ead09f231945ae8c730c3a2222639cce10b76170c6714c65a97a220a60ec5b30ba6233c06680f3183a27bc4ca92a50bd24d0a60ec57916523ccc0959342962b33d42bc855f0edb502c4f84355a60e270c165964d16ea0c4459885b30dc20ebc3a58f1906aa27542b38c690a0a379c4779355162a03343b6903086ab1d2c16585b3183a31941a68f75232a0d5428288ef26aa033481885b71e823dbc952812b13290d56b59835512fa27b40fa88390a6e513a1aac2cb0ace0d545514c6581e652f48864c1d8b6627c42b38ce50a0a379c477935516560334a2d49c3ac9a2dd498383111662307460b855f182a466c2bc89c2983b16cc370874b1e32270c2b38c150a0a379c4779355161e033481882c70edb0bac2db876d0fb52cc6b268d0518e62cc467e85792046466c4fc4b31983a0b2c3a58f1913f2159c6768de711de2cc40668f33194604ac0fa87de86234c1cb268b752d7e5894188967d19560b2c93e8cd50af2157c4f58cd119a622247a08f6f01f206c463286252abd31960738c6499a716dc2f485bb290e334c0ab85918b52164293ec56b24f931961a0814e86235894b2683af16ea4c1cb5f874b0b5e4c941888c670ae627540e5860109e63192188d57f0b5e1d2c2f282cb06222c94b608121039617ec2db8f41233e3dbc952944f015607dca1f56c1964a0d344f58f731eea49c4550835583ea20e409587de862316bc3a582cb0dc20c4409081cb0ab217ec2db88890e663d0432d888d111e1fbc3ec83552bb155fe3a5831106fe16bcabf53258b5e1d2c66b8c6d2d822cac2b989f1039617ec2db92a5264a513c8cf80cd02ae0a14abb8aa6ad8316bc3a5837f0ae627c4abfc1cb01ce064c0ab92db0f8e224cabf91c2ad7f5934b1b8d04ad7b0e04b5ac0870b6a0652b1bc6731a194c1e9838ba8a8b740c42db92a4a60f19cc5d54bfd81fa0b2c1c88bfd1ea53f6e07e95f297fb1f947a087ef0b6e58dc0ab92768c3b3cac30e944e842703cc2d98212975f4c1c04396b497471d3c0e68222839f1d3c0e74b8b974615cc4d64b7596ea2e2c5ba8fdb17f92dd6a2d838516ea2eba018c2d90356069c0188326ad770d146a556b9a32a07aa0e2c5db038957a6388873f2329084ea5e852484030df429495e90a161424109820100515ade13a8292ad6b16cca9e56a3834e5a8aafcc7112bf15a8e0d286b4ad3b0694b4e474386f61d0a983c5b30a4a14ac28484232d460134983566d834a59b24d4c1a504450a961ba85b3010e065c0b489a90376080415256b3965e26542b38b26ad5f340c4f8856719c95aae9dd919303de03341dc56a985a613928a3c3850366451c87a56a3927a108ab4fce3905492d765ae8b288773383c1dc88a2ac3b0e04b0e481d83462072913c0f31d89386e3658e1a9e3316cc91380e903962adc30085fb009a13040d38f18ad2306fc111568d83de5732b26d64d29be538e39f94e31f913336666857313d1523e36c948ea9c71aeca7154fd8e8253f2b45d1b9174949e637d83ad24f1532ea658cc6ad0b0ed412b82ad1ef91d0e37d874298cb19e4632567783de4c5ab30d1b91751594e5288a4eaca319dc685564dac9a58ba97fd2ff19e95936a6f963d857e58e645192131ef958beac6962d8cf640b2b12cc190ce6306ab11c73f0e2244a23a1c3a50e8558760438294a9bf537c6638673199556ee3398d0aa9bf19e4a65c6751a011c1e0d6870693ef3374a6f8d028ba727dca6543e58ba61d042fd436184d616d4043836107b60f94265436186ea48a401483612b75585620295e4aab703bcaad5609810e16d4707819b032d4aa636792a8a4f71d3c1bd927aac0f16dc46e55e9abd20be2b02ced30d824432afac6d52b3d483e1ba920eabe3134421855e98d9e14a2ae9c2c70dce0e349a6888d111e212c8de87d90f2a0c1a272c20709c956661c295992239573615f88a29e33064c78c818e91470e0445151fda3fa591aae2c0f306fe149c36782f48bef16ac2fb548f86e2387a8a1c5ab1d0124f6028948e867f03b449e86cf0a4a16c438f833f221a0ddcae691432b8956366808677154d450e8a1962f08025632ae6c2d512792c1e16582c9160d3ac620891870e3e3ac2ae3c7451d7153061d6835096cb5304569855915892d5e1c0828e96972d2c5b28b56ab631c7439185f6ab5736a42dd8db8a07b01c403b903cab5336e46ca85551add566e2d5852a9e53447c2944e639e52398a432c90f10c9564621e93c6a4db016c26f926c87f7147401e83fa8a2b1c4c28a558da23e587228ac6d10a271454289535f8b9e143c9af5577839616bc61f45138a2600a2ab5c3d9214d044e0968112aabb14dcb2351698536029c8b48ab8909f029c4278ddc96cb2d942e18b4ca7e74fcc6dd55418b7616e46764b858dae2e12552c56f0ad62a92a97c047084d5496286854caa3343e4b0490cc97ab54645ea89bd0ab226ca5eac55b0ae62f52a8cc9b1177a159c5e4550f9af615b46e154f383421ad2a73c1a3031d53468af9646a99b00bc052812f00bd27de296944519f615844fb504380ea01c482153c1a78256f47b84ec58656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc4888541b9856157c617409b8e2e026c35253f388f208ec8ab4d699ad2157c6aa40138026324c2ac8c86a7bb507c2b5946ca723407420693530852405c27886bf1c0e3f64243847f048e08ecaa98662a64b00c493cc7030215333eb4a8ccea44f15bca31516b8cea076a8a1c6330c5e10747194dc58daa38cc76d917893e700a47198407880e45e2347c61127e105862ed9278806305843a5868f228600c46e2916b13e6489a987c2bf2871489e38196af0af6197c51e516b8d1e34fc0b049f382c21a3c3a580311a7e37144f9914389ea17dc0d0914293e7196c3308ce70ace27ca6e2c1610d1e1414a184d3f8e963c62347c68f1b8a45aa57ccaf90cfa34fa8b5c161280634ea794d3252cf635326a7ca950cfa31f2510ca211a9e159c5094dc5aa420582664c715291d28862b9855914411a3e3478cc90cbe0584a9094ca999300c43478cff0ade35aa347c6610062196c0b095210cf233220b0c03102c21c4439f8dc522d65934794868ea2d719849874dc582c21cfc38880311b8a4f74794d1952d725304790cd3b0e221cfc8ca85b309e208942058b8510b250441388663099a12040c58245047e14a48a28f289b8b05842ba964c99ef19d4501498d8cee37123b6c6790ce6350218fc67b0ce62bea0b0d24b063e3c8432f86df0d1e1db46dd8ca519ea489c5af8161146626342d98cf7119e3134066838904b21f6c6db91212721058618f876d0d1e3c8432f8cf50dae00c419b806d01d25094441831902c11db618f876d22d615e4521516b863e1db4347919b0abe365a67bc6d70e0233da3b6d16b063e53548b5868f1e42197c18f852d0eda2dcc2bc8a030cea28fa3b6c5790ed945ae3478f210cbe0c7c19b93f32836466c074855f11063ab455b8ce50d821424996841300da45ac116953ea8374fcc19b868f1e42197c18f941b01d2157c7568c3d19ca178c996838900da43a40cf8154a837466c34753f3866e1a3c790865f063e492c636934518fa01b433e8a95057e09540fd82092707447c441468f863e4e0c34793dd863e53649c1cf210cbe0c7c38189bf2cfa4dac952ca330ad6284241bc66b106d3c8618f8f21006236d42bc8a3d0abe466c6c84f21863e00c4381875499ef141438a83752d7216cc4678c0500d20384200953f236207ac79081e925490c7e18f8cf70cb600c49c18a35126e159c6c48b732d114e0e18f8cf72706196c01885790abe28845b9867914094e0e18f865b006224da6b1c6731b310c7e67b833700da4dac32d803106324e0c6c48559063e358a9c1c33700da0c6432d80310abe15ac6a7831f8dae03a4a12888302c305440aa84130d821b3c2858161033e0c7a9b5c06d066e06f455d4cf78062196c3308cf726d615e44f9536b8062198432d8cf70cc2196c018855f19ce15ac8cd8cd8a5af168c39452a582f20a521cfc36f073e5312925d24b06620b0c3a6819f06f60f2a925c33123bb0dec97551818a0a154a82fd3f31b3d3336286905e8733506c67c42238dae1d341bd85b3037e088c34c83990d352c9636b86d10e32149228bc413090e010c2954093887a145c0494a8b9b9a34fa50bd4d71ac11e8e135828e81eb159c2bd8c1481c703d407146478b664a92162cce50ab2335a072c6cb0c8e154a034d65f0a49013e3a593dd076900c60728069142e00c402782c5230250fa162c03100d203940278231244a285c2ee82c5164917762b9856f13290b161cd93552a42108a018c0e500621764072804f00d200c4381938326d6546c9d186750ade3332018c0e504621bfc01894a71516194a018c0e500d2013c18682310dfe19fc34892d7270616dc8ee888d237a177492581ad00620b1417582e9019a07bc8f487a31a754e0e2828fe6a5af4e0c2bc92d6a9631c7c34f5343855a1a7a608c39b08464d52545ca8b0a8e06b41934a8b846254343658fe6863746c4294406981ca08c421f8c11251e1a44034814b8bb217749254069a0461b2c21f8f92809f08c437f8115066e2a2caa1806904a2067c027814a81cb52c40728703046216bc9a18a0f1c364434291911506354d0e2d7874b296a4d0a4f6c9ed0cc2287aa5ed4bd1332159c5a054bd8ab215cc4cd54b181ca51d62d7945b83823a02a1fcb290cc22d7a592cb250cc22d12a05cc95277319cc64b53839b76198467e52d7948619844fc40e581ca4b5c9c18579144619cc50f52d781ca157c2b392d695b32b646c78579144d2b662af8ad8a6cb03a4b4f527da0ca49f2072c70301ca4b8470d8882822315d433093ea81cb52ec118833700da4d0c37f819f02220c8c0a580e52aa14d0e19b823102220c7218dd51507ae57220b0c22d02c200a4200831b09054a9636591150a494a6e0368337254a094476d802907c6120a071c0e3005145ae129929b055a0e0c1da916b23854c962b3855914214c1e6b8857314854a9616e95849d874ba47619304846708ccae44a178dfe0b441958a16a06316cc818528581c23ca293ed4b1152940c68119115119d408e11894749e674d3435194ec9deb13cc4518f612376014cb504de782ae1aaa669c7c326c9334628794ce839f0d140e74ca3a326076a632c1cb166130761888aafab76340a1bbc67b155d0cf61bb833c96631d2c27985ad0c01270eb208ef501110c464e18311250a157c2bc876d0ce64ee2188c9c32ca6) (q (ReplayFast.packedGroup 6 0xa04072909501ca33647438dc12876039466c8e871b8213c42da840d08522d843088e4915b233342534e878b663ad26e0c28101ca42546e04e21841e48da6e0cdc127b92f064da857317810b5e36682d505ae4f326e0ccd90daa570407280310b6a103421486c505ea0ebc8a086d509e2405c20685b508521b1472482f52b823704381834d090e09145bc8aef21b609f48704dd3aa0234ea66cc75506c203923aac0e528ea1d5265bc4fd1ea924de49b865b16e1313627883ff1fb245548b6848098534e147df84828eab0a043aa4bd19b9219cc6e94b8f9aea15ac6de431f863e37223aac70327b615ac3aa865b277d1d5618f875496e326fc9524b6585860954934825285030394140942d06c12c0e37e843f05f71414a8142f58daa473a106cc83070a30a20fec2fb041a07f417a4281850251d40724a9d86ea510ca544a6b8e0629ac54e886494d71bf421f947b14d62c0c28795029607083417a8427048e120a54ec3411d0d29ae1bf89ed05f203bc3e1950293db1b3ca81428185024f723f0c43f0dfa1f8432781ab23fd0bee1bf8c4305f603bcaab42f586fe556caab82f48f8b2944161874d10ca10fc1bd81bf078e197e0d681a90a950f763e28c4c8503039438184f105020f741bf8865296651f437e843f008e0ffca3d95572ab6527c17a43dd89e201b41028e2105aa0b5c106802907fe10f4240428187ba1cec07284f126a607ac018870305022c0c32f96290cf64c1a32fc65f1ad10a0613883af0e062e3c4f686fd087e58a49bf947b069a2bbc10d90db050242da4f6cb6527b6197e33d93b687bb530c0724361822234ea18dc31b14d619cc537431b8cee19ec5f6431189ea1d2c7994263a58a098a027c4f5009d045e37e8a9c822313c420582251bfe045a072c31b0db20394018836102220dfc54f87030b6a570454b8310843348dc31786cd04310d86018837d0b9a081c15f911b052e093c12683411fad0c6e08889ed01ca00c438185b306360e0454b831129be1c0c2d98381057e1b5c8fb8031010e228c7be8e1d03f6446c1b0953f004a4d945e8431b82222a7c18d940913d90c6eb17811193da1b5c072831b261e1c0c2d98381152e044218dc9ed0636039432f94f72752447c1ee8ee713d90c6e32f866101ca0c6a550c10f0d1d27b65b889ed01ca1c0c8e88cb719b2196c5508cd6a3a30e0407287030e9616bc54b964d19ff0afc8e84cb78e062a840728703196e196c97f4cb79a0e19cc67f4b7193da03942b783810cbe19846b582bf0416228c14b80831f0d2a8636a810b0e221cfc89782bf2acd27b64f68aa12a422a7a550c0e50cbe15bc55086771ae52d4e2ed8fb2952f478408549ed93da50fa530cbab0cee29824f6c0e50cbe489a4c6ccb70cee2a5a18dc98d15e50396018870316a627b45b880e52ce65aa418840e596e227b45a986d701ca523c075c71524e103964f68b5316e20c6ca6f89ed16a62dc4a6294b506360afc36b85b31c5259341c08087114638740fd953f080a03ac266869501c90c6e2d995bd06365184a9f54c596a6531ca5acb7113da523e018870304560c425d0c6751741174e44185d296e3523c4f68b5316e22a7ea538a9f0cea2aaaa53c6770cfa332aa47c9ed2c5d4cfe1078e209f3f057c03f46159fae093a075c4051f3e132c2f180ae81cb1bf4a47820903f60dcc38a82bf0dae00c4381861529624dc4a21933f01d60d3437e94f90232563c072548f86e60afc0188703052e466c1a68fd704a94fce1c0939e81d703ac4674c118aea507a4f6c70327e62d4ca478d3f0ac615eca9089ed0dfa141460884412a054d0e33f9342a91f2d4c088c5750af61984088919b1465518e3ed87e322ed50fe9ad86772ab150e633b81daa86319dc5624b5396a61c0c9f9c73b02154e462b1856f1a99297e3a58a5ea5371d2c2fd43558db208141bf80e71c421b241aa4d61837e583a5a9cb530e06358494d967c9ac315bc2ba8d6d1ac24c96a9093a296a719845a9929baa42537a93dc6730d190cf619e819f29e937662bd856f142104361619690813749d432840318062026ca7b94611bb1026e04d8161021945ee1c09332821b45ec381810d10c92a86550865f1591043604d8161066e026c018929b24f608440ff86fb203a3dc408683ad064149ee04d927b00614a6e8bd870325c149ee19b86fb0c5e1b3486cc3ad21b1455e307915707ae50ca8bdd4c10135450e2d7874f22f52f861078be0a2230cc483ec2bd24f5368e90193a9042200a2554d11f15512dbe20684ef16de045e8b6847e8187030c6d1409b8062026c9928e6909ea407408b874b2ae1045e70386ff240608c412181169a830dfc7054aa981d6443218dc01d083a0c6c8a143dd87ba350433e8afa8647341c33b8aa88637518436a91790d961b1435f831a822f045c19143dd8cea19dc1ee409b80624c949d48e07003a026c208911f01c2149a811c06d066e095277ec19f064d026e381902310ca00c4992809b1c0e009400e93a9203a1b54380811b0a22444477e81ad0d2603fc91f83272a9218cc11e907d0d41444680e8e0702363a7c00e8511275206b477e502380624c94703806d066e043406c81509a3f15ac2ac8d1e81374c940188e07003a4ea43819391203a1b547ca86ff2406183c11890230a2a4fcc24f91572b9e026c94d88649ee3) (ReplayFast.packedGroup 6 0x2b549198c3c98b719cc73b49c7938e2bd2503c679140d30ae547867b192930a62d986312baa505c30880f126e92fd61ba8a9684970a3c14b911b0495031e08f80c72ae92f0633a946e977b565c5424b9f8ce626da5bcc44707c2148a535c09d14d5038e36780e28d1f183c3474b698e2a5ae2152c0f3054907163a081c496c31c546f74b4b870258224e4c0ad139117fe05285fe818714840614b2189e645323a4c74916d12b1e012947e9573593468244078c22101a552c07320790a8628482a08a3f1b9428f45038176140a413c6f320510286050882694df011ca9f4a6b80722e7a426c02f109927b600f8e56826704cc76f49c989a22c822b4c7f70ad1271eacc8c5490b32fb433d8a6e90331d2c71447f7aab22a942ba8ac48fc31f842b9856f13a91f864eb857b18cd1f163e285590ae627223e2c9c70ace30aa32fc57b0ac6288a327c94b05ab0b5413a85cc884f212402884268bb30fc41f789fa8b8315bc2bd8a188a2713cc2ec8fb281c70b540718c852aad12063008864889f1d04a1a42f7872243d216bd4d5158d036e10782d706820bdc06d8e06851b0a34044443d823e4d04285910c8423084462d435b85960d6a1f4cbc10ad615e44d843db8b8215ac2af8bbc8767537457442df8ad615645a64281979e159c4db420186f20af40e7410f821e4d7a072c4112611019e52189b7071a277a01fc0e5050200fc033837d0b6603cc10084130802081c7c74191882218ca033c28100ce0b7c0c895d685bf0a0415f8067007e0394018870307022e0c1ed809284470ecc3fb416985362ae2033c03f01ca0444140803f0dae05a403385cd251a1392033c28101ca019c94882bf02d2578c01f80310e06144a0b4c281057e019c352871f01ca00fc5c1822303f605a4a9f911f24ea10f4200848107d208ec251928f089d088e072803f0502019c5c182bf25220a3c13581af85be54fa033c281057e00fc07281af00ce193c1bc8d4b2d761d342d986472bee088c35e954f01c212645a9823929724dc2033c37d00cd193e07282810e0606bc15f803f00620e04289cb830b3a0f6e0fd911f290603849b882df88024de20d7c281007e5aa414083730e2a0394a01803f1706191cb5c8695035e09ac0fd822f05be07b20d7d53f223e10f420083e9278e5a9201fc03f01ca0a0427891bb07fe021c2da8381057e228c9b8816910b100fe140803f035e0afc35296b10d4100fe07284f5035e00fc14091a71706388449b41af85020f6c01f96730db20e0407282bf2806081c2e68297251a06bc17c4511887e593a1edc281007e1b64acf96730702039415f8207037606bc14b436b8ce635e21afd32d20bd0ace0b2928080cf0afc10382970b9a1b645a9922b251a11ec32982f900ce1a5472041af830229aa0b4c38102de05a4170836b033e0a2c0ca403f85020e0407280310e0600fc0b3c2bf0456082c98493330126446caf1847d049d00fe14082bf007e1a94350873f0d260a0415f803f2bc62e0c0729403070200c438181670b3a2d84036823b10ca489421394b282cf0a0401f8b8301ca500c1c0870302ca2d8403688650dfa10fc32f94b3289a0f6ca81403f850200fcaeb81670323476c3494167807e039414094030e061f1201fc28101ca500c01f851082334ba49dd8b80812759ac88d828e807f03941408b83070200c401f86fd087e1f84666947b0d2a128c32f807f012621640d7843f0cbe0462049c43f0dfa05944f6403f850203945c19403057e0e04018870310ca01b4614803f0b52024c2ce81fb0a26059a049c5a9070205c201fc2810e760394a0182e30e0621940368a170c6a0afc1c08277089a00c42f1803f075e16745bc864f21ca43a4802823922d2434201fc0e50502500c39d85e30e0621940368013121e285c5c18031037a00fc0f781fb012619fc0c8835f03524b940a980d9047249d4014843d05661952325c56b06d3157c6a8435f82ca0e0413b95eb06d251348be86c3051610f432a8239209a20647fd419185c62d2c9a48d570ad615645e6409383f606f40b28b83057e0e04a588193032a036414580292b2226aa01fc70301ca0a04a0188650e2a1cec2f1806d142e2e0c15f8381006259ac14782550126192c241842707b62fd40c8835f007e1894786419197ea1c0c43281bd02ca178c48780312a8a58843128fef20b642ec85a819121392fd6171864fa69219e468f42e39ad215ac9d240938e060394140940310ca06f40b287150e76178c5c182bf07021a7ca58871d2766064caa280d906be49d4049864f05670acc2b5855f2d01046608c86b9278506be0d5935e82331ca40c3817f035e046401482e319a127b64f695ea97070e040418e1c96c31214243843d084d1676916966a8a2314442ce856b271916766988db682e305c4a7f859d0d9e563a5a9d22d049d216615f92168a23196c3b6416f86e6009400e95ae81970b84288811902de032a3aacb8317e90a060728b610eaa2d4c42c828096a716cc27a94fc850303943aa8e8716c20a040f58f2090b314141a886f9035237023aacb610e7e03943aa84f516a51d565b080e50eaa1cfc3818e07003a21640448e492a962192724c75501ca381c5b085110df2392242cc4f1202e103442c8245090d392608c8dc18bc21532086c73f074e043250bd3b7142d33661d5835096c3))) (q (ReplayFast.packedGroup 6 0x21dc44091210f9617141098a152a3615ac51b85d7062229222ebc03f0bae2f741c1945503624ec2109c2130b8b1b84075803f0496278c38288772242288ca84865f0abe27d451b85c5140e177451f45c59bfe0e74517949314910e763a0871108160e745c2424b849615e42b9857b01d600fc2e28c8b19b6359470e85af1af20e34b2294548b8b092c109c0eb0dc200fc28285b3042614940ed8595819a4852125c5790ae6159c07586e1007e1c0c6c58d51087a1c1443c91bd04260d340ed9193024e41ca075c0eb0496171433989b7136215bc4d683e90e062f5433a8595135d1716075824b0b8a1e443e88675135d1e4607585c5049626cc2b189ad0abe17744da45c581d62e7c125c0eb0e0615ec2b9824b17aa0fa45c586730cea2f0c5d88595a5862dba125c5790af603ac12585950fa217142d59563174117163e88675176916562bc857b0ace2e942ee8bcc849715ec075824b1ad22dcc140c673176d092e339828081eb19cc5f140eb8b2a03d407586e1007e1714382887722421e443e2824b0cee547470e8991269a19fc34093871315092e075859504951f16370803f0e0a21e43f7870315de07ac919957a8f2303d407587030cee2b6a2e2c7910b2b03d407586e1007e15cc2ca870510ee44843e2897f0b8a19dc3f086750b5a2ac24bfc5730af250c23e2c5730f891f86a8e844f159e4d34340867f270e2b223e2c5670cee2b0a2e2c0eb01ea15cc9ed45958ae603d40758a8c81eb03ac07a85950b8a1f4433b867512fd17162e291d7082219dc36b89830cea157c4bf8987073a387a3c8c0eb0cee25ea2e2c67723b1165607580f5049719dc339898881eb03ac2b3857b0af2092c2e285ab01ea1f44ab18a9e81eb03ac2b385790496165401f87c50b8a1c0c3c880f50b562fd23c8c0eb0ace15e412585dd0b8b17143e8941e8b2b092c2bc857b0ace03ac2ca85ab0f22558c3e894a715111e4663485dd8822380c48e45958cee2a4a125c57b01d616543c8824b0dc200fc2ee870510f2159c07586730fde319c33a8cc91a411e462bc857b0ace03ac3c885958b2a58ba3c8cad30cf60b5a125c6e1007e17743828877224221e48de857b04961e447b388ef019a19cc8c98b2b16da2c0c9a6868116cd1e462bd856701d61e44551867b19c91e4612580eb1ba5092e01f824a8bbb15ec2b380eb185619cc636859596e634ea26ac67323262c7a1dcc67319ed092e2bc87e10b6234c2075c24b0f2203aa186c6731e51092e0758213061a16543398b7081d71b8401f824b0e0a21dc89083b909aa27542d780eb297a266422785dd134e3af49a685b70cfe1a0485489a081d700fc12583b90dc21c1444087cb10f21fbc8de838127765aac0f7939f132600fc12583b909aa1b843828879237a22043e596ab0ce633dc36a80eb13ab27544ebc9990ad626724eac6e10e0a22043e58879237a1c0cb55867510891356370803f0e0a21e48de87030b6613544ea86731c92267a4eac6d72326033488686c724e1264e33a89c489ab13544ce94510aea14144ca8523082218c6339899e89ab1b843828879237a464c066852b119e5114339841105ad0ee6370803f04961c1444087cb10ee1f8c43c91bd0ae618c43e289930b5e13541dc86d504961b8401f870510f246f444087cb0c6203ac4c9c5790ae62d0cb55867526190ee601f824b0c620ee226ac4d516211f16370870510ee1f8c1658385060e04aca2a44d58ae6464c09381312ae63cbc61b844f0f890ee62b984d50ae61b8438288810f9621e48de83b88c6315ec370803f04961c1443b87e310f246f41c086d70b66264c4ea958113ae18c45ba9455026204ac8c9830705962c3a4ebc6d70b6620644ea46318822545c48e80f10d964de4101863093ab15e42bd856713aa2ca4671966f23252756ab18e93275e51424c9c5b30af600fc38187e11326301c60e4993807e16cc3f086d710311f862bc86e10e0a21e48de87e1119e03348c9932e8fc315e42b3938084971c0c1a6824b13261f844eb95070ad6277470e83af04523dcc7ba92708fc31c0c1a687e10dae57a493883af04523dd24c9c24b13260b1c370803f0e0627544eb95070ad62774a748e1d13b6279c27e92df240e21e44f0886f0c0e08ac4ef49d584961b5c2d988190fc316cc4ee85750abe27544ec95631a09092e370803f0e0615cc2bc824b161a1f8458b9507190e300470e8c8f23821c141c881271e791f8612585790af6159c38185b3163a1f842d98381180e2a5a58ec24b0af61c0c60e8c0716392c361638b0c980f540436b95e924e20ebc38995a0963b092c2d985790ace1b8401f8b1d180e2c1c64988cf019a47023f0cc932ac631aa125c5790ae6092c3f09403190d092e2bc87030702092c36b871524e24cda73bd38f1ad9395e2da9067152d39261c085b3152e06449e084112b7a085c94247918b5e1b64103927110320afc3c8871311460ebcad0424b841608ac125479187021e42720c6772b452c361658b0c8f23081c15f85cd1c420a5c0c681bb0f220be2125c34d057e024c1254e218e221cfc3104e1d8b5e113a6f7c67715010ee69dd919303de03341dc93a29b831cfc714424b857e092a6b4c6731751350633b89749a0b19cc4ef46f78db235022fbc9df0cf625ea2cac6f727810e76277891d0e420e742ca85f698cf) (q (ReplayFast.packedGroup 6 0x76c071861b007e059c06a8bbd01c657d40b141678126004ca10416382c6092c071416382c6004c04981db0dc200fc3828879237a4eec0f782c723820334071861b056603540b38bbc81ab1b843828879237a4eec44087cb0fde566406a42b3a77607bc54c959302cf405c8ba935a82c7024c0f540e382ce03ac1aa86e102c600fc38288810f9621e43f78093002607ac0718c5515ea0e1488e827d0769038e07580130126059c071867b27b215ac57640e381ce038c69d416782c6024c00980eb03b604840b38265aa4634ea0b3c03f05ce1b8438288810f9621e43f789c70dc200fc38288790fde21dc3f182c723820b9c01d96330cf607c445f8a85070a4474aec840f060e0a6413287c10f9a181428195da82c7024c93e40d58dc21c1444087cb10f21fbc17382c7238200ec1c2911d10420ed2065c5a307c9024e00986e101d600fc1c080cb0e0a21e444091bd0fde1f2c2e280930b6a021cb558e0f032e076c0d881cb02ae146c191931b28aa0e0c1c680d50566058c63040d586d20acc2b58c4e81271b8401f870510f203ac0498013237a1714abb815701aa0e0438182c5125a3a9c73b856f29bd024e2ee80eb02ce466c009803f07021c0c8d381db05ce07bc90180928bbb03ac0b3919b0026177469a856b1a2d1776009942301d6059c8cd80130ad639da0b3c16700264f222e2c0cd01ce328a0b3c01302ce17141b4c3691ac917163818e4882cf004c73b86e1019600fc38288772242004caf481671a6a351ca0a8d2482cf19e46e68d93282a36da065c013070203ac3818167002603ac065919b191615ac65440cb8702004c0758703192e032c0b3c1cb058a32c433c8b311901032e009855f1951004e2e280eb0026032c0b387d118ca167433b87f68b8b032c0b383b38e0607961c08e5682cf03ac00980cb18ca466c0b386730cee4f6c2b58ae882cf032c0b3803f002603ac370870511021f2c43c91bd2d5619ccb1e8c652336021c2da87150766188407381e5033e0aca1d9cb450ad62d7a0b3c16704960eca2cac06d1899146e10a82f90a361b34a33451b842a0be466286cd2629113e28295e4876703ac00980cb02ce1f4436a83b30e061674ae0810b0e7633345868a8d007e19dc4c6932b15210ece06580eb0e060e040b382df8b6a167454b416781d6004c065919b18ca19cc43a416399b258f2065c0cb02c6004c0758703039616bc7538f3b021634ea0b1c16302ce00fc065801301d61d2c370870510ee44840e585af089e17ec2db8ebd27c90b1636a9581040b3a9c0854167a72a058e1c080cb0e0616bc54b80cb1d4e03aa065c01301d6032c9ee8c1102c603b469d8e99153d058e01f8d3b26b22a7c17381ef0321032e07591a701d6004c8cd86e1007e1c1443c8877237a059c06581630cea2ce411591931a66146c9d641638cea344a065c03f01d6004c8cd816302ce1b8438288810f9621e43f791bd070215d42b5867516663304173919303de03349cf8c2301964f020b3cd310ad64e8a0b1c0eb0026466c63a856b2739024e10585dd057e024a06dd3c1152d004e0758167267e004c0758167040a036c16f867302c60b1216fcec901b700fc38182df0766036c97043b381da105cb2442df85be19cc50b42df8dc21c1443b912101da0e2c2ca420585be092c0b340e38542038c102432381da0e2c1bf8bae85bf34ec07591a702cf03ac1d9816706463194a0482de8647059c1d980eb0646171433a8b330ab22cd22e2c5c50cea2cd42b18b228b8b10442e2951686470b7c191858b16b90c8e2ba856316990c46689855f1a21059e01f82e703de0ecc075870302ce20c42ce8c6525c1059e370803f0e0a21e48de9193019a0b9c0f783b301d61c0c0b38323029a072c1888740864700fc17381ef24061b843828879237a464c06693dd058e00fc441836509f2481c19185750ac636220b3c0cd0e060e0472481670b5e0c4454b41678e06059c97042138e06072c75382128e83042c31786331f0e1afcb4e950a8bbb082c5c18f86876703ac01f83b30bba19cc5a7855916890b7e16f8b410abe2d0a2eec6e10e0a21e48de86732326285c06683110589058e27785ad02c50b169c882c48b2b19cc2ca8d870aea33922cac56319ea505455c43b381d634fc2ca85dd0ce619dc1d945dd870203a45d7459581d603a4381838b1a76220c2859425082610041c082bf27064dc42ca45d7a8c22aa22e2c5ab1d02050cb0f459d89e2449a2cac59d09ab009c15f937106e61e8a109c5950215004e0758213267e004c07581cb042600fc26a85af0e06042c54b83811c8216562ed85fc89ab135437083110e0a033443c91bd2326156458c44d5a67e13542e2414d829a1c8478c44d58dc2162c1888595162d084e10980eb0026135418895a689ab033407386e1007e1c1443c91bd09a9084e01f80eb0026084c18885c59a7e5442041c1cb0b5e0e040cc80831c1e220c7ce8ab6862316bc0e592e50346064c390958884271b8406680e901ce485458b414d8b5e072c44180e90332064c55b81a3083a105c0a6911f2b7a599a009c2130025092e99f80ea84271b84075803f222e4d3cace883d0ce64d142c58c7d194a32547b18c9e81d703ac10989bb0ace15ec2b9857917a62eac5e38be716e616ac5dc95630cf22fb2109c0eb007e1b8412589e30e0a) (ReplayFast.packedGroup 6 0x1546719851486830d0488743ff83be312a146c04b05190fbe2bc957886ff15cc4e5432b865634da1bec5ef1ac90d0e6cd8dbf0aaa35da1a0c3410af2157c4c14341930e159c569432b8aaa349a17ccd8b0ace28da16acd6707e634da169c5b5294903ee3588b5081cf0134ad640df81be46e406f91cb01f5037e06f837f01ce03ec4e98be12941039eb1180e685a31bec86c41bb8b2a093a073c1bb131a037c0dd82d306fe06ec16880e713a60b52178c1a527a50b460dd864f23960b4216acbe11a750b4e169894b0fee154212ec3ed13ed083e8518dce840f09746e541bb83760bc41bf832b01f60d0415f820e83770dfc1a0820703760b5417c434186860b4606f93aa841f38840c6829683fb35bc2b68db882cf21f4424861881df00a43e180bd0a99037e06f89d30681037e1a082d101be083c5c440df8682059cb0d834106fa1c0469d803105a2059c38186d901de0cb4762837f01be310c52783ff29dd03be1968ec50dee07f407783ef087701bc1c343ff89e20ffc21d8fd923061c5c7e2437d8682059cb0d8d3b06821c0c2c88b3103960df22c8c32d10c90df6186950886cf418457c4341867a004a183c70301d65aba165d41b0ab215ac61d4167867a0cac00940fbaa0a0cf407d836701ce0d0c0098b8681f703ec19e8367075e039c36c837f0e961bdc6f5807f071e4fd412486a481f70cf4073834306ce004c5c383410fda03ec6e186a104ae1734ab040fb867a039c1a180130b8a1fb419e80e706860d9c0098b87068221d44d6820706fa0afc14b80870f22059c0d983b71002448458488050fb2200c3f786e70596521c7b7965d2bb2547c9a6830702ae16dc07d815d0f5a4ad490d8681267216446cd4875867a039c1a18367002650623f6c33d01ce0d0c43a46a198c6292c5fd81b30fda4472272c97f16fe41ba1b8d49519390d9e62389a30b9a446c1b88207057e039c1a082d306ce1c541a186d924e21394ac78693136a093c350847b0a9621924dac0e70686311c36c871524e20b4c1a084e5149d26ce9cb938893634e5c6e549af9cb634a24d1c0e706820b4c38a83430db226bc1038b8324e2268c27281bb1fba334c43249af9eba26b619e801301ce0d0ca5049ab89e2102cb0949a384d60b4c4d5487580264ac465d4367834606a41b34821904204d40958fe090433fac09690688f8b04a483b416782ce2fda364c67b0ad11abe33d8adc81cf0dfc0734595808e01ba179c2f307220e345ff42f396ee0e245c6425d98ae097457b40e781ce548435780e70db20bcc3648e0a87df10ec1f740e781ce0b4c4a581ea81cf07f4327859510ea039c3e2882090eb100c8a04821867a1f823e2ccef1a751656327833d105a042c3f040e7867a0ebc073859500fe21d42da81fd07ae44a434a84c48b2b0f7c0fe40e7867a0ebc43a85b501ce01fc48891290d2a3d840fe84070fc1039e43a80e729021af438440e783fa009c13a88750b9a0cf400983d92b8a16d41d78b8713464cfc07385952a7a30749b0882103c60fc487f87c521f5268e43a81fd07b2571452784f108fd264e3398dae90eb21d44c6cbf30e121b0c4a58d3a92ff314c656838517d521d6327833d00264eaa41dc83b17ad216637387311346223a41dcb9107222dec60144efacfa3ea4b3f43ef89de0ffc23f43ed87de0fb46b74821802652ba3fbc20f157d0fb61f683f11a790fbe1f783f11a311f8600994a08f9b041c2d047c588b2114c87e46018e9618023e0c71325ad1e8e33b8a468f232d8c5204741a61636aa39dc2c31cd11abe103820f1a7518862b98a3a862f0c5c69c4615aa1e292a2dccd831c7a49942dc8d9c8bbb0f8c2a745c58d5e36fa131c74d04c5146e8b6950287cb0f9423a846908de402a25fd33d19a200a21f2c3e508d6118c80943e5a01a11c488543dbaa3a2b342b8898e8787009421243b3829e3f5a1b4c3cb033e0f0a1aac12d20d90c8e19186390c7643ca191d0c50c6e433a16fc0510849070e0e183ca858b12fc20f42b3aa26366c6bb85571a150a066398ce12a8233f2125d1e71ff9084e6ca8da90b86373a102c2051ff2115c7fb420588be43ba0b3c67317dd058e3729320829b38ccaa88fa681eb16aca2d40eb8af6158c50f408381d2020a06ac4f31bc5024e15f82310c2a0a5a009c01301261c0c07580d51076081407a80d50b5e03ac0e58013012621641c0808709e617f459081952ad63d8207ac093002603540758703029a058c07a8bec82c7024c0099426829b024c00980d501d62f4c0b1814d0ab22f1a0b1c093002650a206ac01301262f9c07580d5233615ac5e340e3819a2d2a06ac09300262f4c2af8be681271c0c075809301aa038c07ac1cb0b5e3a9c79d810a81c703d407180d5002619dc1d98a650ab2299a07ac0d50126004c0758bc10e060e0416240e381d6024c0a680d581d6004c0498c650501024e0758093267e0352049c0f501c603540b18093002603ac01f87030cee299452681eb0b3a297408582c90e763334536932b14d1058e1c080d5012603ac38182de81eb038c00983da81ab038c009867301a9038e04994090126004c07a855f0aea19cc5e78b731751024e00980930cea038a049c01301261c0c33b86751c92298a071cbb10ad62ed206ad3ed1785024e140801381c603ac99f816301c603ac10980130126)))) (q (q (ReplayFast.packedGroup 6 0xe2443c888103621fbc3e596b5076a0ab40ab948d1ef92c5e06f8b448aa3082c20a421780622222101c203042e15420f2c5b5070224440f24b159c1e4a844514b119622033412c87db237a4a74401968511592c462da80870702383c0cb81b128ad2c3e1c48087161e200c8de87ef04b24b2caf34b0faada4c140d882ad2d6a228c0ab9292883b1d3420e496b866225aa57ecdd10cea19dc3398d4315fa07946e34b0d81be076a585d27109ed2c0e4cf8679132d2be62ad855513392bd63818031037e0d32409ceeb004e48d231bc42b0c6e08fc12283232172433440990f88c6f3ffc31b8ffc95db1ed490f87b7248202e4b23815d0a5a2bae2c285e2908f02d42c3884695bb0cc49e84adbab2a103a560d43700252ac68cb8258954703f47a98f410fb216dc4028b5b0bf52a8637383052a6a46aa3a4c2c7071a503a204c5050de6521420484452a051c6eaf790248d0f1c6c550874919d61a1c63492ef14ce33923a4c68718d22a8c1d386870e9231a2551c68718d24bbc672810b0e4e2a865508aa294cf0af41058a668d0f2a84551868719da1cfc674871125de339436a912f0cea330a550c67719d11a1e3438ce715421cac9778ce502162ac46ab968a95631a1ca4481ef156246441568ac119d219d44518cc295830a145514ab1871a2e9439592ef19ca2aa68dc810a95431a046744a4d8f964fca393c3471a951c6e06f8b268d0f1a1c9778ce48d0f293430792fb174a1c6c3488ced0dce33a433f8aa32b8630543438391259d1c6e06f8b270e3633ac01f872725de3394a1b82e717491c9e67481ef24061c9a38dcce90e361c9e3398ce48e3759c4676929918d21bc406f8b270c1e08aca1b865115462e9410e82c722ee1f948de93bb03de07d49018ce48d2f1c1496f86df1a11191e10b820300510fa639383e9179215b45f446158b9a18521b6d44306d90cae1958d188bdf016c03b84d724dd16560cc8195017e1ea2209c03f01cf192c37f822480a7014c07342258b660894291864b1c3603d4a1285050ce60be2178c1eb04e108963258231044a191c32895c907ae0bc43638e1b0a42104c23c953f0bde16cc36b8697049e07ec2ca45ef8c360e0469d42f18c361b5c32586470462572417883d708462e7423c838685e32e0c69d42258c96191c2d986d7044a102c20c84052a2a386c8cd8b9d0e360e1cb318fd705e1089636b95e50d8e1b3c2838e1b262208921afc5ef06be365a54cc12b025a3fb2549c40d021526f60d8956c8e8307d43a04807875e01fa3a0c0df16151bf621f86fd2a051c9e1f489bc8cb3133c255880689bb48c4908853f09ba5a5c92b45ef86be1d021c7c7150e220ebc03f8489071e17bc32c43c3803a0f0a0ddd0170375098e393826295135a3c4c749e38d82278a537c023003a086a536c0312245299e451841494c716aca3249f38e9a215a20dd3a9083627ca52ec68103b5293637f8f950462455a1d2c37b074929268bc862f00a6398a41fc21b158220fa51bcab90b7633c2511d583099128561c0948a894b3f0c2524a0793ee06ba49ec5b301e224f429349f781e244e24f3c2bd0111278e36792d293b307d457544cb89c64c0c26544d589aa00a24ebd02b0e650c4668f831093ab0b6c77049d38d3613224e3cb730b6251ca4d7c2db045a4b4a325c1bf002518768de87ef136517f60fd8209250a4dc20dfc0df037d0df6325837c8b9b1734a2e41bf807e06fa21dc97f2a7d06fe4d78da1037e26bc1bd843b03921d345c2912d1c723934205806f06320ef4b31443b935e17f430e81bf135e2dcc8cd837b138e1d3421d8b84938f03c4930461d962a18741bd89af0b6a06fc074954e8c3b1c0c17c8677068106fe0df89af0c3a021c2da9641034a26bc30e80870b6a0dec15e9317038e0d14adb49c38e9a44aa364c6bd266118764d7861d29861b224dac9d70ae615e45a14845817a44c230ec9af0bfb073430e85fc87df1c0c986884486ff0fbc1bf8c2e83870dec1a281c29367096486b95e6935f04344d795d7136619cc9f749b38cfe448c1c18d60935f186c69d49ad8ee201924d1d1210fc6147a4c6c877110244843e5873126860ed24c3c7e5237a18949dd43c58c3626ca153c301054d086630b83c4842b085410c497f8a125852176c2ed1d61252e06f966a8a07015c28145d38ba64b8243ac381175d217e06f885e8ecf114c3b34815815a20523fbc60f1541052e2f0814a854f0a9c8f147ed880229ba17cc2f90abe15e451147c38e9a2da2364c7030d911f0691e8fc28eab26bc33d94d2883b0dec6f54415a40606ee3aa841d2b6606ec20a8791a6d245ea20ac6330752105220ec755032210749ee47558eaa30a475f87558e0610745278633083a49e40dd86d50e0644ec39f86fb0e224b84ab7966d0d9e30340de950a883b10740b081ba883b1c0c84a810a87334b8c1cc41178462045a0a6c41d0812053237bd41f0aea2a7a358c1cd0b5e0dec4e143c585b643da1d2c3a50df60f12350c6c12d45105620a84032451193e2d4871305e9188615e91f48377004c0dd86330c5e56cc16191c70c224bdc023847d084106ee009863324060b0c0c893a9046a06ec1a2824c8bdf20ec5ba842f0ea917362b586208b8b1d2c3e045c18b82337c2b989f88b2b54f4025946a8b2336546d48dcb2cb634f21ffc84907fd) (q (ReplayFast.packedGroup 6 0xf648638b8b2c0240fc40d81810eca427c442825b89ee4322040c52d01b243140288007003645840378139213e41b42a580812b7213dc1ec90c9218e115c44280eda4465802040c0d9218a006c254808121922724a6488848103001c06f85b5095216dc06c90c5019a006c78d84c1096e40fc863911314a2027c9648cab01024964b23919321061f6c0bd9121238a3af4a2f408189ae0f4c3cf924110464a1c2f784970102096c13b82f121790366003805110a20f5c78d8f1d01da036431591630181036606c94ab04a103b6003805110a20f5c20d84208137014442880bf07ae368c22240078036026c864831d166a001c07640dd8a5a110a003c007218a03741eb809b2192123c7f8831d072a41b459a801b0bda427c221852d02e6420cb23915d0eea047e922811e81bb123c7f8809b21920c7400390c5166a1464861840b0036572c3bc878f0eea1df42bf86590a5a0372247c31d008603a403743958136432459a809b21920c740d590cb0bce006c076c0e913dd001e04d90c9000e13a42f68b76800f123c282852d0136432422b842b063a41b42a5854f0b6e1c0437c85ff1fe24584021806f213e03b42f68007165233f45d38395058e2a822ffc01b22a617fc8ae909f2c8e145e0b9908289d3123c296809b2192115c18e8519003627bc2bf81390efa454c7f8448f8136432422b831d0ff1121653b906c863b03a404d90c900360c742478411090a13a423c85172342102c51984131471145e39c91a089d3433400d90c509d220b401f8a24890b3d2404d831d091e104486690c90036194c242947d0a2e4e1486384ad207e060484f85ed146628d432d8a388ca703847a4852d01360c74247840108220144866844d2192146400d84792c9e431428b86530942431a329c01b2c0212b440d903f0efa06042bf85ed213d145e5018a090cb62812247d0c90036430c9b3847f22de431c2558a01081717b42f38829213d0c76866809b00363c6c2d887eb16e637fc20594090a2e1b0488f86532186121c38480df23760d0418e90b3048a077485f90bd04f640fc0c591c4863b189c16b8a8881bb138c863409b813613dc07480dd063a431c36793672186026c00d86531082123c3ce903f095e28042af8a088f3b026c18e90c701ba4d9c3678653009257a4044448f891e286a367c44d21860f4428c801b0a5a30140c6903f007212bc1fb880b0f1648443bc9601248a19b6862847b1fe1194e00d85e32a72432a18ec09b01ba4d9ca06411f830240fa06ec09b241a047c23e90d501b9047e04d84f681bb433441686530646030e01f8afc81373c6c78e80c312fe0c74862811f081601442908417227a458c5c2838110be094434180dd049a1a6404d411f92fe3c6c78e90c32bca4d9c36086cf0a0a19b47ef913308963fc49a9811f035606a486594590f39047e360866d0a0a403c4f3811f213d279e0d0819f21961e7635a83f58b72192c1af431d8952146400d89e7213e2dfc8618451079e0adc86581ad034e06ac18e908320da02e429c81030f3e1e9c3b0879d07ea192c2c04b7f93ce427c28c801b096e431c1e98b7f171a3fc422f82b706a92e3609c86829717117c5bd4b7f896e431c4f3909f0a3241b45bf8b8988ba43325bfc53907a6006c15b96012196206c8ae81a714ef591c84149e78036279c260840b0a4212dc20b903f218e29dc8b081371fe241b422f853916f73aec9224a7780361a0c7f8845f2c9a066c0d0819d13f249dc865913f25b9279e00d90c3034205cc0ce90cb210641b429b94d10ebd030e07480c28ff31a1c274c5390a6641b41aac1ab2195047e22684a90a3200cc00887710ec20fdc1e8937b218d030e27885b129561c8401bcf1b1e3a479200dc11f213e006c7f8819d06a9006e08f909f038200dc86481210d0613a482e94ab008611ec06f90c500361ea405e811f213e06842a5882d121d006e08f909f02e6420c86183cf00b6030c81f803900e206bc0e881a1033a432c836875f0172006a274cb7b024e41b201bc0370187047c84f818120ba049c050c19d20d900de5bd803706aa3fc201bc11f213e06848658b7b20da028427490c3207e0484023824500de037c859844d08f2049c29b90c520ba030c01b8a771bc2270486347ed895250f2050d0bf0242279c12994f9049a2dec83684e92186049c82e8479218a14e4268805b0242433406f903f014242f40ee87ed1c462dfca9784a90ff22d325bfc62b25f645c25bdc11f16ef067484f4b4d81464be403e49e782421134a7c478588e23fc2274c4e908ca4332274d03f0966028c08f909f0f0a13a426988298342432a3c2c829250e222a08fc11f169917e62598784823f068c08f813120b9047e0d58121026a3fc4021806f01be02f43d48b77218a16cc0d890cb24ee2dec341840b0186432486685f90bd614cc3f6811f1f2615240d486c30df24304af584e5038e279cb20411f823e35f44d791b90062504c8a74b7b817a048409a8ff101be1ea42d994850352047ca2c852296ef16cc23c8523290a278c0644b7581be03da5b7c4b3295a222a5b1c7bb037117fe29c85fe96bb37ec8414b5b82e6427a5a6c12b20d92d1600887750eca391a5a1c5e721952cd623790cc964f11d48664b239cea39cc3944b1d87d654ca173c03f05cd065e0cb82571bed2c661c092df25ea) (ReplayFast.packedGroup 6 0x12f481f82bb20da00dc06288cf008e368c21242bb800a417400d957d0f3e066c943924d213d06361ec8f1309c504e622684e308e2432489a84b70b2e48ec27b40bf8a8e138a058c00520ba57443cf928709624932050c005299a417204dc3d9008e11f492a4099800a417405a906d01323fc4052884d02661eb4861815d0b0a44d204cc1b1000a053c836905d016a006c34190c310d61e4c918964b2c8e43142969282812302ac7a2407d895212b4210804d207d01ee00d807a8093572c1cb8658800f00cc00840059e3a3c6c0038005207e01240168005207e001c0c58f1b1e3a387a016d271011100262d784772c764ae454b87a4800b002484f80051fe2001c2f2801b23e61edc9568b272489002600280092186001c0b99083005a028201bc785219100b600d802d0bea432caae879f243e590c2c28587226a431a016cff121924334016801b08e6050c92284a9095a1dbc86381b72c86161424f4005800e00dc00280070b5e06c43004039837214e415d87b2800b001c00490c30072179400d847d171a1a0c8b0906d01d2427c0dc87b72482001486283d70136037453b40058012430c5c6906d0036001c2f2803908fa458484f81b90f6a4a1c3db92410d0603a42d78f1d0a72040cb238005210601f40bd84a926fa107a01cc0a3013e432484f81cb0d0500260038009013e00de0e0909e80130fac00385af001241b401b8ff1008604e49aa843d13c6148a01bc0070bca006c23592450eea1d948f98b768013002429685390a6e431486580070072179400d803700fa1e043b2807b83720c7201bc4b3095e432486384f509c500260038039006e206c3c0800900fa431425484af270a431a01bc0070bca006c8ae87652c8e06e45ad908280130f3c22880390bca006c78d96030ebe10d421896012192432c31a84df218e17d4867909f037201ec3db87b524824a1c34c964700fa42fc84184a904f6164c85e40078036001c004844d013202c486180bf006e12a425c903f0072050c7f8847b008643148368539012201f43bf877b24821374b2390cb030b069c84140918012026400d844d006e12a405f84b9207e02c4861803902863fc423d90c5000e010c83685390122027c89b909f103605cc8ae8a768287491404e8b92806f026405f8007031a427c0c28183006e050c06f8e230941063605890c3000e002404c80bf031a0d54862801b090620b4021906d0a720e542a581a72106591c3cf921f2c8616142514395800e03b40044355a07e027c01c844d003611ec7f892450ee24a1c25a807c831b026405f80b12186002478d8f1d031a595c0c0818b02f209dc84f87290d36420c8668695217e01cc86780ab053e213c3b3866c81db01b443240bf8162430c00380bf00863fc40198009089a03b400380bf00863fc43ba87650356067486595fd213d04de34c90be817f41b404c8009017e14b429b85392196431423d8ff1218e02c48618007003629ac81f818d030205e40a988650e1a463438440bfa0da431c05890c301320024226801b017e11ec8629601102e206c943915d2c8e420c0b98179213e40fc01c809f248502fe83690c7017e3fc2076cff10036019205fc0b1218600cc004844d003629ac81f818102f2427c84191fd002102c604c8009089a006c23e84771fe24314058906d0a723efc8638b7b2c0240fc40d915d02f229da058c0991f7e001c00480990162427c23b90c5218e11f47f8844d06aa14cc07695fc816302f4028813716e9026604c90cb034202648658009000e427c05f8043016241b215dd211246210c400b8102817f02fc84f40d9803649143ba876523e502fe7f88c0f219102668648007013241b40218ff1017e303c84f40bf814202668648009089a006c29b80991fe202fc91880d90206427c0028f0e813314dc07c90c90bce16dc04c90c30012113400d8479218a152c15d8a1d0286427a05fc44d003602fa06cc01b2462557428b40bf81521dbc9534099a19200242268007017e432c04c909f01b241b40218f151fe1036605684d30bce036484180b910e103660bc8b6f207d026628b80bf2196432406c906d0a6e134c2f3801b2aba02643d390c50f4217242c2858722da431a06cc0070086036205fc0bf063b068484f40d981b23fc205fc3eb0012001c05f906d090e010e05e804302722dd205fc009063a3fc4058c06d2192001c00d80df0f5202c405f888521061edc57692411082040c2968864863b43242f680ad003621ccae54099a9a2026215dc0ad0bd6137490440d9803606045d9903e8013001c06c800921860c747f8846b072a5934a2f84ef0066293c97080cd0036037c03292c90ede1ddc9188763090a2df424782ba890b14b400d8abb022a05cc24242bb99560b0c85f867b014e0aea247c2c728c6464a1cac0070012036452792e11e3a18cc8bc946927521b3435f87f71b890c7600380d9149e4b840048139063a1a3c8bc431d81b2001c27780092186047e31190cc81b33d2400380808013001c00492e10103444c19a40098a5a0364862801b01023fc422f831d09520e5486484d1091e02a484f8009103e1de408f40098952036486280070036580421890c700123b040308b93207d123e268845f139220ac93592ad0862002400843958036130425b903f1716431a18ec0d9218a117c003801b2b72))) (q (ReplayFast.packedGroup 6 0x1304002905d001217a40058ff108fa00d658592d8802306c4002905d001217a40058ff10d06539c0a7400b805e2d12004c1b10032431c002905d2196002426b84cf218a432401a800b1fe200bc008876f246201ec8618477197a0f5c83680dd2ba101ee0d890cb0032431c00484d7218a133c8648035000a41740058ff1005e00443b887610a3a0f441fb848b1bf60612005c1b121960064863800909ae431426790c9000a11ec00590c3035600e6002905d0a3a06c400c90c7003641b40a780b31fae063481f4035800a11345938ff10016003e0bb90c28017026c3414009a19606c40048b271fe2002c8648017013a40fa005c009164e3fc422690cb0362001400583552185002e0bb80098012433c09c90c1219600648638077000a41740058ff1005e029400883970eea0a741518765217e003c03d81a7207e17b48418289219204cc96c90c28017002486781392182432c0d88019218e001482e80350016024414e90bf048a069c0d590b32106053c05a80390d064334861862707a2407c1fd878b0f3500e6002905d219600248678035034e420c05a81ab20da06c400d90c9002e17b477c903f0072430c15d90c48017432c0d88019218e001482e800b00b6431409b90c9002e40fc15d90c30a3a12ac0db413780b6431402b906d0a8e001482e95ff08f6110c8618fd50a3a242a01ac0ad015600d2048c009219e04e48608019218e01dc3b987b3003602444428035a17e1a64864400f8036005c0488136801304e486090cb036200648638077000a417400d867f0556003c8618009207e00d404f8017072a0e5c7f88683029e57fc862805b07a649b426d86370f66024485f439780aa0e5a1cac00520ba002481f809f001e430c09c90c10556432c00c90c700ee11341ca8ff100aa117c93790c5109a32f48364395889a002481f8017000a003c86190cb03620d56023806f029e57fc5c490c48013003c86190cb03623c6c78e8355089a00247f8809d21924b64260839480130134238845f2192431496c84c1241a0e040044355827243041558019218e01dc002905d06aa3fc402a802f014a0e5e412801086ab003c861813921820aac86581b1000a3c6c78e82bb218a016c1aa90c925b2130423e8395870217cc27b43558032431c03b801b10d10aee23c8cbd0765003e09c90c1055600648638077000a41741f5851d02863fc4007800b00b643140bb81b70956432455b847b121506de00c90c707a2001482e803d00360fdc3cc8810831b12bc478400f801e05de23490cc801f006486380770272430415581431fe2001482e851d07d6432c00780ad013e02ac864903f217e43340bb880b24223b34862847b048a17c485986330a5631020bbc019218e0f44002905d0a3a00f41fd83f70c4e12a414690b2801f006486380770556050c7f883d1000a417428e803d003649bc98e84db0f2e203c93f87b307ee12a4257903f0082599c13b809110d642fc00a8f0b001e42f20a1c05508d602944128006827306b4865411f816a420a04ec005089a118c22b8fd72186431404dccbd029d017e3b08823095649cc1fc85850c3659342f140378b3e178a00cc00520ba006481f805f097a430c28e803d0972432423184a9006e420c05a801b10d61e6c3c5811f07f9017ea1e90c3000a417401b9083016a006c4358793036e128c2c2815c806f006481f8037219605d484f85971fa2430c02f90c9013612a48538463000a417428e803d079a0f7c1fb90c5101e20ac4e4409b806e432c2cb84a2806f017c8648019207e006c2f38175213e02b40dc87bb0f1e026486180372575026605685e7003606e43dd878f08c64aea02fc019207e017c86584b902ea427c25085e9000a417400d83cd07b20f7c86190c50a3a114429987d680bf165c8f740198032427c02f90cb030a006484f805f2196005c0d580988033026c24480191051026e04d801708f602748b6409ba18a001482e801b002e026c861851d027241b40d090cb0ebe205c8f592470346420a09cd0c5000a4174414911922be1d7a02fc4890032001482e803500363c6c04f85e914ea005c0dc84a901361edc861926b0ebe431423d805e813b001482e8f1b00be12dc861851d07be458c45e84e300f2143409c81432a4900667f8809d0031050e865800520ba430c28e91e9164218b47ca8a4f09de39bc3258cdd1ace11ac2f48ff1027a427a09cc585000a417400d85972416420a02fc4e322de13dc0bb85c48033431c002905d1fe200bc00d805f0032432206ccff12192001482e801b005e006205fc00520ba06740d18b5d213d017e002905d1fe200bc00d805f01b213dc22680bf00c10366002905d005e006c25484b9096e40fc861846b0285017e279800520ba3fc4017801b00be02fe3b792111f7e430c3af9385218900de22b80372189005e86480a3000a417401a801b017e430c231851d111617e43bf80170f9102fe864800520ba00d405f90c7095a133c59a8b4c817f04e41eb90c9000a417401a801b006e02fc86585e709a62d3479a84a91fe245bc023847924a102fe09c8037219200140d0909f0bda03647f8804708f201bc05f814e8273432486284d1000a417401a8457169a12b43f690c6806f001401b81391fe2026c59a90c8806f11340c69385089a138c29688bd07b2001425484b70976) (q (ReplayFast.packedGroup 6 0x6b40d5953706da004c5c38cbf2aaa292c4f289a51d86274204bc5db0e964294085407d8dc6464203dc07b00fa1d2c0f540818646546203ec07d00f605b404095c0811f1d045f740818e4a1aec8ac407d8b4e01f4040871306ba165c39486d9015d020603e849d0b4e02042ea807b03d5020638987cd015e1ae48ad407d96c21ae4a95407b8b4e0dcc0b893270b2e0dcc0d096b480bf16a4a518dc080934d0406480c6807b3f5c2ca40399c2e154201ac1db0e2219cc4cf81e51a8100460ed8d41007e4b7c43b912110fe1ee436e801303b600d4339899f0456082c20a81bb1342265434093f90c82158c2db842b0022266a01ac6070c12267c11589a0805f15cc6b8402d8b6a0e0404381972c39008601380210435006e1be834280330ab433f9190802f401c3e290b080233a8420d400f871229b2004c009158a359496a86751c2e344a005c38d2321002633b8d64800b004400290c30016003c23b803d01b10016007844d000a417401e8ff1005e006c4d6800520ba147400d803d1fe2006486383d1001e00bc2268009213e1d848f583f7095e40fc0ba811f10d5003e01e8ff1006a430c235800f006a430c004909f0032431c002905d00363a5c28e89eb002e12a40e584ab04b5005e00d8005006a4174861851d007a0064863802d21960f447f8802f0012427c1fb880b0f161f3c3bc8ef1248a005c841402d801e00d4861803d1fe2002c002905d0036151c2a181510a4e147423589ea801f002c004909f08860f8402490c9001e00b486585f50071003e01a800e805b001482e803d1fe200bc00d80650d0e006486384d9005a00d486183d1000a417401e8ff1005e002484f801b0ede1dc43e7876107f2125430d85850b86593414081cb13f100b602490c90016110c0108035218600648638f1b1e3a12a4257802d207d012600c90c7006a430c1e8800520ba00f47f8802f003602a423395cb009212ac8d1876f0ee2179430d87cf00be59349399541219500d600583d701ba00d202ec7890d1900d601e8ff11e363c74866805d219201ec8368035207e11d4002905d016600f47f8801b248a1dbc9188102806b130401a407b80122dda02ed0cd000a417401e8ff1005e002c00c90c70036133c054847300c21de43c7805d20da32f45a184ec80bb006c01e8ff1219a11cc002905d005e02a4030876f246255f201ec00b0032431c02e90c9007a011c1eb847900de0374866846f0d0e01ec8cd807c80f701ec008c011219501ee005803d08f20f5c004909f008e01bc09e906d01ba0064863805d2192133c002905d0036179c88c92210f4e161c3c7908309ce028c00b403d80ba432400c90c7000a417400d90c3007a0f4423184ab0a3a0fdc408877d219a00fc205858280bb002c23d8009213e001478d8f1d00ba58ec89e80470d0604f403d88510d1e4ea425f81a12c3101ee8f488ef09ed0176002905d2186147400c90c707a200f4005847b0012427c00d805d027a072c83684f7016612a406b879b0f16433423483f680bb001455b905d21861474005847b0032431c00d806f1fae3bfc4f58021207e1114257873928ee27ec50895330cf60f6a01cc005290602042e9401782ea40fa005c009213e0674005401180120c72005d06d218a14e4002905d0032431c00d957d0f4e207c5c496008013006c0048011219202b42f581b90f6e01740048011219217ac00d80ad002e40fc01c90c300f612a40dc87b724820134044800b03620064863800520ba0f5c03e84230b6630fc0d1906d2ba214b411594fa80f7004400490c90bd602b400c90c709b2006c275405d8022432486284570032431c1e9926b0022432404b95f08073004400480992191002e0048011219217ac0568019218e1364002905d089a002c861803d07a212ac273882b101e57ea005c039218a11340088009219217ac002905d08f2002c7f84039889a004400490c90032431c00d83d30a6657c440d8765110900b601684f680230044861800520ba147401c8ab702ee00242f485b7036233542d7929a8073006486380770022430c00484d90072050c7f8800520ba14741e8801b089a11ec15b90c48073004486180090b6e0064863800520ba023c296805d1fe201ec04b90c5088611241f080391faa1ce428e81a3210616842c38d491ab9025e299800880f711ec04d405d801201ec04b805c813714cc8624097889a001482e9119013641b202ec01100ba025a04dc019218e068cb0580be812f3fc486180090362001482e801b02aa17a428e846b13de566c4f5408f811e41b404d90bf0d32433c155809681370a7404bc1a92181023e04b8019218e004486183d1000a417401e8077003602ccae8875b00f63fc4058903f011e42fc14c90bd049a02461459170811f074412290b303aa42f4144826e80f745743ba80a08023026c836800520ba002404895d124821edc00d807b011e06e42f28011089a006486380b1207e130427b407b8012026c8368091000a41740598019218e136403b801b1b02496c04f807a812314b429f80908137004404d8b271fe1026e00c90c700121364002905d0bd2026c04e88472105027634180470022113478d8f1d018a027486283d72c76458c014919b0a8a51c44f6409d9712004204dc52d0a660246b1d90c480f740fc85f82bf25b1004678e80111e36) (ReplayFast.packedGroup 6 0x345a155c6730503096c151855905024c946b642a38e060a0412d80f505463a9c15942a38ce619d4a908d208503025c12dc25b06fa0a0450b870325c219d4188840d26a613c4214847f0c22112a140c25b0ce60df212dc0f501d20a04151939b0716096a151c5750abe1a1c1b2855f0aea1a1c1c582a284b70e64339825a85470a8c2af939a8547316c9bb428181ea220c55b858b082e1bdc28585090c8e05da13ec0dd0aea096a07ac03f05560a0413e80f515b2037c16b817703de5114a288365019a498a07ac09705020aac07580f484fb0a8c14082ab04fa0b5ca2284110e0619dc984834084fb0a0413e828105460aac1ce8097077219d42b38d2085470be4140809705450a06155867305f2197c07ac0f505010aaea84830d0e06025c43242a39b26159c51f4281830a159c343427d812e0c1a12dd3eb01b908ce12c801c8423037c05941fd8e8a4e2a0ebd2e90039074638a91510b52128a04fc197013e27344e780c50cee25e20e5ce6909ea1c3ca728249234106ee06f834c832f027c0cb89cc81c7038c8d941b780621c120cbc1971c2e25e433b89ce832f27444e284150cfa082c4bc418d8cea19cc01f87030bca1cac0c681eb06ea06dc501810b017e4f040cb89fb25be0b84aef89fe836f06341ba85e503d61c54339803f00f6079451585bb25be4c4c43d86690ad61da450882d90f86004a0c6c03f031a46f433b8673036e037c38185e50e5606ec4c480bf15dd06ee01a8e17010e273458c92e92cee277a0dbc6750ce600fc50189c501be105401a81ef1eb1065e56393c0831b1b7401f934e803306140c681970e8e3b5c4c1862d1316112432e842f1f7a43c448891b9068e00647728990803325ec4bb89830dd20e3400c84f31fd1065e2d68fe8831b1d1c0c685ab07021b24769418d8da6186c172838124e216bc0c684f3010e46ec80a953c831b0e0430d81850bb2107c7bc84911fae4d2a0c2c9f5030a062633980dc830b19dc33a897d1c2e27a20bbc831082905c61768408800f11ac003416f8c2e08ca0a7d2030375050e19b89d4827b0ccc73f41398a1e177209bce171de904ce4df81fc823f11341ed4119812e0372087c0dd1552037408580c514c1040e01892de81bb58bc0818c6d01ba1c9c68140dd820631b4160874d01ba30641b98ab91a0200fc96f8879107a09cc66b810f0d76046408f8cf507422e8a08cc87722422ae48e183e7070657b4678410f8e9a09cc66b83731bd64ffc0878cf1196e331a087d59f023e33d2081c1030762043c0098d02821f040c5d480dd18320dcc38a89110e8a2ae406f82bf20362cac352867f1aae07bca6f84c3052d040e0878c6d2372040a087c0dd073e3062081cd0301ba040c60c40dd821e0374b308ab90722046463681330fb64ba40f781370fca1fbc45682572c62563209bc1330fb64ba40f7811918da2ae41c886e701ba0b2409b4133823231b455c839101ba44843f181330d0e4a2c87a8cf513e20d249e84133823231b48c780dc82332ae41c886e70592243408c87311d7a138409987db237a1f8c94e8803060a4474982956d03ae0a6c13e866b206504ce06e8119027227c455c8ebd232652440668cd70b66233c34385c317fa33c208ccab905fa0d3c4468893237a1fbc3e58119223a4c140f79599026504e655c8ebd0b6e4afc67a928b27961a1a09bc305043a4c6206ecab91a061b741a78c1d00621c1443c87ef1eb207bc09b8c6d2c5e1d34b188257115a0e0c06e41379572340c36e834f183a00c438288810f9621e43f78f5903de0e248c4930515b604ce12b82ad16ae2a9a00cce5300321a9208fcab90b7a1a1c2db8e5f146d043e06f8b2a8207043c081962e821f2ae41c48c1907060b640b295ea82072ae41b98715042e040c67a892d057e3bd4a6f41038b6e157c51b8e5f0d0d03761988df281b31a049ab40cbab7a1d341bc8e1701964f0498480dd2cc6036471540ddabae0e9c82b40d985820de4b07816f03125ada065c4f72bc5031610595c6816702cc0ed86730cea2d7c70b8b38817f3a1c08540b3a8722952058c505140d00761ee80bf003a314405880b2803b02fc00e81bb0416031200ec0bf1c0e00749d4942d06fe043c16540c78662352a05fc0c718a202fc60940c7817e002460b91130ae2272a062ca7f0cee313a05fc0bf18a2305c06289cb0aca4f2c61d40c5817e444c62840bf982e15ec2b189cb233630ea059d113139502c617693cb0012156c61d40ad8382032a051ce151f7611547d740a1931e296c0688acc811f023c538409f8ce6273a04ece4f27cd00d601a8011802202749ea899f012e028405693d5013e267a04ec011013a2c0c04fc097016102764cb89a527aa267c20a867d013900464d380b3132e028c008809f134a4f544cf809728a1027e4cb82ed013d02ce0ed94090c61028e25480a3133a025c58140a3934e028c5aa40b1a796028201ac1db006a19d44cb40ada7aa267c01a89a70022042a051c011132a028c9e589a4815316ac41340a3a7aa15d44cf8097133900469e5801127aa267c4f9916b132d02864cc8af91335027e33c899e802300444d2409d841625d204dc3a10752004a04cd58b0c5d025e04b874b038225b204bc1c101be4ea404b936d1cd21ceca0182ad04de176c34992031f2a539410881ef046e09141218403034e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d14043807300ee01d40e8908705163ae20efc381291605d47548745232a021c039807703be23dc4a88925126a163c42186790f8e259c955821511a5077e1c0948b02ea3aa43a29195010e077c0f389190cea25320f3c74500e601dc2c685bb10861efc3e3889103ce238c955928911920cbc46b41e780e601dc2c687bf1122210c3e385bb00ea3a8c75e91b911a9077e039807700ea23fc4a3801d0012462c75141758e8a05d20e3c1a322de1b4c379922f094905d60bf83810da6057c394416782ce0e04497815f80ee01c403a81751c5e057c72141759d52511c38a817504ea3aa40d180751d060e4c0d38f4e82cf1d1c03b807100ea059c75491f11c5e3d2c0ba925f034e3e5a0b3c13901be51d40b388a90cfa54844654167925e2cb40b34179915605c6373954c82cf0dd40e381671dae0dd40e3874702e205e4475856511c905e60bc80cd2c09059e0688179115e025c0b341c7912a19ec04b88a082e323e444d892711d24aac3f887d916a246dc46c416781a219ec0bc88ec827325a44b781390ce6259209cc097027104f633b896e827325a40f388a502ce23d409c83a324cd04e603b807302e204e44b4894f038e24cc2c787bf112225cc0f388a502ce23d40ef8941027a237ca8f83830392583c0f541df827225a40e385551265059e03b807302e225a44a781c71266163c42187c72556059a0e3c969038e05c409c896903ce229419f88d1129e01cc03b81de83cf04e40b88969129e01cc03b80df11a215b449995f912e6077e2c688430f8e4aac3e188f4838f57e44b9417992be4aaa0b8c9690e2616a44b7867305ea25920b3c0df11a104e64b4895a81ff01141b783a125d50306136829081031b5c527404581020b0c13180c11a961cdc3a681210d4a1a0c7ca80ff049a53e402284f508f6086c011947b0a221b04291890e81ff0b2c060c0811a960b0c090825504a60c641178e9b0c92191407f92eb038e1c940ce89030182441a07fc1a9033e1ffa040c2c30e9a1a7c0408b65074a1a4a040c2c302720ec416187371a9609c40b394c32cce03fc04083a723b9020611d82c30e9a1a9423d86930101059e0908eff058604e6165824c81ff2bf401f90e3209e43747b5829919362a0c57d87d50fa6098495a928704d2001411d8437217103ce01a8259013d038611980b281631c54403407f87ae4f9a014d2490a0a39341c08053233603fc49e806f00fe03cc07080cd005257a401280e5125a06ec009813902ce02c44bf83d709ee08120b3c3af170e3fd423a90ea827306146388d0f19f62eb43a48b2e80ff141438986bd0a3601fc0d4809d835a1532014c0290e2e0bfa014d4850b66233c01285050de6540c1eb80e10ea20e0407f893d00a61b5c01480b1236207a4b0e809d240605c207fc2bf249205e41c0814d052603fc01281a50272014c8cd874503761c5c07880e100521b5c13a8363234a08d4a7c41399f3e465207fc74d058204e2029c0ff00a603920a6d323052d04e60cd89a881ff0e04029892d279603fca42841101be466c0128505290657a4066801316d632cc5208bef1b721d246e740ffa7962dcc1e28025002502c601494432ce9014e01287110e2a2dcc3898719180a127c03f83af0a0a1bf43498620804b014c01281fb016103963a69194804b009402980e505b61c0428286d701fe090c09c83ff0e2e474a09cc0ff00a6079c07280250486053438a809300622bf4b1c8138829b16cc38082db01ca014c07f85fd048e1b5c7e183e32a66053436b85b30e020b6c02985fd1f8654cc9aa84f6829b4024a6f40ff80a6039428285b3157a1b5c38082db233603fc0ef802507fe4de209cc9b10cba512207fceff0631024e7c58247070d00960298209004a1b5c38080530a0a077c21d850505b61b5c0128ecf0e02014c07284230b6614a407091b0804b014c2828719157a024c07f802502720c6411c8093244a03fa09cc23b2c9d03fe362870101fe06b411391808127110407f81ad0a0a014c38c8abd0d8a0b6c3808b2503f603ba029d19b00a65214200850513ee49240708029045a14147f382db0295014e02983810125014e02983810a0a1b5c380814d02720a8407282db1f4e18640f493a0829b04e42828053190a0e0416e40538272141429380e505b60e0443e814d0e2a014c183414d8e021b5c0b38fa6827304e416d82e11f4e0e0407282f9029a0b6c1708fa70272185c9f842f98126186209cc2db05c2053438086d702710b860a682e10a0a1c6429142e185b61c04282854f1f320f5c22282e1035a03fa170d1151f4d053607282db0e02141436b811b290a01440a68849084600a40f4961c829b1c4c4e0814c85bb1c54183414d835201fa072c2dd0416039408d814d0c65039616d82dd1f4e039434742dd8d8a4bea0f3c70103ce1c5c8c341e78b660ce416d87010dae0b844248fa7119e141403480e10052079c08e95dc85b70be416e82db01e24de2183c2bf00de2d4a17cce9705bb0be416d82dd00520f5c38082fa85f30b6c16c838100a50b86602871f1e590aee54c82ba85af3994733872885970dec12092eb06f6090468a42bb9fca04d483542b7884a013414b42b3806a2ac404f42aba02253ec1f24281ad4e3e8212dc19f29e503d612d82811a7e03d2151c09729bd0a0612d82a30ab20a0415586792a42) (q (ReplayFast.packedGroup 6 0x2bf202fc07100be01cc33c892080e719cc038405f80e219cc03880730cf6256445f805f02720ec400980f50ad60094498407380be04e41d8801300e621e4081816712e101ce06f883d0fde16b4038807300ee04f433d807b117e253440c858f0dae24c2038c09100e201cc03a817f12e204e402f83b10026040c43c87ef1d4623cc41e896100ee025c03d92a312b1024602f81390762004c038807300ea05fc4b8810310f21fbc75188f305b220f44b086d5007e01dc20a809712b216344a6816d241e2b1cae090970626080a038c17f00be04e41d880130122218443d8103036e259c36f80f5065201c402f93530fa224542b78934812305fc0c3832902be05f4038c05f02720ec400986ff007e01dc03880750daa480c0ca871505b2026425290df012241520cac05f007e01dc03a92132726437a04cc7130c1e02647ca92030daa017c09c83b100261bfc01f807700ea0b6442485150942077486f415f80be04e41d8801302fe061c194870302be180c35386ad036e21e43f7883d098e04e4039807700ea259ca9d88ed00f625242c78ea51256501449d415f80be04e41d8801302fe061c194807700ea19c433b867f032a259c45d815f10f2040a0afc15f027201cc03b80750fde20f475188ed06e601ec4a4858f0b1a24ac4968954832b017c09c83b11581061e03b8075263e259c33b86751186385c492417f80be04e41d88179802605c6a6080f482cf017c70e80f48273017c0b38171007e04e40bc933b11b504e602f81bf027105e602f8167020600c40b8813912ce3f2c0bc417180be00fc09c91c900be00e40bf807100ea05c4b329171209105c69d4805f007205c403b8075080e129c13790de82ff017c03b8071007e105431984b725b241520bcc7050dbe0ca20b8c1670272017c0b8810302fe193c0bc417f8cf60cc41d28d4b118505e63a1896682e3059c09c805f037e193c46d86e1007e1c1402f4167827221e40b3817101be1fbc0bc81bf00bd05e602f81790b5247dc35d809b2bd905f633a891a82e321e406f883d0fde05c40bc8673027905e695988cc82e3017c0df87150e9a01cc03b89490b1e57dc495416782ce017c01c95c282cf21e492581668197025c06541678fde46f4039807501be059c955835b1189059e06f805f00ee01d446388d5277607bc31991c9007e10549b484b721bd04f60ed92ab11e504e609c8097027a240209cc8ff00be04e444c856b01ea466c47c413d8ce6241a09cc57900bd041e5899304812b01ec55f405f80be25bc02f8107012a2302083c05f0279025633989651c2e19d4491405f8272059c02f408b81a2002202fc05f03d6022c04a833900e601dc0388f7f2096077c849408b812a022c02f807300ee01c405883af020e05c447b88d5071a4264828817d02fe1d1471594811a7505c60458095020e0ebc058807300ee01c40b888e1070a4264828817d02fe1d1471581d082e3022c04a8107075e02c4039807700e20e2484c81df20a1041e039807711c6242447f88d707224b6c3f987c70f7e224c2c691ab251623f42db953111f5025603980950b6e041c8dc817111c6235c96d9301251105c606f91b9020e02542db807300ea05e44638171118905e602f80950b6e041c8dc817901160ebc0d38073030e007446a838d1ede42440d9834b112d061e03980752a9a4ca437186e703de07d4194920311b505e6039807502f222ba083c08b012a069c4ae91b911ee242475486d300e601c41d788e1070a40ec3a2818720fe06cc45380730696424204ac075038e02540838071208e05fc7a78194812b022c02f81e3012a22dc2de93cb1165025604a805f0116078c2de87450cee0bfc49f41e3918619dc4b841df82fe06520e3c05f05e106560be8910820f017c178807300ea422c3a2805f0da610b4754807300ea078c84481070bd6061c83d4107916e025633b89588117017c369808b012a01cc03a872b0e22037c3778195038e077c7c18271085a422c1d687c1033e41ec08381e31e26129c84485850a0e17ac2e5800912721e842ad8b6283bf071c0ca805f0dde1b4c039807504e2077c38880df0bbe4c4491e84a683bf0ce484241c7834e08120cac05f00e601dc03a819504e2421a0cac05f032a1cf438886d302fa05fc394419580ee01c403a82712089017e02f81e7038e2a9410293cb00be01c403b81c703be2a940d29051034640dc0f390530a6e06520e3c1e703be285402f81fb085a071c102c1a51f05071e1c0842d00e201d471781a52082520403a8071085a068c81a90471c5e45bc0e390430a7e06520fdc1df142a4d8a0f3c1df142a017c039807100ea069c55293632071077e1c0871529022854251805f02ca2a920e8c9670ce625c20cac8fb12860e2447541758b5206540d0927680bf0e0436981d10e7a37ac02f81d10e7a037c0ba8ea9010e077c8ca81fb03ce19e448c41e780e601dc0f3858e83f719e448b41e783ce19e446541e790861f1c955867911cd077e02f81d10e7a037c0ba8ea900e601dc0ef88ed1292233495587f3232a1efc2c7892a83bf017c0ba80872b7a01cc03b8075094609d4843405f82ea07441a7873d0e563aa404382770da6022c039807700ea017c2518187210e4204144908f0756088c84c41d182ea021c0ef81d103ce246c339892083cf19d433c896083a3) (ReplayFast.packedGroup 6 0x3a435d86b305860464369814b00e6098c0f7825110ba0c9c35c809c84c70afc35986bb04c621741218de9023a39f41938129033e3b1a131c52d0daa1b5c36c825114de3bbc0af414b829600fc130cf1104863e220a5c0e902320b0c35d86b903de094442e814b1fcd04661618119057e1b4c36a87e0846b014442841899bda381431f8e18823303a435d947881d308fc07440f78e461c9440e40e9847a03a408c823481d314b40748023003e1b5c36c80f702bd046635d86b91fce04740d68e9e81d35a4cadf40d5810e1c4c06a40dd8b760982022c38d0fca200c44691771ea60ed475e934d055202ac2e38226804b01143168024808b03a406e80450ce6341a022c119008a1c9c0124045804a02bc06e8045016f19cc586404584c6011408c8025015e406c06e867f0ce62eac48980b718dd01160228d0d01d20622131d1b90049098627e8f2a82330094057962e816f0e3416386e30c0a3c1c6ab888d111e224c0fb81f10c4a46f443787d90fba1f2c3209193016e55cc1db83d5024614f402f40e9815e0092022cee5004b098401281190c36192c02294de804b098c01280dd04d20bf4074426984c20374129c2530215098e012810f01b90096130962d0ce633e4012856b19b5009632580250abe1a1a0c2d2f503620e244d9404581ba0114632818484c32abcb288aad021f037c03840e981d2043a12ac1791dca35ba03fc56f00fd094e086801284770e04a50423380420a02117c67904570c44195420b834a590208dd401056d03166ec937311de03aa057c0af0e8a3ae4121914a815f1d1434f862d1dca1a4a04dc0df009901c63c8804d80e20dccac7804c80e31b3497d404d80e2026c36a95bd05b21c5452486110d960dcc98482bf04160a5c02684d502363e6204dc0712b7a032c11580c5261245ec15f92fb0416446c36586bf0c22252c1b98297088a01342a981a92c1901c697d80710c2256f45c1922880e31b3430786bf0d9602bc0f287152b7a025c36a9173045e1c7c3a285990d260ea404d823500e108be3078cff03cb1cfc97d86cd0d7e07941d586b483cb0dccac741d78d02003a0dbc1d70165036637180d881b71c4c2d481e507022b1c06d4191abd2039a0b8c17102df358c6c88e1702de2b5a0b8cd230cea36620b7c6771b31045e88285e92161045601c80e9002503c69ef8115191a03c4655814325e504569788c891916031454640f1812e4bca074c73f236e025ca6080e901ce4b82074c0e7012e53044328337203a0b42073c0e901ce0d442f081a91d1503a674380e90e7e502404b956681d3039c39f946101d250b420881910896460c39f86990e0e1c2a074c73f2812025c27b869d0d22045407480f100de0aac54f4115822a50240b78117031d05be1468f250c65045e39f86a12905045639f825b01cf1bbcafc86fb00261afca0e93aa80ff15d4004406b81ea01ac3a58513022e01fc0b8803125be0454035809701ce537c2b7836a81cf00c4073407f82e201ac04b803125be03742b7857b1ae2290c47793552cd2319403f411782e201ac04b803125be5484545811500d600c407384f529e251f4a908097297654ba08ac17100d6025c0db86df00624b7c5e8406b81ea00c496f94c100d6009408a87d1022e15d4578867d1a71045ea60811500d606dc36f803125be045c6de857902dd045e01894c100d604543e8802525be045c667416f948a162c684411580d6009401881b70dbe4b7c08a857502de40c418f416f86ee037208ac3151b7501ae01881b70dbe1b6c96f870328be17345c78115022e10fc2e7816f26ba4aa435c86c703424d7c035937f2a8e120c278842680bf017c3ad422780be219a112c05f292d088e02f88148437017c281421580be3c0a104c05f1f8d081602f8d808407017c18741ff80be1e320fdc05f0ee5079e02f8bde83c7017c3ac41df80be20220eec05f24a5040e02f91de808b040c06f804527aa07d43398aab057e19e409b8cca808b037c9ea86d70546040c0fa85af0e96037c0ee902d1c52077c198804483bf1d2c71493470ce619fc60d800f18dd077630d964d2c6d040e30d964d0062037c0ee810310f21a5a081c6ff0242186cb26803101be077443c8103044a17020eed1bd27aa19cc974867b0cae306c55580d10e2a0dcc4968cda83a32a444ab8ade838f1cac0cacee5015105e60bc901901e9061e69486751b4d05fe33c8c7882fb037c59b41778cee369a0a1c20b029d02a60a18db3015233cc0bb82ed1b562d1c0be4177973636ac04b81431b66357c6d28177146240bc2aa8d8482ef050c6d98d5f0ab64f2c6c2414382862b9c33b8db082872e6c6d58e17173615446d540a9815228c42bd85770aca36cc6d28ed71b0902a60548db3069640bc3878d850aba3692054c0a91b5615bc2ba85631abe36946c28177073607fc2eb40a9889a186c0a18a312a5215ec2bb85651abe36cc6d28d8529ca1bcc9aa80a905f61014222414382fe050c19d8db2828715bc2ba85631abe36946c2814314c505fe889864b1b6505f633c8d2e82cf059c13f82831e71059e779827b1ded057e0698e64827b1c7439283c710b9009e013826e827318d401f866481331b9c96840919b9e02b46dc4077812e4e6203ad5f9017d01ce03a8a470ce619d40398a4080eb1e8c4c740739c2e2822038c5b921a6))) (q (ReplayFast.packedGroup 6 0x1ad4051819d1db1028e061809d010203dc051819d1dd9028e04e8005018613c427a844d000e028c0ce8ed0814700cc07c80a7053a377410a877709b21e1c09c8129027e028c77180d30a5a198a094c6d50da61b5c30a89370b7e0b5433340f788ee067476e408188ee113400280a51e2a3d7c09a81a9254e3e44b1a8776800f0274061800501ee3d5c0948ed5010213d4278814508ee3ddc003877703521d8c3fd8f72828b1b5c36a86b30da61ae42a4812f845e03a2040c0250252027439186d50e3a1b4c36b85fb08d6117c0408f771ef608d40aa4129833a03da092c6d30dae4b8429680d2823f155c06940f78d661ae42a68f851d12027406186d30dae03dc096811925c2054c0a8844d030238d4922876f246255740b98eae81ef1b5436b84f509e6107c012846b1eed027606187230d661c7436986d70d72384407b8ddf0a9a14dc08c80d31bb6047c970809d0bf5047e0698ddb02321b5436986d709ea03a46fc81451bca17a46c683370c9503de06180f7023b00146fa87250da61b5c36c81190a5a034c6ed80bd1c263bbc6eb82971bd20a0c577811f09ea009208cc6d30dae219427a8a0e81ef37e470880c30e461c7436986d7027e04ec6f285fb1bb617a406980090a5a14cc28e92e11c0a11dc70040c3800a2aca051c0a3028a04ec73c40a39caa04fc728409d828a37e2047cde90c4e380203cc00502ce38c471382791c59014601286d700fe5a0a013c7230e4a1c7401281bb2606009c296805101a62c8a013c6d50dae11dc4284005811e00140128079004e028c0619303013a380434c80f6813b030c0cd82491f02001404780c304924c0c051809d0049030e051802700f2001415f8699018638147da8245024a0462061c027000a028c34c8079004a11640a58e0c814701e4097402780f2009c11f823d1bf1009e0518005011e11240518027000a009436a86d301863c9c15f8afd0cc22bca061c129018601e401f8e148187028c03c8005011e1b4c57e84490311028e35b86b30ca24f8c047800500f21c8c36a86d30dae08fc11b8e191c2a37a401f80a30996107c12e8e00814700fc03c808f000a138c70486d50da65a6c7dc8e011be2189c3378dca80f3028c0028723011e030c265969b09c6131403c82bf0445030e36a82bf1a75028e00280250146117c7dd40a3800a11d40124027800a009404786d50d6e1acc36b86d904ee009c0108245280208dca1984470145009e13b808f004e0474061819f2c76088c7008005004a09462348e1484470014047819f2c7600940ddc47508d63eba0cfc0c3000a00940cf92d90147028c0dd924f1c0906ee22984611c01067e7258e3f08c2375a061c23f0492066c35986b70caa1b4c7c486991e4e030a0cdc23f000a023c35b86b325da112208ec19b023a052e1248f80823b066c013811d000a00940a58e0d1f6a11847e6419b804e047413b8005004a0494429814b800a5a6c00283e500490496002808f0e46599c09284e32d361312092c2491ef60924002802508b23e2208ec005004a023c39186d50dae391408e8e3b083e132c2648e3f07b2116c21280471bad0476002802508ca392a07bc46d08ca3832013c27701ee0474013814a8233009439186d50dae3ed423284731f4a04947024027800a0094013811908d23e920a5c11d1f76009e002808f004e110a08ec005004a0474230845502323eba08ec11d025f3854094c2491f11049620f83c313da011c511411d800a11740124119800a1b5c4f6826e81ef01e40028025011e1c8c36a86b70d661b4c36b80f7083e0f0c2658119023a11844f68125047e011c32a9583007e132457e86991e4d04966f8827f1bd103de03c8005004a023c39180f7024a132c2288118824b001436a86d30dae097401f811d9e2209fc7a841199e0a09fc7a340f79e0209fc7a140e9942e56a2002c11901ee001412480e9024a379408e81a3025104760028249024a03dc6f2811901d2595408e81298256377a092c11901ee00140748129024a04740968e78824b1c8c3928e55032604940d18e788253046407b8005026a03a208ec7230e4a1b5c36c81a3108903a6124808f01d209847768e15023a179490240e98da601cc01882c310b9001607b86d30232113404786d51f123b540028df9014a03a403992bd00621dd43b2864b0372157c50f40e99bf23b5439187250e3a1b5c36c80e9025e068c42282d6800b3e2404786b70d6608fc00281291ef618ec32a86d30dae288457e41298e461c7436986d708f6120207bc129011e1c8c35986bb0e3a1ae40cf81a1033a066c12d83211f0a166c0e080f682530464369823d077e06ec35986bb033a3bf208ec6d30dae219208cc2c30232004c01f958682331b4c36a82bf294103de36a86d307e903a60748e88813b11947bb408f85861b54369808f057e1f82047c11d011e1acc35d86b904620274b3c40e99bf204a476a408f823203a436b82490296023c3258223008603da111cf890446094403694e084a31b5c36a86d309dd088e35986b92c4d023e07481190492052c12286d315fa0afc39186d50da63bec0028f8900b218e47c686991f02023c11082511d120c047b981ad033e3e1476a9239044617ac32e8db884a314b436b804302bd052e35986bb0ff90466161811901d21b4c0a5807304c607bc128885d023a) (q (ReplayFast.packedGroup 6 0x5a4c2ca40058da600cc00f80730006001436a86d7004e011c02880411cb2189c73481328083001c02087230d661c7436986d70db2388c0c087a90086008c03180ef0bf62192028c0070e461c9438e86d7164606040218eed02563a72023c0070dae39ac0c080431dba04ac7484027800e001438e962a803f0154001c015000e1c8c392871d004a007c0a38003164611742348e6d004e39aa001c01f002a01440028725008e0d1419b828f04ae000c019867f0e461aec38e86d30dae1b640328b49179203c416381250bf616dc0e2958f1af61cd461a4065823e0092028c247000d011e0018007002a007c0a38047008202240328b3100a1019659880a2808f001c00a801f028e000c39187250331007e04e80038066005400380050e4a1b4c36b86d90292091c8b0806f1fae007c02382970006028413780788007001439282970e461b5438e86d3164639647308e6b0006189c1418af68067019400a80070066052439187250e3a02e406080bd23da00940538b2281830054003803302921b4c36b969310c902f627a95b08173001c39186d50d661b5c36c86b900622bd442e8b711bb23ca474a91f9004901960d080338e461c940198065019a02e40c981a300c502e602a8065004a029e2b180d280cb005400387230e4a1c74032809d028e00fc591409d800e1c8c39286d70db200f2032c015000e01940a0814725c901960198007035a005400287230e4a1c7436b8063027a00c40218b2280c7005400380050d661aec0d692af027900ce00a803300ca027436b80070d661b4c35c805500c6010c2a680ec813b1b5c047c07f0049019636b8015000e001439187250e3a1b64032803d03860cdc00940658066030c00386d50d661b5c35c847b0a920194018864b142d01967e98fbb0a66034a031c7230daa1c9438e86d70db22dc457a8b2280671c8c38e85fa802b0054019800700da001c00286b30da61b5c36c86b910ca14b40af87a9017a153c23d8ab280ab01b400340339f120094019845d1ef500ce012802708d23dda013c0070daa1b5cb4c40158daa1b4c36b80c309ea13cc0128f89083e3ddc01f83ec800f030c00380150d661ae4a4d802709e213d436b86d500a9005600280151bea001c01386b30d761b4c36b8e69013a06b46ef8dfd006637b4193830107d2048415387d50ff606846f24033802a385400380050e3a1a7c0d6809d00661b5435986bb0e4a1b4c0d082911bca0f1c8928ff3247e00c40478cb28067009c0028477156500560038027089a001404e80c308ee06b400a8f911ebe3a44053812d254e1ddc3b181a10ff63b7200ac09d004e00140318e85025a001c0d68f5b00661134032876f2462487405c8f171b5a005408440b9800a0274742871d0d3e001c0d081a705223b44755912505fa0c92031c033000e009c0d6844d014e018c3bb87630ede48c4053809d018602e4060829d01d204b474640c181820ad2074c0050e3a1a7c04e8007053a0a647468f3f224a069c17e87571d650306002871d0d3e09dc00386bb0e4a563c06040b98ec6001c05c8f1f0ff6068476540b98d761acc1938763014e00cc013844d053605a415c83b101720484096885d1d1102e63b180a7000e02e43fd91fb034239e205cc277004e13c4002824f2cca38dc13d91711e7d02760d58006804f009c07480250172117c238809d09e63ed2013c025017211d401380c281d3001455986b30dae1b4c97086b9000e009405c845f01d2153c23a802681d3049436b86d3149e4b842a38e6d02763dea05cc0c30172377c08e80e909e604946ed813b1bf103a605c8ddf004a001c36a86d30dae107c700845107da38142a380f48173009407c80b904a2380205cc0c30daa1acc36986d70d72107c27992e1024a153c11a8dda813b009436a86d7083e4422003c6d50d661b4c36b86b901860274003802501721524884841f09e64b8205cc007004a027406186d50dae02e4279841f037502e60038025013a06ec00380050daa1c9436b83d705be500408d80510147049472c4081800a56d2003c007018613c435c86d50dae1acc2a484f500ab1b4c0974007889a0274061800508ee020400380551d223eac7af8537014e044c0d280b91d6d01561c186b30d721534002871d0d3e19fc27884f50daa1b4c36b80551fa63a74074822b0a6e0fcc6a9817922460b8a02ac6b90d66153436b84f50daa1b4c05140078d661ae4040854d018611dc27884f5000e1b5436986d701ee01547468f910a6e03a408c822b07e60cdc3258d5280ab1acc35c80810a9a001438e80c30d3e11dc003809d00aa3a447af80a7025a04648fd833710263c8a02ac0c3013a11dc04080f70e3a1acc35a86b90a9a13c427a844d00aa001436a86d30dae00cc0948e9d1eda14dc09680e90456029c14e83f300c23554004876f0b7e07ea094c0c308ee020407b86b30d72153427884f5000a1b5436986d702523a1429b80e904560fcc6a981358062192a094c09d0066030c23b808101ee1c7435986b50d72153427884f5089a1c8c36a86d70db2029c14e8ddd109e08543bb827709b21e1c09c82330cc63c242cc862706bd03de35986b90a9a1b5c27a86d50da63eac7e980a38c4603a2040c005018611dc04e81a901023da47d58fd31f3637743bb87630ff6067477440818186027438e80810d66) (ReplayFast.packedGroup 6 0x32ca056d1211d5a02b4372811b06ea0dec0bd820f13ad04fe2f285b70b7a56ac72f8d94827b2c4403b4107820e480209dcc57237a09642d480cd02ae30fca50413981be2daa097c4192a7d009e0138024825b148416f41298cf2287a092d40b015e049409493b902163252094c17919310496a058c9902862a3c33b8c96823f1c0c05fc191017d0476a7281708007000c1a9411b8006171208cc0031bd5044e00188188213000c9874105800649c2080c0031c3d03de0018fb081df000c76d40ed800644ba075c0032b8103a6001959e81c7000c9ff40d380063f22067c0031c5103160018fa28187000c0f440c180061a6a05ec0030da102e6838801c8163000c8e240a7819a0382050c02d0e06094a04ecb691701020e014802501d6020c13e402d805a004a044c003083900b6528802d037e00942bd80c5136e033401f92188103000c8a1405580f630f2019c003039a1d3c1bc8041225e021cb5e9447034a514cad6402d867a06fc52b8025067a0b0c1bc857b0aea00d40e780b2804f092c22e84751fed007e00f9113004e00cc016802513b602742b28c9080871594012403392d2007a016c01f2796007c0e5801f12d2009c6488c9d006615844ed4027805a009c00f80df015e2d62016c0df004e010c0168b048087000c00f804300aa1d14897802702f9015602182fd003e071c1d8871501620afcb1c84a28087009c33d80df14a5009e0138033a226007a013c0330cf6015402185e50102007c04482c7071a02843a48fdb0b6603344678026811300b405c4043814e00b405c80430b66029c0408055003e0b1c1c680890e8e018c5519193019a23bc01340898112007a021c0a7005a007c06080af008602f46ac40c1805a02040508bd8817b007c3a385af00aa020403194908173010c00f40a78cf600ce04e803280f30b1c1c687de8067007c8dc8079006635f4040872b00aa0ec45ec8371058e3d4c3f287d9237a20148c98131076d00ce0408079014e0e040198055005a02e42d98561179635fc3a480cd0cf23474043953c817302040508bbf0aaa2f2a054c5770049029e03c80810762007c56f81d1013a04147b791b914d102769e5801e80f3007c03c809d1dae2b4204ec08100f200b4534838d058e007c3a385af1546015203cc0330006007c3a385af01020b9403c80a71f9219cc04e40a79a5601e60408079030d015600f8195014e261400f8a2f00aa07d4ab294db013d015602a801e814f02f44ff8e17145619cc51740a1871a02840538a0d0152200c44683b70bd23af2054c38d237a4eec8c980a9019a033c0d880b9076a0a144c28e0f13fe02f633a8a2e817306d440288010fb24484ab988711d7902a68c980cf277600ec0f7889d071a1b9c16390270aaa0edc0ec88050fb255cc02f84ff296e187c3058a2b240628b2053c38d0e9246a440287d9024e55ca050c38d128a0024514855b292203443ed91bd091e4484401934d1d7a0ed41db82a909c202ac1124089815e367a040c195003d01e61c0801f0e8e16bc5878041188900ce057801e805b46e400fc01f00f205e4054401f806601e400980810cee020404480a7014200b46228e17003d00b6050808900f201ac43c91bd01724ba412c81ef019a2d2c20a802c8173028406f808901022d6470b93fa814f02241c08081069e0b64339801f0146037cb5240a38006021c2da82d90e2a0e044e98f7d029a05941d48100814319cc040408980060224ae08a7c811300cc548807900624bd403588810f964c1405588b5001e0a7c040868503b90206044808100f201ac44087cb10ee448443f87b910f21fbc8de803105fa1b740198ca118922b8c982800f235e0abc15884e101be02840ed827925d1022600180812b81011e97482c9008d02060408da7011216cc0408033280e037c0328ca1013b0e046248b0f03b501961c080871356037c16c96a52a660a1c20280648113000c0448f3124e20e0403c806b10f220bc8de809d01be028c16c81db2d4a356c58e80e2814701e400e856b1859027604093a68113020404e80df011102861c4953b06b21ab416782cd02ba1ec43d7878903be07fc346805b0c8502761c0807900d621e48de8259019a2d2c0198079013a05fc64f409d80d621e43f791bd00621b741c481850e3e2632044c08100f200c40198b5916362c6459b4081807201e2019c10d0152037c019808101122d64622809d005b01e401f8da725be46fc7ac8879019a07bc3f7802d27ed0276019808915c200cc0bb8089837e01e2040c079037e000c0408277069e00cc6d393ff003d0206001803327fe1d52019c09700f20434054803f14ce07ac0199611021607bc4f98f5914f100ce03c8a6701be00ca03cc0791a5a19d46d74079932636a470b8ae480cb000c169808706ea1c542da84252886019415296a513a60532032c2d32a7e1092031c38d0fb646f489088031d7a4cd41db4055815e28aa028c3f10049011e44087cb10f21fbcab693052d5a54ea021c0af17b501060018b3c80674ff40ed4027815e35fa00fc675156a308404d8d28802b1eac3c48203041201641814007858e0e3437090270bd22a82002c0ab03b9000e0408007002a091c06180050006001c03680d30a5a0462002c0070e461c9436986d70db2007c0028595004e07044324027800e1c8c39286d90dae)))) (q (q (ReplayFast.packedGroup 6 0x53c050403da7b6038c009803d01c600b40e6874f1eca00f41618ba3034a1ac2071c03d15ba00f407980e918ca038a074c0f3007a03a403f8103150219f46328c24820703cc063803d02f2040c6328366820701ac43c91bd25d222043e58031260a003c8c492f5015620da079c07f02f203a406380f301a201ac44087cb10f246f44c48a43139a17dc9748285260903a6074803c81e715cc0358879237a00f406f810301d203ca081c56f004a3a9c01ec07f0e0600f42ac85730ad6361c519936b09dd00f603f81030ad62f8c01e8ca4820701fc2b9856b14a228ca071c07f1a9d011e43c91bd008d031e06f807f018e025c07182bf280604dc59d40e3818e025c06f8a58818f037c0638a511369031e06f80b30af200d42af856b02f2037c03f8703162e2d04085936b0025031608880a0816f37bc62a40a38e96031203fc67901c6031c03f80b701460e04014841301ca04d46418c7718fe4b7c43b9121020624b463d85bd0e5e3202081c7131902007c2e1872e81cb008c07240e3814657a403f40c780fe028caf480b7258e0ec400980c7026a4b7c44087cb10ee448405b807f014600a413b8673123e349461391af2ada4c1400785c7015b02ac05640c780fe028c38a8373125a01fc0518029016e19cc692855f1a6901fe32580df00fe031c0f7867303b600c403588790c52147432b40c78ce602dc9c7407f81c6009403f80c700d621e407180250ade03c40bc80df014602dc1c087ef237a00c42d780e90cf22ccc68d8185183d038e05180e3280602dc33c83ee818f031c05140f78b62228c1b987152c3a09ac07b80c1237503de202812e81c70afc81140b781462d2c05180b70c9601ac43c80cd2d1a195a062c06b11021f2c98286a3001d028e0df80a2816b49dc00f40a38146186c05a91bd0c9601ac0bc867b01be41943398a591602011c54240b590f201ac32540ad853e0772051c61b04c9024617e82f3041900f617e83b10025002e1d882fd1ae2002c156894a805755a4012402386f61c5c3898719003e00f415e88a3004607241e383cb034a06b42518193028e00aa011c03d057a228c01180911a95008e1bd803d057a028c06f828f0e321c5c38a83c704ea578c01184992a9d028e01e837b057a0a3c8ea88a3076210e418c83c10792074c0489295101a4b02048c713077a568201ec71706f600f4122824706d100f618c803d0e2e0af4b48403d8e321c4c13b83b1077a082c1dd82390352021c145843904be4b3494a81ad0936128c08184d9092500ce06581cd0e9e0af45d18033035a58fa019d07d06f608042d781cd068e1d3c4b580df0066500c016841f007a097424880c48113155c0124081815a16bc0448cb3039a028c62b80911b9e02045f7839102720dec30e888d251202b40449607196502b60448cb3294202b40398db90146315c0488dcf0ada35bc0148d952332492c5f740ad8112294465940a3936202240718cb2811304e405680911b9e022407480a2811352840488dcf020e02446e78d950dca02241098733111a224c8de883d0f960edc1da81b1055a2c542c840ad812202241d88dcf18ae083c16480ad1b2a084c37290e70e660ab444691bd0fde4ba4a9d81ef04ae09e45ab8af6815b024405a8dcf015a52ba05acc5701220ec4107813d29410256a71939881234e64a718dcb2c7a4f12044d4a10122022465987130702046439f8dcf020a02b2048c0911b9e1cfc11d81188123365407b8091012a315a048c6e5011232cc06f8b6b069e0e2416480910e66223444987ef0f960d5c1db81b10275024606f8b6b0592022465983890dca16a42c289630b6e02448de87ef05d60ba4a9d8357016a00ec0ea815702ba166c3d684f903c621bc3068dca8123171c0448cb30712179437280df16d6258c401888d076e0ed439880ab053e089c0ff81210f5e046c83880d1012235ba08dc1b10b6e3f0406f8b6b011232cc1c4834f0b5216140ab8fcf24ee2ac48988381040d03de6ca80891966037c5b58db9020e046c58485bd17de22341638f6f237a1fbc0d89193019a459c62b813b06ad02462f28090812b168c0898094810332cc8888cb30b5e03dc040820706624b9a056d3990052028c62b8141020e2c445b5832d02662902051c141020e36e409f81eb015a0edc4018801273220f4890807b01461ccc00f84890d5102b60a08db90366290419681b1020e0ec49cc80ad2d7905066dc8bef028a315c09f81411ede06cc520414581be041c6dc8b6b028a16eca8f919f289e223444981ef050a1fbc5268af6828b2dac29681070762007c7db85a90a1a16dc2cd80ad273105065f7919b1ade048429681071b720d3c09f91ab1ede223444781b1237a20f43ec80df16d655cc8c9815b019a46b48b3801e8237041c6dc8d951612224c3e5811b2352290208dcdb9020e365458488930f9622343f791bd065a2dac1da83b70362046c62b9201115a4ba409d8279003e2bdc1c08d950d56055cad485b32339046e0838d9507520b6490795eb1bce007a083c0df29420ec4395820f071a2fbc16c837527325a9405140ad96d6055c056816518ad02b6659810716224a7c1428af6812336e42d980910a0e3ab49b3961700d203345b580ad0fb6096462b8e711e9a0f640d68a9c815b585c5b5929d015a3654a74923b0ba2315c0ab88dd2402) (q (ReplayFast.packedGroup 6 0xaa019c6ed01f500be06f804d0057006c0014021800602fc00dc673000d000e00180bf005d000e0018021009600fc015807b007200bc2d8811300d6006c01e82a501ee01940ed81ef289e00ca015c0390006006c01e802100560e2403b404b8cf2001a01cc02f017e002a017c003003600f4010802f003e00e400580130b4e01ec01583890216131c5498429202e13c403784cd0c2607bc02586e31ee23f042db8733111a46f49748b0c807300bc00f801b007a000c01085a90702036c036807b00562c3c586402f8b0a01cc017803900e2002c03692fd09e23d844e091ba80e32c3403f82e500e101fe001802100e600bc01c801b007a004c06f81db03d6042c263802b085201bc1c482c90c061b8c06e407380e6025c005407380fe00ac1b98715020201ca03fc0030042006c01e838900e601de5888b0c800f001c0404075800e4f3a039c00700ed01be0038afc80db001c9cc406b800e4ce202ac0070af9011e00385808083001c59f403f800e351201ec007197500e60038d768067001c5fb402f800e36fa016c007153500ae0038c5e804f001c5434023800e296a010c0071ba9006e003801b0e9a032c01180ed2731006e00394a1000e000c3a6810b10ae4eaa009c0072755003e32e80248017001ca504003800e002c6df8003032235dc2b68073037a006c97e8e0700da549a001c0070006020433d8aff2c7a4e62005c097000e528438881048007000c00381eb03ca0252003c0390026001c2d9800b00520e0404384cb001e3df414a82450486009a007c0390016004c007802f2b99003e00580330072001c0108405083200b4009953f018604b443a400b80560d3c13880070026028401c8021083200ac007806b10f246f42d9816100164ba412c81ef019a52fc10c869326dd002e01c84f3005a004c050800b01be01fc58f80a316d900ae01580390e2a003c1ba8100805700b403f80b6801f00ac33b802d00fe00f40078ae8807b004c2ba8024801f00e40438381000e00a400980a1004210642029551001e00ccaf482bf0bc6228c0a6871302ea05ac077402b805a01fc00980250aea36da007c013005a01fc0038039014200ac00789c726e5003e015803d005a01fc0038d930cee003caf48ad48057001c07a8029005607bc0f5919b002602841188039004210647d6806f049e0ab40168013014201ac44087cb001601fc05b93e9260a49f201ec0130ac60092007c02d0072004c050806b10ee4484005807f192a05bc6cb8d930e5e1a041af800f00a900ce00980a10e0203d2010c0070072113c0108039000e004c05080331c9a573401e8fd92822122488f822d228a0104003803f0e4216cc058403f800e09cc138403d8042001c72685090a0e00e42d9803d007e5102020c00700263934283801f09f200b403f80a100d621e441e835f0b1100fe01c80070316592201ec039000e16cc0098e4d0d8e028401e8085223e08b4060824f049a0cdc7eb403d800e39342d980390a12141ca204033800e509401c8013004a13cc5908c391fae138c80440318a0e007a010c02d0072001c00980a10b66037c01e803f004200c4360850728824adc4d7824314bd00c606f802d007a00fc0108013004a001c9aa807f007216cc0f780a100d621fc3dc8879237a00c471c883f24ba55440f080cd00660bbc37d86ff169e2db45b3816303b500fe00380390b6625fc2fe403d800e16cc01e85fd0a12393201ec1ef005700b403f8013014201ac43c91bd01be07ac01540398026002c3818039022a042a01cc007002601fc0418d3a806702f4017c0a10062024a009c0070026014c07a4013805a0d84003400b805a043400580130662037c03f80ff14a200ca016c11f000d00ae05b92e914b1004e56e800b800e002c38180748017002c00380c51a75002e0728007800e00e40154007800e002c03f802d13be227c0bc8a43005e27341c480410016004a017c715000e01fc0168179148600ac51f818d020a28ca016c02f0ae600f4005802b018e01fc07883810b5e00fc618908d008e01aca01802c808f21e4440861d0f9626f201fc5af022600aa017c17900fe00ba01ec07f000e2dc2019ca431466063451f400b80fe001c5b880330055001e0158039000e002c03f856f0ad61564012936b1d4e361a005ca510025001e0158039000e00ac0bc807f1ae224a4016800b191200f43a5803f008300c436e802b04ee29b410b8e25081e1384056403fa11a01049c6403d800e023a005d6bb0055001e01596bb0056500c015814300fe3224003936b142d001e004807f0056050c5e180c702f201fc01581431ae2001c10e838d0dba1134381803d03de00fca2a8433001500fe063817900fe00ac0a18d71000e00f40e981ef043a0e3436e82770e0617a40da8889233e21b4005403d80f217a4a27402b8056031c01e82fd01c607bc173402b807e031c079806b10f246f4023810303de03a417780cd0ade00ac07a40e980d621e48de810303de011c06392e901d21c0c2b981eb032d040e023803d029e15bc012404782f2011c9f08ace808f01ac06381030cee492c078804701d630ca081d46d01d200f40bc87031596492c07881eb098e29ec0eb8ac881e703cc5328677178d03ce0bc80f314e619dc5fc40f381d2031c01e80e303de3d642b581eb003903a604b803c81c7) (ReplayFast.packedGroup 6 0x29a000c2c70d161b8c1c680d100ae0004006808d2c6620e43ec81f9100a1ef4b2c83b481a319fc08280d101960e3416386890d161b8c06a91772ae618f407c80050b6e016c401886f09f21532082c2c70d121a2c33f8104800b3dbc002919e820b008c1c6807501de262445c80d51ea5034601180ef15a9004616380c3071a1a2434586e30cfe19ec0088639060a035407788b08023030c371838d0cf61814163867f020a0ed440191bd10de0bac27c8011019a034407794831585041634480c3071a19ec345802900b20354ab98005058e0edc40191bd05d619fc093801081ab1f64402805b876e00141da40298c0a0b1c1c686e300520c143f487d90f72201432183b500b60012008c023011e1cac061807501be03bc0088a1f130607d434f82ad110d01b602885b30a4a1b0406a405180da16cc0c18050810b47b40424103ac42021206dc241010902a6124808480e7091c042406d8e2e1af40674061810a01b4030861b06350186042806100da19cc33c82bf13762ee403980db01522f9a076c08f01d90406110829f10b103de30280f503e207dc05580f703ea0b1c373800500b2016cb1987e90f72189432140f7858e1b9c27085bf269a223444791bd10de1f648c995730246086c3db81b881eb18141c682c70dce513c75e8aa11e823cac7b781f103ea07dc4468221015646f48c987950436596203fc07f01e902460478983141627f200cc01901ee2eea025c5b30016112c43185090a4500be025802e8033012c04840038032000a033c04b00cd03fe02584e481f7012c41d40f780960bca07ad151000503ceb02800281e30bfc00140efa036000a075c04b181103a6025822881cf3b4c00140e59dae000a071d29700050376677800281b7512c00140d98ea6000a06ad1b50005033e8c3800281971bcc00140c98de2000a063c04b194d03160258cb08187012c09240c1809603c205fc04b190102f602583ae8173012c4ef40b780962772058c04b13c102be0258cae815b012c5cc40a780962a52051c04b12f502860258cb8813b012c605409b80060bfc8d0409780063b5c08e40958c5a000a030c34b0005007e79b801e808f01841858046811f1d14001408b810e02a40044085905a000a03dc00300f600c429184010fe9014648880028093000c0578dbb0092003c3168dbc8093000c02880751cba000c0258a3b0016363c0578dbb0e8a0bf433d80fd15e2465413985b3070213941d780491d1d01d6889800280a3000c03a80af1b76002402887450cf62bc40fe80cf010a28ec1a582c521d90216043800880eb012c00180af1b76002402880df237213941d790eb21fe0d2c80a8a3b00a6418a038c5b3001653ec5bc406f8396000a036c339000501ae9e5800280cb46e40014053811602ca025c969000501160228085011e400a022d001004a43ea016c5b326820324292402b8ac2156c004402783fa000a011c0af0005008637287330b6e170c05a401389f61b943ae40038006004c001810f00d9000e015800300d6270c8bc40038042009c01180031c2e006c03a40279c2e019401640239c2e008c0328026800701ac03880030c6601bc0f780d880530b1c373902680174f2c02280290015011602293cb009501169e5811100a6004a017ccad23562e52011c02f0016026c075402181be008a003c0210c5a008400380970e8a0282003c09712d21d1494b82ff012a001c8da86bd09e202bc3a280df2226027402280b30ac22d3a022c01b008a04946c38d97239a1d22022c01b01620b1c0568ca512a601148de8b69014e520a04ed19520b1025e3a282ff015e006c04a82fd000e037c8898683012e027405180b7143e290c033801113be28cc16385bd1542513c8cf821d22c902de05b8b55016502de375801b058e010c0928d871b2e0e340d990270c72212a058ccb51b76451c5b48c58815b03f4163801b05fa57cc5b48c08814705c46e48db516ce28f465785bd058e03f4b43409d801e05c400d82fd071e027465c8a451b7a451c5b48c5c813b020465380b3146a03f441c919513b102568dc89690129025e1a38b64812b001c04a9113012e1d1417f80af0036028c5cb8bf1179e26dc0d9871b0139028e04a8745001e028627891b50d7a4654a4c4097815e2f8c00784f10c99025600391b917ca1d1417f8171222615844dc4093819a018e018807b0a49001e27a8007165a44f4003870f2c0a47b476b8ed30dea58847f180cd0e8e3b944b480df0b56179404b809500220284051800f003205c40498a4500c64ed2051c011058e290c50f89df232646f402240a1936e003c4dc4095812e02540218171001e2f3a04ac043024a05c40078b4f26a2365a049c04313c1001e04b806f001e001a030c44d00c101562268054808f1134023402588be0092047c46b0049021e2b88024810b11440124083885e0092040c55d0049007e0b6801e80ff16a400f407b8b4a007a03bc713003d01ce06a810480e3006c263406b80362a4a02fc2551ae1010602b805e8047000c33b86750ce6008c0208e17000d019633b80028097006c0854045871a200c02283b6807314e483b401b8036012c01c404d8556009201cc03903d5012e0f28ee5005500fe09489fc80373b94001801b007219dc005801301ce2bbc2ce856880371e4400d403d817202ca01ccee5012e))) (q (q (ReplayFast.packedGroup 6 0x79a00bc01700061db200bc00b03ea07bc0028019071a01d400b80bd003a03b424688a2803b000c043898a803301d40018087148900060008052802f023c06940158002284a009c0011ae500460008bc4801b00045644009800235aa003c0011ae90016047800501a60254000808f0182000c005809d003601d403280a1016202b4a4887db0fc60bdc07880c2800b00140038673017d001e33c800580060254057400380160064006801100060224000801b00ea18d400f867b14322b3c08485610011000e000800d0022006400d80750016004c060867b000e28640018981000a50bc00a80090b7603d2003c0010182006c00b8d550196001a009c011010e0034008800b0cf601d4001800100d60cd2008c001001a006400d808f001603c400980c30022005c6aa856d1b1e500c3574013801a18140058019058e01d4010855b09f615540128013003a1f6c05b93bd2806028a012c08f01e2006c03a806f14750086000808f01e2003400c801b00ea002c00f8a1900de00aa00fc0010182181400280171aae00740fa8501002a260200ec005296e53aa008c08f01e2006c03a8a27018600146ab81f50cf20242006c019011e008c0328075001600440788001058e006c0068a11148602e40338a1f0aaa268c5198801009d0036000800d002e017c2ad8d96802300040118011010e022c02180e51a990046000800b00320b1c00d802300ca01d45088a430172019c0028d57285e4d3442c81ef055a2234449821d237a1f2c1279193076e3f5c06681b1031e055c04c809f00220dd44828a3280330184000806500462f0c03a89b7011e03c42ad8bce802f0014ae9400b801601ac00b400b803201d401a80e5001500660359475002f000403a80350166005c2b68b40802f01d401a85610165005603b807e8023055c00f400f871a464c3ed91bd22421f8c401934d1d7a0ed41db800509c20a7c055801524f5003600080c10ab6030a005c001010e010c5a040078002039c04540018002023c1394001803601940368011001a003c000856100020044003800b017a179457580630206003c0148075019a16cc0188069011e036406f82b3019e026c12b86c30d7e01cc06d81ed035d003e008800b000217940038aeb00c6040c04780d90096044474380bd018603ec0b8800f00ea00fa007c8210366036c85890ab0c764282003c011000202f40058007024200b400790ad002e2082007c011001b04440074007800202f400690ad0b66023c06781170d82001c29140178b66023c23e80208023023c00580cf0192004402680a90d49004604780cf0b661b0429180010bca02f40058033000e045c04080fa8003000407f806d0032004400580f3010a040c04780cf0d82247400382bb1a7e03a2008c00101fe01b400c808f0016033c07986c102062474003847d0576003603a80e8800301b40118095004e002c00b800d017a05c4224800101e600440428007200e0094880400181be030c00e8bcd1b1e02cc5838d87293a000403e8e7b26ae040407b40278016003400c80231b0e19ec0138ad2802f002c0068e870222005c03680190f0500860718522802f003405e85b3011e002c28c80cf0d821494291810300a2001c23e801720ee401c8588055014a20d402392312bc1003605e808f0016003401085b30052040c01740298b66023c06786c10a4611dc00380288043003405e80208067099c01b4021811e002c2d980cf0d820324291852500e2001c010402980724402010d101020600e2008c0850089003603680190422006400e80bd0a320b94a968011005200340198159007a170c01090af220622348de81b701c200ec09895a5204100f60248e8702220c5a019d09b2bce170c29a85370fe246145f5400d8b6600640478157001a0334017c0e30a4900a600c80b500c6055c066800c8033023c8a440118b6e0b940058aeb00220064017401180162bac00e952d0b6e0b9405e80110dca1ccc00cc88d237a024c07040118016023c0248beb1d0e036403a8dbb009636f40168a3b0c0a03f4019852f20e9003e74380190cf203aa006d0ad0079001633f80ef0046019418d80018002037c52e4001800a003c31f86390002181416382fd0dc618d4008872d060200a443788330a820032014c08f011a002c061807b0a021124053907880230014008888d058e1f94035851f0185004600080050dc60b1c302886f237a464c066808d0016030c2808062800b003c02c80410002181416386890d161b8c1c680d52ae603e4002805b0b6e200c43784f90a760044065854c801f010400082c70d121a2c0079177130e00a2007c0bb001e0304044800c801f000405d800f0c0a0b1c371800b0186020c321885510b621bc3b58531061102ee00086810cfe037433c80be80f7030c28084fb0182018c03d81030a5e14c483c40a78206018a046c0c109f60032020c67b00031a0400080230189003603580c28003000416386e3011a18f410f800d2ae6029c8bf87e72776464c0f980d1233e041429d80bb2afa01043cf84ff23d6035a082c12723250346000808d014e45fca1540a78dc61a2c34480010c7a0034ab9838d058e201444783b7076a3af4158828505d21f6c3ae853b017604ac102400d871a0032046c38d058e45dc006c7e50fb246f440293d6800319fc000802301de) (ReplayFast.packedGroup 2 0x31c6da800b0002003a008c0751469003e0078060801b037c001400581be008c04a8003002e001403a8014800b005c00d8003000e0024002800b00ca0044ae9867f01de19ec00640178036019403a8003002e021c51e401780c2006400580050006005ca2788871aae01e4339883909c20a7c055805700ba)) (q (ReplayFast.packedGroup 1 0x1c6de80970ab63a9c52240038006155404a806b001a05c2001c00301be002a001c02305ca000c00780950011003e17280030ce6025400940018046) (ReplayFast.packedGroup 0 0x12a003406f800528ea000c00d800700020042003c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42683 : (runProg 6 (evenMask 217) (s42683,get4 s42683 0) p42683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s42683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z6848,(R u1 Z3 1)⟩,⟨Z895,Z4852,Z895,Z895⟩,⟨Z1740,Z5511,Z1740,Z1740⟩,⟨(R Z2506 u108 108),Z5998,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z271 u14 14),Z3864,Z7301,(R Z271 u14 14)⟩,⟨(R u54 Z1083 54),Z5229,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1867 u116 116),(R Z5604 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2836,Z6184,Z2836,Z2836⟩⟩,⟨⟨(R Z514 u15 15),Z4447,(R Z7780 u116 116),(R Z514 u15 15)⟩,⟨Z1358,(R Z5309 u117 117),Z1358,Z1358⟩,⟨(R u57 Z2095 57),(R Z5694 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),Z6370,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4774,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5425,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u44 Z2266 44),(R Z5792 u117 117),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3376,(R Z6550 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z6890,(R u65 Z23 65)⟩,⟨Z935,Z4871,Z935,Z935⟩,⟨Z1760,Z5534,Z1760,Z1760⟩,⟨Z2570,Z6036,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z337 7),Z4027,Z7414,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5628 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6232,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z546,(R Z4539 u117 117),Z546,Z546⟩,⟨Z1390,(R Z5348 u117 117),Z1390,Z1390⟩,⟨Z2171,Z5719,Z2171,Z2171⟩,⟨(R u126 Z3203 126),Z6416,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4794,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u79 Z1582 79),Z5443,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2347,(R Z5819 u117 117),Z2347,Z2347⟩,⟨Z3425,(R Z6596 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z6973,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4892,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨Z2634,Z6076,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R Z7588 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1223 120),Z5267,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z580,Z4615,Z580,Z580⟩,⟨(R u84 Z1434 84),Z5373,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2215,(R Z5743 u117 117),Z2215,Z2215⟩,⟨(R u126 Z3293 126),Z6460,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4813,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1653,Z5466,Z1653,Z1653⟩,⟨Z2412,(R Z5849 u117 117),Z2412,Z2412⟩,⟨Z3500,Z6652,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z163,Z3805,(R Z7132 u28 28),Z163⟩,⟨Z1041,Z5210,Z1041,Z1041⟩,⟨Z1828,(R Z5583 u117 117),Z1828,Z1828⟩,⟨Z2680,Z6126,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z473 78),Z4367,(R Z7688 u28 28),(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),Z5286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1997 7),Z5672,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6324,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4679 u117 117),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1487,(R Z5399 u117 117),Z1487,Z1487⟩,⟨(R u44 Z2249 44),Z5768,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3325,Z6504,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z847 65),Z4833,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5487,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2446 79),Z5964,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3569,Z6755,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z6856,(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z4857,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1746,Z5515,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6006,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3880,Z7338,(R (R Z296 u69 69) u72 72)⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z2842,(R Z6194 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z519 u15 15),Z4467,(R Z7801 u116 116),(R Z519 u15 15)⟩,⟨(R Z1365 u28 28),(R Z5323 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),Z5701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u116 116),Z6378,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z693 78),Z4778,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1557,Z5430,Z1557,Z1557⟩,⟨(R (R Z2316 u46 46) u61 61),Z5797,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,(R (R Z6562 u28 28) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3690,Z6894,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z942 u20 20),Z4876,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,Z5541,Z1764,Z1764⟩,⟨(R Z2584 u58 58),Z6048,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R Z7450 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5253,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,(R Z5634 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6248,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,Z4565,Z551,Z551⟩,⟨Z1421,Z5356,Z1421,Z1421⟩,⟨Z2187,Z5726,Z2187,Z2187⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6424,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4799,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1591 79),Z5448,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5826,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3441,Z6610,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R Z6980 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R Z4900 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5562 u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2657,Z6092,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z4263,(R Z7592 u28 28),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5272,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u118 118),Z5658,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2960 121),Z6296,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z589,Z4627,Z589,Z589⟩,⟨Z1439,Z5380,Z1439,Z1439⟩,⟨(R Z2236 u108 108),Z5753,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3303 126),Z6468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z796 78),Z4817,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1657,Z5471,Z1657,Z1657⟩,⟨(R Z2423 u15 15),Z5856,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3506,Z6672,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3825,Z7193,(R u84 Z181 84)⟩,⟨Z1049,Z5214,Z1049,Z1049⟩,⟨(R u44 Z1832 44),Z5589,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u54 Z2722 54),Z6136,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u78 Z479 78),Z4383,(R Z7738 u28 28),(R u78 Z479 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5292,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u56 56),(R Z5676 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3032 57),Z6338,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4695 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,(R Z5404 u117 117),Z1497,Z1497⟩,⟨(R u44 Z2253 44),Z5773,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3333,Z6522,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),Z4838,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5492,Z1706,Z1706⟩,⟨(R u44 Z2461 44),Z5974,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3577,(R Z6783 u28 28),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R Z6867 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),Z4862,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1752,Z5520,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6018,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R Z7353 u28 28),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),Z5239,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1885,Z5617,Z1885,Z1885⟩,⟨(R u120 Z2856 120),Z6202,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u79 Z525 79),Z4495,Z7831,(R u79 Z525 79)⟩,⟨Z1373,Z5330,Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z5708,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z700 78),Z4783,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1566,Z5434,Z1566,Z1566⟩,⟨(R Z2321 u61 61),Z5802,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,Z6570,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z6899 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z4882,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨(R Z2611 u118 118),Z6058,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z387,Z4217,(R Z7459 u116 116),Z387⟩,⟨Z1196,Z5258,Z1196,Z1196⟩,⟨(R u54 Z1934 54),(R Z5639 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6256 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4575 u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1425 84),Z5362,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2193 44),Z5732,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6442 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4803,Z758,Z758⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z5834 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7003,(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5197,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 Z1820 44),Z5570,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2661 u116 116),Z6102,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z456,Z4307,Z7602,Z456⟩,⟨(R u121 Z1265 121),Z5277,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1984 7),Z5663,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6306,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4647,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1461,(R Z5386 u117 117),Z1461,Z1461⟩,⟨(R Z2240 u108 108),(R Z5757 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R Z6486 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z811,Z4824,Z811,Z811⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,(R Z5864 u117 117),Z2428,Z2428⟩,⟨Z3545,Z6688,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5220,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1836 44),Z5596,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2745 u61 61),Z6160,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4405 u117 117),(R (R Z7752 u28 28) u116 116),(R u78 Z484 78)⟩,⟨Z1328,Z5297,Z1328,Z1328⟩,⟨(R u120 Z2068 120),Z5681,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3046 121),Z6348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4719 u117 117),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1533 126),(R Z5414 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2257 44),Z5778,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨Z873,Z4843,Z873,Z873⟩,⟨Z1726,Z5498,Z1726,Z1726⟩,⟨Z2482,Z5982,Z2482,Z2482⟩,⟨Z3593,(R Z6808 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z6886,(R u1 Z17 1)⟩,⟨Z910,Z4867,Z910,Z910⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R Z2556 u117 117),Z6026,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),Z3999,Z7364,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1895,Z5623,Z1895,Z1895⟩,⟨(R u120 Z2914 120),Z6216,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u79 Z532 79),Z4523,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1384,Z5343,Z1384,Z1384⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6408,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z704 78),Z4789,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1577 u15 15),Z5438,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2342,(R Z5807 u117 117),Z2342,Z2342⟩,⟨Z3417,Z6584,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z6920,(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z4887,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z5551,Z1791,Z1791⟩,⟨Z2620,Z6068,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z4229,(R (R Z7529 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5262,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1954,Z5646,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6264,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z574,Z4595,Z574,Z574⟩,⟨(R u84 Z1429 84),Z5366,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2198 44),Z5737,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3259,Z6450,Z3259,Z3259⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4808,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5460 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z5841,Z2402,Z2402⟩,⟨Z3472,Z6644,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R Z7072 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5204 u117 117),Z1025,Z1025⟩,⟨Z1824,Z5576,Z1824,Z1824⟩,⟨Z2665,Z6114,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z467 78),Z4331,(R Z7633 u28 28),(R u78 Z467 78)⟩,⟨(R u121 Z1274 121),(R Z5281 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1992 7),Z5667,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6314,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z618,(R Z4659 u117 117),Z618,Z618⟩,⟨(R (R Z1471 u30 30) u61 61),Z5391,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2245 44),Z5762,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3321,(R Z6496 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),Z4829,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5481,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2434 79),Z5956,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3550,(R Z6712 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,Z3859,(R Z7276 u116 116),Z247⟩,⟨Z1077,Z5224,Z1077,Z1077⟩,⟨Z1848,Z5600,Z1848,Z1848⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6174,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z493,Z4431,(R (R Z7768 u28 28) u116 116),Z493⟩,⟨Z1339,Z5302,Z1339,Z1339⟩,⟨Z2083,(R Z5689 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3056 121),Z6360,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4770,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1541 126),Z5421,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2261 44),(R Z5785 u117 117),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,(R Z6540 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z887 u20 20),Z4848,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1735,(R Z5505 u117 117),Z1735,Z1735⟩,⟨(R Z2502 u108 108),(R Z5990 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3609,(R Z6843 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z6849,(R u1 Z4 1)⟩,⟨Z897,Z4853,Z897,Z897⟩,⟨Z1741,Z5512,Z1741,Z1741⟩,⟨Z2507,Z6000,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z290 78),Z3866,(R Z7322 u28 28),(R u78 Z290 78)⟩,⟨Z1088,Z5230,Z1088,Z1088⟩,⟨(R (R Z1868 u108 108) u116 116),Z5607,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2837,Z6188,Z2837,Z2837⟩⟩,⟨⟨(R Z515 u15 15),Z4451,Z7788,(R Z515 u15 15)⟩,⟨(R Z1362 u28 28),Z5312,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2097 57),Z5696,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6372,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z690 78),Z4775,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u44 Z2268 44),Z5794,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3378,(R Z6552 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z6891 u28 28),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4872 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u54 Z2572 54),Z6040,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4031,(R Z7424 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5249,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5631,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6236,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z547,Z4547,Z547,Z547⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨(R Z2183 u108 108),Z5720,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3205 126),Z6418,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4795 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1583,Z5444,Z1583,Z1583⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z6600,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,Z6975,(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z4893,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5559,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2637,Z6080,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),Z4251,(R Z7589 u28 28),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5268,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨(R u121 Z2957 121),(R Z6288 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z583,Z4619,Z583,Z583⟩,⟨(R u84 Z1435 84),Z5375,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2226,Z5745,Z2226,Z2226⟩,⟨(R u126 Z3294 126),Z6462,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 Z790 79),Z4814,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1654,Z5467,Z1654,Z1654⟩,⟨Z2413,Z5852,Z2413,Z2413⟩,⟨Z3501,Z6656,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3820,(R Z7143 u116 116),(R Z164 u20 20)⟩,⟨Z1044,Z5211,Z1044,Z1044⟩,⟨(R u44 Z1829 44),Z5586,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6128,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z476,Z4371,(R (R Z7695 u28 28) u116 116),Z476⟩,⟨Z1282,(R Z5288 u117 117),Z1282,Z1282⟩,⟨Z2030,Z5673,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z6326,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4685,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1490,Z5401,Z1490,Z1490⟩,⟨(R u44 Z2250 44),Z5769,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3326,Z6508,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z849 65),(R Z4834 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u103 103),Z5968,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3572,Z6757,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z6858,(R u1 Z9 1)⟩,⟨(R u84 Z903 84),Z4859,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1749,Z5516,Z1749,Z1749⟩,⟨(R u57 Z2521 57),Z6008,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7340,(R u7 Z302 7)⟩,⟨Z1108,Z5236,Z1108,Z1108⟩,⟨Z1873,(R Z5613 u117 117),Z1873,Z1873⟩,⟨Z2843,(R Z6196 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u79 Z520 79),Z4473,(R Z7810 u116 116),(R u79 Z520 79)⟩,⟨(R Z1366 u28 28),Z5325,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5703 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),Z6380,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z695 78),Z4779,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1558,Z5431,Z1558,Z1558⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5798 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R (R Z6564 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z6895,Z35⟩,⟨Z943,Z4877,Z943,Z943⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨Z2596,Z6052,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z4195,Z7454,(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5254 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6250,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4567,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1422 84),Z5357,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2188 u108 108),(R Z5728 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3211,Z6428,Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4800,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1595 79),(R Z5450 u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u126 Z2386 126),Z5827,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6618,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z6995 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z4903,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5565,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2658,(R Z6094 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z436,Z4271,(R Z7594 u28 28),Z436⟩,⟨(R u57 Z1248 57),(R Z5273 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1975 u118 118),(R Z5659 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z6298,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z593,Z4631,Z593,Z593⟩,⟨(R u84 Z1440 84),Z5382,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2237 u108 108),Z5754,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6472,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z797 78),Z4819,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1658,Z5473,Z1658,Z1658⟩,⟨(R Z2425 u15 15),(R Z5858 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3519,Z6680,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z182,Z3830,(R Z7200 u116 116),Z182⟩,⟨Z1054,Z5216,Z1054,Z1054⟩,⟨(R u44 Z1833 44),Z5591,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u54 Z2723 54),Z6138,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z481,Z4387,(R (R Z7739 u28 28) u116 116),Z481⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5293,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z5678,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),Z6340,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4703,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1498,Z5406,Z1498,Z1498⟩,⟨(R u44 Z2254 44),Z5774,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3339,Z6524,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),Z4839,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5493,Z1712,Z1712⟩,⟨Z2463,Z5976,Z2463,Z2463⟩,⟨Z3579,Z6784,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R Z6876 u116 116),(R u1 Z14 1)⟩,⟨Z907,Z4863,Z907,Z907⟩,⟨Z1753,Z5522,Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6020,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R Z7356 u28 28),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z5240,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1888,Z5618,Z1888,Z1888⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6204,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4497 u117 117),(R Z7852 u116 116),(R u79 Z526 79)⟩,⟨Z1374,(R Z5336 u117 117),Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z5710,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6400,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z701 78),Z4786,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1568,Z5435,Z1568,Z1568⟩,⟨Z2330,(R Z5803 u117 117),Z2330,Z2330⟩,⟨Z3412,Z6572,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z6900,(R u1 Z39 1)⟩,⟨Z958,Z4883,Z958,Z958⟩,⟨Z1788,(R Z5547 u117 117),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),Z6060,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R Z7491 u28 28),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5259,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,Z5641,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6258,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4583,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1426,Z5363,Z1426,Z1426⟩,⟨(R u44 Z2194 44),Z5733,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6444 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z777,Z4804,Z777,Z777⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5837,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3469,Z6632,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7024,(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5200,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,Z5571,Z1821,Z1821⟩,⟨(R Z2662 u116 116),Z6104,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z460,Z4311,Z7615,Z460⟩,⟨(R u121 Z1268 121),Z5278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1986 7),Z5664,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6308,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4649,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1464,Z5388,Z1464,Z1464⟩,⟨Z2241,Z5759,Z2241,Z2241⟩,⟨Z3318,(R Z6488 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),Z4825,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5477 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,(R Z5865 u117 117),Z2430,Z2430⟩,⟨Z3546,(R Z6702 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5221,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1837,Z5597,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6162 u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4407 u117 117),(R Z7753 u28 28),(R u78 Z485 78)⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨(R u120 Z2070 120),Z5686,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3047 121),Z6354,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4731,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1535 126),Z5418,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2258 44),(R Z5779 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3353,(R Z6534 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z881,Z4844,Z881,Z881⟩,⟨Z1729,(R Z5499 u117 117),Z1729,Z1729⟩,⟨Z2488,Z5984,Z2488,Z2488⟩,⟨Z3595,(R Z6819 u28 28),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z6887,(R u1 Z18 1)⟩,⟨Z915,Z4868,Z915,Z915⟩,⟨Z1757,(R Z5528 u117 117),Z1757,Z1757⟩,⟨Z2560,Z6028,Z2560,Z2560⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4011,Z7367,(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1897,Z5624,Z1897,Z1897⟩,⟨(R u120 Z2924 120),Z6224,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z535,Z4531,Z535,Z535⟩,⟨Z1387,Z5344,Z1387,Z1387⟩,⟨(R u44 Z2140 44),Z5716,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3199 126),(R Z6410 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4790,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1578 u15 15),(R Z5439 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2344,(R Z5812 u117 117),Z2344,Z2344⟩,⟨Z3420,Z6590,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3732,Z6923,(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z4888,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1793,Z5552,Z1793,Z1793⟩,⟨Z2623,Z6070,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z402 1),Z4231,Z7536,(R u1 Z402 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5263,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1955,(R Z5648 u117 117),Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z6268,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z575,Z4599,Z575,Z575⟩,⟨Z1430,Z5367,Z1430,Z1430⟩,⟨Z2202,(R Z5739 u117 117),Z2202,Z2202⟩,⟨Z3260,Z6452,Z3260,Z3260⟩⟩,⟨⟨(R Z783 u15 15),(R Z4809 u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1637,Z5463,Z1637,Z1637⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3475,(R Z6646 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,Z7092,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,Z5206,Z1027,Z1027⟩,⟨Z1825,(R Z5577 u117 117),Z1825,Z1825⟩,⟨Z2668,Z6116,Z2668,Z2668⟩⟩,⟨⟨Z469,Z4347,(R Z7643 u28 28),Z469⟩,⟨(R u121 Z1276 121),Z5283,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1993 7),(R Z5668 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6316,Z3018,Z3018⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4667,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5393 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2246 44),(R Z5764 u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3322,Z6498,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z840 65),Z4830,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5482,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2437 79),Z5958,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3563,Z6713,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3860,Z7295,(R Z268 u14 14)⟩,⟨Z1079,Z5225,Z1079,Z1079⟩,⟨Z1851,Z5601,Z1851,Z1851⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6176,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z496,Z4435,Z7769,Z496⟩,⟨Z1340,(R Z5303 u117 117),Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z5691,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),(R Z6362 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4771,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5422,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u44 Z2262 44),Z5788,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,(R Z6542 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z891 84),Z4849,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1736,Z5508,Z1736,Z1736⟩,⟨(R Z2503 u108 108),(R Z5992 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3610,(R Z6845 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z6853,(R u1 Z5 1)⟩,⟨Z899,Z4854,Z899,Z899⟩,⟨Z1743,Z5513,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6002,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z291 78),Z3868,(R Z7333 u28 28),(R u78 Z291 78)⟩,⟨(R u54 Z1089 54),(R Z5231 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5608,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2839,Z6190,Z2839,Z2839⟩⟩,⟨⟨(R Z516 u15 15),(R Z4453 u117 117),(R Z7794 u116 116),(R Z516 u15 15)⟩,⟨(R Z1363 u28 28),Z5319,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2112 121),Z5697,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6374,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4776,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1554,(R Z5427 u117 117),Z1554,Z1554⟩,⟨Z2295,Z5795,Z2295,Z2295⟩,⟨Z3380,(R Z6558 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z6892,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z4874,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u54 Z2573 54),Z6044,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4043,(R Z7444 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5632,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6240,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z548,Z4551,Z548,Z548⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨(R Z2185 u108 108),(R Z5721 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3206 126),Z6420,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4797,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1586,Z5445,Z1586,Z1586⟩,⟨(R u126 Z2380 126),Z5822,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z6602,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z6976,(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z4897,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5560,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2652,Z6082,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z424 65),Z4255,(R Z7590 u28 28),(R u65 Z424 65)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R Z1971 u118 118),Z5655,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z584,Z4621,Z584,Z584⟩,⟨(R u84 Z1437 84),Z5376,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2230,(R Z5748 u117 117),Z2230,Z2230⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6464,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u79 Z791 79),Z4815,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1655,Z5468,Z1655,Z1655⟩,⟨Z2415,(R Z5853 u117 117),Z2415,Z2415⟩,⟨Z3503,Z6664,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,Z7158,(R Z165 u20 20)⟩,⟨Z1046,Z5212,Z1046,Z1046⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6130 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z477 78),Z4375,Z7702,(R u78 Z477 78)⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨Z2035,Z5674,Z2035,Z2035⟩,⟨(R u57 Z3030 57),Z6328,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4687,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1495,Z5402,Z1495,Z1495⟩,⟨(R u44 Z2251 44),(R Z5770 u117 117),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3327,Z6512,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),Z4836,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5970,Z2454,Z2454⟩,⟨Z3574,(R Z6762 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z6861 u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),Z4860,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1750,(R Z5517 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2524 57),Z6010,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3882,(R Z7343 u28 28),(R u7 Z303 7)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z1876,Z5615,Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6198,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z522,Z4489,(R Z7825 u116 116),Z522⟩,⟨Z1369,Z5327,Z1369,Z1369⟩,⟨(R u121 Z2121 121),(R Z5704 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6390,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4780 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1560,Z5432,Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z5800,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z6566 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z6896,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z4878,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨(R (R Z2607 u116 116) u118 118),Z6054,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4197,Z7456,(R u7 Z343 7)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨Z1928,Z5637,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6252,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4571,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1423,(R Z5359 u117 117),Z1423,Z1423⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z3231,Z6432,Z3231,Z3231⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4801,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1598 79),Z5452,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u126 Z2388 126),Z5831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6620,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z6998 u28 28),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5193,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨Z2659,(R Z6096 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z440,Z4291,(R (R Z7595 u28 28) u116 116),Z440⟩,⟨(R u57 Z1253 57),Z5275,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z1976 u118 118),Z5661,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2962 121),Z6300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4635 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1443,Z5383,Z1443,Z1443⟩,⟨(R Z2238 u108 108),Z5755,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6476,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z800 78),Z4820,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1659,Z5474,Z1659,Z1659⟩,⟨(R Z2426 u15 15),(R Z5859 u117 117),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3521,(R Z6682 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3833,(R Z7217 u28 28),(R u84 Z187 84)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5217,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1834,Z5592,Z1834,Z1834⟩,⟨(R u54 Z2729 54),Z6142,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z482,Z4399,(R (R Z7746 u28 28) u116 116),Z482⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5294 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2055 u56 56),Z5679,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),(R Z6342 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4707,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,Z5407,Z1499,Z1499⟩,⟨(R u44 Z2255 44),(R Z5775 u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3341,(R Z6526 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4840,Z859,Z859⟩,⟨Z1723,(R Z5495 u117 117),Z1723,Z1723⟩,⟨(R u44 Z2472 44),Z5978,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3589,(R Z6791 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z6884,(R u1 Z15 1)⟩,⟨Z908,(R Z4864 u117 117),Z908,Z908⟩,⟨Z1754,Z5523,Z1754,Z1754⟩,⟨(R u121 Z2547 121),(R Z6022 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3983,(R Z7357 u28 28),(R u7 Z310 7)⟩,⟨(R Z1127 u118 118),Z5241,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1893,Z5619,Z1893,Z1893⟩,⟨(R u120 Z2912 120),Z6208,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z529,Z4511,Z529,Z529⟩,⟨Z1375,Z5340,Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z5711,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6404,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4787,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1571,Z5436,Z1571,Z1571⟩,⟨Z2332,Z5805,Z2332,Z2332⟩,⟨Z3413,Z6576,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z6905,(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4884,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1789,Z5549,Z1789,Z1789⟩,⟨Z2613,(R Z6062 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z4221,Z7519,(R u1 Z392 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5260,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u54 Z1943 54),Z5642,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2950 121),Z6260,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4587,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1427,Z5364,Z1427,Z1427⟩,⟨(R u44 Z2195 44),(R Z5734 u117 117),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6446,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z778,Z4806,Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5457,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5838,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3470,Z6634,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R Z7025 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5201,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R Z5573 u117 117),Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z6110,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z461 u14 14),Z4315,(R Z7630 u116 116),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1987 7),Z5665,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4651,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5389,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2243 44),Z5760,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3319,Z6492,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z817 1),Z4826,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5479,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u79 Z2431 79),(R Z5871 u117 117),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3547,(R Z6704 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7258,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5222,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1838 44),Z5598,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6164 u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z486,Z4415,(R Z7754 u28 28),Z486⟩,⟨Z1337,(R Z5299 u117 117),Z1337,Z1337⟩,⟨(R u120 Z2073 120),Z5687,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4768,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5419,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2259 44),Z5782,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3355,(R Z6536 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z882,(R Z4845 u117 117),Z882,Z882⟩,⟨Z1733,Z5502,Z1733,Z1733⟩,⟨Z2489,Z5986,Z2489,Z2489⟩,⟨Z3596,(R Z6839 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z6888,(R u65 Z21 65)⟩,⟨Z917,Z4869,Z917,Z917⟩,⟨Z1758,Z5531,Z1758,Z1758⟩,⟨Z2564,Z6030,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z335 7),Z4017,Z7408,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5246,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6226 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z538 79),Z4535,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1388,Z5345,Z1388,Z1388⟩,⟨(R u44 Z2151 44),Z5717,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3200 126),(R Z6412 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4792,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1579 u15 15),Z5441,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2345,Z5816,Z2345,Z2345⟩,⟨Z3422,Z6592,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z6926,(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z4889,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z5553,Z1794,Z1794⟩,⟨Z2626,Z6072,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z415 65),Z4235,(R Z7568 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z5264 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1957,(R Z5649 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6272,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z577,Z4603,Z577,Z577⟩,⟨(R u84 Z1431 84),(R Z5369 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨(R u126 Z3291 126),(R Z6456 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4811,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1638,Z5464,Z1638,Z1638⟩,⟨Z2407,Z5846,Z2407,Z2407⟩,⟨Z3491,(R Z6648 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7097 u28 28),Z141⟩,⟨Z1032,Z5208,Z1032,Z1032⟩,⟨(R u44 Z1826 44),Z5580,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2669,Z6120,Z2669,Z2669⟩⟩,⟨⟨Z470,Z4351,(R (R Z7650 u28 28) u116 116),Z470⟩,⟨(R u121 Z1277 121),Z5284,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1995 7),Z5670,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6318,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4671,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1481,Z5396,Z1481,Z1481⟩,⟨(R u44 Z2247 44),Z5766,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3323,Z6500,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),Z4831,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5483,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u79 Z2440 79),Z5960,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3564,(R Z6738 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3861,(R Z7297 u28 28),(R Z269 u14 14)⟩,⟨(R u54 Z1080 54),Z5227,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1857,Z5602,Z1857,Z1857⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6178,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z503,Z4439,Z7771,Z503⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z5692,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),(R Z6364 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4772,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1544 126),Z5423,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2263 44),Z5789,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3373,(R Z6544 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z892 84),Z4850,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1738,Z5509,Z1738,Z1738⟩,⟨Z2504,Z5994,Z2504,Z2504⟩,⟨Z3611,(R (R Z6846 u28 28) u116 116),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z6854 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4855 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,Z5514,Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6004,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u78 Z293 78),Z3875,Z7337,(R u78 Z293 78)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨(R (R Z1870 u108 108) u116 116),Z5610,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2840,Z6192,Z2840,Z2840⟩⟩,⟨⟨(R Z518 u15 15),(R Z4455 u117 117),Z7798,(R Z518 u15 15)⟩,⟨(R Z1364 u28 28),Z5320,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5698 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6376,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z692 78),Z4777,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1555,Z5429,Z1555,Z1555⟩,⟨Z2310,Z5796,Z2310,Z2310⟩,⟨Z3382,(R Z6560 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z6893,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z4875,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1763,(R Z5538 u117 117),Z1763,Z1763⟩,⟨Z2576,Z6046,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z340 7),Z4047,(R Z7448 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5252,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5633,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6244,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4555,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1393,Z5354,Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5723,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),Z6422,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4798,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1589 79),Z5447,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u126 Z2382 126),(R Z5824 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z6604,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,Z6979,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z4899 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1815 u67 67),Z5561,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2655,Z6084,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z427 65),Z4259,(R Z7591 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1973 u118 118),Z5657,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2959 121),Z6294,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z586,Z4623,Z586,Z586⟩,⟨(R u84 Z1438 84),(R Z5378 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2233,(R Z5749 u117 117),Z2233,Z2233⟩,⟨(R u126 Z3302 126),Z6466,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 Z794 79),Z4816,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1656,(R Z5469 u117 117),Z1656,Z1656⟩,⟨Z2418,Z5855,Z2418,Z2418⟩,⟨Z3505,(R Z6668 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3824,(R Z7192 u28 28),(R Z166 u20 20)⟩,⟨Z1047,Z5213,Z1047,Z1047⟩,⟨Z1831,Z5588,Z1831,Z1831⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6132 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z478 78),Z4379,(R Z7733 u28 28),(R u78 Z478 78)⟩,⟨Z1296,Z5291,Z1296,Z1296⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z6332,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4691,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1496,Z5403,Z1496,Z1496⟩,⟨(R u44 Z2252 44),Z5772,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3328,Z6516,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z853 65),Z4837,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u44 Z2459 44),Z5972,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3575,(R Z6769 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z6864,(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z4861,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1751,Z5519,Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6012,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7347,(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),Z5238,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1879,Z5616,Z1879,Z1879⟩,⟨(R Z2850 u56 56),Z6200,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z523,Z4491,(R Z7830 u116 116),Z523⟩,⟨Z1372,Z5328,Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z5707,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6392,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z699 78),Z4782,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,Z5433,Z1564,Z1564⟩,⟨(R (R Z2320 u46 46) u61 61),Z5801,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R Z6568 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z6898,(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R Z4879 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z5544,Z1773,Z1773⟩,⟨(R (R Z2608 u116 116) u118 118),Z6056,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4199,Z7458,(R u7 Z344 7)⟩,⟨Z1184,Z5257,Z1184,Z1184⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,(R Z4573 u117 117),Z557,Z557⟩,⟨Z1424,Z5361,Z1424,Z1424⟩,⟨(R u44 Z2191 44),Z5731,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6440,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z754 79),Z4802,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1601 u87 87),Z5453,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5833 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,(R Z6622 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R (R Z6999 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5196,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R Z5568 u117 117),Z1819,Z1819⟩,⟨(R Z2660 u116 116),Z6100,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z450,Z4295,(R Z7596 u28 28),Z450⟩,⟨(R u57 Z1254 57),Z5276,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1981 7),Z5662,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6304,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4643,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨(R Z2239 u108 108),Z5756,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3306 126),Z6484,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z803,(R Z4822 u117 117),Z803,Z803⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u15 15),Z5862,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3524,(R Z6684 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3835,(R Z7248 u28 28),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5218 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1835 44),(R Z5594 u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2735,Z6152,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z483 78),Z4403,(R Z7749 u28 28),(R u78 Z483 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z5680,Z2067,Z2067⟩,⟨(R u121 Z3045 121),(R Z6344 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4715 u117 117),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u126 Z1530 126),(R Z5413 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2256 44),Z5777,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3351,(R Z6528 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z864,Z4842,Z864,Z864⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,⟨(R (R Z2478 u46 46) u64 64),Z5980,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3591,Z6803,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z6885,(R u1 Z16 1)⟩,⟨Z909,Z4866,Z909,Z909⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6024 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3995,(R (R Z7360 u28 28) u116 116),(R u7 Z312 7)⟩,⟨(R Z1128 u118 118),Z5242,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1894,(R Z5621 u117 117),Z1894,Z1894⟩,⟨(R u120 Z2913 120),Z6212,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u79 Z531 79),Z4515,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1381,Z5342,Z1381,Z1381⟩,⟨Z2131,(R Z5713 u117 117),Z2131,Z2131⟩,⟨(R u126 Z3195 126),Z6406,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4788,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1574 u15 15),Z5437,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2336,Z5806,Z2336,Z2336⟩,⟨Z3415,Z6580,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,Z6911,(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z4885 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1790,Z5550,Z1790,Z1790⟩,⟨Z2619,Z6066,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z396 1),Z4227,(R Z7522 u28 28),(R u1 Z396 1)⟩,⟨(R Z1206 u56 56),Z5261,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1951,(R Z5643 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z6262,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,Z4593,Z573,Z573⟩,⟨(R u84 Z1428 84),Z5365,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2196 44),Z5736,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3258,Z6448,Z3258,Z3258⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4807,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5458,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z5839 u117 117),Z2401,Z2401⟩,⟨Z3471,Z6636,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R Z7043 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨(R u44 Z1823 44),Z5575,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2664 u116 116),Z6112,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),Z4319,Z7631,(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1990 7),Z5666,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6312 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R (R Z1470 u30 30) u61 61),Z5390,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2244 44),Z5761,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3320,(R Z6494 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,Z5954,Z2433,Z2433⟩,⟨Z3548,Z6708,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7263 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5223,Z1076,Z1076⟩,⟨Z1845,Z5599,Z1845,Z1845⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6172,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z490,Z4419,(R Z7760 u28 28),Z490⟩,⟨Z1338,Z5301,Z1338,Z1338⟩,⟨(R (R Z2078 u72 72) u103 103),Z5688,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3055 121),Z6358,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4769,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1539 126),Z5420,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2260 44),(R Z5784 u117 117),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,(R Z6538 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z884,Z4847,Z884,Z884⟩,⟨Z1734,(R Z5504 u117 117),Z1734,Z1734⟩,⟨(R Z2501 u108 108),Z5988,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3606,(R Z6841 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z6889,(R u65 Z22 65)⟩,⟨Z932,Z4870,Z932,Z932⟩,⟨Z1759,Z5532,Z1759,Z1759⟩,⟨(R u54 Z2567 54),Z6032,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4025,(R Z7413 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5626,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6228 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4537 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1389,Z5346,Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),Z5718,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6414,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4793,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1580,Z5442,Z1580,Z1580⟩,⟨Z2346,Z5817,Z2346,Z2346⟩,⟨Z3424,(R Z6594 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z6961 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z4890 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1799,(R Z5555 u117 117),Z1799,Z1799⟩,⟨Z2632,Z6074,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),(R Z7578 u28 28),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5266,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1961,Z5652,Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z6276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z578,(R Z4607 u117 117),Z578,Z578⟩,⟨Z1432,Z5371,Z1432,Z1432⟩,⟨Z2207,Z5742,Z2207,Z2207⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6458,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4812,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1649,Z5465,Z1649,Z1649⟩,⟨Z2409,(R Z5848 u117 117),Z2409,Z2409⟩,⟨Z3498,Z6650,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R Z7118 u28 28),(R Z162 u20 20)⟩,⟨Z1038,Z5209,Z1038,Z1038⟩,⟨(R u44 Z1827 44),(R Z5582 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2674,Z6124,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z472 78),Z4363,(R Z7676 u116 116),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),Z5285,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1996 7),Z5671,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4675,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1484,Z5397,Z1484,Z1484⟩,⟨(R u44 Z2248 44),Z5767,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3324,Z6502,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5484 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2443 79),Z5962,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3566,(R Z6754 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z270,Z3862,Z7298,Z270⟩,⟨Z1082,Z5228,Z1082,Z1082⟩,⟨(R (R Z1865 u108 108) u116 116),Z5603,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2825,Z6180,Z2825,Z2825⟩⟩,⟨⟨Z509,Z4443,(R Z7774 u116 116),Z509⟩,⟨Z1355,(R Z5308 u117 117),Z1355,Z1355⟩,⟨(R u57 Z2091 57),Z5693,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),Z6368,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4773,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5424,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u44 Z2264 44),Z5790,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3375,(R Z6548 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z894 84),Z4851,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1739,Z5510,Z1739,Z1739⟩,⟨(R Z2505 u108 108),Z5996,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3613,(R Z6847 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42683 ok42683)
