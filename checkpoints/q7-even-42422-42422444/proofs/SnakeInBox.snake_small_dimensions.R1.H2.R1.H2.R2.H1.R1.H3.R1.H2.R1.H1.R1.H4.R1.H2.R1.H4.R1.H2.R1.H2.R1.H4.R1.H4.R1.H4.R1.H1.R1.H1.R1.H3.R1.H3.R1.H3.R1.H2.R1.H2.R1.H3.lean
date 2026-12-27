import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s14854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948912050220) (lf 57349) (lf 57349)) (node (lf 101166882275464) (lf 7305766419586253045782) (lf 101166882275464) (lf 101166882275464)) (lf 14967070879) (lf 3359083)) (node (node (lf 81000833945388945089052676) (lf 1080963973643927606) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135801968320663) (lf 108864402407486) (lf 135801968320663) (lf 135801968320663)) (lf 61030076833871) (lf 131948911755275)) (node (node (lf 83418980732527781374738436) (lf 5903588682303826657288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 56630151028807) (lf 17114783927) (lf 1026904284635299864)) (node (node (lf 12819112095) (lf 828755799320117260) (lf 12819112095) (lf 12819112095)) (lf 1080978823360086160) (lf 3326241) (lf 136347495268380))) (node (node (node (lf 1597579) (lf 100060658843700) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 936849888300892192) (lf 3288719403) (lf 3288719403)) (lf 6913024067) (lf 3375481)) (node (node (lf 1302663) (lf 1080989262411497536) (lf 1302663) (lf 1302663)) (lf 12819259547) (lf 140203773485231) (lf 100064618512438)) (node (node (lf 7895918115861830975622) (lf 7305586267904576503816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 40136939708425) (lf 1720444884563509310) (lf 83567984410648)) (node (node (lf 10805829785) (lf 7305604288900155785236) (lf 10805829785) (lf 10805829785)) (lf 1531270608053633044) (lf 3375413) (lf 1026920777309929500))) (node (node (node (lf 10000343173) (lf 128649974612020) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 114360215797796) (lf 1450033) (lf 1450033)) (lf 15369781444) (lf 83571943604235)) (node (node (lf 5436219409) (lf 125351037141068) (lf 5436219409) (lf 5436219409)) (lf 175926223028272) (lf 16175186096) (lf 963880280480464968)) (node (node (lf 12416393367) (lf 7231916385199915925512) (lf 12416393367) (lf 12416393367)) (lf 981897982089117834) (lf 3547567) (lf 1035911484024553496)) (node (node (lf 29140078338053) (lf 96766955749396) (lf 29140078338053) (lf 29140078338053)) (lf 2040009) (lf 3522881) (lf 126450682920988))) (node (node (node (lf 1122313) (lf 1117024657037197364) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 108863462883376) (lf 1466515) (lf 1466515)) (lf 1108016365720617126) (lf 2953019403)) (node (node (lf 12013707411) (lf 1080989262411497556) (lf 12013707411) (lf 12013707411)) (lf 15235375299) (lf 8523817079) (lf 126450682986507)) (node (node (lf 1946378261) (lf 130851011411976) (lf 1946378261) (lf 1946378261)) (lf 14027448523) (lf 3326223) (lf 1080947480969510936)) (node (node (lf 15503581351) (lf 7674566193072293806102) (lf 15503581351) (lf 15503581351)) (lf 745501) (lf 3359063) (lf 1144040757645852700)))) (node (node (node (node (lf 286727) (lf 5637767212) (lf 286727) (lf 286727)) (node (lf 15772016811) (lf 107762206408726) (lf 15772016811) (lf 15772016811)) (lf 122610245099727) (lf 3285391)) (node (node (lf 9463480452) (lf 9150666024534118629430) (lf 9463480452) (lf 9463480452)) (node (lf 9076653869361651826838) (lf 114362363281476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 110620845065368920025317422) (lf 5637505035)) (node (node (lf 10000416900) (lf 828739306377019400) (lf 10000416900) (lf 10000416900)) (lf 98530627489893313900199942) (lf 9372063017957162926262) (lf 1116976278524887064)) (node (node (lf 14966579355) (lf 855785093665898508) (lf 14966579355) (lf 14966579355)) (lf 5839151123) (lf 3162407) (lf 109955995041820))) (node (node (node (lf 7158066364012550996100) (lf 1035927976698888244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 108862389141536) (lf 4228243499) (lf 4228243499)) (lf 15369789635) (lf 3473785)) (node (node (lf 1695903) (lf 1117002666804346952) (lf 1695903) (lf 1695903)) (lf 35738356211759) (lf 9372026984762366017710) (lf 1144014369970962486)) (node (node (lf 1253401) (lf 84671522357256) (lf 1253401) (lf 1253401)) (lf 1477224663142154248) (lf 140204243140798) (lf 1035911484024455192)) (node (node (lf 6644080675) (lf 7231844334202947633172) (lf 6644080675) (lf 6644080675)) (lf 47834326425623) (lf 3506485) (lf 5100797980))) (node (node (node (lf 13221601413) (lf 125351037141044) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446929) (lf 104464745218086) (lf 62126769446929) (lf 62126769446929)) (lf 15369535652) (lf 83572212072472)) (node (node (lf 10805715081) (lf 136347495596108) (lf 10805715081) (lf 10805715081)) (lf 4765294659) (lf 974931) (lf 9060384844)) (node (node (lf 101715631349897) (lf 891813890416492552) (lf 101715631349897) (lf 101715631349897)) (lf 5436448843) (lf 3227913) (lf 8412616101106624823320)) (node (node (lf 88255274414894044026257412) (lf 936849887495585812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794139) (lf 3211591) (lf 139646433067036))) (node (node (node (lf 7379382255801213173892) (lf 963870381587300406) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 169328347742228) (lf 936853188446388286) (lf 169328347742228) (lf 169328347742228)) (lf 1630361895557480490) (lf 9328558108)) (node (node (lf 14161207443) (lf 1117019159478976596) (lf 14161207443) (lf 14161207443)) (lf 55531042054213) (lf 8523800679) (lf 139647037456468)) (node (node (lf 10477894764999764770828) (lf 6272568601973985820684) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 13893198023) (lf 3277079) (lf 8855401009271242670104)) (node (node (lf 12416508069) (lf 7010501420816051503126) (lf 12416508069) (lf 12416508069)) (lf 1826911) (lf 3211615) (lf 109955995041836)))) (node (node (node (node (lf 1106053) (lf 126450682986540) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 130851950936086) (lf 26941055131661) (lf 26941055131661)) (lf 1827025) (lf 3441009)) (node (node (lf 647215) (lf 119852807848000) (lf 647215) (lf 647215)) (node (lf 16711622809) (lf 114362765934666) (lf 16711622809) (lf 16711622809)) (lf 132507192090799) (lf 5100699659)) (node (node (lf 47832447000599) (lf 6493920521460625080328) (lf 47832447000599) (lf 47832447000599)) (lf 127008023109831) (lf 25233924214) (lf 83567984345112)) (node (node (lf 8191210140627843104918) (lf 107761535320076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14430134467) (lf 3244331) (lf 125351036878876))) (node (node (node (lf 4630585349) (lf 125351036977204) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 828755800930730020) (lf 11879702695) (lf 11879702695)) (lf 15504007331) (lf 3219847)) (node (node (lf 2214731789) (lf 1035937872303784008) (lf 2214731789) (lf 2214731789)) (lf 69823350956063) (lf 9372022478413690945710) (lf 5637668875)) (node (node (lf 18143619751945) (lf 7674566185375712411656) (lf 18143619751945) (lf 18143619751945)) (lf 14027399365) (lf 3195139) (lf 1143997876691959832)) (node (node (lf 11208532131) (lf 6272631656766815633428) (lf 11208532131) (lf 11208532131)) (lf 12618104419007622332438) (lf 3424567) (lf 139646432968732))) (node (node (node (lf 73735) (lf 136347495596084) (lf 73735) (lf 73735)) (node (lf 131953275027600) (lf 122056931524646) (lf 131953275027600) (lf 131953275027600)) (lf 61029808136231) (lf 83571944095768)) (node (node (lf 14027071633) (lf 1026940568519524428) (lf 14027071633) (lf 14027071633)) (lf 13356277955) (lf 1666396739890462770) (lf 126450682920971)) (node (node (lf 6789122479188201341064) (lf 7305793433487435923464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 44535388872717) (lf 3195149) (lf 963853888912982040)) (node (node (lf 1368103) (lf 107762072190996) (lf 1368103) (lf 1368103)) (lf 52232909840411) (lf 3457353) (lf 126450682986524))) (node (node (node (lf 614411) (lf 1080963973643763766) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 13154844740) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 130857656139946) (lf 9060319260)) (node (node (lf 46732801122323) (lf 1117024657037197396) (lf 46732801122323) (lf 46732801122323)) (lf 125907571875973) (lf 7986798647) (lf 1144031962157006934)) (node (node (lf 6375612447) (lf 7674521151578461880332) (lf 6375612447) (lf 6375612447)) (lf 16040714439) (lf 3424537) (lf 8855473066865280729112)) (node (node (lf 12416508041) (lf 91269531746326) (lf 12416508041) (lf 12416508041)) (lf 69825364418591) (lf 3342687) (lf 136347495333932)))) (node (node (node (node (lf 1597573) (lf 1026938369496236076) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 107762474844186) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1859683) (lf 3391859)) (node (node (lf 1302673) (lf 136347495596096) (lf 1302673) (lf 1302673)) (lf 1564827) (lf 140203773485287) (lf 117656804573236)) (node (node (lf 84023517546408279781031942) (lf 6493929528659879837704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8486466157489772093574) (lf 2089087) (lf 1080947480969183256)) (node (node (lf 35736342700049) (lf 828744804740546580) (lf 35736342700049) (lf 35736342700049)) (lf 981902380672499858) (lf 3440941) (lf 136347495333916))) (node (node (node (lf 2483200005) (lf 5637767220) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 7305766427282834440228) (lf 16040452267) (lf 16040452267)) (lf 195719848542276) (lf 3408255)) (node (node (lf 3288473609) (lf 8486484168583169130568) (lf 3288473609) (lf 3288473609)) (lf 17114325167) (lf 202317723713584) (lf 139646432968711)) (node (node (lf 1261025489527668744) (lf 90169080578056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1663051) (lf 3318163) (lf 8633895965198249279512)) (node (node (lf 15235080355) (lf 91269397528596) (lf 15235080355) (lf 15235080355)) (lf 9076798001593970114710) (lf 3375425) (lf 5637767196))) (node (node (node (lf 1122439) (lf 1144031961552699444) (lf 1122439) (lf 1122439)) (node (lf 3691405347) (lf 936849889374634032) (lf 3691405347) (lf 3691405347)) (lf 1108016365720846534) (lf 981868290710913048)) (node (node (lf 5570207763) (lf 1080981565829988436) (lf 5570207763) (lf 5570207763)) (lf 13624729795) (lf 1859795) (lf 117656804573268)) (node (node (lf 981871590588432522) (lf 108860778528776) (lf 981871590588432522) (lf 981871590588432522)) (lf 5302214727) (lf 3211535) (lf 981868287690965016)) (node (node (lf 10846928735012479320070) (lf 114359142055956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 122060489179290) (lf 3277139) (lf 139646433132572))) (node (node (node (lf 1663115) (lf 1053942375476985910) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503480342) (lf 13960151120) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 69826572574827) (lf 9328820252)) (node (node (lf 46730922074117) (lf 9150621013826612281444) (lf 46730922074117) (lf 46730922074117)) (lf 1026930679425286276) (lf 16712130775) (lf 900803493189877784)) (node (node (lf 6375596055) (lf 7305631306099873546252) (lf 6375596055) (lf 6375596055)) (lf 12396576851988690042896) (lf 3178785) (lf 109955994976284)) (node (node (lf 12416589961) (lf 891813891356016662) (lf 12416589961) (lf 12416589961)) (lf 12913288357382309134366) (lf 3457381) (lf 1053942375476805676))))) (node (node (node (node (node (lf 155653) (lf 136347495432236) (lf 155653) (lf 155653)) (node (lf 101166882259080) (lf 7674701301061115166742) (lf 101166882259080) (lf 101166882259080)) (lf 17114587351) (lf 3391851)) (node (node (lf 81000834017446539126980612) (lf 9150548930943806783542) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 114361960628286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61030076833839) (lf 131950724382748)) (node (node (lf 83572884127876) (lf 6051162634893771505672) (lf 83572884127876) (lf 83572884127876)) (lf 56630687899719) (lf 16577781975) (lf 1035911484024258584)) (node (node (lf 14966595743) (lf 93467883945996) (lf 14966595743) (lf 14966595743)) (lf 5839167571) (lf 3178789) (lf 139646432804892))) (node (node (node (lf 1335443) (lf 100061195714612) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 999900283084193824) (lf 3288719399) (lf 3288719399)) (lf 7181459523) (lf 3408249)) (node (node (lf 1433735) (lf 1080992560946430016) (lf 1433735) (lf 1433735)) (lf 12819194011) (lf 140203773452495) (lf 963870384875814966)) (node (node (lf 7896026202252887867526) (lf 7674521149379438624776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 44535120453641) (lf 140204310388927) (lf 83568521281560)) (node (node (lf 10805780625) (lf 6125039689778361270292) (lf 10805780625) (lf 10805780625)) (lf 1761367) (lf 3391797) (lf 1035927976698888220))) (node (node (node (lf 11074084997) (lf 131948912148532) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 936849888703545382) (lf 35737416622125) (lf 35737416622125)) (lf 15369781412) (lf 9060384779)) (node (node (lf 9731940489) (lf 126450682986572) (lf 9731940489) (lf 9731940489)) (lf 175926223028256) (lf 132507124760752) (lf 1026930675263766600)) (node (node (lf 10805780629) (lf 96766150443016) (lf 10805780629) (lf 10805780629)) (lf 1053955576127045770) (lf 3383707) (lf 1080947480969347096)) (node (node (lf 55528894341157) (lf 855785094202769428) (lf 55528894341157) (lf 55528894341157)) (lf 1646745) (lf 3547567) (lf 128649974611996))) (node (node (node (lf 40133852274697) (lf 1144046255204073524) (lf 40133852274697) (lf 40133852274697)) (node (lf 169328347856932) (lf 114361021104176) (lf 169328347856932) (lf 169328347856932)) (lf 61030076604459) (lf 9328492572)) (node (node (lf 14161191059) (lf 1144039658134208596) (lf 14161191059) (lf 14161191059)) (lf 1613893) (lf 8121147495) (lf 131948912214027)) (node (node (lf 18143888187405) (lf 7305577262904345001996) (lf 18143888187405) (lf 18143888187405)) (lf 14027448519) (lf 3277077) (lf 1116976278525345816)) (node (node (lf 15503646887) (lf 87970996813846) (lf 15503646887) (lf 15503646887)) (lf 696397) (lf 3408215) (lf 1117024657037197340)))) (node (node (node (node (lf 286739) (lf 119852807847980) (lf 286739) (lf 286739)) (node (lf 15771984035) (lf 108861718052886) (lf 15771984035) (lf 15771984035)) (lf 140202699612319) (lf 3309935)) (node (node (lf 139271) (lf 981894675969933376) (lf 139271) (lf 139271)) (node (lf 9076653868811560468630) (lf 122058944790596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132507192090855) (lf 125351036813319)) (node (node (lf 10201768068) (lf 7305541231908302716936) (lf 10201768068) (lf 10201768068)) (lf 98531217785703672605851654) (lf 2039929) (lf 1143997876691763224)) (node (node (lf 12819095703) (lf 891813890684928012) (lf 12819095703) (lf 12819095703)) (lf 6107586627) (lf 3211559) (lf 5100699676))) (node (node (node (lf 872488965) (lf 5100798004) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 114359947362336) (lf 7449468971) (lf 7449468971)) (lf 15369789603) (lf 3506553)) (node (node (lf 1695919) (lf 1144024264971223112) (lf 1695919) (lf 1695919)) (lf 35738356211743) (lf 8855513644349823500462) (lf 9060319296)) (node (node (lf 18143619768341) (lf 6493974564656153624584) (lf 18143619768341) (lf 18143619768341)) (lf 1477224663142137864) (lf 140203706269886) (lf 1053925882802372632)) (node (node (lf 2886000675) (lf 7305631310497920057364) (lf 2886000675) (lf 2886000675)) (lf 52232641372183) (lf 3522869) (lf 5637668892))) (node (node (node (lf 13221666949) (lf 126450682986548) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126800) (lf 107763280150566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1892455) (lf 83571943833624)) (node (node (lf 11879456905) (lf 139646433132620) (lf 11879456905) (lf 11879456905)) (lf 5033730115) (lf 974899) (lf 9328820300)) (node (node (lf 10805780617) (lf 936849886690279432) (lf 10805780617) (lf 10805780617)) (lf 5167996997) (lf 3260681) (lf 8486403077401597247512)) (node (node (lf 15369281699) (lf 999900282278887444) (lf 15369281699) (lf 15369281699)) (lf 6376087635) (lf 3227975) (lf 117653516222492))) (node (node (node (lf 106507) (lf 1026920777310011446) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 12752191550) (lf 1499191) (lf 1499191)) (lf 131407411962059) (lf 100059182235659)) (node (node (lf 1220629) (lf 1144040757645852756) (lf 1220629) (lf 1220629)) (lf 55531042086981) (lf 8523800663) (lf 1026938371845161046)) (node (node (lf 1302559) (lf 6493929530858903093260) (lf 1302559) (lf 1302559)) (lf 14966972619) (lf 3293463) (lf 8486529178191163850776)) (node (node (lf 11208532105) (lf 7674584207470803320854) (lf 11208532105) (lf 11208532105)) (lf 69825364451415) (lf 3244383) (lf 5100699692)))) (node (node (node (node (lf 1138821) (lf 128649974677548) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 7231844337501482516506) (lf 24741897609229) (lf 24741897609229)) (lf 1826977) (lf 3457393)) (node (node (lf 81605370723245044590002182) (lf 117653516222528) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136351858475160) (lf 122059750096976) (lf 136351858475160) (lf 136351858475160)) (lf 140203907735783) (lf 9060384820)) (node (node (lf 47832447049751) (lf 828743704423596040) (lf 47832447049751) (lf 47832447049751)) (lf 7896134315035445444742) (lf 3080313) (lf 83568521216024)) (node (node (lf 1318945) (lf 108861046964236) (lf 1318945) (lf 1318945)) (lf 14430134419) (lf 3309867) (lf 126450682724380))) (node (node (node (lf 1409392645) (lf 126450682822708) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 93469494558756) (lf 12819243183) (lf 12819243183)) (lf 15772442819) (lf 3416479)) (node (node (lf 3288473613) (lf 1144024264971288648) (lf 3288473613) (lf 3288473613)) (lf 69823216672815) (lf 1974385) (lf 117656804573248)) (node (node (lf 1261025489527685140) (lf 87970057289736) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 13490495625) (lf 3227907) (lf 7379517368183718068248)) (node (node (lf 11476967587) (lf 6493992585651732906004) (lf 11476967587) (lf 11476967587)) (lf 14430134423) (lf 3473719) (lf 109956263641116))) (node (node (node (lf 188423) (lf 139646433132596) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 828759099868315690) (lf 3691421747) (lf 3691421747)) (lf 13208400242012121219142) (lf 83568521052171)) (node (node (lf 14027202705) (lf 1080983764853276748) (lf 14027202705) (lf 14027202705)) (lf 13624713411) (lf 2023651) (lf 136348502523980)) (node (node (lf 10404098780955983101962) (lf 8191237149027105013768) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 5436465227) (lf 3244301) (lf 981868287690899480)) (node (node (lf 30239724199971) (lf 7674737328758622568468) (lf 30239724199971) (lf 30239724199971)) (lf 122610245001371) (lf 3539273) (lf 128649974677532))) (node (node (node (lf 1155211) (lf 900819986133090358) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 936857586492899398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 129207784521898) (lf 5100503051)) (node (node (lf 29139004497941) (lf 1144046255204073556) (lf 29139004497941) (lf 29139004497941)) (lf 125357748953282) (lf 7986667575) (lf 83565836730392)) (node (node (lf 2080595991) (lf 7231817308207136849932) (lf 2080595991) (lf 2080595991)) (lf 16040845519) (lf 3490073) (lf 9371981900930087698456)) (node (node (lf 12416589989) (lf 6494019608349008805910) (lf 12416589989) (lf 12416589989)) (lf 12913148743045081579550) (lf 3514795) (lf 100059853537324)))) (node (node (node (node (lf 1204359) (lf 1080981565829988396) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 114359544709146) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6913040483) (lf 3424627)) (node (node (lf 1433745) (lf 139646433132608) (lf 1433745) (lf 1433745)) (lf 1466539) (lf 131407411994831) (lf 136348502523956)) (node (node (lf 100615985504407) (lf 828744803935240200) (lf 100615985504407) (lf 100615985504407)) (lf 8486466157489704943750) (lf 69826438225983) (lf 819738698689445912)) (node (node (lf 87045020344130017658339344) (lf 7674521155976508391444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 5704933445) (lf 3457325) (lf 139646432870428))) (node (node (node (lf 4630683653) (lf 117653516156980) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 8191210142822503530532) (lf 12819226791) (lf 12819226791)) (lf 195719848542244) (lf 3441023)) (node (node (lf 5435957257) (lf 9371927884122838220872) (lf 5435957257) (lf 5435957257)) (lf 17114325151) (lf 202317723467824) (lf 109960223096904)) (node (node (lf 101715094462613) (lf 7231871349203642138632) (lf 101715094462613) (lf 101715094462613)) (lf 99739700883462732043010058) (lf 3449251) (lf 83568521379864)) (node (node (lf 15235113123) (lf 6494019607249497178132) (lf 15235113123) (lf 15235113123)) (lf 1761481) (lf 3408193) (lf 117653516156956))) (node (node (node (lf 1237127) (lf 1144039658134208564) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 12349472816) (lf 1499315) (lf 1499315)) (lf 1108016365720846502) (lf 1026904284635267079)) (node (node (lf 1812127763) (lf 1144031961552699476) (lf 1812127763) (lf 1812127763)) (lf 14161600707) (lf 1859763) (lf 125353386082388)) (node (node (lf 18143888236565) (lf 111059801817096) (lf 18143888236565) (lf 18143888236565)) (lf 7449731147) (lf 3244303) (lf 1026904284635758616)) (node (node (lf 10847144907794593103878) (lf 122055723565076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 120410617757850) (lf 3391829) (lf 1053967664244621340))) (node (node (node (lf 1155085) (lf 963870381587464246) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 14899675230) (lf 105015777091735) (lf 105015777091735)) (lf 69826572574823) (lf 125351036682251)) (node (node (lf 46732801155093) (lf 9372063008604333998182) (lf 46732801155093) (lf 46732801155093)) (lf 125357748953220) (lf 16712130743) (lf 83567984214040)) (node (node (lf 6375858207) (lf 828752500785184780) (lf 6375858207) (lf 6375858207)) (lf 16174948559) (lf 3211553) (lf 5100634140)) (node (node (lf 101166882275492) (lf 936849887629803542) (lf 101166882275492) (lf 101166882275492)) (lf 14967070935) (lf 3539301) (lf 1116992771199516716))))) (node (node (node (node (node (lf 286725) (lf 963880277192015916) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 104463671476246) (lf 1400875) (lf 1400875)) (lf 17114587343) (lf 3441003)) (node (node (lf 79174300680324) (lf 9371909859828724056118) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653869361651925142) (lf 108864805060676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69826438291535) (lf 5100634123)) (node (node (lf 10201768082) (lf 6272523563778688778248) (lf 10201768082) (lf 10201768082)) (lf 56630687883331) (lf 16577781943) (lf 1053925882802176024)) (node (node (lf 10671579287) (lf 828759097855049740) (lf 10671579287) (lf 10671579287)) (lf 6107619411) (lf 3227941) (lf 100059182432284))) (node (node (node (lf 1597587) (lf 963870381587218484) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 12349341728) (lf 7449485359) (lf 7449485359)) (lf 15504023779) (lf 3424633)) (node (node (lf 1695879) (lf 109956800544840) (lf 1695879) (lf 1695879)) (lf 104465551409306) (lf 140203773452463) (lf 1026920777309929483)) (node (node (lf 7896026205551489900678) (lf 82472499068936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 44535120437257) (lf 140204243271902) (lf 963853888912785432)) (node (node (lf 88521290481808) (lf 6493974571253223391252) (lf 88521290481808) (lf 88521290481808)) (lf 52232641470535) (lf 3424565) (lf 1053942375476805660))) (node (node (node (lf 13221568645) (lf 139646433067060) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605713) (lf 999900283486847014) (lf 35737416605713) (lf 35737416605713)) (lf 125909249589412) (lf 126452897726475)) (node (node (lf 10805715085) (lf 128649974677580) (lf 10805715085) (lf 10805715085)) (lf 175926222913568) (lf 132507124760752) (lf 1080973870792310856)) (node (node (lf 10268876937) (lf 855785093397463048) (lf 10268876937) (lf 10268876937)) (lf 1053962173398212746) (lf 3178761) (lf 900803493995544600)) (node (node (lf 55528894275589) (lf 882806691967041556) (lf 55528894275589) (lf 55528894275589)) (lf 2039961) (lf 3178821) (lf 131948912148508))) (node (node (node (lf 9739988966106397196292) (lf 100060658925622) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 169328347856916) (lf 882809992917844030) (lf 169328347856916) (lf 169328347856916)) (lf 1630363545429098570) (lf 9060122652)) (node (node (lf 10403111059) (lf 1053968763756265556) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 8121147479) (lf 136348502523988)) (node (node (lf 2214830101) (lf 81373255860236) (lf 2214830101) (lf 2214830101)) (lf 14966989007) (lf 3162391) (lf 1143997876692221976)) (node (node (lf 8486322024707295297670) (lf 6272631657866327261206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 696349) (lf 3424599) (lf 1144046255204073500)))) (node (node (node (node (lf 548899) (lf 117653516222508) (lf 548899) (lf 548899)) (node (lf 1053937981793255562) (lf 114359276273686) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 140202699579599) (lf 3342703)) (node (node (lf 647185) (lf 5637767232) (lf 647185) (lf 647185)) (node (lf 12416639129) (lf 114362497499206) (lf 12416639129) (lf 12416639129)) (lf 140203907735787) (lf 131948911886343)) (node (node (lf 47830433718291) (lf 5682263782215928414216) (lf 47830433718291) (lf 47830433718291)) (lf 127007083520195) (lf 25233924214) (lf 83566373732376)) (node (node (lf 14966579351) (lf 936849886958714892) (lf 14966579351) (lf 14966579351)) (lf 102157552558725185994768402) (lf 3227943) (lf 5637570588))) (node (node (node (lf 1409359877) (lf 5637668916) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 130852622024736) (lf 4228243495) (lf 4228243495)) (lf 15772475619) (lf 3539321)) (node (node (lf 7600842271574581133446) (lf 963880277192114248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 69823350956087) (lf 9372026984762365821102) (lf 5100797963)) (node (node (lf 13745439023113) (lf 828750301493461000) (lf 13745439023113) (lf 13745439023113)) (lf 13490512069) (lf 3162371) (lf 1080947480969248792)) (node (node (lf 3422871587) (lf 7674566191972782178324) (lf 3422871587) (lf 3422871587)) (lf 12618104422856248672326) (lf 3359031) (lf 117653516058652))) (node (node (node (lf 13221798021) (lf 128649974677556) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 108862791794726) (lf 16174686383) (lf 16174686383)) (lf 61029808365607) (lf 83572212269080)) (node (node (lf 14026940553) (lf 1035945568885194828) (lf 14026940553) (lf 14026940553)) (lf 5570601027) (lf 811059) (lf 125353386082380)) (node (node (lf 12416458905) (lf 12349145096) (lf 12416458905) (lf 12416458905)) (lf 42336231399437) (lf 3293449) (lf 8855337958876459368472)) (node (node (lf 15369281669) (lf 12349243412) (lf 15369281669) (lf 15369281669)) (lf 6376087627) (lf 3293511) (lf 119852807913500))) (node (node (node (lf 221195) (lf 1035927976698970166) (lf 221195) (lf 221195)) (node (lf 30239992635415) (lf 891820490707484740) (lf 30239992635415) (lf 30239992635415)) (lf 131407411765419) (lf 4295196683)) (node (node (lf 29138736029715) (lf 1080992560946430036) (lf 29138736029715) (lf 29138736029715)) (lf 97926681079912863791333380) (lf 8523800631) (lf 1080981567373705302)) (node (node (lf 2214846487) (lf 828744804203675660) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 3326231) (lf 8855464059666025971736)) (node (node (lf 12416589991) (lf 828753600967917590) (lf 12416589991) (lf 12416589991)) (lf 69825364451407) (lf 3277151) (lf 5637570604)))) (node (node (node (node (lf 1204357) (lf 136347495596076) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 7305631313796454940698) (lf 26941055082509) (lf 26941055082509)) (lf 1712289) (lf 3482023)) (node (node (lf 1187979) (lf 119852807913536) (lf 1187979) (lf 1187979)) (node (lf 1564851) (lf 130856782774366) (lf 1564851) (lf 1564851)) (lf 140203907735759) (lf 5637570571)) (node (node (lf 84022336846697872777953286) (lf 7674512142180183867400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8486430125394151096454) (lf 16712130745) (lf 963853888912719896)) (node (node (lf 35736342749209) (lf 114358605185036) (lf 35736342749209) (lf 35736342749209)) (lf 14698569923) (lf 3375405) (lf 128649974415388))) (node (node (node (lf 2483134469) (lf 136347495432244) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 828759099465662500) (lf 16040468655) (lf 16040468655)) (lf 15772442787) (lf 3359103)) (node (node (lf 5435957261) (lf 8043744296414825070664) (lf 5435957261) (lf 5435957261)) (lf 69823216672799) (lf 62129856716849) (lf 125353654517824)) (node (node (lf 1261021641035644936) (lf 6272631650169745866760) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 14027399305) (lf 3260675) (lf 819738700702728216)) (node (node (lf 11476983971) (lf 828752501322055700) (lf 11476983971) (lf 11476983971)) (lf 14967038151) (lf 3522871) (lf 109956800512028))) (node (node (node (lf 319495) (lf 1026938369496236084) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 96768432144426) (lf 3557187619) (lf 3557187619)) (lf 13208400242012121219110) (lf 83572212531224)) (node (node (lf 1204243) (lf 1117019159478976588) (lf 1204243) (lf 1204243)) (lf 14161584323) (lf 2023635) (lf 136347495530507)) (node (node (lf 14698143899) (lf 107761266884616) (lf 14698143899) (lf 14698143899)) (lf 5436465223) (lf 3293453) (lf 1035911484024651800)) (node (node (lf 56628540137507) (lf 108861583835156) (lf 56628540137507) (lf 56628540137507)) (lf 122060489244874) (lf 3244363) (lf 131948912214044))) (node (node (node (lf 1269899) (lf 900819986669961270) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 13289062470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1957999) (lf 9328754716)) (node (node (lf 46731190542357) (lf 9371972927815693402198) (lf 46731190542357) (lf 46731190542357)) (lf 109964384813188) (lf 17114800375) (lf 819738698689249304)) (node (node (lf 4228112411) (lf 7305604284502109274124) (lf 4228112411) (lf 4228112411)) (lf 1712209) (lf 3195163) (lf 8855491081263790243864)) (node (node (lf 11879620745) (lf 7674638250666331865110) (lf 11879620745) (lf 11879620745)) (lf 12913288357382577635358) (lf 3375461) (lf 900819985864507436)))) (node (node (node (node (lf 1597575) (lf 1117010363385823276) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 91270202834976) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 7181475939) (lf 3539315)) (node (node (lf 1695889) (lf 1035945568885194816) (lf 1695889) (lf 1695889)) (lf 1466523) (lf 131407411994799) (lf 139647037456436)) (node (node (lf 118209782161559) (lf 7010438362724686807048) (lf 118209782161559) (lf 118209782161559)) (lf 1646665) (lf 1720444884563640414) (lf 83567179104280)) (node (node (lf 10625473221738958618640) (lf 82473304375316) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5704933397) (lf 3178801) (lf 100060658843676))) (node (node (node (lf 4630814725) (lf 125351037075508) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 107763145932836) (lf 16040452263) (lf 16040452263)) (lf 1603336999258325028) (lf 3506559)) (node (node (lf 3288604689) (lf 117653516222540) (lf 3288604689) (lf 3288604689)) (lf 1144019320927797406) (lf 132507191877809) (lf 109960223162440)) (node (node (lf 10805780631) (lf 91268592222216) (lf 10805780631) (lf 10805780631)) (lf 129207314800843) (lf 3482023) (lf 963853888912883736)) (node (node (lf 1351717) (lf 828755799856988180) (lf 1351717) (lf 1351717)) (lf 2040023) (lf 3440961) (lf 119852807847964))) (node (node (node (lf 1368199) (lf 1080990361923141684) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 104465416306736) (lf 12282388643) (lf 12282388643)) (lf 1071983720075411622) (lf 1116976279532273688)) (node (node (lf 5570224147) (lf 1026940568519524436) (lf 5570224147) (lf 5570224147)) (lf 15235342531) (lf 1728691) (lf 125351037141003)) (node (node (lf 18143888236557) (lf 114358336749576) (lf 18143888236557) (lf 18143888236557)) (lf 6375989319) (lf 3260687) (lf 1035911484024717336)) (node (node (lf 10847144912193109417990) (lf 6493974572352735019030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 745557) (lf 3490133) (lf 1080989262411497500))) (node (node (node (lf 42334217805837) (lf 1035927976699134006) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 15973417070) (lf 135802102669463) (lf 135802102669463)) (lf 69826572574767) (lf 126453166161948)) (node (node (lf 46732801187861) (lf 5460866824533992112136) (lf 46732801187861) (lf 46732801187861)) (lf 47833655337027) (lf 17114783975) (lf 83568521084952)) (node (node (lf 10805829787) (lf 90169349013516) (lf 10805829787) (lf 10805829787)) (lf 16174948553) (lf 3244321) (lf 5637505052)) (node (node (lf 96768164659336) (lf 999900282413105174) (lf 96768164659336) (lf 96768164659336)) (lf 14967070927) (lf 3408231) (lf 5637668908))))) (node (node (node (node (node (lf 548869) (lf 1117002666804314156) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 7674728322658879438870) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 17114587295) (lf 3457387)) (node (node (lf 79174300680324) (lf 8634103147273783115830) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076626847213796245654) (lf 111063828348996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69826438291503) (lf 5637505031)) (node (node (lf 83572884127876) (lf 6493884492663606050824) (lf 83572884127876) (lf 83572884127876)) (lf 56630687948871) (lf 16577650871) (lf 1080947480969052184)) (node (node (lf 12819095707) (lf 96766418878476) (lf 12819095707) (lf 12819095707)) (lf 5839151171) (lf 3309861) (lf 4295393308))) (node (node (node (lf 1597603) (lf 1026920777309929524) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 107762877497376) (lf 3154468903) (lf 3154468903)) (lf 15772459235) (lf 3449251)) (node (node (lf 1433759) (lf 963880277192048712) (lf 1433759) (lf 1433759)) (lf 1564735) (lf 9372026984762366017742) (lf 1080963973643681803)) (node (node (lf 7896026205551422750854) (lf 5903651732698609958920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1477220814650114056) (lf 140204243271870) (lf 1026904284635496472)) (node (node (lf 2617548835) (lf 828750302298767380) (lf 2617548835) (lf 2617548835)) (lf 52232641470487) (lf 3473717) (lf 1080963973643681820))) (node (node (node (lf 11074117765) (lf 117653516222516) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 12349390886) (lf 62126769446957) (lf 62126769446957)) (lf 125909249589412) (lf 83571943637016)) (node (node (lf 14026940557) (lf 131948912214092) (lf 14026940557) (lf 14026940557)) (lf 1597507) (lf 16174940336) (lf 1144024265575612488)) (node (node (lf 12416393365) (lf 882806691161735176) (lf 12416393365) (lf 12416393365)) (lf 8634058124478159274122) (lf 3211529) (lf 8043681219631762702360)) (node (node (lf 10773348923200854310916) (lf 891813891221798932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 136353804779672) (lf 3162439) (lf 136347495530524))) (node (node (node (lf 9740205138888510980100) (lf 100061195796534) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 891817192172601406) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1630363545429098538) (lf 3489890315)) (node (node (lf 12013723795) (lf 1080990361923141716) (lf 12013723795) (lf 12013723795)) (lf 55530505183301) (lf 8121147447) (lf 136347495596043)) (node (node (lf 1946329101) (lf 6051207673089068548108) (lf 1946329101) (lf 1946329101)) (lf 16040730831) (lf 3227927) (lf 8412679151501408124952)) (node (node (lf 11879637157) (lf 6493992586751244533782) (lf 11879637157) (lf 11879637157)) (lf 630813) (lf 3490135) (lf 100059182432300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807913516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 122055857782806) (lf 26941055131685) (lf 26941055131685)) (lf 9371950412022486253726) (lf 3408241)) (node (node (lf 647199) (lf 117653516156992) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 122059079008326) (lf 16711622839) (lf 16711622839)) (lf 132507192090831) (lf 100064618266676)) (node (node (lf 30238650343447) (lf 5903624711100845686792) (lf 30238650343447) (lf 30238650343447)) (lf 127008023044291) (lf 25233924214) (lf 900803493190008856)) (node (node (lf 14966841503) (lf 12349177868) (lf 14966841503) (lf 14966841503)) (lf 14698602707) (lf 3309863) (lf 117653515960348))) (node (node (node (lf 2483101701) (lf 117653516058676) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 91270471270436) (lf 7449468967) (lf 7449468967)) (lf 15504007363) (lf 3187075)) (node (node (lf 1187857) (lf 981894675970031688) (lf 1187857) (lf 1187857)) (lf 69823350956079) (lf 9372026984762097385646) (lf 9060384832)) (node (node (lf 18143619768329) (lf 7305631303900850290696) (lf 18143619768329) (lf 18143619768329)) (lf 14027399367) (lf 3187075) (lf 1116976278525083672)) (node (node (lf 6644097059) (lf 87970862596116) (lf 6644097059) (lf 6644097059)) (lf 12618104422856248672278) (lf 3408183) (lf 136347495432220))) (node (node (node (lf 1105927) (lf 131948912214068) (lf 1105927) (lf 1105927)) (node (lf 16174686353) (lf 114360350015526) (lf 16174686353) (lf 16174686353)) (lf 56631493189671) (lf 83571944030232)) (node (node (lf 11879587985) (lf 1144031961552699468) (lf 11879587985) (lf 11879587985)) (lf 5033746499) (lf 679987) (lf 125351037075467)) (node (node (lf 12416393353) (lf 104462731952136) (lf 12416393353) (lf 12416393353)) (lf 5436448837) (lf 3178765) (lf 83568521478168)) (node (node (lf 125355399856260) (lf 7674701299961603538964) (lf 125355399856260) (lf 125355399856260)) (lf 6107586635) (lf 3424585) (lf 125351037141020))) (node (node (node (lf 352267) (lf 1053942375476887606) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 936856486981271620) (lf 34638307581975) (lf 34638307581975)) (lf 130857656139978) (lf 9328656412)) (node (node (lf 29139004465171) (lf 1144042956669141076) (lf 29139004465171) (lf 29139004465171)) (lf 125907571876035) (lf 7986798679) (lf 1117010364392734806)) (node (node (lf 4228128799) (lf 7231799293808627335180) (lf 4228128799) (lf 4228128799)) (lf 14966972615) (lf 3408153) (lf 9371972893730832941080)) (node (node (lf 11879637129) (lf 7674593214670058078230) (lf 11879637129) (lf 11879637129)) (lf 69825364418639) (lf 3318163) (lf 117653515960364)))) (node (node (node (node (lf 1335429) (lf 139646433132588) (lf 1335429) (lf 1335429)) (node (lf 11068262641749675245580) (lf 12349292570) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14899871904) (lf 3359091)) (node (node (lf 1187975) (lf 125351037141056) (lf 1187975) (lf 1187975)) (lf 1564843) (lf 140203907735727) (lf 9328820276)) (node (node (lf 84023517438318590189256710) (lf 81372987424776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8486466154191170060422) (lf 16712122552) (lf 1026904284635430936)) (node (node (lf 35736342732825) (lf 6493929535256949604372) (lf 35736342732825) (lf 35736342732825)) (lf 14698569875) (lf 3391789) (lf 131948911951900))) (node (node (node (lf 4630618117) (lf 109956800512052) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 96768029491236) (lf 11745452199) (lf 11745452199)) (lf 1876069) (lf 3383707)) (node (node (lf 2214731785) (lf 8486466154184659615816) (lf 2214731785) (lf 2214731785)) (lf 17114325175) (lf 202317723713616) (lf 131950724382784)) (node (node (lf 1261025489527685128) (lf 6493992579054663139336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 936859236700815496) (lf 3293443) (lf 8412535036313332006936)) (node (node (lf 12013854883) (lf 90169885884436) (lf 12013854883) (lf 12013854883)) (lf 14967038103) (lf 3350935) (lf 1117002666804314140))) (node (node (node (lf 581639) (lf 1080981565829988404) (lf 581639) (lf 581639)) (node (lf 3557187603) (lf 12349423658) (lf 3557187603) (lf 3557187603)) (lf 13208400238163494748198) (lf 963853892201398296)) (node (node (lf 1543675923) (lf 1035945568885194836) (lf 1543675923) (lf 1543675923)) (lf 15235326147) (lf 2023603) (lf 117653516222471)) (node (node (lf 14698111123) (lf 7453376393276635529224) (lf 14698111123) (lf 14698111123)) (lf 6376005711) (lf 3162383) (lf 963853888913047576)) (node (node (lf 56628540203047) (lf 8191291198819703324692) (lf 56628540203047) (lf 56628540203047)) (lf 122060489244826) (lf 3244369) (lf 136347495596060))) (node (node (node (lf 1400971) (lf 100061195894838) (lf 1400971) (lf 1400971)) (node (lf 11437512780695877238806) (lf 13557497930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 62129856929895) (lf 9060384796)) (node (node (lf 29138736029701) (lf 9371981935014948159574) (lf 29138736029701) (lf 29138736029701)) (lf 1026930679425286276) (lf 16712130791) (lf 83567178907672)) (node (node (lf 4228112407) (lf 7231844329804901122060) (lf 4228112407) (lf 4228112407)) (lf 62127843418185) (lf 3440925) (lf 3490021404)) (node (node (lf 12416491657) (lf 855785094336987158) (lf 12416491657) (lf 12416491657)) (lf 12913288357382577569822) (lf 3391845) (lf 100061195714604)))) (node (node (node (node (lf 1335435) (lf 100059853537332) (lf 1335435) (lf 1335435)) (node (lf 1351106279510409228) (lf 891813892027105312) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 7181492323) (lf 3252619)) (node (node (lf 1433739) (lf 1053967664244621376) (lf 1433739) (lf 1433739)) (lf 1400987) (lf 140203773485263) (lf 900819990092513334)) (node (node (lf 6715326495144419672198) (lf 7231799291609604079624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535120453701) (lf 1720444884563640382) (lf 900803493190074392)) (node (node (lf 10625612834976808763408) (lf 7231817312605183361044) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 5704818709) (lf 3244337) (lf 100061195714588))) (node (node (node (lf 9463472261) (lf 126450682921012) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 108862657576996) (lf 16040583343) (lf 16040583343)) (lf 195719848296484) (lf 3539327)) (node (node (lf 5436088337) (lf 119852807913548) (lf 5436088337) (lf 5436088337)) (lf 35738356162593) (lf 16175186128) (lf 109960491597896)) (node (node (lf 10268893321) (lf 6494019600652427411464) (lf 10268893321) (lf 10268893321)) (lf 129207314768067) (lf 3514795) (lf 1026904284635594776)) (node (node (lf 55528894275619) (lf 828759098391920660) (lf 55528894275619) (lf 55528894275619)) (lf 1761433) (lf 3473729) (lf 125351037075484))) (node (node (node (lf 1630343) (lf 1144040757645852724) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 107763951239216) (lf 12282388627) (lf 12282388627)) (lf 1108012517094375590) (lf 1143997877296545816)) (node (node (lf 10134659219) (lf 1080983764853276756) (lf 10134659219) (lf 10134659219)) (lf 14161633475) (lf 135255098540210) (lf 126452897726548)) (node (node (lf 15944730714125) (lf 122054918258696) (lf 15944730714125) (lf 15944730714125)) (lf 7449862223) (lf 3293455) (lf 1053925882802634776)) (node (node (lf 15503515811) (lf 828750302432985110) (lf 15503515811) (lf 15503515811)) (lf 745549) (lf 3539285) (lf 1053968763756265500))) (node (node (node (lf 80999653353768227677749252) (lf 1053942375477051446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 107764890763326) (lf 105015642742935) (lf 105015642742935)) (lf 69826438324327) (lf 128649974218763)) (node (node (lf 46732801122309) (lf 5682227753418909384712) (lf 46732801122309) (lf 46732801122309)) (lf 47834058006599) (lf 17114783959) (lf 963853888912588824)) (node (node (lf 10805829783) (lf 828753600296828940) (lf 10805829783) (lf 10805829783)) (lf 16174948497) (lf 3277089) (lf 128649974349852)) (node (node (lf 101166211170440) (lf 12349259798) (lf 101166211170440) (lf 101166211170440)) (lf 17114587355) (lf 3457383) (lf 125351036977196))))))
set_option maxRecDepth 524288 in
private def p14854 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12e429e862889971d7c54b42798836107c443427184e2132c13c455b80a6156a585c0c9029601a2584c50509bd2c1e0c280e5024d0ed61da836f86de0c6217dc36905f52c161dd82f49607105c1e183809603106c21d410b871e0f5a082c10b002a041217dc2d906290bce179801905f52bfe16982f495fb16ac1314afb84a60ab413a42d589b2110c220804d05aa0bd257cc42708dd2bde215842900512bd626a83d4892f125c056475f8ebe0b0a370c24704351b4637086d095e708fc25546e187c61b82578c07100de2bb2577c6250c092bb620e846880e701cc06280ac8b930b441968312861715442e442278616089c0334ad1830603445684aeb885a11ba204c409071e0f520cdc2bf02de066a574c38f07f60f5201bc0b5006e0d44041461f8a8a019a21ac4af0c3e12b2219c43508652b9e119825095cb06040d2422985ba0b6c26f415380de08a40a9460b8c160bd2571c4950a492b8627f84030a512b7e00880849593109c2204173953a05ca562c233031e2b621b9c18f06e518de16483088c67123c056463182420094189462f833a02042a8857a86e708fc1b94627884e11ca30fc42d08bd17d62fa819c8c3b0dbc189461b84c6168c2dd82c08ad3045c2b485328c33009c17b45638ad62b22080c1010ac614ca30bc2d1063518562a480668c270dc416883148c1b1704161460b85ae0b5426f40db80ca2b1406d460989fe100c292460784e60a262d285a085070a0c26b82888a7301ac29c454f80aa153a0eec05503b914be02b852e8c0305b43094119845a046208ac16d022917ce0b6861880cf0144033406580a201920ecc05503b1020e03580828617015c185430980ae0c2208bc053022d0cee038833a810301ac04045e58c4e186a2e7c6270bc9170e31385ce8b63189c2d845718c4e15c22cbc6330b2d14c630f85308b0b187c2c2456b8c5e15aa0d5c62f035517062e185c08b57170c2d545dd8be617722ffc6150c0d17e630a85fe8ba318542e845f18c2a17e229ac6370a6917be31b86008b6f16dc30645ed8b6e17c22ecc5ef0c15161e2f78586871b18241c6457f8c1217b229bc6090afd14b6318852c89a3187426845358c2e13421c6c5d90719003e29b800e8a6714d400745318a66003a296c531001d06ae296800e833702dc028819a82e701540d540db81b6014c0b94149830205221a0c079068102260398088868701e41a141e580ba0792106c07704190c5602f8314823f016c08f412580b60492093c05b024d01a602c80688247016c091412180b604820acc07502b10c5e02f83168633017c18c431380be0c4a552c2d9154906d602e81b48337066c0324433886600a256ec21d0b37169c30a859a8637017c18d4adb891a14aa31ec0d1070101fe03580b3042a00d403f458f801e18f42c7411581ae04ac08a41db80aa076a2aec05915b5024e2ae809295b70efc1dd806895b3034c568c365015914e629c8082958f093405645638c12158a2e5c37d098d089e2e3854483bb077404941ab844e06aa2adc09315a2045a2abc411098d001e04985570ab618bc30f85450b96001c184434780f20d1a08cc17500da0462003c00700cd000e13780028233036c13781188ac3158404946358126155c317854500cd1866028812f022d15ae2ab80928a9f18d40ed454d8c661864268400b85a20bd2001c051000617bc2c781d900160014563400380a215342b5800283bb153c0ee4559801e024c2ac85308b2717bc2c94575846a12c229cc5390125054e049857502a52b3e11a84be8f2b1d7c162419b8bea066a103c06f040d1d7e31285bc8e571c14395884d01ea1e52382c70501e603ec3e947058ebe03f4382463d8bde14da312c6270c49157e2af80928bcf179c2f9863c8bb718cc2ed4acb8256099255ecabd04c52b0e1b380ac8293052406481a48b1b187c2c645f58afa152630f85488233014c0498ad10231173655e850e8aa318c42a8459d8b3a092a043c073010d16262688ac30be9153e567858c810f031c043434580f20d1229cc5570c5e153a297c5890b1e14bc29c85450b9a2b2a56bc55b01252b2e565806680070194001811495ab01e4569c36101592b3656680928acf187c2b34ad18ace2b3e30f855a959b15742b481149597001c18545658c5e1592309c053005e02dc09780650126184c2a2408580e602120b9c1730229171e31785c68aeb15d42acc6310ab12b262bc819c958f04540328ac58aca18bc2a24ac38c6e185a54ec5390b1d180e31986028c6b163c04985390abd06ae0d581d88b3b024c2ce86138c5e155a29ec53d0c2516d62708a9c8a83124c29341b98a8216d20dbc1b70372137a2a1c5430c692b06271850c957f14441328abd8c46168e31985a28a87150c3108510957713842884ab989da14822d6c5b90b4b18dc2d6453b8b4a0b0c29d85bc956f18d431b85a0956b094c1324ab3822209d230dc61b09a115ce27a85268a7f14fc2b94ab18a7616c413a45e18c6e1782557c6270b492ab608883ae955709240cc82c4955313b41568272954f005401282f48ad318242b44aa580be0da41894aa3897e131c11a837386e602b2550c50f08762a7e31185f78c6617da54ec50f0a3e188454dc6370c692a662728510952f139c28844bb8a22132c1314237848e12ea0dac1b5046e079210cc2470431) (q (ReplayFast.packedGroup 6 0xc841918a06803b020400e832106462b7c544841512460074096808106422b7c2088a27016e14e417e401d9246020456f801d02561b3200ecadf003a020402c808f0cba0ef44bc865708220eac4af408f803a0c7428583c7003a2b7c49180d701021944047831f06aa0f741d180590cb20fec4a981790ada17ca047c01d0a2618a42e8865102ee0caa046c3d7068d013e2a1851c803b2b7c00e8115124602041bc854b025205342bc81d3009e035c208808d0022021c21f408d82da017402c893b1282254c11180bd07560d742ad404f81ae0164027858d0122023c04682ff057e163c0cf89328b1f01644a142bf80b2253a0cfc2bf033d163602c893300b2250c02e8059127a02f40b680d700b2013c1118acd04de253a21fc29900b210fc33b82e50ce115e6036806b00de016429c88ff053e24122a5c01d16c9151e1038593163d0bfe2be85790ace15ac17f811686f3007408a808112462d9402c858d097a258402e805f08ba016406b805d009e07cc49e895512721144164803b034e19142c7837883a70164499401d95be00740408321022a0534513401d83a602041908923063a02dc094801d0022104429c82f505fb05b406b82fd0ace15f40ce816313210bf62f98a8a83a702041918321063a06bc544417785ca193a08ac92301d604545ad80590102016c0bb891b064610545ab41779246045409680591299045602c894d01020c8c08a80b714f210545124115924600b40328081064629e420a81d300b2248c075805b02a219042a285650a8e0204191802d00ba013c51089fb148604540b680d7022e0bf417f81770a59074e2a585371246016c20881d313be27f40b8819d02c6249c4b641d380b2248c075805b02a219042a285650102035c0e98a230be705e41d5811683a7248c06b85450aca151c016808100ba013c2f9811502da0bf41d582ff0a5a29140bbc1d30ad5020602f8a7502ee0202490c2470589242e5428325151915ee0f9844282ef028404b814d0349000e0bb80028103020402f8a28810302042bd8923016e00b4485805f00b6282a485c16d16c11b260b680b716c115ee02f8923124e058c4c9408181020c7400e801105ea2d92040c05900be016c4908923063a029400e8011082a24bc095816d05ea14e44a8890b00761b240b180b108820674213857b068615444ab834d01012d9602f805912b225e64aa831f12b91b3602c895500b21b3420a89328d9b0c7c366492392f20164491894c96b3017c02e850308bd248e4bc8b58923f016c02c891f063e248a364c31d0d912d6602c8b59122d2d8609785f58bea01924bccb6112f22d6402f89d492f32b7c02f8978810708540414b638c52144a2b6c3f30bda15b25b0c32115be017c4bc89d116b3051c5ac41d9834e07621dcc05f00b6136426983b896bf11ec1568b1887f315b42f683f88db7000c526458d812e0c7405283808a73004404343018446069c10a853901060c042a9858d03b5173627385cd15691b3602c895c8d931b3436482e70db52d1e2808b4695bf0c740d7c01d00220bd20d6c1af035a14d2537c50d0a6a188250ac4250885000e116800288c3168c134445d88c2134c22e497994e20c8453a4975864229ba493c09715bd24364868a1502be25e2486c16302b625d22ebc1a70bad199627e86649203106c21c48fd887e243c47e815d121910fe21f890102be249a21fc16302b623fa113c1c3087d00362e38948800b0034002822696b7016c02c8b5a8b8f0c8c1928a6c861315142e383088c37094c30d4b018bf62c025adc9a716b6244c02d805916bb04ac48d4b5b80b6269c02c892c96b3006c0088102934f269c09781311331269e4d3812d13bd2456491812b12292d5e09689fa96ab294454aca8f08a22a525a9c05d00b613ec12d828696a30ab455c8b4f85822d362e0863e9697168c1324b49825e04c44cd466580be017424984608c8f19943234b4780ba016c15b8b4584b60a2a5a1c05f00ba2d06212845e8c2b13d428b45d78446153a297c52f03b50de60d3822f03b5030e1bc86150bad00fe01f80c300d12cfe24d842d08b12cf616983409677014c0bc855e91bf1d7c289488187ca2202469c36d08d60b841a147278e4e0f7c1ee88c68e4f237c1f188d28c97192c393870101f61f3a393c0f301fa1d6a325c7270f2203d442446478c8e194407e864a8ccb2cec33280fb0ced2cee07a80f30d252ce62498b3789fa149259ac2e91667107421c4b31871e0f5417d83b8965f10942204aff888611040268afe85e311dc20f846485df0bbc1788028965b0ab416140498092022257ec41d087617ee57e85fa8a8313f42a04b2b854e149a4c0c21513011b2e27b8516859f0b3c2ac467987ca0f9c36546758cf20f8c33a4b2989161302593c0fb157d2c9621d86978be2169a334c25301e6099232ac41d0875193603c807507fe0f62324c6490cd2193407e86548cd303d407986968c93192433480fb0cf12ace2798ab28bbf16ac2ef4b2389ce2c8a558cab10c752c8e13a8511037218b2590c5e50c752c7e03782210abd2c7602a81a703552c6e116817b15ad2c66274851e962f033c58ac18101592c4e0678183015918961b883188977189425d4043808601a2588c41d15412a7e54f850e961f107421e46cd961e1aec17486cc961f0bac17286c2961b) (ReplayFast.packedGroup 6 0x134220411f830a039408f411781ae045a1a0c1bb068114ee29d8262886302642184afb89da2bea144c95305122bea5b9c11b03210a1e143886f81d2137a2fac5070be9097612e886e8963026c04e84b090df097c014486d90de11fc43643938a0e0e4c12f84de81c716c431d40e181c2038c26f4b71855a208247bc4e311ed2dbe1ca83429447070c511447988f22db615685b496d7026c04c82bc96d30b4418b41fb883a1192021c201008607ea426c3eb10992ab611982bc8d9b070c36684cd0be121361c28aac908321041f1884c8af311dc2bc4b6589da0ab45b24b6789d6179c28e4b6588f22d8e1238a7c96c30ab45adc60d0ea510c604e840e83bf10c40ef45e78bce0eba2f8c5f108752c3e1c1835a8bf717ec5874ac584a613b42f249fd8b2e16ea249c4931672130456284be8be317c45b145478442151a1adc4e713f90cee1ad833a96af024c2bf83f2969f094c07d8264964b094c27985e49603070c5804ab788c62adc4a94b1f883a119a322c1c30c8a087257ec25303862bf258bc247046e2c5c1604b1b8b4615ba1ccc02707312c061298b00962f14f42df4b0981d2048a1c8c39109bd22de27488b68b8b091c25c4243848a090c04942ed871e29120efc1df08bd06ae0d585c505d92b7e2128444959f01140fe4acd884a2c22507c3e9141d0dae0e68448868b0d141b5836d0879116620f847708cd078622f845903c212b2434c4e709ca21a2563c2d306852af60dd8342954314140f1842508b529f65a7851e94df11ec25b4a4588be116c521c371062528ee3a982ad169d1916322859885c30b8422046bd81e6065c35e48f9883e23e217bc04b05ed28e621581cb0885288e5928268944302f42eb48dd87be1ee2446c3df1119230646e83df1181186e156861a92732a7c59948d187ba0f8c468429d853a24e2507c47f09d214724fec25314dd24e649c83448e6303d439849e987ce202241cc83907ce1e323e3c3e30f8d1f0e1f187c293bf0f943bd478b87c60f943c549b587c6208241ec3e3107920fe1f1883e92f30f8c422496f82aa0aec48fc3d709aa14a2472c24f098d232656784c68aeb15d426347df884a1f6e282891e8f7f029c0d245a7883a094c27689530b4e16842f8853507362c3a37cc0fb0df11eee4728a968f4b093c05642eb849e2b1a16fc4fb051e145a14ec29d16720adc3dd82eb05be1df43e987d10f3e1f3c3c681c3083e1dfe5928952887b13d429242df853a1eec175843d12460adc19c877f0a960f9c20e880910ee0b7c464477f9672152c20e83e71012230c43b81c309e22a822a5c3e7118110f63dd82eb07ce20e2175c29d056e2ce41f2854b0f7e1f0c3bf87df0f4a1f6c17581c30836094c2fd843c8f7f0ce415b8b390f7e17fc1f1841d0ef61e743e382df8386094c27a82df04c51efe2ff83e312f2138c3e045ff87c61efa2a5c3e30f150b7e2d385ff0a4a11d4232429d8f76152c4da877d0f1a1f3c0e187d9124623c43d5896f0fae24e41a1802700320b7c17081cf077a0f5c3e58299053a137c27d89df0f3d26d63dd854b07ce232c41c8809124623c446081c3136a232449389390686009c00c82df05c2073c1de83d7117a0a6414e84df09f621dc4efcb07055a27a451d83ab147126d646081c312df1384588454b87c60f943c5854b0f7706ec49c83428a970f941f187c90f860ce43df841d136a1f1c49c834305be0b841de83d70f760a741c184eb09be13ec27b879d0a9625ba4dac3e507c61efc270897987ca0f8c3bd81c31621130e12084c292df1f244a887c092af070c4a9c25304c5254620f847f08c9250e28b81ed098125061be84be92770db4056493986c20db425f492f8fae0f9c4644927911a0f9c3d54923918a0f9c3e9491f83c6117a35ec2ad0d7923fe1b0836d0989055e1cb815707ad23ee1b08342856f0adc280852891e30b641b483428c1b183431f48e584a62af2288c4ff09bd118623085108fc702a415e430181660c02265c2ad09951ef60128019020d099e12982668f2b1e54288475389da0ab428f470b883e138c53741bb85c20b4c22041b3837606cc221437989c60de417846cd957a144a35ec53b1569197631185128caf195c476465989ee116232bc47b11c9191655782688c8311e423f88e68c0b03f407d870a88c311843114261805209842fac39309bd174627a8ae28b1f03f407d86f68b1b11dc47545798606114a2a9c7e301fa23c22a5c2530bca18122a1c47b163114e60be80ac8a5f007435e44a989ea14a20bac85d08fe218a061c0bb0185054e0ba8152894f015458d41d389ca074a0bbc37502ed020e01a808288db08cc58b4463855a2ae221fc1c304390de65778510868f136c22f42ff884e110a002c0b90009066e098802d03350bf61b6823908da12aa002c0050a5d06c61ee81b0857f29dc53e846314ad074e1c183b083630f941f187bc835f13bc27284eb11f5067e0cf83dd07c61d4a0cfc75907c21bf20bbc3231215013e270804e822b062c15e408f83620792043c4a7015612a2040c9bf122607d44da401d803a0204491808f022a104420a805b010e05dc0b88a0e82ef016c4f14087882a016c4f18321063a05dc02d8011010e06bc4b74177826202dc01681630be9045602d8059003a2492048c5530b0a071a047c31d010200740d7805b123e))) (q (ReplayFast.packedGroup 6 0x128e07980fb0f550be627e840509461492025c04b0f7a0be203dc07b081e279410a89f2906b01ec10889808f7f08a418947af81361efa08cc1190f5e03d407e87288f5f1d74079884a8db713f429440bb845a02ea184c6db06aa0c22167c071059d18ce079813316362ad20a2c229062d01060a2804086d7294c51c8af705de0daa248c4910c651e960cb88de8be3144c099853f0c5507f62f881fc8f2f1e9407a80fb0f2d1e963ea80f3109d1e6e03c805d047a24ea399c733130e25f410789828b3727ec4e4812d1295085e10b859b04c51e4e23b84b68e9711d45c544c395760ab431685b50b8211d426182c08e9308fc58a47478252041449646bf817a1afa399c73314aa084c51b4733842a08445194731846a12f4128470d8756275a381c2d106251b6e19184308d7f089456b4447884e111a31bc0d3046a2b0a31ac01900d1186618f8636817702ec31a460581ce21ba065c059019602b228ec18d024110c605d80668283050408f4365815a125c57183650989023e0478202881f103c109820f12d5103e4b3821113cd0dce44c87af01fa20d2137c0db0ec907760ee826f0efa03ec3bb426f81e603d43f641dd8e261bcc07e870c831f012c084418989ee122c5c641198e061f4407d879281b71814398879a8083033402040218822036c25f848b091e11d426388c90a5e008456483bd078a062408c81dd05be0fa428e863b031e1d2c3a287490e660e0c20d8b250e3d077645683e3114d063e1f4851d0c76173c0c786bf10ea213445784010f49063e1c18b6702220f8c4394189918622cc1f188aa823313ac45b4021897e123c46484c700420b8c06d848b08ea0fa446183c5077a1864481840f031a063c08c88c3117609040c481dd0a3a18e431f85db0b820f7445a888b07060b145b3812b0741062645688af070a2d9c088818910e9077627488b107ba22e208cc74507ba1d1a06dc4c7120e241408c80da831313ec5a240db831212fc24583b50db6036c1918924831312fc4838021091e232429788c3031a0edc21880ac823314bc25f84c709160ed436d89070042036c1918119129e093c1b94119897e122c1da86db01b60c8c263811904de24f40f6894c823312fc24583b50db6036c191894d0a5e12fc24788c9098e122c1da86db120e008458980db064624cc0b680bf06aa093c0f68aa3127a0624494822d00da046418181dc81b714bc25f848f1192131c48380211626257451580b714f223945518373031a06245418a0d143604bc48681f3148200bc06d490d898e09bc0f68a4e8863240c2184907897e122c1da86db120e242c544832112b9242e191831f12a9241e26384bf09160ed436d81f914f20c7c53846db8a5e12fc24788c9098e241c4ac890b00421b6c3d240218026008403b82f88db72a3448389590176131c0b5818d031e060c5058a81145204bc53a81ed0db5241e26381f914e924160fa82ff05e5240e263852f0802093c55146bb95fe0bca30cc1e705fe0b7c30c81e48a5f007429783e30d75230e246843d082212fa33cc3e507ce230a33ac6790ce9057e0af84628e6b084c10889b286b304b44e142cf86b20b3a2c3c90d0b0d189e31387351206083c48347358422084c49b471b83ee110a1a3c4d7068d189e4828935042a24fa03bc07700f2189a077c25701de099237ac71b0e6a03f437a4b35899a098a3ebc0c707030d841c045898b1210e23a7c3e70e9d1e6611181da86a70d4c061440d881a2b8a392c7d701f61e6237fc7250dfe03f43ab4b2b948e27fc1378a6a953f0b0423a8b2a8be306f42f84619802e186212ec25d0051284e27e849908b5179e27585e70a41268654f8b3481070f9c041497789162baa4b9c3630631258e2d885cf04ea133c1d8415f969a2cb20adc96302be056c4bb496392e6058c509458792c626ac0ae89a0812300d410a8091010515562c3855493b7276419189d4932f276c1d589d482b30f240ac4919813202a41c048a986c22b1a403c33907a901f6403807d115124460c681248667265c48c8910830b0114199806881cb03940c2431b824a048c04c801500d10b661b482d906352e46029805504ed159e2b38531070e045a09dc3ff07ad037e09d80df0245062e0c58124969703ec5a5442f837a1eea187c42f061e117a5c7c4e308fe1472590cb210a412e36216845a91ff23fc247846e851313b4144400584460012558c4ed15622ae2569c17d00ea0344569463580a218d24cbc131025e265a5c5c42708e12e2624684c0970f12342384b85854e2de25c1c1d708a91ace35982ad0d452256129889497030c845444b7f82560b0a5bec12d025624ca30fc02f163a187a5bdc0bb017e04da5bcc05f00ba016c2828a3109b60a2a5aec2e306ea0cda041c0b301050c0602b8300957f13d4292823f09510106020806894a7110451c82ee90f321fc1f18878912b03cc55f4497892a125a2fac3ff082d15d62ba84be87b701d403c83da84bb09742fa4891884a14140f18a44911b223444883e3112910a6224844308520bd248cc13102562462142c28303ce110c26d84d3050928c6282845e917722cc1ee88ba91ef012c083442b8856110a1c8c507072106be0d788f6934f0fec085488d87ba2232496c9a7125a2d74489498194a6260451842ed89aa0bb25bbcaff15f106160c2812096eb) (q (ReplayFast.packedGroup 6 0xf8c4664633872e0f52014c1cd039600a230fc95107d2201a307c401082d17f62fe88ea8a970a2c2a587ce8c0b0f941f187c08bff19e43e845fd87ca1f822edc0ad06fe105a2cfc04d159d166e14e83d48b131e2c41c457992f2214a297c89b07ca1ec2292c74f0df913fe46d83e3119d092e2cf824a89cb213c271c3e3108512e60d18434856f0ffc15b428b87ca17fa072c0e50515126e50783d489330ce4574436989362cfc1b48aea892f065c319417f82fe0492248c09d01520692236c1fd0df102d60cb884c800b001405a4397800a0e5a12ec00504b911ae002887488c3001443942eb800a0baa22ec0050921111e0028ad48873001431b4435800a1d221b2c00506c910ce0028af684c3001413043b9800a2b4a1ccc005092d0dae002836a85df00141774305800a11b2039c00500e50b8e0028ad08507001456c427b800a2a8a056c005015900a60028028840b180c2fe404980921ed41f388a483fb03f407a871e82ef0ffc09d8b6f07b101261f2804882432bd404b410d891a0ffc04b80b915b613545c382a30275042e4cb899c820709ec0c540f980460e62061c41b0b1102265458a8707a22862024c3e30f65011e0448049008e111a05dc60f0b8902e61ff84d909a60f54235809681430014219409787fe149202fc2050e9501761e384ff0216047c598405b89322cda01bc3ab006d01663028120803b107c2bc401b825e1272008c4770b89001629783bb000a030c33b400581f200141f28650800b14bc050809701f206941e0817700b6065c1f286e50db2278c0bb8a990c5614fc00286df09c6190c07c801b0022040c0508097034a007402f805d00b20434349864708c202e448789a313560c1430f40a587f62cc2002c0050a5d028e12984ed055a1d4c31c863b16c2168c2d88acb04e9001600283c10d550016002801d00be017422e8475014619940528b5907720fa402783bb0d8d029602e805f08ba11d437885b5054e2de435940a380ba017c00e8177014613f422f8419168602ec36183bb0dd5028e02e805f08ba11d405280a3086a141428186a316da1bc205dc0bb00ba017c22e847503fa0eec37641fd8a26188c31485f70a7a0b8a05dc01d05061b043638b5908060ee2002c01d00be017402c8a990c5214f422e8475000a0a0c363866509fa1b145a1845f0d86106425c824103f900160028b4701750b8e02f805908722d7425b4005800a0a9c5bc80bb81f202ec2858292800b017402f845d08ea05dc54c862d0b8218842f085a50c46176c272850b089603e400e80a30142016c02c85b50cbe0b8c15e86a902222acc48e82711402133c1d7835d000a0b02171c0f90cbe017402f845d0746029405180590a0a1a7421a840f0dd203ec19b838305c514e60888a048507017402f845d08ea00740bb8b6d0b6a2e1434f410789c611dc44c40c387c619c205dc0bb0186194407cc3c30a5d030e05d852f07c60f0c32740bb8a5e14e40bb805f00b6016400d8011025202ec083892d082a104c1dd80c30d361bbc07d8999138e0eac4e540c3802204a400d81070776030c07c80fb139903e602c805b002204a400d8107125a064c02e868e8187016c02c80110252006c083859b07760c7402f84e7152e188c31085a30bc22d3c34c838302220ebc4fc891b13320d7407c80c2817704a4297831d02ee017c02e805b00b2006c00886af0d26041c321892d032610541dd859b0db22a64311862d0b46170416182a705061a8455a8111055603dc4fc891b13da0d5405d468f8d1e1a641418a99054e1d7a357c5390dc91aae37283e30da5030e1f180c28a732d4c1e080a30142185415e801d0d3e017402d8b2a82ef05dc35742e385c60e820bbc3e30d5504e609c895d17022a3209cc1771216256205cc1990f2a02e409c431b876e062c25440b580ea14e2059c0b3131a03044c240b3816602d452c413f827e0c6a107c20f12f50e46272888484bb0e4412e4397872e0e54014480587ce231a169c2d317160d0a30cc0cf04a112765168a2908a2287211cc49d047113161bf84c486b30c0c2c3430b86b2251201bc619061600da22ccac115de11623fac17102f2278a13fc27f04751fa6088878e8ef30f8c3bd470f900a1c3c3fa87e9109a1de23b1c763125d22c63cb870701fa1cb23e3c3e711951d8e1f287c68e6b1cd44b2460d805a02dc09880648b5b18342a1426f8b5a0b0a06dc0db04de1f6407988528e131d8c1f287088213009400c8108893b1274575418f954e063a033c31d00cd214646e87cc8e5f1f641f187c88e4b1cbc39280f501e62142397c7630e1203f439748af935e2df44f1488b91a60f52442c4e709c22212439c0d111151506274887285db136417644938926150230cc3550c311cc60698730881b10b4509430f8a060c3a0d7c50b035d010619a8040850f13fc206425f84be0a1a176c39505d9124e3328492835f13840d7440b881625ba2b6c56d022d22b60478200801b0034539414589a6136c0a248ab8b6209ca2f8c1110be1229e27b8a1503d22d0244ccb0d0a1d222e1b3874890eb2b843a486088aa30ffc21e40838b161544041807e90e7107c23f8454881f0df41e3423988e611bc11c84ae80f701ec207896890df044413b484d822218ca11dc23b03c916b62d682728877070c2fb85a3166a10ea1dbc3b71221) (ReplayFast.packedGroup 6 0x1192124c33d081108c6504831f1415084618589f683930b9c1748808805700ac184415d87a2256a097c8af026204bc4ce415b8b0e23f4190815b12ca07240ae899e839326a419089aa80ff289c4aa812f141100d601a821500fe15540e4420796fa249201bc211006d0406016802b12c90036006810112ea252a041c1a701061e620fec94d14f20c8c53a418b86de189421e41018b8e0c7c4a340ef93d21df201ec3df0ef60f84405400f801e1a4a008c23d0a4d003e36085890d361eec0de800f142a110c2ff86790d1e194434f400f8d3600442c481290a96139c28786230b462ad43dd80390c4216941298b910c06107449c8af1007a2bf40df823106b60f9c07783e102ca003c1c388df0a620aa42c885d5040e2c7c19d8aec807b139c5888939007a143c311860315e2107431085a50b46094c55a81bf06b608c45c881fd070e0e2408041138556044c13a417587fe2cda073c0e70a49054e2c784a30e75004634980110d81023624c83788023062c273808d0a160a4c28686290a7a0a2c1438011084a140c08289cd054a07742e2824708ea296c22d81e714290046273850d0c422a6c314853d0c46168c15f815308f205d42fe83e5049200443bb42bf8c121acc1b384910c850a1e0c58287142a06f43dd8588850f062c145850b0526023408289cd02321a3c06d8105139a142c14383bb080616243628abd00ba29ec36387cd079a29da152c8b10f2e1d82145c4e70a1a188c2d1828b0e7620b433487aa85170f943c3858f156909b65658afa8493094c55a8b4f073a1c2c3b94175902e0044475415382ea2ad41248b4f073a054a124c8f30d1e239a0bac1750ea6218a0c5c18b0516062c273808d13420eec0244231952e188427382530b15074e34e87d88317139c046850d0c46168c0e9818b109208ae3258ab48317139c28686210b4a188c30185a30bee0e8c599865503fa1c8c3c681970f4a132c0c541fd92ae003a0e9c8970ffa255c416418b854e2b84429400f807a2bc420e84e704a62ad40df835b17220b3406c800f0a66164c1c683cf03f62bb41158206811b023443c808d0a26188c2d188410e0a2ad20b3c1fd08da1e22046c50b011a0f1a0b0c7af00e50236046869281d308c40f2408d811a03a43ab83e30ea103a60468a970c46168c0748b4f07c620ea074c8470cd21f2a073c3e307ca1bea06ac5ed07ba0fda046c50b0526039c1c180d501d2058454b86290bf2054c04689ff02ce139c20f84770e1609b422a41538ee21cb4129870a81d3035407380e902c22a5c31185a3169e0c7427182bf107d0356073850b0526103c53c80d502a6107c0b081678cbe1ca20a9c38306b6041e1f1872081ab2a5c315853f0c4217841f2811103a627fc5bd805706aa048c583818b0926035450b8a6b02a6295a073c16101d22a5c31485f90c46180c2d184e7063a039c0b3875d0ec21c8c20f848308ee0bc4083825312a62ad41ad845508a609240d3803907120ea416782ab1645059e54b86230b46139c15282bf0da2059c42542bf82222a5c315853f0c5214f42fc84e7083e120c240801108b211dc083879308aa092402a81d50a8e081c0ca85910be204dc2a4802d08610a9642787971569039e285829301d22a5c31185a3081e130c073875d0e261c8c3b2841f12a61b341ad81bd0eb60e1422186510eb103a6351816109ad02a610682a4811b048c0928b071222008c01280e9014e02a4106808d09560afa277c89307c6223a26bc8690a1a188c2d186210a160a4c26b841f09de039c39d8b0f0e39039e08889ff02462c1c0c580e709260a92277c73d105e19a43d64481883e120418384528907107c2418b8289af1b44419874109ae22720b3c6230b4618844a981671569135e3dd81670b99124e09181250046029c10642a189ae0a82217c2330c31001e02b8006884703742b342cf80ae0b3a1c8c4f312c50c0601a830086130c8c18441db848220d200ec4ef0039059e01c85a504a62e440ed41618a160a4c08289cd0e5619240b3849303ba0e4428686230bee142c1498105139a05843258a150b1209de217869282c3142c1498b330d9a05820b3c50b052604144e6851303ba09dc34d84230ce1058608289cd073e1e340b2816702c228944c78a170f5e12440be8072884713f421146d995162a3c190895e89bb2a044a7832114fd0a8626e82a1027509de13b86708b17107449c839b0a69108e31685c10c5214f41238a9f0b8909de34986c10d3611e434f41db81da16940888ab304ee069c11681db0b1614b421183870a691b0e27e86c28cbf0f8c32f875482eb05d442046d382222bea363c0fb07c61bea362c4e707ca225429246c3894a116a33cc1b10cf20f9c1f088be8d831b043e187d28d830f941f388c48cf306c442846718ce219e2359cae115e61822357c76f0e6e0ab439f46ab866a0802354c2931159181646888c08bff18142ff42ef85de1102351c86707c62192350c40105d51a7e397869d87ca1f1a34dc92707ca0f8c3d446938d261a6643b83e70f3d1a4e1f283e30f391a3e23f8b6c8ca3134c32842a187fe0a842944679900a1f5233bc10512c919c61f283e30f8919962d085a51551197e2738253164d194626c83ff1116025a1efc3e307be203a327c09d04a10b462128b4105a22912323c37f098d190e20184168c6f)))) (q (q (ReplayFast.packedGroup 6 0x2c1c29583d505fa0b642548003001a02bc0d180d10192031414983cd063a010c4b289c9137a26fc48989991396271c0358357044205e41d5800680871c940d7864a806f000c00680370136068c06880c90d520ef41e0818b040500de0c080030c9a00dc0218434806f060400182b9006d01e61b9827b162e038a01bc60907fe00da006c64d07fe033c0068181060a08cc03c8609006f025c26a83d5034a0b64223803680f30604326804388c20dc40d280378786052c101400d819e0ffc294852b09aa08d41ea836d0085000e1ff802b0006033c12883ce80070ffc00183d907aa135414c852880070ffc00180970a56135409d800d02960ae41dc8403115900361ff80030a5606042488161082a0ffc001843d052614ac04b84d502760a8c5c5800f0c122c1c16c84910e4a0dbc16989c9137a26fc4cc89cb138e00dc4e2400380560db417e80030956109c19f800d00860324062807907822bfa03ec1530f0d01e603c808d0c9a0ffc0804079884e0a841ef83ff02ae047c32680290e1201ec40187fb0fe2207405a8780808719341ff8005086a247a006c1a30342103a001c36d0c9a026c235830109aa04ec58383ff157e128400782d9047a08fc0538343158e00640428079034a010c0948403029602cc006800300fa1eda03cc02b0c9a18f4021c02506d500ae33c804300f2172c1be85f5005628542128b2f065a020426a81e708bd0206021867900f20df42e5841707fa183c1ed82ea80f319e416a807907aa0ff420083db05d6155a015c679008600ac20b83fd0ae901de0b3811906061bfa026cb750885011e1bf83988087105425f802b00860db455e40438086073451c8675082618cc33c40438056285402183c5082a131c0678491034a060c2ba4043811a1d8a015c047098201dc263837f084e11042e58b29005601e4239829705360a7c16a84df009a020416f81b5078a1454021408186fe11745c48509082a06445b98185050209f4100404d8aae011e03c897715f2109c22082ff009a11cc03b81f5036612f424684750af6011c1e082ef078604144e6872501b6013c1f482aa808f123c01584270882185c1e6402b884e0e8c104824102aa25dc57c84bd008e0bfc22081bd03ea01342bd83bf020a0eec582833b058e07f40b389650102272401589c682ab082403b825d134e055412482ea84bb0d041bd848f097d082621388ff0412191c1a0842700ee269c0aa829f07510826594825d077a109c23982090c8e0bfc220804d0aba22b41df829284bb01dc12e436f8e4a19da1adc0f501e6208a1aac425088217244534107820e1c8a18bc7a708f61e8a005c4f7165e285428b88a7009a002a08fc11f12222c241eb430187fe025c11f852881af035c1d583f90be50b9e129866515690b860de82fe84ff187c5c7416782ce1d143da80f3106d09ee2a988608447088c10a806b00ae0d542ce8377060108c61188a0c8407093c024407b80f609ec1c440e384fe1fc205dc4ed04e6038c55c4069887602ea009c01300d104060ab802880f3040403c84c7097e23241b688d30882110c59e804d05c20f4c101841685c31a841eb81cb072d040608082e106622b22080c2e11592109c35d406582020192170c8fb11520b820c1c181030612a214ec2330ae504b64d68931025a278204ec319062e027431a41cf86ce12ba00ac023002a073a146c2a501b611ec08c42878e0e056c3a6428586de0b6418b82db07a9097651c842704b905160a28b690881097612d84410886013412e427f902a03f43c0427b92ca1cd410a89ba849f0bcc09c42278bba0e82101c0cf000902c6058862e83ff2a042288a48831f063c0d7c5890d9a04720c7c08d0a9504f63f381110fdd047607783e313bd01d603a85da8237014c21140e58d2e089a052c2e70091023650a808d014a0bfc1e386c10bfe19e428982b70c4618a4310869f0c0617e454d825b08fe15044a88b8f0b6a074419c83e9054e10741ec84d501c9023617f811b0d8219c42ff808d0cf1046e17f867907f60a7457440a5814a10c41e340a587860f1c08d81af0a0e04740528678823711240c783c7023610ac153828d085201140ff827f02a2105425f8475050d046e224835b05fe0f1c22184db09a6182c0098045051a093c101828502360bac1bd827b027a105a1adc3bf035f06bc28686290a7a1a6c33880490d3e17fc537835b06ee17143bd83e501dd10c615b8678883b2aec3108a9b0cf21b0424d85fe866f05e42b641b782720cdc02440f981f206da207c0770813128424f80ac85df10cc1774403829a17d21acc7010ed60d643b343df871e14421e7cae70a5502562f183b080d3025403443cd83fa012211dc4fb0a2d07965a489148023079411d801086670ccc4d2892b025a2772001c98912fe25b40018908878f0bfc00743898e6a26c2127c24f07110ea622e8470871b11ec2e24389896213121c2c9db122d0de647483e311a90d6e2ff833d88f619c219dc2fb0c2611ba103c12f033d01ee03d812d0c4d04be0978207122d0c2e022806886131c441f18712815702ac3f142bf857e190432b42f1813602742574251846a0942061c38301850b3e276851f115618ea15fc8f30b1a23ba074c20301d207fa155c1570cf10aa60078762851702ac3274099814e026412842878b6a1a7a0fdc1fb11f2) (q (ReplayFast.packedGroup 6 0x13d42088529087a0d9c55f83c100260334056c2bb0159020e4db89b9010627020b4c1390091059e1e28003033d0586279886e82b7231c020880882af094c156853a82ab02f4086415186ee01220a7c2e90091052e05e80b2828f06c445f83e70f99038e2db85d9018e038c02a8270828702f40b880b281cb2d7c072413b8efa17143ea40f980061812008c0f9002101c64c08071041e2612096c0030cf104860c08aac81cb1d4c231835f055a094c2e085ab03720b041618953155202f40b880e4818318dc46b409781820d5c05c403b83e2011a014c02904b614140f1889104522d02014c0290a0a2b240f1832d168100a62c485130c46168c04681bd04c6095412b84cd04d200a418e84370a0a180c04b8aa103c607dc23a8b41065a0cbc01d8a87152211941cf834f118900ee096895d127a25541a4805500760482096c051005a04ec0968a8882770d2c090c2cb024104b61a48352824f0b14160821f02de02c201bc1bd024e166430880370d35049e55784ba80d701ac2b4412180d606aa08fc06b0ac5046e0358a20822701ac35f410d80d62d5a085c06b023504260358558820301ac12140e580d6175a071c06b1675035e0358b1c81a701ac25340d180d6156a067c06b0a59031e0358560812701ac04940c580d615aa05cc06b0abd02d6035854e816701ac2ce40af80d6180204bc42511e21f6a014c4250a0a19d404b81e304be2d041868028812f2b7c19687de810f0bc404381cf06ce0e0411c408f83861dfa03dc3b3161101c64c081db042628d2037c4cf0bcd01b649e895908a22582035c06d0cba01ec03583e50ce501ae047859700e201ac03786890dc200ac371408f8d9e165c035806f0d0a10fc348407b811e0f8c2cb806d0dba02340de807b0d11023e0d7806c80f701ac037821c80e31ab41f186b080db01b4057807080db01b4047868880db01ec038806d07ca0f14329406d816601c403d806d00d601bc0cb80f3012e19140b48577155e19a405a82df00561a9205ac2df0d4d02ce03883e50d2901c6038866b05be01ea038c6670cda1984035806f00e202cc56e89528167091c34081c3005619ea038c6610cce094c038806b00de085c0de81c30cf60bfc33f821b0b2a17bc2348419088502be1f386ac812f01ac03780968137000c1a240978dc227f4490408f87ca1982040c0f5020d01ee37383e30da901e60f2812c80eb03944ab40738d2e2402034c6f506b61e7c07d878480cb08d414e405f84a6181c55a4047884a011a02dc48b00b501762798112808713c423d804280b713dc4a1818880b313dc1b48354808f13dc168844480870ab45b140418a1e188c31485970a7a00de10c805f0b8900764e9870d1335000e00e83ff0006016c15b82a8803b0b7c00182f90c9a0ef427e83c100860a843df8175094a007405680c900e60ffc36d8461032600dc1e2805b001a0c6c30a865102ee117c15181e9008207741c2870e8087000c1e28615003a19341de84fd02ea12942fa865100b20be41ff805b02ee02b406380cd006e0f0436d82a109be0a8c08282ed03d20474020c07b01cd00de06780d30be9007600183c107fe2ce40c189190c1d000e32683ff000617d40208081008613d42548abf006e12f41bf8365030e007201bc3ff008612a414c808100860ffc00185f500820f6401b864d157e0f0448c80ad018e04ec06683c500ea0ef427a8059031611d416a86bb009204bc0ad8107050e1bcc1ac80690ded010e2058081000617d432680470c9a020400185f50872010c1e183bf050a00dc02083ff0a320f2403a807909aa140429183d502761f5c583808f009201740a7812916060bcc05784dd0db205ec03289d514c228a44c9895902c6066a032c35d07ee17ac2a48065122e035c492408f87862bfa03cc0750542193400185f500860efc02083ff060202b405780cd018e0adc0ab812700f2137c1ca8029031e1d8a03cc0370086000c1ff8529054e17d41e183bf050a04a41ba85190792012417986d900f20a640ad4085835e152a03cc7f5010a01e40c781af037a1e843dd879080eb000c2fa804109a602e403a40858bd617b42a4858100ca0674499405d82a203345814043856e020400185f507fe0a4c021823d00ba0cd4398808e80870a4c04080030bea010401b83ff010a029c02e837d066212ac56480431399021604080030bea193421c8293000617d41ff86ab00b902061ff852b012e135414c813a80f301e43fa810b07e901061ff836106ce048201bc0370102128400185f50082193415b840b087204140a388ac81030ffc01b80b9012e14ac26a813b054611c203ac3010956025a01bc0030bea01d404b8367006e05da03ac5f507fe13541ea810911f500de00183ff0a520c0404b818700ea12aa00ec10d02ed000e0018143020900361e28104800f00a40464003856e19341ff8003000e00342e883bd07821544254818b082a10d402480c9049d0036003800d003a0604003864d092a08fc1cc84b9060a0324354400d821a0ffc0068096803b001c08683ff0a52003626a859a800f000c01b800707fe12a4295852909aa04ec0be864d0812003c1ea879b15c22c1c19c8475001a012400e8b2b029a0a4a00ec37910f22224441801d040a07ea006c3ff0a52135409d817d07860692003c03715c20ffc29484d50276) (ReplayFast.packedGroup 6 0xb61af83a702f203642fb81c5037e0f2c48083f3059a033c2f4402783ae089416740158836009c0df81c5017a00540e1825309da00b402a8057172216cc2fc8456805b02f4013817104a602cc0498b5f0a6e18e431d819d0b4616c4136401582e2094c276835f0ea618e431d85a30a9a16c455a8afb02560052013c41b055a094c2768ab708c62ac4590815f037e071431c816d017a168c55a8acb002b042c2be819c8027026c044809f004e03840158013008e01ec09f80150245009e027809f002604940238079014e009c04c88ac804f013c0098089027d007e43e80fb1051000e1f2800280270384050804f013e02240968013013a0c6405580cb1289004e04f8091025a036c050804f0112004c00f8033020e01dc4a48a67005a2dac5728a1f0d9203f40134033813e0414096874704222dac572401f80260244050804f013e022409689f913ee01dc5b58ae50e8d004e04f809100d204b406d80a1009e022400f8a47002603a44ff4013813e0224096801313f1007e01f81b503d607bc03881dc802700fc0308a6713162dac0198ae5003e287c095816302da1bf400980b081d3046403b804108a204ac5ad84ee8123027c04840a1813e041409689cd0103036c03482ad02a601f40408926804702ac18c401f94da0c2c4a440178046007c00b80a1041611c202dc07903bd001e02d800680b3016400340e18d96001a005c00b000d00860108006819b196400340978a2a001a03dc4f9000d01e627b8006808f145c003403b800e07dc01d401d800e07b40f98046801f001c1e08007077a001c0078a79051e209440f8291020e04143c2806900f2065c4d684130922006400e400f800e29e41488107001e0ab4147804f09de04445068079876e05fc20b4035924e0ab4411400f800e0ef40074025800e0a3c1488141076e025a007c00714f20a440828089004a041c1478519001e040c5b58ae500f207e401f81f703e20c2c01a89d9020e03d43f48068806b266c4fa897113d627bc50380f5034e053c01a400f800e29e41488105020e009414789cf01ea01a43c78111140601bc0a0812500f60fac00740258112001c53c8291051e211c012878c813f0f14003409b8476001a001c027000e000c34e4027800e0f1401380898782001a013c08d01120094073808d124e1af4349402589d6249c4118107055a04440cb806f165a0fbc1f885bd0b7215c42d88391153604dc13a827100821d4c0228259045e02d200cc703154a0c4c00c82db16160094013408d85be001a044c3e7117a013e1de8006802b008c00a80e8804b2a94189804f004a027a027c08d0112013c04d40cb96d225cc532804f14d100f61c184eb0a69003e01e800e817f094c276826e813f05f40ac409b94362a4c1e88a90812f01ec0074091820a2732037c06f156102364af815d125102161c8863a80930c9c024408386520122035c32b00910196190804880c70c8c024404f864a0122022c063009101061818048807b10040a3403781f2238a014c05300d5001e0038762801f0f5c0a340078052162400383e5010a003c04680370ef100a6042802b0ce1003e0428589001e09dc046400f801e2aec3108a9b0c46180c2d18007010a00ac2c4825b031e06f40e581cd04d203f41ee814700522b34360827f0bfd00a655d86290a7a0e3c1cb80290cfa19bc331838d0d05003e042808d010a04b401585890a2618b42e086230b46165c00381bd04d20f941f180fb01fe14bc3c187e5048e049a003c12d0d3e249c0968085005600f455d86230c521884301853d1536001c26c8425057e011402088e711da09fc0a34007801e0214096804f00522a840f18a31061e0c441c984ad013e001a027c12d057e19c4022c5b505620abc0278abb0c5214f42fc86230c06003c13584e10b8a226425b86871022204c04b841f0a8205cc233404187c204ea01ec0850056021404681bd09c2056c1f3811d00821f52013c3d5028d004e1728048802306a4084400d844e16a2001c011080e10140098045082600341e08049077a0f1400181390c6200f2009c011080a101c1e083c50026009c03280ca804f02441e083c50c2a07dc01f8011077a0ed430e844b03e2009c16e87bd081a1b0c106873303ba020c4b2409187820f1430a81f7007e0114006804901c202fc06681c914c629044ca809b012207c40d38a4e81370114006834d01f22a44564809a819b02fc0068045151102fe1de83c10092003402283c5007e18540fb80e10022104c066816714be18540fb803f0092264451e8a85017e185416f81f10636292c118816d0445059e0e4831f132628fc53083510122069c0f88a4c81c303840b3831f132628fc10a8a6082cf297c4c88215147903865318a41042a2652066ca2b144e0c7c5144045878a00441de83c1154e14742098003008a0b5c179803d0e361852022c2f5008a00f2056c2f711ee109c070403d820a081a008c03d015a185427a802b077a0b7c294800d0782000c20b842f019a07a450a8010819b167c14a860a815b0f04179803d887a13d429483c1077a00f45218295045100f630a84f50a5200340db8149082d003600684f5082214a421e8731082a0ef41e280030c2a040c066803d02ce0ccc33a80ad0e4e091c44640ad882210f41b38abf09ea14a41bf80ac807b000c01e40cd878a))) (q (ReplayFast.packedGroup 6 0x1142768043048e29f4420884b08ea29744e0842d009e02ac3de83130199003e0058001107a0004046800b0252006402589c107ba0094027800f133900660a7800113a2297c027808d00d22824007c00f048e04f2007c08d103e0444277400b811200040968579000200640468021009e04a40078151001600e4420400b95920bfc0058033028a00fc03187bd0159003e0008019011a0084007802d108200f4022c82316ca1fb201ec3e3007320845b287ea805b04b4213800b010e2dda010c001124e0f8c415401b889600540208a110c4a282a00cc4e500030234349812d04a6000449380190d72013c277811109e60e0c5a5856f0b5e178c0998135156605841d783b102e202dc116835d01aa031a00cc001124e00642d08b4e803313b4000892704a616942f0804f09de00f40888ab302c20e0c5a583af056a0acc0d683b10ade0fbc2278133026a02dc05a400180022ad42d085a5025a013c00c811115f6125c3ec4019956a168c2dd85a10b4a2a6c46d88d90dae2bec17384ed08c61d4c1568aab0a86006408783ed079608bc0d680b480032ad42d485dd0b421694129812d07ba013c00083a109920e0c5c884ff00332ad42d185bb0b42169454d8afb05ce118c3a982ad021e0d7c11782c102aa0b0a000c04f156a168454d85ab04a60e6c03180890032006c17384ed0ea6074426884750002106422d80c08037013c09684fe803316a429f85a10bc2044427983b100ca04d200ac475002a250419e4015811a0054000847b0896220418b4015811a027c00a800108fe112c28c8475003221040838021097e1304022805b16aa146c0ff8121093a065c3c240198056023404f800108fe006439c888704f21fe451180fb10fd0066000808d08ea005424284870896146401084bf09820114120824d00c2016c0368b550a3607fc1608aad022a04842dd816b0b46014424e80b70172031454e85450c1a09a405781d913e10056000847b08ea0054046881f10e200ac260886b0fe6016402d81c3145e114451f4015802a000423d8475011a25044384015800211ec2258475011a21b44388045097d0006000858880130e741cd807304c900060008019002a015400480010836094c242847b090e13a4156807915f6025c04885bb0a9a0e9c027802c802b0004129848700360ab455482e7017e16bc2d885a30b7a254c16081650029006e000801984a613a404489270052005e0a780c280132c04000c26b08fe11ec225851908ea000400488a1113e130425f809f049a018402d873f0072114400b8021008a01b4547851b03fe045400c801b141501161b182fb062a0b7423740398012000423a847b1142146404f873f0982016c030824d00b212fc35a8485090e13a4517893d0072146c528828305c6063450e80af13e100e6135805f149203ac08a8019025d00a602784ee802f25044504009800211ec23f802b114611d400485a1002e16942138af90d6e094c0dd804d013e1d0c01484ef00f60982014c26b089611d41d18ab30222058416c851b08a2282c4888a9480130b844a9400188fe11ec22585190002027c00482530b422abc2d28045155100260158953037a0bfc3ba8b4f057d00060008253090a11ec24384e908ea002402a844d03aa00e457d8045155e17944a98ab5038201245a88053074e05e406e802907160cda029c6bd169e1f3a024c00108ea13a4243847b090a00240228aaf12a6070402a844d03aa00e457d82530bca037455a8241048a01240af8179074e034435e84c10fb901260b68acb0216044a022c4e9090e12140008055089a075401c8afb055a16f431d82c30582118c122817104a6011455a85a10a6a0e9c1e5810c808b04ac0b2811e80730ab412985af037216c42d1854d0c7e16f44a98ab501b2118c16182c1038205c41228101021215fc1c3838b07e500261568253155216bc2d885a30b7a0b04120809f09821db45a788e0800311ec00087ff00562002000c25308f6121c27482ad0072014c000800901162e4414485b1038e16f42c2824b058100e623d807700e20ab41298485090e13a403c8aa915f611340ea8451012e05e404885bb0b7a168c2a685c304ca254c06c8039038e160c1dd8565018a035c08b8045059a0122048c2c301220b0203bc253090a11ec24384e900ee024a04bc15f01222d4203bc02b055a027c38b868b00ed024e156809f0e321a3403bc079156501c640d802b103100b627782ad1602094c23d8475005a0b042dd85a304ca01dc03880fb101901de04f876901f62362016c48509de13a41568b01090e11ec03b805500f22bec048815f04a60b0c2dd85a304ca106c2a6802d02ad02460b6814a80f306e42d8863f0b7a14841618143058101de20d8253055a13a405f8273017605c42d985b10bf216f422b82c100ae052a038c02b09de027c08387670e2a070c26082410c3500ee12986390c7618fc2d185b10b8209945bf8afa802700ec009401d803a004a012c025002501a606f801280c7025c009406183f2004a02dc1ed002501660f98012806707dc0094005806602241798004808f276401fc91700c6275200cc181057900160098079029a022420a8491009e104c00c805b0f5e05a40f881490192117c1a38005085a02a2019c089025a004c015814d082a109403c804f08260164248801903c1) (q (ReplayFast.packedGroup 5 0x17fc2a5869b0b12001c046800d01ce04b4259858901f60f8c3ce80050f9100363dc89230d32029412985fb038603ba004c5890022094c278800d0112002400b812d013e004c0e94009801a106c008809f0b1200240478309124e04b4007804f11b50026006808900221624004800d01121624008814f00ea027c184400981f6094c0044013924e003c292400d802204b4005808d013e162400983bb002a006c0068018803723d400784ee801b03ec2788253070604445a5856f0b5e178c09a8133156605841d783b1016e0c1c069854900ce00bc018800d04cd005627882530eb61dbc39f865b0d5e1d9c00a8a3b0ea60b3c01383830c7218ec31f81d5158a168c2d885cf0b8210842278ab500ba0b0c1d680ff01e202f41f781088027004c2c48011025a002c04f876f0e7e00543a986390b4608aa009c011001616240098019924e003c01b40138b120044096800b0026006402788f4803316240088013001e00a2009c4f104a60e0c088804116960252008c08d0d2500265a785df029e00241d0400f802a028a005c02b0003027c0004005855a2ad417385a10b462a6c2d285bb0ea6118c57d82c1058600541af822502f202f408d80e30b4e1222000c0e7011a0004096812901b600143cb8000800b003c005800101f6249c07680f701e602240278005025604c40ca81990d32094c01d875309da2bec55c828901ca11f41af85b10ba616f416084b5010601ac3e58057074a0b2400884d0800b000400580fb124e003c02782c30b5a16f42df85b90b6214f454d8013000a00641f4841706ea08dc07d892701e61f2c36987f68033148455c84eb10f5004e07d8927003e1b4c060400f800204b409480808017003c0968013011a207c00588228027003c0008129025a09ac040400f811204a400082a5025a0004007812901b5003e00780210222013c00c8129000201bc1f58025003620e408c80f500fa004c325814f05e62822009c0eb0252004c00e8333048e0772010c04f0002211c07a878e803304a4027800f04d605fc002812d0032217c42c8111008228140118a0a803304b4007804f000a00640948001051a00140c9802116c220ca010c12904d605fc0c980210b5a13ba010c11100350066431885d10ae00540208111010a2c62007c00f011a208a007c08d1369002e1f18b711089000600084e501120234096800f01322ab4145806100160004094804f024a006442d8831104e21541568538803304b4000804f0032053c01089d1025e172420a8046804304a43de804b062601fc31e81b68033208c42980350a72211a007c08d000204a4096800f124e208c3f68853006a) (ReplayFast.packedGroup 0 0x890016027c00180010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14854 : (runProg 6 (evenMask 217) (s14854,get4 s14854 0) p14854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s14854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5244 u86 86) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7258,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u112 Z2431 112),Z3801⟩,⟨⟨Z269,(R Z5470 u106 106),Z269,Z269⟩,⟨Z1387,(R (R Z7780 u52 52) u116 116),Z1387,Z1387⟩,Z2837,(R Z4111 u78 78)⟩,⟨⟨Z462,Z6716,Z462,Z462⟩,Z1771,(R u121 Z3057 121),(R Z4745 u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z6972 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z2079 u102 102),Z3475,(R (R Z4935 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5316 u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),(R Z7448 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2521 57),Z3858⟩,⟨⟨(R u71 Z327 71),(R Z5640 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u93 Z1485 93),Z2866,(R Z4330 u106 106)⟩,⟨⟨Z541,Z6757,Z541,Z541⟩,Z1822,(R (R Z3234 u61 61) u64 64),(R (R Z4788 u90 90) u102 102)⟩,⟨⟨(R u112 Z791 112),Z7061,(R u112 Z791 112),(R u112 Z791 112)⟩,(R (R Z2160 u44 44) u58 58),Z3563,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5369 u90 90) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z7559 u52 52) u116 116),Z1182,Z1182⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3895⟩,⟨⟨(R u7 Z344 7),(R (R Z5711 u102 102) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z2926 u116 116) u118 118) u128 128),Z4478⟩,⟨⟨(R u108 Z582 108),Z6831,(R u108 Z582 108),(R u108 Z582 108)⟩,(R Z1919 u102 102),Z3339,(R Z4833 u96 96)⟩,⟨⟨Z881,(R (R Z7126 u52 52) u116 116),Z881,Z881⟩,(R u112 (R u108 Z2285 108) 112),Z3619,(R (R Z5007 u78 78) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5415 u90 90),Z141,Z141⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7716 u52 52) u116 116),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2664 u116 116),(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R u65 Z421 65),(R Z5776 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1704 65),(R u57 Z3019 57),(R Z4571 u106 106)⟩,⟨⟨(R u46 Z659 46),(R (R Z6883 u52 52) u116 116),(R u46 Z659 46),(R u46 Z659 46)⟩,(R u71 Z2007 71),Z3390,(R Z4865 u106 106)⟩,⟨⟨(R u84 Z950 84),Z7197,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3716,(R Z5050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5258 u86 86) u102 102) u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1064 93),(R (R Z7270 u52 52) u116 116),(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2438,Z3823⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z5506,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1392,(R (R Z7810 u52 52) u116 116),Z1392,Z1392⟩,Z2848,(R (R Z4215 u86 86) u106 106)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z6721 u28 28),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,Z1787,Z3069,(R Z4749 u78 78)⟩,⟨⟨(R u71 Z746 71),(R Z6992 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 Z2099 57),Z3498,(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5322 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R (R Z7472 u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2541 121),Z3862⟩,⟨⟨(R u71 Z331 71),(R Z5661 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1558,Z2873,Z4366⟩,⟨⟨Z546,(R (R Z6777 u52 52) u116 116),Z546,Z546⟩,(R (R Z1843 u44 44) u52 52),(R (R Z3260 u125 125) u128 128),(R Z4794 u90 90)⟩,⟨⟨(R u1 Z821 1),Z7074,(R u1 Z821 1),(R u1 Z821 1)⟩,Z2204,Z3569,(R (R (R Z4980 u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5376 u90 90) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,(R (R Z7603 u52 52) u116 116),Z1202,Z1202⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z3976 u78 78)⟩,⟨⟨(R u71 Z365 71),(R (R Z5715 u102 102) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u1 Z1663 1),(R u57 Z2940 57),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨Z589,(R Z6841 u28 28),Z589,Z589⟩,(R u46 Z1926 46),Z3353,Z4843⟩,⟨⟨Z889,(R Z7132 u28 28),Z889,Z889⟩,Z2295,Z3644,(R (R Z5011 u78 78) u102 102)⟩⟩,⟨⟨⟨Z189,(R Z5434 u96 96),Z189,Z189⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7736 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5781 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1726,(R u57 Z3029 57),(R Z4586 u106 106)⟩,⟨⟨(R Z673 u30 30),Z6905,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u71 Z2016 71),Z3427,Z4873⟩,⟨⟨(R u84 Z998 84),Z7206,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2401,Z3752,(R (R Z5196 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5272 u86 86) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R (R Z7292 u52 52) u116 116),Z1079,Z1079⟩,(R u112 (R u108 Z2485 108) 112),Z3828⟩,⟨⟨(R u7 Z316 7),(R (R Z5600 u96 96) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1440 84),(R (R Z7835 u52 52) u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2855,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z503,Z6737,Z503,Z503⟩,Z1808,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4773 u86 86) u102 102)⟩,⟨⟨Z754,(R (R Z7014 u52 52) u116 116),Z754,Z754⟩,(R u121 Z2123 121),Z3521,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5346 u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),(R Z7502 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u7 Z336 7),(R Z5667 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1563,Z2877,(R (R Z4431 u96 96) u106 106)⟩,⟨⟨Z557,Z6788,Z557,Z557⟩,(R u108 Z1855 108),Z3319,(R Z4798 u90 90)⟩,⟨⟨(R u65 Z840 65),Z7083,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2213 u44 44),Z3575,(R (R Z4990 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5380 u90 90) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z7630 u52 52) u116 116),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2632,(R Z4010 u106 106)⟩,⟨⟨(R u71 Z369 71),(R Z5726 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1689 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4535 u102 102)⟩,⟨⟨Z593,Z6856,Z593,Z593⟩,Z1937,Z3373,(R Z4850 u102 102)⟩,⟨⟨Z917,(R (R Z7150 u52 52) u116 116),Z917,Z917⟩,Z2310,Z3656,(R (R Z5016 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5440 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4078 u78 78) u102 102)⟩,⟨⟨Z450,(R Z5786 u106 106),Z450,Z450⟩,Z1754,(R u57 Z3033 57),Z4618⟩,⟨⟨(R u7 Z714 7),Z6912,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2022 71),Z3434,Z4895⟩,⟨⟨(R u84 Z1004 84),(R (R Z7225 u52 52) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2420,Z3757,(R (R Z5206 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5279 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z7375 u52 52) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2507,Z3835⟩,⟨⟨(R u71 Z320 71),(R (R Z5615 u96 96) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 (R u93 Z1476 93) 94),Z2862,(R Z4278 u90 90)⟩,⟨⟨Z519,Z6753,Z519,Z519⟩,Z1816,Z3211,(R Z4781 u86 86)⟩,⟨⟨Z775,(R Z7043 u28 28),Z775,Z775⟩,(R Z2131 u106 106),Z3530,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),Z7532,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3882⟩,⟨⟨(R u7 Z340 7),Z5682,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1594 93),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4465 u96 96)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z6804 u52 52) u116 116),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1871,Z3326,Z4809⟩,⟨⟨(R u65 Z853 65),(R (R Z7105 u52 52) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2241,Z3614,(R (R (R Z5002 u78 78) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5389 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1250 57),(R Z7692 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2660 u116 116),Z4018⟩,⟨⟨(R u1 Z396 1),(R Z5758 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u65 Z1698 65),(R u121 Z2961 121),(R Z4554 u106 106)⟩,⟨⟨(R Z647 u78 78),(R (R Z6867 u52 52) u116 116),(R Z647 u78 78),(R Z647 u78 78)⟩,(R u7 Z1990 7),Z3384,(R Z4860 u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R Z7165 u52 52) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2345 u110 110) u125 125),Z3703,(R (R Z5020 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5460 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z7761 u28 28) u52 52) u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2827,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z455,Z5855,Z455,Z455⟩,(R Z1762 u106 106),(R u121 Z3047 121),(R Z4739 u78 78)⟩,⟨⟨(R u7 Z723 7),Z6939,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2052 u48 48),Z3469,(R (R Z4925 u78 78) u86 86)⟩,⟨⟨(R u84 Z1013 84),(R Z7250 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z2426 u48 48),Z3780,(R Z5218 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5245 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7260,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u112 Z2433 112),Z3803⟩,⟨⟨Z270,Z5479,Z270,Z270⟩,⟨Z1388,(R (R Z7789 u52 52) u116 116),Z1388,Z1388⟩,Z2838,(R Z4112 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6717,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1773,(R u121 Z3058 121),(R Z4746 u78 78)⟩,⟨⟨(R u71 Z740 71),(R (R Z6980 u52 52) u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u57 Z2086 57),Z3488,(R (R Z4936 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5317 u90 90) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z7450 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2524 57),Z3859⟩,⟨⟨(R u71 Z328 71),(R Z5647 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 Z1487 93),Z2868,Z4334⟩,⟨⟨Z543,Z6759,Z543,Z543⟩,Z1825,Z3255,(R (R Z4789 u90 90) u106 106)⟩,⟨⟨(R u112 Z802 112),Z7069,(R u112 Z802 112),(R u112 Z802 112)⟩,Z2189,Z3564,(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5370 u90 90) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,(R Z7592 u28 28),Z1184,Z1184⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z3935 u106 106)⟩,⟨⟨(R u71 Z361 71),(R (R Z5712 u102 102) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2927 u116 116) u118 118),Z4490⟩,⟨⟨(R u108 Z585 108),(R (R Z6837 u52 52) u116 116),(R u108 Z585 108),(R u108 Z585 108)⟩,(R Z1920 u102 102),Z3341,(R Z4835 u96 96)⟩,⟨⟨Z882,(R Z7128 u28 28),Z882,Z882⟩,(R u112 (R u108 Z2286 108) 112),Z3620,(R (R Z5008 u78 78) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z5416 u90 90),Z159,Z159⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7725 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2735,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u65 Z422 65),(R Z5778 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1712,(R u57 Z3020 57),(R Z4579 u106 106)⟩,⟨⟨Z663,Z6894,Z663,Z663⟩,(R u71 Z2010 71),Z3417,(R Z4866 u106 106)⟩,⟨⟨(R u84 Z952 84),(R (R Z7200 u52 52) u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u62 (R u46 Z2365 46) 62),Z3718,(R Z5054 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5260 u86 86) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1067 93),(R (R Z7276 u52 52) u116 116),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2443,Z3824⟩,⟨⟨(R u7 Z303 7),(R Z5590 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1393,(R (R Z7815 u52 52) u116 116),Z1393,Z1393⟩,Z2852,(R Z4229 u86 86)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6724,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1788,Z3071,(R Z4750 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z6994 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u57 Z2100 57),Z3500,(R (R (R Z4941 u78 78) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z7481 u52 52) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2542 121),Z3863⟩,⟨⟨(R u71 Z332 71),(R Z5662 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1559,Z2874,(R (R Z4426 u96 96) u102 102)⟩,⟨⟨Z547,Z6782,Z547,Z547⟩,(R (R Z1844 u44 44) u52 52),(R (R Z3261 u125 125) u128 128),(R Z4795 u90 90)⟩,⟨⟨(R u1 Z823 1),Z7075,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2207,Z3570,(R (R (R Z4981 u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5377 u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1205 u20 20),(R (R Z7610 u52 52) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2613,(R Z3986 u90 90)⟩,⟨⟨(R u71 Z366 71),(R (R Z5716 u102 102) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u1 Z1666 1),(R u57 Z2941 57),(R (R Z4516 u102 102) u106 106)⟩,⟨⟨(R u108 Z590 108),(R Z6843 u28 28),(R u108 Z590 108),(R u108 Z590 108)⟩,(R u46 Z1929 46),Z3355,Z4844⟩,⟨⟨(R u84 Z894 84),(R Z7134 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u46 Z2296 46),Z3645,(R (R Z5012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5437 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1341,Z1341⟩,Z2757,(R Z4063 u78 78)⟩,⟨⟨Z440,(R Z5782 u106 106),Z440,Z440⟩,Z1729,(R u57 Z3030 57),Z4598⟩,⟨⟨Z705,Z6906,Z705,Z705⟩,(R u71 Z2018 71),Z3428,Z4889⟩,⟨⟨(R u84 Z999 84),Z7210,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2413,Z3753,(R (R (R Z5197 u86 86) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5273 u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,Z7299,Z1082,Z1082⟩,(R u112 (R u108 Z2487 108) 112),Z3829⟩,⟨⟨(R u7 Z317 7),(R (R Z5608 u96 96) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z7846 u52 52) u116 116),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2856,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z512,(R Z6738 u28 28),Z512,Z512⟩,Z1813,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4774 u86 86) u106 106)⟩,⟨⟨Z758,(R (R Z7020 u52 52) u116 116),Z758,Z758⟩,(R u121 Z2125 121),Z3524,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5347 u90 90) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R (R Z7510 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2550 121),Z3875⟩,⟨⟨(R u7 Z337 7),(R Z5671 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1571,Z2878,(R Z4434 u96 96)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z6791 u52 52) u116 116),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u108 Z1859 108),Z3321,Z4801⟩,⟨⟨(R u65 Z843 65),Z7084,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z2219 108),Z3577,(R (R Z4991 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5381 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z7633 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2634 u52 52),(R Z4011 u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z5729 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1692 65),(R u121 Z2955 121),(R Z4546 u102 102)⟩,⟨⟨(R Z620 u29 29),Z6860,(R Z620 u29 29),(R Z620 u29 29)⟩,(R u7 Z1981 7),Z3375,(R Z4851 u102 102)⟩,⟨⟨Z928,Z7153,Z928,Z928⟩,Z2336,Z3660,(R (R Z5017 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5443 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z7749 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4079 u78 78) u102 102)⟩,⟨⟨Z452,(R Z5787 u106 106),Z452,Z452⟩,(R (R Z1759 u102 102) u106 106),(R u57 Z3034 57),(R (R Z4734 u78 78) u86 86)⟩,⟨⟨(R u7 Z716 7),Z6924,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2023 71),Z3437,Z4897⟩,⟨⟨(R u84 Z1007 84),Z7227,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2423 u48 48),Z3763,(R (R Z5209 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5282 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z7390 u52 52) u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2509 57),Z3837⟩,⟨⟨(R u71 Z321 71),(R (R Z5616 u96 96) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 (R u93 Z1478 93) 94),Z2863,(R Z4306 u90 90)⟩,⟨⟨Z525,(R Z6754 u28 28),Z525,Z525⟩,Z1817,Z3231,(R Z4784 u90 90)⟩,⟨⟨Z779,Z7048,Z779,Z779⟩,(R u46 Z2141 46),Z3531,(R (R Z4951 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5364 u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z7536,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3883⟩,⟨⟨(R u7 Z341 7),Z5686,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u93 Z1595 93),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4470 u102 102)⟩,⟨⟨Z575,Z6810,Z575,Z575⟩,Z1893,Z3333,(R (R Z4828 u96 96) u106 106)⟩,⟨⟨(R u65 Z856 65),Z7107,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u112 (R u108 Z2273 108) 112),Z3615,(R (R Z5003 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5407 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2661 u116 116),Z4025⟩,⟨⟨(R u1 Z398 1),(R Z5760 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1700 65),(R u121 Z2962 121),(R Z4566 u106 106)⟩,⟨⟨Z653,(R (R Z6872 u52 52) u116 116),Z653,Z653⟩,(R u7 Z1993 7),Z3385,(R Z4862 u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z7170 u52 52) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2346 u110 110) u125 125),Z3708,(R Z5043 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z5464 u106 106),Z247,Z247⟩,⟨Z1373,(R (R (R Z7766 u28 28) u52 52) u116 116),Z1373,Z1373⟩,Z2830,(R Z4099 u78 78)⟩,⟨⟨Z456,Z5868,Z456,Z456⟩,(R (R Z1764 u102 102) u106 106),(R u121 Z3048 121),(R (R Z4740 u78 78) u102 102)⟩,⟨⟨(R u7 Z725 7),(R Z6949 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u112 Z2064 112),Z3470,(R (R (R Z4926 u78 78) u86 86) u102 102)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7252 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u112 Z2428 112),Z3783,(R Z5220 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5249 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z7263 u52 52) u116 116),Z1023,Z1023⟩,(R u112 Z2435 112),Z3805⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5480,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1390,(R (R Z7801 u52 52) u116 116),Z1390,Z1390⟩,Z2842,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z6719,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,Z1779,(R u121 Z3059 121),(R Z4747 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z6982 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2095 57),Z3491,(R (R Z4937 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5318 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2535 121),Z3860⟩,⟨⟨(R u71 Z329 71),(R (R Z5653 u102 102) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R u93 Z1499 93) u125 125),Z2869,Z4347⟩,⟨⟨Z544,(R (R Z6762 u52 52) u116 116),Z544,Z544⟩,Z1831,(R (R Z3258 u125 125) u128 128),(R Z4790 u90 90)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7071,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2200,Z3566,(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5372 u90 90) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,(R Z7594 u28 28),Z1196,Z1196⟩,(R (R Z2610 u116 116) u122 122),Z3955⟩,⟨⟨(R u71 Z362 71),(R (R Z5713 u102 102) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2928 u118 118) u128 128),Z4502⟩,⟨⟨(R u108 Z587 108),(R Z6839 u28 28),(R u108 Z587 108),(R u108 Z587 108)⟩,(R Z1921 u102 102),Z3351,(R Z4839 u106 106)⟩,⟨⟨Z884,(R Z7129 u28 28),Z884,Z884⟩,(R u112 (R u108 Z2287 108) 112),Z3632,(R (R Z5009 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5432 u96 96) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7733 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z5779 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,(R u57 Z3021 57),(R Z4582 u106 106)⟩,⟨⟨(R u46 Z665 46),(R (R Z6899 u52 52) u116 116),(R u46 Z665 46),(R u46 Z665 46)⟩,(R u71 Z2012 71),Z3422,(R Z4867 u106 106)⟩,⟨⟨Z969,Z7203,Z969,Z969⟩,(R u62 (R u46 Z2367 46) 62),Z3719,(R Z5055 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5268 u86 86) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u86 86),(R (R Z7285 u52 52) u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2444,Z3825⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5598 u96 96) u102 102) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1428 84),(R (R Z7825 u52 52) u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2853,(R Z4241 u86 86)⟩,⟨⟨Z497,Z6732,Z497,Z497⟩,Z1794,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4768 u86 86) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z6996 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2105,Z3501,(R (R (R Z4942 u78 78) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R (R Z7488 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2544 121),Z3864⟩,⟨⟨(R u71 Z333 71),(R Z5663 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1560,Z2875,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨Z548,(R Z6783 u28 28),Z548,Z548⟩,(R u108 Z1846 108),Z3317,(R Z4796 u90 90)⟩,⟨⟨(R u1 Z825 1),Z7077,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z2210 u44 44),Z3572,(R (R Z4982 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5378 u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1215 84),(R (R Z7616 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2626,(R Z3988 u90 90)⟩,⟨⟨(R u71 Z367 71),(R Z5720 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1668 1),(R u57 Z2946 57),(R Z4530 u102 102)⟩,⟨⟨(R u108 Z591 108),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u108 Z591 108),(R u108 Z591 108)⟩,Z1931,Z3357,Z4846⟩,⟨⟨(R u84 Z906 84),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u46 Z2297 46),Z3649,(R (R Z5013 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5438 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1355,(R Z7741 u28 28),Z1355,Z1355⟩,Z2761,(R (R Z4071 u78 78) u96 96)⟩,⟨⟨Z443,(R Z5783 u106 106),Z443,Z443⟩,Z1735,(R u57 Z3031 57),Z4610⟩,⟨⟨(R u7 Z710 7),(R Z6907 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),Z3430,Z4891⟩,⟨⟨(R u84 Z1001 84),(R Z7217 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2415,Z3754,(R (R (R Z5198 u86 86) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5275 u86 86) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z7300,Z1088,Z1088⟩,(R u112 (R u108 Z2498 108) 112),Z3830⟩,⟨⟨(R u71 Z318 71),(R (R Z5609 u96 96) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u93 Z1474 93) 94),(R (R Z7852 u52 52) u116 116),(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,Z2859,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨Z514,Z6743,Z514,Z514⟩,Z1814,(R u108 Z3107 108),(R Z4775 u86 86)⟩,⟨⟨Z764,(R (R Z7029 u52 52) u116 116),Z764,Z764⟩,(R u121 Z2126 121),Z3527,(R (R Z4948 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5350 u90 90) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1165 71),(R Z7512 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2551 121),Z3880⟩,⟨⟨(R u7 Z338 7),Z5672,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1572,Z2888,(R Z4448 u96 96)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z6794,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u108 Z1862 108),Z3323,(R Z4803 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z7085 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u108 Z2220 108),Z3579,(R (R Z4992 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5384 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z7641 u52 52) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2635 u52 52),(R Z4012 u106 106)⟩,⟨⟨Z387,(R Z5745 u102 102),Z387,Z387⟩,(R u65 Z1694 65),(R u121 Z2956 121),(R Z4547 u102 102)⟩,⟨⟨(R u93 Z641 93),(R (R Z6861 u52 52) u116 116),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1984 7),Z3378,(R Z4854 u102 102)⟩,⟨⟨Z932,(R (R Z7156 u52 52) u116 116),Z932,Z932⟩,(R (R Z2342 u110 110) u125 125),Z3665,(R (R Z5018 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5444 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z7752 u28 28) u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2825,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨Z453,Z5806,Z453,Z453⟩,(R (R Z1760 u102 102) u106 106),(R u121 Z3045 121),(R Z4736 u78 78)⟩,⟨⟨(R u7 Z719 7),Z6925,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2030,Z3443,Z4898⟩,⟨⟨(R u84 Z1008 84),Z7243,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2424 u48 48),Z3775,(R Z5210 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5283 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z7421 u52 52) u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2512 57),Z3841⟩,⟨⟨(R u71 Z322 71),(R Z5620 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 (R u93 Z1479 93) 94),Z2864,(R Z4310 u90 90)⟩,⟨⟨Z529,Z6755,Z529,Z529⟩,Z1818,(R (R Z3232 u61 61) u64 64),(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R Z780 u48 48),(R (R Z7051 u52 52) u116 116),(R Z780 u48 48),(R Z780 u48 48)⟩,(R u46 Z2143 46),Z3545,(R (R Z4955 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5367 u90 90) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),(R (R Z7544 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2585 u54 54) u58 58),Z3885⟩,⟨⟨(R u7 Z342 7),(R (R Z5708 u102 102) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1604 u96 96),Z2914,(R Z4474 u106 106)⟩,⟨⟨(R u108 Z579 108),(R (R Z6816 u52 52) u116 116),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1911,Z3335,(R Z4829 u96 96)⟩,⟨⟨Z864,(R Z7108 u28 28),Z864,Z864⟩,(R u112 (R u108 Z2274 108) 112),Z3616,(R (R Z5004 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5409 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z7703 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2662 u116 116),Z4042⟩,⟨⟨(R u1 Z402 1),(R Z5762 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1701 65),(R u121 Z2963 121),(R Z4567 u106 106)⟩,⟨⟨Z654,(R (R Z6876 u52 52) u116 116),Z654,Z654⟩,(R u7 Z1995 7),Z3386,(R Z4863 u106 106)⟩,⟨⟨(R Z942 u20 20),Z7191,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u62 (R u46 Z2354 46) 62),Z3713,(R Z5044 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z5468 u106 106),Z267,Z267⟩,⟨Z1377,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1377,Z1377⟩,Z2834,(R Z4104 u78 78)⟩,⟨⟨Z459,Z6713,Z459,Z459⟩,Z1767,(R u121 Z3055 121),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨(R u71 Z733 71),(R (R Z6957 u52 52) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u112 Z2073 112),Z3471,(R (R (R Z4927 u78 78) u86 86) u106 106)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7254 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u112 Z2429 112),Z3786,(R (R (R Z5237 u86 86) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5256 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u29 29),Z7267,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u112 Z2437 112),Z3806⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5495,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1391,(R (R Z7806 u52 52) u116 116),Z1391,Z1391⟩,Z2843,(R (R Z4213 u86 86) u106 106)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6720,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1782,(R u121 Z3060 121),(R Z4748 u78 78)⟩,⟨⟨(R u71 Z745 71),(R (R Z6990 u52 52) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2097 57),Z3495,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5321 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z7466 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2538 121),Z3861⟩,⟨⟨(R u71 Z330 71),(R Z5654 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1553,Z2872,Z4359⟩,⟨⟨Z545,Z6764,Z545,Z545⟩,(R (R Z1842 u44 44) u52 52),(R (R Z3259 u125 125) u128 128),(R Z4793 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z7072 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2202,Z3568,(R Z4963 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5373 u90 90) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1197,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1197,Z1197⟩,(R (R Z2611 u118 118) u122 122),(R Z3974 u78 78)⟩,⟨⟨(R u71 Z364 71),(R (R Z5714 u102 102) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1659,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4510⟩,⟨⟨(R u108 Z588 108),(R Z6840 u28 28),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1923,Z3352,Z4841⟩,⟨⟨(R Z887 u20 20),(R Z7130 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 (R Z2292 u106 106) 108),Z3642,(R (R Z5010 u78 78) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5433 u96 96) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7734 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4059 u78 78) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5780 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1724,(R u57 Z3022 57),(R Z4583 u106 106)⟩,⟨⟨(R u46 Z670 46),Z6903,(R u46 Z670 46),(R u46 Z670 46)⟩,(R u71 Z2013 71),Z3425,Z4870⟩,⟨⟨(R u84 Z997 84),Z7204,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u62 (R u46 Z2368 46) 62),Z3722,(R (R Z5193 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5269 u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z7290 u52 52) u116 116),Z1077,Z1077⟩,Z2453,Z3827⟩,⟨⟨(R u7 Z315 7),(R (R Z5599 u96 96) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1429 84),(R (R Z7830 u52 52) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2854,(R Z4254 u90 90)⟩,⟨⟨Z499,Z6733,Z499,Z499⟩,Z1805,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4772 u86 86)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 Z2121 121),Z3505,(R (R Z4943 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5343 u90 90) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R (R Z7499 u52 52) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨Z334,(R Z5664 u106 106),Z334,Z334⟩,Z1562,Z2876,(R (R Z4430 u96 96) u106 106)⟩,⟨⟨Z551,Z6786,Z551,Z551⟩,(R u108 Z1849 108),Z3318,(R Z4797 u90 90)⟩,⟨⟨(R u1 Z827 1),(R (R Z7080 u52 52) u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2212 u44 44),Z3574,(R (R Z4989 u78 78) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5379 u90 90) u106 106),Z88,Z88⟩,⟨(R u84 Z1227 84),(R (R Z7625 u52 52) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2629,(R Z4006 u102 102)⟩,⟨⟨(R u71 Z368 71),(R Z5724 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u1 Z1672 1),(R u57 Z2947 57),(R Z4531 u102 102)⟩,⟨⟨(R u108 Z592 108),(R (R Z6854 u52 52) u116 116),(R u108 Z592 108),(R u108 Z592 108)⟩,(R u46 Z1935 46),Z3372,(R (R Z4849 u102 102) u106 106)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7140,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u46 Z2300 46),Z3654,(R (R Z5015 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5439 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z7743 u28 28),Z1358,Z1358⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4072 u78 78) u96 96)⟩,⟨⟨Z446,(R Z5785 u106 106),Z446,Z446⟩,Z1741,(R u57 Z3032 57),Z4614⟩,⟨⟨(R u7 Z713 7),Z6909,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2021 71),Z3433,Z4893⟩,⟨⟨(R u84 Z1002 84),Z7222,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2418,Z3756,(R (R Z5199 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5276 u86 86) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3833⟩,⟨⟨(R u71 Z319 71),(R (R Z5611 u96 96) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 (R u93 Z1475 93) 94),Z2860,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z515,(R (R Z6746 u52 52) u116 116),Z515,Z515⟩,Z1815,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4778 u86 86)⟩,⟨⟨Z770,Z7042,Z770,Z770⟩,(R u121 Z2128 121),Z3528,(R (R Z4949 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5353 u90 90) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),(R (R Z7520 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2560,Z3881⟩,⟨⟨(R u7 Z339 7),Z5675,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1592 93),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4460 u96 96)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z6795,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1867 u116 116),Z3325,Z4807⟩,⟨⟨(R u65 Z851 65),(R (R Z7093 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u108 Z2222 108),Z3613,(R Z5000 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5387 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2637 u52 52),Z4014⟩,⟨⟨(R u1 Z389 1),(R Z5756 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1695 65),(R u121 Z2957 121),(R Z4553 u106 106)⟩,⟨⟨(R u93 Z644 93),Z6863,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1986 7),Z3382,(R Z4859 u106 106)⟩,⟨⟨Z935,Z7164,Z935,Z935⟩,(R (R Z2344 u110 110) u125 125),Z3691,(R (R Z5019 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5454 u102 102) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2826,(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z454,Z5810,Z454,Z454⟩,(R Z1761 u102 102),(R u121 Z3046 121),(R (R Z4738 u78 78) u96 96)⟩,⟨⟨(R u7 Z722 7),Z6938,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2042,Z3454,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R u84 Z1010 84),(R Z7248 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2425 u48 48),Z3776,(R (R Z5212 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5314 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7446 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u57 Z2518 57),Z3854⟩,⟨⟨(R u71 Z325 71),(R Z5639 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u94 (R u93 Z1481 93) 94),Z2865,Z4322⟩,⟨⟨Z540,Z6756,Z540,Z540⟩,Z1819,(R (R Z3233 u61 61) u64 64),(R Z4787 u90 90)⟩,⟨⟨(R Z783 u48 48),Z7060,(R Z783 u48 48),(R Z783 u48 48)⟩,(R u46 Z2154 46),Z3547,(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5368 u90 90) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R (R Z7550 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3886⟩,⟨⟨(R u7 Z343 7),(R (R Z5709 u102 102) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1614,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4476 u106 106)⟩,⟨⟨(R u108 Z581 108),Z6818,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1914,Z3337,(R Z4832 u96 96)⟩,⟨⟨Z873,(R Z7118 u28 28),Z873,Z873⟩,(R u112 (R u108 Z2275 108) 112),Z3617,(R (R Z5006 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5411 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z7710 u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2663 u116 116),Z4046⟩,⟨⟨(R u65 Z415 65),(R Z5765 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1703 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4570 u106 106)⟩,⟨⟨Z657,(R (R Z6881 u52 52) u116 116),Z657,Z657⟩,(R u7 Z1997 7),Z3388,(R Z4864 u106 106)⟩,⟨⟨(R u84 Z947 84),(R Z7192 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u62 (R u46 Z2356 46) 62),Z3715,(R Z5047 u78 78)⟩⟩,⟨⟨⟨Z268,(R Z5469 u106 106),Z268,Z268⟩,⟨Z1384,(R (R Z7774 u52 52) u116 116),Z1384,Z1384⟩,Z2836,(R Z4107 u78 78)⟩,⟨⟨Z460,Z6715,Z460,Z460⟩,Z1770,(R u121 Z3056 121),(R Z4742 u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z6961 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u112 Z2076 112),Z3472,(R (R Z4933 u78 78) u86 86)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u112 Z2430 112),Z3789,(R (R Z5241 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14854 ok14854)
