import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s39270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7674701312056231444522) (lf 90117)) (node (lf 725166411895472272) (lf 126454038577176) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015844126878) (lf 963886874932985940) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 8781505939988143390732) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 954848892238331932) (lf 8560181070686570725444) (lf 112711552868493)) (node (lf 26940786663461) (lf 8486313014205142695976) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159877) (lf 5682227753418909384712) (lf 7047159877) (lf 7047159877)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 12214951990) (lf 14161240211) (lf 14161240211)) (node (lf 11068316686594672508964) (lf 963864884700430380) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972619) (lf 8560036922513145774088) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 7305658335394219212826) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 702645111196188696) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187605) (lf 7896161326730020814902) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568621101254) (lf 693631310174011404) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3162407) (lf 8191327234213792120864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7231979457584931782704) (lf 1204363)) (node (lf 12013854883) (lf 6862999529118679597084) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 125358553464916) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 8781650055176219508748) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 1035920282600914984) (lf 7969930297422576746566) (lf 647199)) (node (lf 3288670217) (lf 8486457129393218813992) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 693629111150755848) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164155175485482) (lf 1044923081459761174) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516339658901) (lf 13690830859) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 7527091336166825705524) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7305766411889671651336) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 7674737332057157451802) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043618172539944263818) (lf 8043555118842196099096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322663) (lf 1026920777310273590) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 7674539165976971395084) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211569) (lf 7305703376888051138596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3539325) (lf 8191291214212866113584) (lf 319495)) (node (lf 99517413499043) (lf 102265050841116) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 1026940568519573594) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603428) (lf 6125039689778361270292) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1695919) (lf 819754097288069172) (lf 8560262142076933308496) (lf 1695919)) (node (lf 8560081976655523119240) (lf 7896017206044386557996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388921925) (lf 7305604282303086018568) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 936853181466918934) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 119855827910746) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040583343) (lf 8486457135990288580660) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 7969885227341442498568) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 7010528447911373914144) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 100065759117336) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051482) (lf 117660227125306) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 999919527894007962) (lf 7305649320498383061004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 8191147093527231856678) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 954846692946640920) (lf 8560181067388035842110) (lf 221195)) (node (lf 88859811120685952419553286) (lf 1053928081825988636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575395639430) (lf 909808496441638932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 8781415872393642328084) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 8633913990591875072044) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 972891874627551254) (lf 2023651) (lf 2023651))) (node (node (lf 1677893641) (lf 15301640203) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 666609712141336588) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 8560145022098342395936) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 963853889584152600) (lf 6375858207) (lf 6375858207)) (node (lf 499765) (lf 981896875395989580) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 8191120057635816423436) (lf 6510338079) (lf 6510338079)) (node (lf 3539285) (lf 8560181054193896308774) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 8781505956480817807402) (lf 548871)) (node (lf 88521290481808) (lf 6715371533333206204444) (lf 88521290481808) (lf 88521290481808)) (node (lf 516145) (lf 117661971955796) (lf 516145) (lf 516145)) (node (lf 12986944728738600452128) (lf 7453376395475658784780) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 918828891648401546) (lf 85771235885084) (lf 8781560013969997512772) (lf 918828891648401546)) (node (lf 3288670247) (lf 7896026211044618059816) (lf 3288670247) (lf 3288670247)) (node (lf 5973352457) (lf 6272523563778688778248) (lf 5973352457) (lf 5973352457)) (node (lf 7047258153) (lf 8191327227616722354196) (lf 7047258153) (lf 7047258153))) (node (node (lf 29139004497941) (lf 981886982677020730) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7305676339897124077576) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 7305676349792728727578) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 85772107743256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99517816152213) (lf 116560447045686) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 891789696731103244) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 8781695102167609573408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3424627) (lf 8191210149419573297200) (lf 1597587)) (node (lf 8338730055520019054755) (lf 810733701276532764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 855765297221779476) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 810742494416699403) (lf 8191327255104513048646) (lf 1187975)) (node (lf 97318121824421) (lf 8486466136592473571368) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206375243971) (lf 855758700152012808) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 972868784883023894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 810733705035423890) (lf 1026937269984591883) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8191210127429340741640) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7969930273233320935450) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 6715425574329711493144) (lf 18143888236565) (lf 18143888236565)) (node (lf 135252212596902) (lf 8486529194683838267446) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765570287955625001034) (lf 6125039685380314759180) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3359035) (lf 7231979450987862016036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3441023) (lf 8781623053369664536624) (lf 1630343)) (node (lf 125905692598437) (lf 8412634117704157593628) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554259650) (lf 8486529214475047567450) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 918833285130780683) (lf 8781695128555888640080) (lf 2214731789)) (node (lf 1400875) (lf 8633886968994110799916) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458500) (lf 8559982879317617229832) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407344681134) (lf 1071961172301299734) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 13745439023113) (lf 1026940571136852058) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288702993) (lf 963869282746941492) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 7674755336560062316552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 8043699234030272217112) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911276699) (lf 126456320278586) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 7010510422517748121612) (lf 6241869853) (lf 6241869853)) (node (lf 3195211) (lf 7305766428382346068006) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 83569326358539) (lf 8191291221909447508030) (lf 1269899)) (node (lf 100617059377319) (lf 8634112140179386712092) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270597) (lf 999887086058979360) (lf 5973270597) (lf 5973270597)) (node (lf 131407143526599) (lf 7674638249566820237332) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 981884780365135883) (lf 11879587985) (lf 11879587985)) (node (lf 129205167055019) (lf 8043699245025388494892) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 7969732104954111623176) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1044953867785797654) (lf 1859763) (lf 1859763))) (node (node (lf 5972893705) (lf 15435874315) (lf 5972893705) (lf 5972893705)) (node (lf 12282405043) (lf 7527109351664846848054) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 6124985642184786214924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 7969876233336327274528) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 117657945423896) (lf 12819095707) (lf 12819095707)) (node (lf 4094074909) (lf 119860458373196) (lf 4094074909) (lf 4094074909)) (node (lf 105784551419033653416149022) (lf 7305703363693911605260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490135) (lf 8560226090190170095654) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 7674737340853250474026) (lf 286739)) (node (lf 2885984291) (lf 756690505747988508) (lf 2885984291) (lf 2885984291)) (node (lf 401441) (lf 8634058127770183745620) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 774711497837576203) (lf 8781587035567761784900) (lf 385041)) (node (lf 7046766631) (lf 102265856147496) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 7674476113383164837896) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 1044919782924828694) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801122309) (lf 1035930178205564986) (lf 46732801122309) (lf 46732801122309)) (node (lf 96768634470564) (lf 1035922479141093420) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223437) (lf 8781415865796572561416) (lf 6510223437) (lf 6510223437)) (node (lf 16577798361) (lf 7305766421785276301338) (lf 16577798361) (lf 16577798361))) (node (node (lf 102814874558611) (lf 6862945483724127797272) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148048020) (lf 8486466144289054965814) (lf 12148048020) (lf 12148048020)) (node (lf 6510288981) (lf 1071933684510277644) (lf 6510288981) (lf 6510288981)) (node (lf 3244331) (lf 8191102056431446442020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 55528894308389) (lf 7527091322972686172188) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1026938369496318038) (lf 1613893) (lf 1613893)) (node (lf 13134604255219359170596) (lf 6125012668180596998164) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1302667) (lf 963864884028997643) (lf 8781650087062056714310) (lf 1302667)) (node (lf 128104984289447) (lf 1026913080728879144) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314800843) (lf 936823494652641288) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 855780690384781334) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 954862087519273109) (lf 981902372551442443) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 918833286473154612) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 7453367386077380771848) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 6493992592248802672672) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 810731502253277208) (lf 18143888187405) (lf 18143888187405)) (node (lf 450585) (lf 128655075131446) (lf 450585) (lf 450585)) (node (lf 122610245066955) (lf 7231844329804901122060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522875) (lf 8191246171619522560036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79790579942186610048679940) (lf 702645114081869848) (lf 7969876249829001691198) (lf 79790579942186610048679940)) (node (lf 1026915284316102818) (lf 8412670146501176623132) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6912925767) (lf 15301640288) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 8191075026037589147668) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 981883684142137396) (lf 8781695136252470034526) (lf 3288473609)) (node (lf 58827831894059) (lf 7896026213243641315372) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 7231844327605877866504) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 999906875724562454) (lf 958547) (lf 958547))) (node (node (lf 2214797335) (lf 14630469643) (lf 2214797335) (lf 2214797335)) (node (lf 797232803100295312) (lf 981883681256456244) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 8191291192222633558024) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 8560081971703559094304) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 7896161310237346398232) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454618) (lf 8412670172889455689804) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820749) (lf 8191102043237306908684) (lf 6241820749) (lf 6241820749)) (node (lf 3342667) (lf 8781505954281794551846) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143965709) (lf 10200743947) (lf 8560262132181328658494) (lf 42333143965709)) (node (lf 127005875298467) (lf 6715389554328785485864) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094343) (lf 999903578733396030) (lf 7047094343) (lf 7047094343)) (node (lf 135805726941351) (lf 7969849205141493235732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1204243) (lf 1026920779659116598) (lf 1204243) (lf 1204243)) (node (lf 8633913991695816810634) (lf 7896161321232462676012) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 6494001586253917896712) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 6493974574551758274586) (lf 958549) (lf 958549))) (node (node (lf 119307817394313) (lf 6198808653873847435288) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550856883) (lf 8412553067204515938358) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490077) (lf 7674737335355692335136) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (node (lf 516151) (lf 13690994764) (lf 516151) (lf 516151)) (node (lf 1004422578034032798) (lf 8560081960708442816524) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473755) (lf 8781650069469870669862) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 8191264189316566958122) (lf 1138823)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1053958868151566420) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 8781559983183671934988) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 837761893560287243) (lf 8560289157077627813956) (lf 385035)) (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 666607513118081032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 891800691847462934) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235091) (lf 12483387450) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 7969786148149640167432) (lf 114912791199888) (lf 114912791199888)) (node (lf 208914994659388) (lf 8191210137324945391642) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691307031) (lf 8412697182392592056374) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 7010456379322219577356) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 7969759141945038684196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8560181059691454447664) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 8412535038512355262492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 8634103164865969160278) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 7305604288900155785236) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433735) (lf 94564442800139) (lf 8781587038866296668234) (lf 1433735)) (node (lf 128104447385737) (lf 128654135607336) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456714) (lf 5903651732698609958920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 972874282441244694) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 47832447000599) (lf 14362001415) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 7896161325630509187124) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8560172030501967134728) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7305658338692754096160) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 7527091320773662916632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 335897) (lf 8043735281518988918842) (lf 335897) (lf 335897)) (node (lf 122060489244874) (lf 7969714092754625363980) (lf 122060489244874) (lf 122060489244874)) (node (lf 3547567) (lf 7305676356389798494246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92368641532038) (lf 819738704125280280) (lf 7453376422963449479230) (lf 92368641532038)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 126459138850916) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 7969732111551181389844) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436219409) (lf 12080021515) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267570048622602) (lf 100067101294636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 8191075019440519381000) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 999907975236206614) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 1106016) (lf 5972893719) (lf 5972893719)) (node (lf 97318457376912) (lf 119858847760436) (lf 97318457376912) (lf 97318457376912)) (node (lf 118761551708308) (lf 8781623031379431981064) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 7453340377673756033056) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 8486457120597125791768) (lf 4228112411) (lf 4228112411)) (node (lf 499771) (lf 8043744298613848326220) (lf 499771) (lf 499771)) (node (lf 53332690034775) (lf 7010528436916257636364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391829) (lf 7453376409769309945894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 81000833945388945089052676) (lf 819740897712504843) (lf 8781695118660283990078) (lf 81000833945388945089052676)) (node (lf 8486322021408760414342) (lf 7822230227550390878248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047012361) (lf 999917872384557144) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266394278) (lf 8191237155624174780436) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 1035927979182309430) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131685) (lf 8486457131592242069548) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 7453205266386399789082) (lf 974935) (lf 974935))) (node (node (lf 118757524668552) (lf 6862891440528599253016) (lf 118757524668552) (lf 118757524668552)) (node (lf 12550824083) (lf 918834385984782390) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 7969660049559096819724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 7969930276531855818784) (lf 3244321) (lf 3244321))) (node (node (lf 6509830169) (lf 10201333784) (lf 6509830169) (lf 6509830169)) (node (lf 105015911309471) (lf 8634112166567665778764) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 7453340366678639755276) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342687) (lf 7674638261661448142890) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7969849217236121141290) (lf 155653)) (node (lf 725166411895472272) (lf 128653061865496) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015575691422) (lf 8412679184486756958292) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332287299617) (lf 7305793435686459179020) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552966797) (lf 981870486713761803) (lf 8781541999571487998020) (lf 112711552966797)) (node (lf 2751782949) (lf 98967321215016) (lf 2751782949) (lf 2751782949)) (node (lf 5973254153) (lf 5903588682303826657288) (lf 5973254153) (lf 5973254153)) (node (lf 1908841) (lf 7969930269934786052116) (lf 1908841) (lf 1908841))) (node (node (lf 945853788618653843) (lf 918836583665713163) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11068316686594672508940) (lf 8634040091381441675308) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714443) (lf 8781397851398063046664) (lf 16040714443) (lf 16040714443)) (node (lf 2023639) (lf 7969741122048971030554) (lf 2023639) (lf 2023639))) (node (node (lf 50031738740763) (lf 8412417942723020161048) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074917) (lf 8043735279319965663286) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553951430) (lf 765688905285681164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211559) (lf 8560262115688654241824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342703) (lf 7305766433879904206896) (lf 1335435)) (node (lf 15235080355) (lf 7527082315773431414812) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8634112170965712289876) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 693635708220522516) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 1053934681110429736) (lf 8191291226307494019142) (lf 647215)) (node (lf 7046832169) (lf 8634031081983163662376) (lf 7046832169) (lf 7046832169)) (node (lf 120410416455883) (lf 720650709317632008) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 1071944679626637334) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525703317) (lf 13691347020) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 8412535051706494795828) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 7453340364479616499720) (lf 5839167571) (lf 5839167571)) (node (lf 210014103650366) (lf 7969885237237047148570) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 8043618171440365453450) (lf 774702705234247704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104465887019174) (lf 1035927976699232310) (lf 104465887019174) (lf 104465887019174)) (node (lf 1794139) (lf 7969687071156861091852) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 7969786163542802956324) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3359103) (lf 8781587024572645507120) (lf 581639)) (node (lf 125905692565667) (lf 7822338307344378200092) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1035947767908532314) (lf 125908377247941) (lf 125908377247941)) (node (lf 1044961022799544484) (lf 6272613642368306118676) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7600842271574581133446) (lf 819754091852234763) (lf 8781623070961850581072) (lf 7600842271574581133446)) (node (lf 1044928033423917192) (lf 8043591158634331406380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921869) (lf 7674539163777948139528) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877774) (lf 972881979022753814) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 84023517546408279781031942) (lf 119853210615819) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 8634031088580233429044) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8191246156226359771144) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 8781415878990712094752) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 102264782405656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455803985946) (lf 981886979791339578) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321755) (lf 7453223273088327909388) (lf 6510321755) (lf 6510321755)) (node (lf 3342663) (lf 8560081975002093977638) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 954846693215076376) (lf 8781541996272953114686) (lf 352267)) (node (lf 88859811120685952352403462) (lf 10469769244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 111058526748694) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288199) (lf 7010555462912068419604) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715081) (lf 963870384875814966) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 102266124582956) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 7231862342004387381256) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 999913472794427414) (lf 2023635) (lf 2023635))) (node (node (lf 5972893717) (lf 15301959780) (lf 5972893717) (lf 5972893717)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 5682263784414951669772) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 8781505950983259668512) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 8412679151501408124952) (lf 10805829787) (lf 10805829787)) (node (lf 499757) (lf 8412697194487219961932) (lf 499757) (lf 499757)) (node (lf 6376087639) (lf 8781415867995595816972) (lf 6376087639) (lf 6376087639)) (node (lf 3359063) (lf 8781541983078813581350) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 7969876238833885413418) (lf 155659)) (node (lf 88521156264080) (lf 6862945485923151052828) (lf 88521156264080) (lf 88521156264080)) (node (lf 516129) (lf 981901273442500692) (lf 516129) (lf 516129)) (node (lf 12986944727638820388896) (lf 7674737324360576057356) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 918828892453707914) (lf 1026906486276390940) (lf 7969930296323065118788) (lf 918828892453707914)) (node (lf 26940786663433) (lf 819747497601056808) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047094281) (lf 6493884492663606050824) (lf 7047094281) (lf 7047094281)) (node (lf 15638257893) (lf 720660604922314774) (lf 15638257893) (lf 15638257893))) (node (node (lf 46731190542357) (lf 102263910301754) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 8486484153190006341676) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 7453250292487068925960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 7674611231267590848538) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421711769747) (lf 6346436649659320827928) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148162724) (lf 8043744286519220420662) (lf 12148162724) (lf 12148162724)) (node (lf 6510288983) (lf 909804095509020684) (lf 6510288983) (lf 6510288983)) (node (lf 3326247) (lf 6494001601647080685604) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3506547) (lf 8560145030894435418160) (lf 1597603)) (node (lf 1351717) (lf 8486313007608072929308) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8486484176279750525014) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 891794094777614356) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1302673) (lf 810742500255236140) (lf 8560262136579375169606) (lf 1302673)) (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 882780298318888968) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 1044926379994693654) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 954848893111279762) (lf 14227767307) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 7822338320538517733428) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8560145008904202862600) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 8560226083593100328986) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 7822230218754297856024) (lf 18143888236557) (lf 18143888236557)) (node (lf 135252682399910) (lf 8634103147273783115830) (lf 135252682399910) (lf 135252682399910)) (node (lf 12765570287955625000986) (lf 6272613637970259607564) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391803) (lf 7969849213937586257956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3473791) (lf 7305793463174249873470) (lf 1122313)) (node (lf 125906229469349) (lf 112160655638556) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 125358956118106) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616135) (lf 7305631310497920057364) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 954862086377865268) (lf 8560289168072744091736) (lf 3288473613)) (node (lf 58827026571307) (lf 98967589650476) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249052440094493458444) (lf 8781343808202534502408) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407076245678) (lf 891820483057057814) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1677910037) (lf 1053962166686400523) (lf 1677910037) (lf 1677910037)) (node (lf 11215841098488869093392) (lf 8486466143189543338036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 8191264170624869285896) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293455) (lf 7674638256163890004000) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 8412634115505134338072) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911211163) (lf 7896161338824648720460) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 7305658327697637818380) (lf 6510321749) (lf 6510321749)) (node (lf 3244363) (lf 7969849215037097885734) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 83572212629528) (lf 8560226103384309628990) (lf 1400971)) (node (lf 127005338443943) (lf 126454307012636) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012421) (lf 1044923082332766240) (lf 7047012421) (lf 7047012421)) (node (lf 131407143526567) (lf 7969786154746709934100) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027071633) (lf 981884783653765174) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 918828888426643500) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 8191093033839028895752) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1071975465952673814) (lf 1728691) (lf 1728691))) (node (node (lf 88520954912905) (lf 15436177510) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 7822257256844736544822) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 6272559594774731063308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3391773) (lf 8191237162221244547104) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 981868288093667352) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 1026932871938179148) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 7453277316283856453644) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359067) (lf 8560262118987189125158) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 7969885246033140170794) (lf 548883)) (node (lf 2886000675) (lf 92369446043676) (lf 2886000675) (lf 2886000675)) (node (lf 1441185969645944864) (lf 119860995244116) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7181492323) (lf 7674755338759085572108) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 774711504212951080) (lf 8191327254005001420868) (lf 647185)) (node (lf 57727112241161) (lf 7822338313941447966760) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 7969624018563054534664) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542568) (lf 792721498568917014) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980732527781374738436) (lf 1053944574500093963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 96768634470540) (lf 1053936877919010860) (lf 96768634470540) (lf 96768634470540)) (node (lf 6510223377) (lf 7231916385199915925512) (lf 6510223377) (lf 6510223377)) (node (lf 1908953) (lf 7453340374375221149722) (lf 1908953) (lf 1908953))) (node (node (lf 120407060603027) (lf 7895963151853741735960) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 8634040096878999814198) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 5903651734897633214476) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 7969876242132420296752) (lf 2483101701)) (node (lf 55528894341157) (lf 7822239228152575868956) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704884293) (lf 1035945568885276758) (lf 5704884293) (lf 5704884293)) (node (lf 13134604253569890156580) (lf 6272586620770541846548) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1433739) (lf 963864887586111532) (lf 8781695123058330501190) (lf 1433739)) (node (lf 128104447402121) (lf 11275075624) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314768067) (lf 972852292208476168) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 882802288551657494) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238247673875) (lf 117654187327499) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 8412634130898297126964) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 7674728314962298044424) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 7305649331493499338784) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 8412526029114077249560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3691323417) (lf 7822338323837052616762) (lf 3691323417) (lf 3691323417)) (node (lf 122610245066907) (lf 7305631306099873546252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 8191291207615796346916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 756688302966505483) (lf 8191237178713918963774) (lf 92919001391241)) (node (lf 1026919682362613922) (lf 116558702215196) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217821735768159698950) (lf 1053968763756265568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 8560009907512451268628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957257) (lf 98965375418420) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 8043600165833586163756) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 7305631303900850290696) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1044942872669356054) (lf 974947) (lf 974947))) (node (node (lf 48930482233367) (lf 14630871130) (lf 48930482233367) (lf 48930482233367)) (node (lf 97318457409704) (lf 8412697181293080428596) (lf 97318457409704) (lf 97318457409704)) (node (lf 117112149942421) (lf 8560226073697495678984) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 8781442900588476366880) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 8043735262827291246616) (lf 4228128799) (lf 4228128799)) (node (lf 104466155389082) (lf 8486457149184428113996) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 8560036924712169029644) (lf 6241820701) (lf 6241820701)) (node (lf 3457357) (lf 7674728331454972461094) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143932933) (lf 756690508633669660) (lf 8781623061066245931070) (lf 42333143932933)) (node (lf 127005875364007) (lf 774711501327269928) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436399625) (lf 999910175803162698) (lf 5436399625) (lf 5436399625)) (node (lf 131407143297191) (lf 7305793440084505690132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 1026920777309929483) (lf 1543675923) (lf 1543675923)) (node (lf 8633913990596238000266) (lf 8043735273822407524396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7010483408616565243930) (lf 958517) (lf 958517))) (node (node (lf 87971199090824) (lf 6346382606463792283672) (lf 87971199090824) (lf 87971199090824)) (node (lf 12282388643) (lf 8486340043499488362550) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522845) (lf 7969885240535582031904) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 1026904284635856920) (lf 2214830105) (lf 2214830105)) (node (lf 516127) (lf 8486529206778466173004) (lf 516127) (lf 516127)) (node (lf 122610177982622) (lf 8781442889593360089100) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490139) (lf 7010555475006696325162) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 8191291210914331230250) (lf 1204359)) (node (lf 12013838499) (lf 8633850931400998748188) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 14227865684) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8560226075896518934540) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 981877083783626763) (lf 8781695121958818873412) (lf 647179)) (node (lf 2751766537) (lf 7896161319033439420456) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 5682263782215928414216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 936836688792256534) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339626131) (lf 981896874993221643) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8634112148975479734316) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 8191147077034557440008) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449862207) (lf 7674728324857902694426) (lf 7449862207) (lf 7449862207))) (node (node (lf 120409073868947) (lf 6715389545532692463640) (lf 120409073868947) (lf 120409073868947)) (node (lf 7986405399) (lf 8486484158687564480566) (lf 7986405399) (lf 7986405399)) (node (lf 119311441764505) (lf 7231817308207136849932) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506477) (lf 8191120070829955956772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 8781541988576371720240) (lf 4630618117)) (node (lf 95119098552483) (lf 7822257242551085383708) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021381) (lf 125358687682646) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 7674539170375017906196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 94567328907308) (lf 8781623067663315697738) (lf 1695879)) (node (lf 128104984289417) (lf 6862999537914772619308) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058123378647646346) (lf 6125012661583527231496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 1071953475719790614) (lf 7449960527) (lf 7449960527))) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 8043735278220454035508) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8781532959386884407304) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7969741125347505913888) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 8043600154838469885976) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 954865382027067450) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 8191075021639542636556) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211591) (lf 8781415882289246978086) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92369178402950) (lf 819738698689216523) (lf 7674737351848366751806) (lf 92369178402950)) (node (lf 88858040197222780681601030) (lf 119857237147676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 128658162139236) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643239) (lf 7010510426915794632724) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9731940489) (lf 12080734260) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 7527109346167288709164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 8560009900915381501960) (lf 114362968260748) (lf 114362968260748)) (node (lf 811059) (lf 1044943972181000214) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 786443) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318323159184) (lf 1026919677798645812) (lf 97318323159184) (lf 97318323159184)) (node (lf 117112082825364) (lf 8560289124092278980616) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326231) (lf 7674701306558673305632) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 8634031073187070640152) (lf 6375596059) (lf 6375596059)) (node (lf 4094124085) (lf 963882476886474828) (lf 4094124085) (lf 4094124085)) (node (lf 6510338139) (lf 7305676342096147333132) (lf 6510338139) (lf 6510338139)) (node (lf 3424597) (lf 7674737338654227218470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 81000834017446539126980612) (lf 819740903416971292) (lf 7674737355146901635140) (lf 81000834017446539126980612)) (node (lf 8486322024707362447494) (lf 7896017203845363302440) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973352517) (lf 1071978764957499486) (lf 5973352517) (lf 5973352517)) (node (lf 8781695141208057757862) (lf 7674737328758622568468) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013707411) (lf 12214255623) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7674593206973476683784) (lf 14966989007) (lf 14966989007)) (node (lf 974903) (lf 7674566195271317061658) (lf 974903) (lf 974903))) (node (node (lf 118757994471560) (lf 7822122132363240767512) (lf 118757994471560) (lf 118757994471560)) (node (lf 6863008549520194945170) (lf 8412634131997808754742) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917878962176198) (lf 8191020978444014092300) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195173) (lf 8191291205416773091360) (lf 3195173) (lf 3195173))) (node (node (lf 87046200935750735069642768) (lf 8634103130781108699160) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 860289795624386718) (lf 126457528238156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690051161) (lf 7674701295563557027852) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375457) (lf 7969786166841337839658) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 8191210146121038413866) (lf 286725)) (node (lf 88521290514584) (lf 6346436651858344083484) (lf 88521290514584) (lf 88521290514584)) (node (lf 860289795624386718) (lf 8486466160781729382484) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600517712) (lf 7453367388276404027404) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907479523466) (lf 981870490002604060) (lf 7674755369545411149892) (lf 774704907479523466)) (node (lf 22542605918217) (lf 6863008542915004121128) (lf 22542605918217) (lf 22542605918217)) (node (lf 7046995977) (lf 6051162634893771505672) (lf 7046995977) (lf 7046995977)) (node (lf 7047274597) (lf 8191291198819703324692) (lf 7047274597) (lf 7047274597))) (node (node (lf 1220629) (lf 963872580610506763) (lf 1220629) (lf 1220629)) (node (lf 11068316684945203691532) (lf 117659287601196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966972615) (lf 6494019600652427411464) (lf 14966972615) (lf 14966972615)) (node (lf 2023607) (lf 8781397861293667696666) (lf 2023607) (lf 2023607))) (node (node (lf 85231410240267290920763402) (lf 8486204919017992585240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557072917) (lf 954863183003811894) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 855760899175268364) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 8781623044573571514400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3482023) (lf 7674701315354766327856) (lf 1597579)) (node (lf 12013887651) (lf 7822230220953321111580) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 126458065109076) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 720657306387398676) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 11275395112) (lf 8560226107782356140102) (lf 81605370723245044590002182)) (node (lf 57727649128457) (lf 116559507521576) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206509478091) (lf 747672307484508168) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 855775192826560534) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136316053) (lf 963886877818667092) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 100067638165556) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 7674701293364533772296) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 8781541976481743814682) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 8412490000317058220056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220161190) (lf 1053942375477149750) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 8191048000041778364428) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424565) (lf 8191147092427720228900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3383707) (lf 8191327243009885143088) (lf 1122439)) (node (lf 125906229436579) (lf 8043699236229295472668) (lf 125906229436579) (lf 125906229436579)) (node (lf 116561924366530) (lf 1053962166686449754) (lf 116561924366530) (lf 116561924366530)) (node (lf 125909249589412) (lf 6493974571253223391252) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187857) (lf 837768490630152203) (lf 8560289163674697580624) (lf 1187857)) (node (lf 1044931881915957384) (lf 810742497369554988) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 42336231399437) (lf 7969687068957837836296) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 999903577189629974) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253401) (lf 119856096346202) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 116560312827956) (lf 3288703017) (lf 3288703017)) (node (lf 51132995510293) (lf 8560181037701221892104) (lf 51132995510293) (lf 51132995510293)) (node (lf 3211535) (lf 7010555469509138186272) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575444) (lf 7822338305145354944536) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584825526706189451290) (lf 12483035194) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869909) (lf 7969732107153134878732) (lf 6241869909) (lf 6241869909)) (node (lf 3408201) (lf 8781442903887011250214) (lf 3408201) (lf 3408201)))) (node (node (node (lf 614411) (lf 981868290979348504) (lf 8560199081786545356862) (lf 614411)) (node (lf 100616656707747) (lf 8486529180390187106332) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489704943750) (lf 855771897982861344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 7231916391796985692180) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456905) (lf 963870381587218443) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 7822338316140471222316) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 7305649318299359805448) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1044949469739221014) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 1053968765970890854) (lf 2214797321) (lf 2214797321)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 7305793446681575456800) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 8486466127796380549144) (lf 12819112095) (lf 12819112095)) (node (lf 499741) (lf 8486484170782192386124) (lf 499741) (lf 499741)) (node (lf 6376087631) (lf 7010555458514021908492) (lf 6376087631) (lf 6376087631)) (node (lf 3408215) (lf 8781559997477323096102) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 8560172049193664806954) (lf 286731)) (node (lf 1335331) (lf 7822176177757792567324) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 8412697198885266473044) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 7969885229540465754124) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 10469212171) (lf 8191291225207982391364) (lf 139275)) (node (lf 57727649128487) (lf 100066832859176) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159817) (lf 7231754255613330292744) (lf 7047159817) (lf 7047159817)) (node (lf 128108608659625) (lf 855768595756695574) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 46732801155093) (lf 1026922976333217803) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7969759126551875895304) (lf 1712209) (lf 1712209)) (node (lf 2023657) (lf 7305703371390492999706) (lf 2023657) (lf 2023657))) (node (node (lf 102815008792731) (lf 6641584554839210524696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148162708) (lf 963870382258569270) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348761) (lf 936825693675896844) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162411) (lf 7305658340891777351716) (lf 3162411) (lf 3162411)))) (node (node (node (lf 873787397950750854) (lf 3252619) (lf 8781505959779352690736) (lf 873787397950750854)) (node (lf 29140078370853) (lf 98966515908636) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 8634058128869695373398) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 936830091722407956) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 819749693805658123) (lf 8781623065464292442182) (lf 1433745)) (node (lf 128104447402149) (lf 981877084186689576) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439491) (lf 891787497707847688) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857656139946) (lf 792726996127137814) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 954862087250813074) (lf 14228217940) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 7896125296833490157620) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 8781505937789120135176) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 8560262112390119358490) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521691) (lf 7896017195049270280216) (lf 51129505521691) (lf 51129505521691)) (node (lf 450613) (lf 125356540198966) (lf 450613) (lf 450613)) (node (lf 12765570287955624935450) (lf 6493974566855176880140) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3473723) (lf 8191210142822503530532) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2751602697) (lf 3506559) (lf 7453367415764194721854) (lf 2751602697)) (node (lf 125906229502117) (lf 8043735265026314502172) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316997) (lf 126458467762266) (lf 125358554316997) (lf 125358554316997)) (node (lf 61029942616103) (lf 7674566191972782178324) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 963869285632622644) (lf 8781650096957661364312) (lf 5435957261)) (node (lf 58826892337187) (lf 6863008545114027376684) (lf 58826892337187) (lf 58826892337187)) (node (lf 12249052438445024641036) (lf 6493974564656153624584) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1076488969238724782) (lf 909834881834975254) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48929945346069) (lf 1053962168901124186) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318524526761) (lf 8634040095779488186420) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726246480931749908) (lf 8560199052099731406856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326223) (lf 7969786161343779700768) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 8486421091800106762264) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 8043735291414593568844) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 7453232280287582666764) (lf 6510321741) (lf 6510321741)) (node (lf 3260747) (lf 8191210143922015158310) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1663115) (lf 1026904287253135384) (lf 8781587032269226901566) (lf 1663115)) (node (lf 127005875314855) (lf 128653330300956) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294601) (lf 1071944680097038368) (lf 4765294601) (lf 4765294601)) (node (lf 127008828350631) (lf 8781442893991406600212) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027202705) (lf 100064618610742) (lf 14027202705) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 8412634126500250615852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8560027915313891016712) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 6125039693076896153626) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307817394325) (lf 15704342539) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170915) (lf 7896044233139708969014) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 6493920523659648335884) (lf 122610110882003) (lf 122610110882003)) (node (lf 3440925) (lf 8560172043696106668064) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 8412697165899917639704) (lf 14966841503) (lf 14966841503)) (node (lf 4228341815) (lf 1035940071327137868) (lf 4228341815) (lf 4228341815)) (node (lf 122610245099679) (lf 7674638245168773726220) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391835) (lf 8781623047872106397734) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 8781541985277836836906) (lf 548899)) (node (lf 3422904355) (lf 6641602571436743295004) (lf 3422904355) (lf 3422904355)) (node (lf 1597507) (lf 1026937269984690260) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 8191264172823892541452) (lf 15504023779) (lf 15504023779))) (node (node (lf 90119) (lf 810740301231980584) (lf 8560262135479863541828) (lf 90119)) (node (lf 3288670245) (lf 8043699242826365239336) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 8559919828922833928200) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 855771894291628054) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 1053944576715079738) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 11543511084) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027440332) (lf 7305703361494888349704) (lf 14027440332) (lf 14027440332)) (node (lf 16510681304) (lf 7674701303260138422298) (lf 16510681304) (lf 16510681304))) (node (node (lf 120409073885339) (lf 8043537104443686584344) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309031) (lf 117659958689846) (lf 4228309031) (lf 4228309031)) (node (lf 5973385241) (lf 6125012663782550487052) (lf 5973385241) (lf 5973385241)) (node (lf 3326251) (lf 7010528450110397169700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 55528357404677) (lf 8043600157037493141532) (lf 55528357404677) (lf 55528357404677)) (node (lf 6778626117) (lf 1053959967663194198) (lf 6778626117) (lf 6778626117)) (node (lf 13134604255219358924836) (lf 7010456383720266088468) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1695883) (lf 981879282806915083) (lf 8191291228506517274698) (lf 1695883)) (node (lf 97318121808009) (lf 125355600674856) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 999873890375352328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 891809487940616214) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 1026938369496236043) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 8486421107193269551156) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 7969876220142187741192) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 7969732118148251156512) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 98966247473176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 434217) (lf 8412634134196832010298) (lf 434217) (lf 434217)) (node (lf 122610245001371) (lf 7453205258689818394636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 8191327236412815376420) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756688309946753158) (lf 774702708119928856) (lf 8560172060188781084734) (lf 756688309946753158)) (node (lf 1026919682631049378) (lf 117658213859356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118211393151171) (lf 15435874400) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 6493992585651732906004) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 1026919680415924276) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 819749696624312364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 7674566185375712411656) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 936857579513495574) (lf 974931) (lf 974931))) (node (node (lf 1677910025) (lf 125351037239307) (lf 1677910025) (lf 1677910025)) (node (lf 797232803100295312) (lf 8486484157588052852788) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 8191327221019652587528) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 7231979448788838760480) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 954846690329395224) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 8634031101774372962380) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241755165) (lf 8781397853597086302220) (lf 6241755165) (lf 6241755165)) (node (lf 3490125) (lf 7969876236634862157862) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 774704907143184412) (lf 8560289153779092930622) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 94569274638376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159879) (lf 972891876573773904) (lf 7047159879) (lf 7047159879)) (node (lf 135805189808295) (lf 7453367392674450538516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 1812111379) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 954857685445673004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7231844337501482516506) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711117960) (lf 6641530511643681980440) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 7453151215494289850380) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178785) (lf 8560181050895361425440) (lf 3178785) (lf 3178785))) (node (node (lf 6509830173) (lf 1035911484024815640) (lf 6509830173) (lf 6509830173)) (node (lf 4228341815) (lf 8634103159368411021388) (lf 4228341815) (lf 4228341815)) (node (lf 122610177917086) (lf 7231979437793722482700) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539291) (lf 7231916403891613597738) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 8781587021274110623786) (lf 1335431)) (node (lf 15235063971) (lf 94568469331996) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8486529211176512684116) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 8781587004781436207116) (lf 15772475619) (lf 15772475619))) (node (node (lf 385031) (lf 92365419511819) (lf 7674755370644922777670) (lf 385031)) (node (lf 7046766629) (lf 8043735271623384268840) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385855918090) (lf 5903624711100845686792) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 972865486348091414) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525670547) (lf 112156629106699) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 14027440272) (lf 8560081958509419560968) (lf 14027440272) (lf 14027440272)) (node (lf 210014640652382) (lf 8560172040397571784730) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6862900449933387776138) (lf 6862963498122637312024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 8634058111277509328950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 7305604284502109274124) (lf 14564384921) (lf 14564384921)) (node (lf 3522861) (lf 7010555471708161441828) (lf 3522861) (lf 3522861)))) (node (node (node (lf 73735) (lf 3473789) (lf 7969903263730184568880) (lf 73735)) (node (lf 99517145063587) (lf 7896044218846057807900) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 126458199326806) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 7969687075554907602964) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 8781650089261079969866) (lf 1433759)) (node (lf 792726454291169416) (lf 7527082324569524437036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8634058124478159274122) (lf 6272586614173472079880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 882809985133166614) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517438318590189256710) (lf 14362001419) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 954862083492184116) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 7453376393276635529224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195149) (lf 8560036935707285307424) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 819738701508034584) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 8412670162993851039802) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 8781370831999322030092) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227975) (lf 7305703377987562766374) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 819738704393715736) (lf 7969885257028256448574) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1026906483659112476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 128658296356966) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726957799) (lf 7969741118750436147220) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715085) (lf 837769590141796363) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 7822257251347178405932) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713499443340) (lf 6125057697579801018376) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 1071965570347876374) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1138784) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 1035926877187604532) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 8781650052977196253192) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162395) (lf 7969849211738563002400) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (node (lf 4094124077) (lf 8412679180088710447180) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 7453250294686092181516) (lf 6510338135) (lf 6510338135)) (node (lf 3473749) (lf 7969885243834116915238) (lf 3473749) (lf 3473749)))) (node (node (node (lf 95118293082253) (lf 837755301926486044) (lf 7969885260326791331908) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 8043591156435308150824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094341) (lf 5460866824533992112136) (lf 7047094341) (lf 7047094341)) (node (lf 9076843046387410583718) (lf 7969885233938512265236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 12214919222) (lf 14161191059) (lf 14161191059)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 7969741112153366380552) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7969714100451206758426) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490711117960) (lf 7895909108658213191704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1482805) (lf 8486421108292781178934) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101266) (lf 8559955859918876213260) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227941) (lf 8560226086891635212320) (lf 3227941) (lf 3227941))) (node (node (lf 88521357631641) (lf 125354526933016) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015844192430) (lf 128656551526476) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018385) (lf 7969849200743446724620) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408225) (lf 7231979454286396899370) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 8560145027595900534826) (lf 548869)) (node (lf 88521290514576) (lf 6641584557038233780252) (lf 88521290514576) (lf 88521290514576)) (node (lf 516157) (lf 8634040113371674230868) (lf 516157) (lf 516157)) (node (lf 12986944728738600517664) (lf 8191237151226128269324) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 918820095555379338) (lf 85768349646859) (lf 8560199085085080240196) (lf 918820095555379338)) (node (lf 57727112241189) (lf 7822239234749645635624) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159889) (lf 6124949611188743929864) (lf 7047159889) (lf 7047159889)) (node (lf 7047274537) (lf 8781587009179482718228) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801122323) (lf 981886979388424203) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292645) (lf 981879283209945132) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7010528434717234380808) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 6494019610548032061466) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 8633778871607937433624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025196665124454420) (lf 8486457137089800208438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 882782497342144524) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260711) (lf 8560289137286418513952) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3359091) (lf 7969849220534656024624) (lf 1335443)) (node (lf 15235113123) (lf 8043591149838238384156) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 128657088397396) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 738671705165316116) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 11275427880) (lf 8781587036667273412678) (lf 1187979)) (node (lf 7046766601) (lf 963862685677174824) (lf 7046766601) (lf 7046766601)) (node (lf 120410282221763) (lf 765686706262425608) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 891803990382395414) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136348821) (lf 981901276059746388) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 837768493180338228) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 7969849198544423469064) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 7674755346455666966554) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 135252682399922) (lf 12214599734) (lf 135252682399922) (lf 135252682399922)) (node (lf 52232909840411) (lf 8781343810401557757964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 8560081973902582349860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3408255) (lf 8560262124484747264048) (lf 1368199)) (node (lf 99517413531813) (lf 918820092333621276) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017388738) (lf 14630518874) (lf 125358017388738) (lf 125358017388738)) (node (lf 127558718357668) (lf 7010483405318030360596) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1140957193) (lf 837768496066019380) (lf 8781650092559614853200) (lf 1140957193)) (node (lf 1044931881915941000) (lf 8412526040109193527340) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 8191047997842755108872) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 1044939574134423574) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619768341) (lf 1026940568519524363) (lf 18143619768341) (lf 18143619768341)) (node (lf 26941055115281) (lf 8043744285419708792884) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632900) (lf 8781541966586139164680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244303) (lf 7231916398394055458848) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 7896125281440327368728) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276715) (lf 125356808634426) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 6494001588452941152268) (lf 6241869901) (lf 6241869901)) (node (lf 3162443) (lf 7231979452087373643814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 83571944194072) (lf 7969930293024530235454) (lf 1155211)) (node (lf 127004935774371) (lf 125354795368476) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436399685) (lf 909815093511405600) (lf 5436399685) (lf 5436399685)) (node (lf 128108608413863) (lf 7305703368091958116372) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940553) (lf 981884783385329718) (lf 14026940553) (lf 14026940553)) (node (lf 102816082649251) (lf 7896125292435443646508) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 7674584199774221926408) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 999917870841004054) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 15436144742) (lf 5972959257) (lf 5972959257)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 7674728328156437577760) (lf 3326235) (lf 3326235))) (node (node (lf 14966595743) (lf 8634040080386325397528) (lf 14966595743) (lf 14966595743)) (node (lf 4094074925) (lf 8634058123372137234508) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 7231916387398939181068) (lf 6376054863) (lf 6376054863)) (node (lf 3424599) (lf 7969930279830390702118) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 7453376411968333201450) (lf 548875)) (node (lf 2617548835) (lf 8043537106642709839900) (lf 2617548835) (lf 2617548835)) (node (lf 499745) (lf 8486484175180238897236) (lf 499745) (lf 499745)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 10470121500) (lf 8560226106682844512324) (lf 253969)) (node (lf 2751782921) (lf 837761896110571560) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098593296452) (lf 7453115184498247565320) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15638257833) (lf 999883785980035094) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801187861) (lf 1026922978950807610) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 1026915279752134700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 8191120055436793167880) (lf 5436465229) (lf 5436465229)) (node (lf 2023641) (lf 7969786158045244817434) (lf 2023641) (lf 2023641))) (node (node (lf 120407194837147) (lf 6715371531134182948888) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517749035156) (lf 8412679167994082541622) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401625) (lf 972854491231731724) (lf 5973401625) (lf 5973401625)) (node (lf 3195179) (lf 7969741127546529169444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7305793455477668479024) (lf 872488965)) (node (lf 55528357437477) (lf 6863008536317934354460) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 119861129461846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604255219359170628) (lf 972858889278242836) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1695889) (lf 837764098019508268) (lf 8560289158177139441734) (lf 1695889)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509461699) (lf 909801896485765128) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857655943338) (lf 1071950177184858134) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 954862087519248530) (lf 981902375571374166) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 8043699249423435006004) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 7305793433487435923464) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 8781650062872800903194) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8043591147639215128600) (lf 15944730714125) (lf 15944730714125)) (node (lf 450601) (lf 126456051843126) (lf 450601) (lf 450601)) (node (lf 12765561280206010400794) (lf 7010483400919983849484) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3506491) (lf 7969885242734605287460) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2751668233) (lf 3539327) (lf 7674728344649111994430) (lf 2751668233)) (node (lf 810742502202319010) (lf 954848889352650780) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 128657491050586) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7969714097152671875092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 981883680853491723) (lf 8781695132953935151192) (lf 2214731785)) (node (lf 58827831877675) (lf 7527091331768779194412) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052440094493409292) (lf 7010483398720960593928) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 958563) (lf 936856480001851414) (lf 958563) (lf 958563))) (node (node (lf 18143619768329) (lf 14630838362) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318390276241) (lf 117659824472116) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400518164) (lf 7969930263337716285448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195157) (lf 8191147090228696973344) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 112160387203096) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 954875277631717452) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321693) (lf 7969741114352389636108) (lf 6510321693) (lf 6510321693)) (node (lf 3293515) (lf 8560145025396877279270) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155085) (lf 10201653272) (lf 8191327250706466537534) (lf 1155085)) (node (lf 100617059360931) (lf 6641602578033813061672) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973352519) (lf 855777395541000234) (lf 5973352519) (lf 5973352519)) (node (lf 135805726941383) (lf 7231979442191768993812) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7674638256168252833928) (lf 100062001020939) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 112161729380396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 6272640657369000624136) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 6272613645666841002010) (lf 958565) (lf 958565))) (node (node (lf 119307280490633) (lf 15704612970) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170899) (lf 837769592691966006) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 7010429357724455305228) (lf 119311441748167) (lf 119311441748167)) (node (lf 3473693) (lf 8781532972581023940640) (lf 3473693) (lf 3473693))) (node (node (lf 999903581619609754) (lf 8486484142194890063896) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516155) (lf 1053954470105055308) (lf 516155) (lf 516155)) (node (lf 122610177982670) (lf 7969786150348663422988) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440987) (lf 8560289140584953397286) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 7674755355251759988778) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 6862963500321660567580) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1035944469373648980) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 8560199054298754662412) (lf 15772459235) (lf 15772459235))) (node (node (lf 253963) (lf 819747500218302504) (lf 8781623064364780814404) (lf 253963)) (node (lf 26940786647049) (lf 918826689403387944) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 8781280757807751200776) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 882793492458504214) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 99516071190675) (lf 12482723851) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 8634103141776224976940) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 7674638242969750470664) (lf 114912791199888) (lf 114912791199888)) (node (lf 761917) (lf 7969849208440028119066) (lf 761917) (lf 761917))) (node (node (lf 120407194820755) (lf 756688306724732952) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309015) (lf 981884780768084022) (lf 4228309015) (lf 4228309015)) (node (lf 6510288921) (lf 6272586616372495335436) (lf 6510288921) (lf 6510288921)) (node (lf 3391789) (lf 7305676355290286866468) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 7969885249331675054128) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 819740900531290140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778691653) (lf 14362083414) (lf 6778691653) (lf 6778691653)) (node (lf 128108474425541) (lf 7231817312605183361044) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302663) (lf 981879286095626284) (lf 8560226109981379395658) (lf 1302663)) (node (lf 128104984289445) (lf 126455112319016) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 1044909887320145928) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960551) (lf 936845484885409814) (lf 7449960551) (lf 7449960551))) (node (node (lf 47830836387863) (lf 1026938372113596502) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 112162266251316) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8191237149027105013768) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 8191093047033168429088) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 6863008534118911098904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 434201) (lf 112162668904506) (lf 434201) (lf 434201)) (node (lf 120410684874907) (lf 7674566187574735667212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 8781623046772594769956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 83572548509830) (lf 810731505138958360) (lf 8781532989073698357310) (lf 83572548509830)) (node (lf 1026919682631073957) (lf 981870487116922908) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007486173379) (lf 15704342624) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777123) (lf 7305649324896429572116) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436088337) (lf 1035926879670681652) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 8633895976193365557292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968260804) (lf 7969714090555602108424) (lf 114362968260804) (lf 114362968260804)) (node (lf 974899) (lf 972886377069330454) (lf 974899) (lf 974899))) (node (node (lf 48929945346057) (lf 125353654517856) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318457409680) (lf 8634058110177997701172) (lf 97318457409680) (lf 97318457409680)) (node (lf 118761551708356) (lf 8560262102494514708488) (lf 118761551708356) (lf 118761551708356)) (node (lf 3277079) (lf 7305766425083811184672) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 116561923440716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 6494019602851450667020) (lf 1826911) (lf 1826911)) (node (lf 3375445) (lf 8560172046994641551398) (lf 3375445) (lf 3375445)))) (node (node (node (lf 80999653353768227677749252) (lf 810733704162213916) (lf 8781650082664010203198) (lf 80999653353768227677749252)) (node (lf 8486285992611741450374) (lf 6862999535715749363752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973270537) (lf 1071971068376105040) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266394310) (lf 7674728321559367811092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 7305631313796454940698) (lf 974951) (lf 974951))) (node (node (lf 118757994471572) (lf 6715317487938654404632) (lf 118757994471572) (lf 118757994471572)) (node (lf 12550824099) (lf 7822338321638029361206) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 7674512144379207122956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 8781541979780278698016) (lf 3211553) (lf 3211553))) (node (node (lf 2214797329) (lf 1053925882802733080) (lf 2214797329) (lf 2214797329)) (node (lf 105015911309487) (lf 125358016593996) (lf 105015911309487) (lf 105015911309487)) (node (lf 122609909481630) (lf 7305766414088694906892) (lf 122609909481630) (lf 122609909481630)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 8781623050071129653290) (lf 1597575)) (node (lf 11476983971) (lf 6715425576528734748700) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8634103163766457532500) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 8781623033578455236620) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 1026913083346157608) (lf 8781560015069509140550) (lf 385055)) (node (lf 57727112224777) (lf 954855486422417448) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 7969660047360073564168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 999887084514967574) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117110136283283) (lf 13691314252) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 128654404042796) (lf 4228259887) (lf 4228259887)) (node (lf 14027423888) (lf 7231979435594699227144) (lf 14027423888) (lf 14027423888)) (node (lf 210014640652350) (lf 7453376403172240179226) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8043492070650799079562) (lf 7527046284777389129752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 119858981978166) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7453178237092054122508) (lf 14564368537) (lf 14564368537)) (node (lf 3178801) (lf 7231916400593078714404) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3506557) (lf 7969930285327948841008) (lf 188423)) (node (lf 125905424130211) (lf 8043618171436002656284) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 128657222615126) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718603460) (lf 8559982885914686996500) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1695903) (lf 11543863340) (lf 8191327260602071187536) (lf 1695903)) (node (lf 1044931881915957412) (lf 7822230229749414133804) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 7231817306008113594376) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 891817184522125334) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546404981246148614) (lf 14362435670) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452263) (lf 8412670159695316156468) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 6494019613846566944800) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 8633895965198249279512) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051498) (lf 116560715481146) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 120410617757850) (lf 7010501415318493364236) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260743) (lf 7969786164642314584102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 837753102903230488) (lf 8191246185913173721150) (lf 106507)) (node (lf 88859811120682653817520134) (lf 1035913683048071196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 666609718516678668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 6494019607249497178132) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 8412553061706957799468) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968211596) (lf 6272631650169745866760) (lf 114362968211596) (lf 114362968211596)) (node (lf 13651122103079349665842) (lf 936859778536783894) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 48930482233365) (lf 1035953267949748324) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691421747) (lf 12080382004) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 8781695088973470040072) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 8191210140623480274976) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 8043744270026546003992) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 117661435084876) (lf 4094124061) (lf 4094124061)) (node (lf 6510338127) (lf 7969759128750899150860) (lf 6510338127) (lf 6510338127)) (node (lf 3490133) (lf 8191246172719034187814) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112710479126669) (lf 918820090991050763) (lf 8191246189211708604484) (lf 112710479126669)) (node (lf 1384489) (lf 810740298346299432) (lf 1384489) (lf 1384489)) (node (lf 5436383241) (lf 630578716099051528) (lf 5436383241) (lf 5436383241)) (node (lf 9076870068535266164902) (lf 8781541973183208931348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 12214255627) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8191102041038283653128) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 7010510430214329516058) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 3557187621) (lf 112162400469046) (lf 3557187621) (lf 3557187621)) (node (lf 1108004270019068102) (lf 8781316788803793485836) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309861) (lf 8781587015776552484896) (lf 3309861) (lf 3309861))) (node (node (lf 88521223381137) (lf 8634112137980363456536) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844192414) (lf 8043744303011894837332) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018337) (lf 8191210129628363997196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 7305766430581369323562) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p39270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c91c873ea3d747ac03d525387e228ba3aac2bb00b11d1e01e80a5007a1d0c3a38831105a1cc43aa8051027609fc1c98274a4a3018c8fc524f8ebe1eea91ac41b2469473e8e780a4a3670c8c8d9524d81da4922925c7bb0f9320cc3e4524980d60cbc06144b980da12e2923c1ab10a1474605291d10279491606f9242897b01b425e5243808e0cc4061523f83b2018491f5241873a1e2291fc0f7247b0e748fc523b815e0d623a6c74d014948e64168728a46f00f40a7813ca46b1a6424f52338e860292918d1b504b948be0aa8788950b0fbc54251db807a0a140198050a383053c067828b063a1e2601e91db0fee1e2412d8011000a47028edc03d0e721d648ed51cfa39e0982916c2f706a1471e8e987608e4f005c05291c70e4d1e4e3fb8792a457030428e522984a6489e10c83128f871ecc3e151eba3d60292912c219049d1d163a280a4a447085c12752218e6a1cfa16ac3bd05a9487e2e185290bb216aa8d5c047235548760f4921b8666100290cc06305a9485e42387ab90721eaa90ac04501ca0162042c06701be0c340425213866209d28d5c3312355484642387ed90721fb2907d1d30f211d2e3a580a48fb320e43ec520d84da0e92905c6f90bba1c82904c1e90809015e0228056a40f13f406152058a1217d2901c0db14c9480605580b1010947fe16b878f814a471c3c7478d90621e328fec2130ca2098a3c2c82d0f0947ee3bc8735905a1cd28fcc03f014a47440a151f781b202923d4c8450f5147d607582088e7b20cc39e479f8f3e0d2a87dc6df0e3243ec41351f38e42210e38c90fb10851cbe39788430e4147c631891bb8dbe46ec40351e380c6010410991e305ae1e0c8f7c8330f1d473e8e78784a3db01048f151eb8e8620c439d4a6580ce021250cca19145608cc53251e98e8e02923dec82d0f79479e2fa8578a3cb1e243fb87c0a3c7084c12e4057828a015a8f0c2cf1791477e20d856708a547760aa881e8e5703dc8de4725807e03441508155014a1d0c3a387250e561cc43aa91db80a2000c09d47a18e7a20cc3d051d980da475e27b80c2a3ab474405251bda37a02928e9c82d0ea947463aa91cf905a1d1a8dec749228e04ea3a8c8310ea146c601f8033019e053c40fc051014a46c43984763903e1d8a3c0d1bd0f0147360eb813aa397011402b51c990621e0202ac04500a91d7e419875ea38f20cc3a251c58e4a470e3ba81fa834301a40d047578eae207c3c351c1827601448dfc751237b20c4398474f8eee20cc3a751bb908a209a43ac1ab10e944de03691368e5b1cb43c451b9867a0ea28dbc847102f20e440b51b58f120294396874aa367084c12d479f814a1e7c8d8c8310e8546be0568404a35b011c19e91ab842e09d202dc04500b546a6023833d042e09da8d3c02b049d069603481a487ff14142fc43fd87fe02f41fe51a58442088c37651a380fe137a8d0c1810365467e090919aa33b1bf42288568a3370da41c6519983da10048cbc0c10bed461638c8609230a20da8cad13b0059464e0fc858d0c0d463629585992319464637d8720a31f04848c5518d824e15628c5c36b0719462630291878fb2461641c87fca30714ac2cd9181824615628bfc36b024a0e328bec58b08a242b2414c8290dbd1db63b687db905e1f6a8bdc0ff0dd945e63f988030f5d45de3eb87eb908a1faa8bac0e906a145ce2b487d70fc721143f1517187a20f4c1bb82ee8f4b20bc3d2456b804e00a431341398dfe163409c856aa2df0ce4176516d866e0bba8b5c44309ad147e25584d68a2b1454057851ea2d31bc42c485230a8d459e0148444a2cb086c10c83d4a2c70f441ea806b04320ce417751618aea040a8afc04501ca0ad402a515d808a0ae402d4581884a16028adc06d09fe109425e5159a2b23dcc2388f78a2b3121c23a8f70a2af455c6a784711a81455e8a78d5308ea34fa8aac34b22a71e04418879ea2a302ac05785f4a29f121c2378d44a29b012422f870708b9452e02280e302d6015a8a4c7bf228f207c3ab5145809213fc331c45f0cb2198c376514386d60e2a8a0c0b5017600b289fc6ef0c6a44f638c880b105e20ea89dc21b043a1bb289cc04909fe117289bc501097944d638185ee84170114075820aa2671424061513181fa14f2897c6e10dce15f2896c1e70be144ae3808714a25300a42108423025e0e2437651278bb61822892c0e3008a082e0b88056840b082c0558204a24713ec28e5121817a081a88fc6930e021bb288ec04501ca0ad402c511b808a0ae402c511981d20d5a88bc117048200b288ac3350d95160603684ff096915ee2c086e30af5444e27d851d015617d2888c1e704014416036841f2209443e27c85f38092107422f45ef8be602fc2f7510d89f21472885c04501ce0162884c1e709f617d2883c04501ce015a882c4d109ee12d2881c4f908b94406122802ca1ff171c24985a921fb1c643f590fb908a20d287cc33b05e143de10f82ec901320e440450f58dd61b8c879c26d075143c637586e303d20e9a877c5c7092616ba876c67321ad43ae2e185aaa1d303f408081c4a1cf211442150e58202067a520c3d907ca2902871c3e315f943861f18a1ca1bf14bc298802ca1bb09241268a82a1b70d9c1f690d987b20efa83bd07720be19447e650d7843e0cdc13e50d58b861764869c5290b51) (ReplayFast.packedGroup 6 0x4d1e3b8883aa68b1f642ee93438ffa18129a0c1950b754cfe30d802ca67b176c2d6533b8fb6152299cc3ef0e414cde19c8400a66b091c96a53338c36186401653198b9e4c62998c81510694cbe29685b8a62b171498a532d824e0e3a995c10f036d4ca617286aca64f185c32043c5906a0d843d483c4a64b0b941e7532385ca4c861b583cea63f0864177531d80ca018c98b531b824e0e4298cc06100be0f940dac1f503694c5e308869ea62b14942d7520986720f2c90447c180821f043de872d23d2003412e531180ca13bc3e34e8f80ce03740614e8d9d1a075c9884e8d9d1e3a340ef8f189d1f07740ec81e11d1d4c4e0758206a623076c0ec8ec4a61f034c06380d11bd94c36190832d1bc94c2e0f380eb24ad452601f8567107245240a15307806e00fc064930710664c263a8873aa60f06c403b53058c3a1aaa8abc0cb098a00ec8ab53039c32194470453018bd64bfe29985b8a5fb187436452fb872e04ea97cc0ff06d6067296dc0e525b54bde31e8446a5eb03e40f181bb03394bce12b825106da0e32978c0cd0076131c03d52ef833a068408085b8a3830c8c10983bd073a4702976c507085d4bae2b18142a4eb189493a52e981d2051410452e78852109c37652e581d208223c7c063064a0ef43c752e3a46e1112970c4f908bd4b7e27e86caa5bb079420052db85760162907d20f05b547068e082daa5b30ccc1ab4781841e476c3c0825aa5af141c22f52d586d20e2a969c0ed06b14b4619a8356a3871d448e152cf8c2e18fa966c33506a94b2e1de81d903094b26200840306e20f52963c33303da4962899c1ed22654b16095813101f60e2a961c6cb0d924b0630e86b0a57f03948e552bd8f164aee3d986bc8eef453438a473d83f601e439e8776a57348dc22452b78a124a6295ac41d08b944ce1a09132a567187433e52b18eae0982957c4fb0bed47ee8fd81faa55b0e648e652ab898e01e2954c02b04a54a9e30181faa54b13e428b52a38f5220d2950c41d0ae2117294fc02b088d4a7689d8250a2ab0c74326915504b94a6e2b38142a5330d04365529782364a5611e802ca5274594127529187260fea947c6b10c2e189412a528d883a1192945c55f0c921192944d13b04a94a1e28385f2a38347043c852858a0e030a941c34108014a063f486dea4ff036c02c475d81ee073c39f873b23a61d7409d818507260eec1fd526f883a111a933c41d089149760b08050a47f46fc028523788461084376523583ca081a919c0dd041148c602891bf239947f61a08402a3d7037410351e381c605ac02a51df9076473e4008604a3831e148d943ab829e47321d1c3a30dca0eaa3a3c0470e8d46c60f0926ea2af017c8f5514f808248c28a2c041239d198e0248662a1c307448d84845884a451216ac06305a921060329234907f0ca491f483d808647f241cc4ed23bd20de341915690670744933475580921d52418c04924b920be0e89236905b07448e048298646478a412c489229d014601e80508c671bbc319418580c2061212dc04104b501ee02f807a85af018c16b418780c2061a0c4c061031101de02f80768937019424d44538086114a12fc04104bd098e020826284bb010412e4261808209820a1c03f028504f601f813c827f00fc09f4141807e050209dc03f027512660328498893b019424e407980be01e21c3c6f3070d152e378854a8a9f1bc42a7454d8de215322a4c6f10a910b6e03182da893f019424f45478de2151a16cc06305b1208e1f290e08c6b1bbc31a462f8dde18ba318c6ef0c61208641788288fcf20bc3f3480b905e202a401c839106d1e5e41c87968ed720e43b54017905a005a3bec82d0ef91f1e41892328f7320c43e347b78f721eda3d8c7b90f611e763dc879c8ee71ee43b94801900620023f9c8030fe51fa640187e88fbf200c3ef47d590061f523b8c8030ee1206e412881a9027209440947d3904a1f4a406c82510191ca64228728902b211440a4811908a20423d9c7b310451fe63d987f88fef1fdc410477f8fee1dfa3bdc8330ef51c664208718907720fc38c4837906e1c6241ac8350e3120ae41e8718904f20ec38c46df90561b7a394c8270dbd005e3948016a36701048d951cd81ee00fc8e65213808e484a8b6c06b22d945be035916ea2070124881527d81ce443293dc0eb224512d603684b48117019c045408980ce0222876c04721d909d60238274896f01b425b44bb80da12ea13ec04704f909e6023827884ef011c13b427b808e09ea17ac06b05e90bb603582ec85df01ac17742f180d60bc287bc06b21ed0bce03582f288bf012422f408780ce021a872c06921c9067e034819e833b01a40ce41a380d2068a230c04908c1118e024846288bb012422e5139884a44e293cc0e72235435e02390d6a4ef036c8e552758c4600b23ccc8250f3149ce30b86b0a4e3006c014845ea4df178c2f291f888cb0124232522f851648ba936c5f50bee49ae29985bea45f0344917526983ae47de1cc8788a38b177457f47d18f661f423aec8310eb91d0e06a806523ee180c8e28742a4cf03cc0a3813aa4cb01a40f59258a4c700a42244059808a0162930c0f90059497e10b82508f1f1e3c16d50f980d643e23a4c0e3239502963a480a4a3ef138c8fb525d81da496e27c80c2a4b303b492bc4fb018549562b38bd8a473)) (q (ReplayFast.packedGroup 6 0x3f361f88fcc9db302ec05c8049008e1c04433c67d25fa19fa430c049008e3b641cc8fde90b3529c42c88670b0a02ec05c80b7008e100c1f88fcd232217dc42685991002528443054a7817202dc02394a587461c141d48371080138b60a7815b1c59528e1838350a943172c302549f808e52661b483a891db01144768cb102a23352476c16502aa3a6a470c8ed11c65264470549d8092011ca4dc6150cf94a0637e9281233952662e58523233a18143f1c7e30ff5525e35386a90ced525618e914ea3ef05548fb54938dce1bac114549181fe03ec0e2548f86e20f42a46c20f29170cac12e54898aae04b2a22d14108bd2456036806b0d6a1a64a2289151222187435954878cce4ff2a42c6bf0c3a19daa41c4d52903107c25a547f81ea06bc0c345b38b660692a3ed1a504e951ee2d38188a8f3075c07b8142a8ef00fc0ef874aa8eb03740de8a64a8e714d4a38c42d0dd94c0605480a7257b107c01652bb8646098a7cec1dd02851e562519300868f019434c8213068e4af412e4347868e0b5c95d8794868f0d1c7ce86bca8df140c351842d096d395e40d87f09c4f395c72c85651c4d51b602382770046030aa35c99b00ea25daa34c52b28cf1c2c37654658a5e111aa31c43728c31844317545f8e16517629985b926fe160aa2dc1e527914db621b936c8a831b642a08632a733172c9cc545989561372a2bc7d5101d4de69bc863e899f20ac3e984cea8ab1c2c2bc5453894a136aa28c36f023e0e3aa27c5c30bb616a2a26c08306254b06036806b2581512e3148692a893019c0358314a88f019c035824d06295116036806b0d6e1abc48a544380da019c26d544180da01ac37086b0a86f172c3789436a87f183c37790fa9b1b01b403485bc9b0f50fc6c684c11b0d50fe26184c51d9d3f3676283991f9950f62f185dd128950ee347827ca8734f2c30346df8dbe1f7c2a3543786ce0fd4a035435888e156aa0ac6e9071536067119415077a36023d3c80d0f4d50ce124830ea86304140e44f9d8fee1d2a6c0c06700d23604a0a4de585fa0be46f24dbf9b7e0bec7ce542fa85e08b4119889ea85f225411788d49c6718443184e2380d638cc71181ab035e390a711ce3300ce01ac6b581a91b55232e2c988818a4a1522431c06d00d2388a42bc8811196215c08788629197042c08488ca9103214443b810d11013a2e2e187189c4714b42df4d819b2a0e747118e8b03623602776c02f00a1195e32b86ec9b2b019c0348eed1c6206c46ca542d90361eb2777c82b101a18ba719c06700d601a46cb8eef036238ca998d3310d3950ae421871ea80f0f74a035429848e0c52a0ac06700d238d6a0a8e34a84f39c40d78dfca82b505472381af1b5d38d671a8ef2a84b147426d54238bb616aaa10cf171eba06ac6fe541f80da01a4935541d80ce01a40e3541b80ce01a40e45419875a231a6d0c1b103523682a0bd33b104d4dde9bb85469c6b38d40d88d98a82b06a40d58d6ea82706bc6dc49098bb62422a08c337043e09daa07d1bf027550361988217055209daa05c52b0aae15f42bf85050be5502635b8803108e4fb2a03c2cf106a1ea41df5405844a089c37654038dda089c1ea54018fda1ff430353ff80c60c6c3a553fd842e0ab413b524b89d6106c229924b093d4fee277841b0ca2114a9fcc0f723a14fde9c884bca7eb0ca40f091e8a7e70a14107823682af055c0a053f1a7e217f43018f6aa7e3424c3008f68a7df07a41e5819ca7db1bdc38f53eb81d2079406153e981d24f9e0f380c2a7cb141c23153e3865e0c1c9f0c21905d94f7601493c121be04aa68ed3dd1a3a0a3c7e153df81c601529eec2a305120a8468053db8a664d029ecc6110c654f5e26184c11ae14f56307861317554f4e6bc81571ac14f4690885aaa79f03ac06e8d76a79b3b6c76e864d1d4d4886339827c8f4300e43d0400989de1a6419380cd098601e439d878d0f72126c24e8009002a4c440c182da80ef488403b53cb900220ea9e4c06b0672030a9e3c6ad22b54f1607980f71ac54f0e07f81a4a3a300fc8e853c18c3e4efe38486eca77b02bc05686c8a7770c6c10882f905ad1e8626182ff00f61e841a553b9815e01629dbc571276b1414231537f89fe4dfa8eac1d123aa05029d9c3cb22dd4ec634e83eb05920f3a1adc0df01110d4e1ad80ad06a54ebe04181caa743103c9d053ab87c24eaa9d6d0e70e394eae9d583d916514eae38286e527260e2c1ec83e5145e0f8c50b8247075e282a9d4c3e514754e9e1cb8ea8a74b183c31853a38a46161c2a453998a464e628f8c60f23e14e8638b85870bba4e7e905939d8c0e4e6e400884ca733161c9058549272f1f6c424539587e246429c9c12107194e4629985baa71f03e40ce538d87d6482a9c5c6e70c7d4e2619c8402a70f14b42ab53858b324dc29c1c6ef10554d361ec934ca7031424365537f884a117a9bec083062d4dee9bb854e89a7134c28a5379883e11129bbc7df10754dd62ed93738b86181a9b8c52d0ab14dbe1b583d4a6db1f64404862f0db2151a9b5c52d0ab54da60419367832a07229b2c70b0b054d8e1b49354a6c320ac40d869ea6bf1b9c31f842108894d762958558a6b706549acc4ab0b7d4d5e2218644a6ab1c2c1d3535385ca0f529a8c08109b54d3e30b86aaa69b0fbc1e1534b87d60f429a4c4ab0b71) (q (ReplayFast.packedGroup 6 0x20dc41251778a4a45dc98a5579a89e45de8bb85469867178c61955778a6e4d92abac437212555ce3f587faaae30ed455a556f803a02e417a4aa3876a2a8aab6c0bd04111a8630986b70d412f061f78bc0aad708643225569a4164e6ca5d5567886e45a2ab2c45d0d01558e37c91f2aac30ea4201555f87ca28b25a6d20b1699557640d884b0e3d556e3468358aab30eb45d6555783c6030a8eac03f23a955562c28714aaa707d49e55551886e4f62742c6ef1d0906ce0fa81b29807162c601554f8b16301aaa6c1f912e9552e10f833705e9391672284091c8d552605680ab05ea009c0ce551981f204ba8bec6b722f93a0e7278e830c023a229f8c6b716c90f161ed83c49d0b18449b04e5186761b222a1c5851d0a17f430193f10a863942742ce85211a17fc7b34a2187ca0f645104e858a863a142ff8e4ca4d3078c10351fb819e47ea3c7c1d90f1d47de14792688e7b032439e4de5851e47da6dfcde51b7d4fd602093f4a99f166ca67514983be45228aac28d22a948be18e922ea4bb1434a8c51a187be4682018c03124b9537601c94dca98711e4a6148cb8b8a232aa3dc1db28f54bae0ef92eaa7e700cc9f952ab819a4aaaaa3c0ed25494fae19993eaaa8b079c2fb52fb83ba4bea99ec5c326790b5619282d4908313ac420483d864e20f241cc0431071449e2e19126a4470aac91154ff82e24f7a66ac1eb29fd00de01b8cd4a4430cfc91053a38b964e8a989c1e7262520ce01f88328eab03943aa45b383d616caa45c65b291552962cc94a4a1ef0cdc87b491b8b86173448d5543897212dc015842b26820bcaaa0c4470aad54fe17780c1096d54f636c85aeaa7706542de5539832a54de2dd86eb07a954d628495338676030a950c505254154c61198304aa5f0654a86552d86e20e92a95c21704f154a61cc951eaa4f1ba433e55258dd60ea2a91c36b07a146ae15491aaaa43140c19d86a70d8d547e107828304b5509e28481ed0be94aee10992baa7530f649d4541388724f6277ed4271e2d368e6d194131df9327e7128cb30296327aa8ece2502b2058e0b18c98aa37546c38587092769546e28286ed25ce117422f866d00ed546623994e4a98b1c2430a8676906f531441b551781ca0d62a69c3d5060e458a412d4c51aa620946ab54c5a9a6531203bc70b075100be017807687ff15d41ff45b3820216caa8ac7570281544e06d8086aa230adc183863d2a1f0864128550d8a5a16eaa85c1eb271d46862e491a0aa131bb491b95078c4200b2881c41d220554161ea8404aa07197c96b516d843e45b203bc0c700ee0142a70c1010b6e06927c6cf8d05165382a80c165019e0142a7fc5010b6a17d2a7ec62309521aaaa44c41f28e60da4a4446c5842e09f2361c6c301821b12a7dc2e50621522e37086e7056246941988276a38f471c0c44e2f993e0554717477d87c20d7c87d473f8ca2522a11cc73f0efa08e2a7cc4671aa153de2e285250a8d1cf601b873ca997083ca6553cba796182aa7ac5a30be153ce0e880d523a153c61278644a9df0e4c90454ed8abe20baa75c53d0dd9368e0d881a91b4553a60ef94e78ace04f2a72d4e508fe121485254e5a0f6122c84054e383ba19faa70c2851f4133560d880c900f11cf60d8873c99a7334466a846719a532c62338cb0a98711c4a6154df873a20b28fdc14f23f60142a6ec2ff00f5536e30a863ea1b70b3c86d54d980921b9c3708582a9af1bac3728582a9ab0344145831d0f8e4744398800300a1534e23b847308f24302a68c213229d47b619191ec8f030a143c054cf8e16502aa66c01308a5532e1409494992335242628c909103171444054c99eca11cc7b354c7a3f6476aa62d4c50912122c85554c5a142123485254c388d634caa60c6150c8152fe37386e10afd52de3e48782a483183c317467f8652490233dc67f0dc219ea77bc00f08a536766ce8ef7035e36ca6cec1b103523672a5ac751027552ce25586aaa95b0e7419491d4a7f3020c26f4cb983ae4fe2641c12f02e532066408c83035e32e2640c1b103523202430c2330c692166430871310b252b405b80a9028a0824a5a94b302a252daa5ec7d90ffa52ee2e58606a973461c2a754b78092011465b8471195952d6024848b08e63b6c0a78f74a96701240228cdb08e2334aa56c859295a218405d80b70bee167443754b18a464672a57c5c323e504ce09a81330e4d52b6024804525fa42bc2458d42a5fb11cc2388d5a90c3218442c8049008a4bf46aa93ad88e642a2471c5230a8d218642c804925fa15eca53886109124eb2430c8e308de2182a4fc705293d3e367c682971f79529638194a4a9570a041428d18a1a302ec05b80490bee43442fa54a9817602a428e54a580925286295857ea75b01240228d55196a15946a1485990b202e405b8049008e011497e857b275a355465a8cff1a860e642b294a511c54eb642c92fd009202ec054851d217e11dc85152fd817602dc02485f70bea1c0c868c5330afd328e0ac8ca29fdf054464c4fdf9946052c64e4e2582ca05840aa8e2491db098c3ab814290b321640a280bb016e02a4104851d11d923864708fef1fbe192c7f848e191c242bc32690b091c3193c32890d090b31c4c470885891ef4eb43fd48e18b3a167c2c294a71db24bf447088f6a5fb529c05b80bb0b3a17dc05c80470806) (ReplayFast.packedGroup 6 0x579e22196570c7e1c4caf385570aba137c0df9676ac97170c41a87eb1056206c2ed933d289e05fc36c86d50d3e47cc164964aad13439cb1c920b187943f687e81b2acaf1b9cb2b50fda1fa2c52b43d5970cfa140c19f86c8a1fb1244a9790fd2c9d16a629485a8ac9f0f9c37988350fd620ac40d8c470d36315430a964f2d0b0eb45d3564f86e21c24b2786ed186e14842d450fdaa5e456c24890fcad07110ca6d5681888658f62cf963ca8630edc4fa50fdaa5e311c2e38bf10886536c62a962f0bc659c461b41b3a1fa4d2c61381b318ad1e96379882710561e943cc8387060a01bca18567f8b3a59ee347912aa697124487e8c57184e172c9a555938d061c529a5c6f3163e59ec1f3819527b620d42dd8c3f21ce1bac9a5920aab1716148954a1b8e0206549ed9539094e128c2dd916d1ca21b9cab241b39436124437981b32b2552f6348871494db161ca5e41b38b961bccac58a6d104e20ec3ed8771274630fc9c8817f036559f6a9c9607044959ee3798b1f07ce564aa96c3710e0a54b2ac9d679184e564c62756798b96170c60856778dce1bacb39d1630c894e1601683772a1143f687e952f0a5a16ec0bf8c5714364e1453655a5846644fa87ed15b18ae43f462795a50de612441f085c32ce543f62488c4f0a421bcc2e183e121f959d620f84baace743f42948c3eace314acad256578886156c00f86e90c3610b4b2a84bd01f202fc27b9657033d59be84690a308da35425f3c5cd0b862f9ab1ec1230ab94e36873938ca70b173c379883b0ee206ccb1e85cf0de620ec3b881f5036650e408281090bba4dc49c2859f13cd286e1f483e7143506ce2e781b2aaa7173caa955cb8bb6572ab36c5cd0b862f8ab35c3f1241559a602c817aaccf08cc1188a72ab4b1664ad256658bba58ba36dc7a50db60e1ab31c5db2c4154b6a9683ceacc31c2431086ecacbf100c8b8565d81be2992b2dcb310b8e2d4287ed0fd289d593637386e32c9959661f18ac4acaf01b4016841f09be06fc2ad565587aa0f4419c82eeaca7594c51485c916a1594e2e185cf144d59465d085c31731593e1b89468ac9b09c4340564b87d60f4ab24c487090211d483d4c318bc630c2b23c6e9079d58fe3d2880b070e58fc31956438a5a590ab22c61b047e1902b21c5572c83107c223563f886204142ad563d8b0a58f2b1dd63b0b9a173c524563d820a4dc2b1dcbeb0baa2972511ca23166217545144a238b9a173c51156398d6e1a6c8db93eca2fb0dc438286ec95e32bd457c917d15e155aeab582eeac6f2e0c2e18b84ac6b2bcc2e18af4ac6758cc2e185c9149d58ce60585cf149958c61b883d6ac5f1a6c8db9620973b0eb45ce4a1587ca0f8c50a56278ba6589aab5c61b2ad558b6306863e988b17142e58c44ac571644b14c4370a8d589e2e285cb14ad589620f8448ac47102c30356218d6e1bdc38e561f8a4a4ddab09c3e72c2558761c090faac370f8c41d56198b8a172c5a856178b8a17442e58be0ac2b05fc1e95613846657bab08c7030dd9583e2b38d7aac1b0b2498b55fdabfa203ab05c5dd0e394cfe99f8640ac1307e49e5557f90021fa43ef86f90a461774abf5607abf2128c0ca95390b761b9c375916307a2191419c84d505de071cab0801d28b558163749162ac070dc4b00c709075155a62ee9568a6ef1bc49bb55ff90562034aa855ad87d647caab0c07f038e56b40e455438e1615f2a96d16d2a5951c60fa81f31361515e38495070dd9133626694570c65290e21594708d37184c35b869a844b290c8b6806d2a86065406080bf095a45042dd9171044a1b8cab0553f8dc616ea521c027005254fa3dbc7b72bfe290c2e68a4eabff173c2ea8bce8f6f17442e585d3148d06d63b987b703ea0f941ea83cf02fe0fac0da841300de0d0c18955fd8fbe153aafdc2c72a260c5aafcc53b033616eaa5ec5dd297a4e8aafbc5dd287157d621284ff096d57ce833905d08ce4142af8c3cf03d2067aaf7c6112bdb44f431855eb9b32369c38d8da4abd310ac08091410979579e26884f70aae14bc29684bcabcb13dc28e55e38e021a02acfc0ad015e567aaf0c1f503e627caaefc11d005957760c881c88b53178c2d455db909a482aaecc6f90bc647caaebc68f0e29575625e84f709bd574e08c802caba302fc20155cf83ea261a930c06d0aae156420f9260ab9b00a425e55cb8bba30a2ae4d1cb0589571e40c880b28c1571619782f4ab87009c01482f5018212f2ae0c0bd017e567aadfc3392b7b07a420055bb8fda4d0aadcc029025956ae01381a4803f007cad555b787c220d2adac535005956ce28693f8ab631bec1f8871eab5f07f406155ad83fe04b2ad5c0bb097956a621684bcab4f147407581c694430f8451055a58e0615e2ad1d179262954f63ef880ea6c3140c19d959e9caf4d8436786d10d3e395c2d75361906a4d843f5953cab43089c10c8640ab3f0bd401584bcaabf0f84aaf559d8dce1b842bc559b81d61472accc5030d91565e34586152b1d4d1e9a381b8ab2b1a441248646a9b71a2ca6d5593a1fa5602ac8c2c5060e0b0aac7c7010ced563621b913eab1729b40878c26ab130ed41d68a8cab0f1adc62a55858d6e30925ffc5db0bba2ffaac1c42b0e06160aac0c525289d55fe2a3856908ce1812abec5910b122d22abdc02d06f220de29b86ec904b)))) (q (q (ReplayFast.packedGroup 6 0x200c423817f188e149498a85ab0bc630dc4ac8ba70df656c434b877c92b31c0c03489592dd2065441a881506e245f49d8853518aa5a9434582712b4219e41e783412dc95c1e0ca97010b8a311ab82c691076a2ab2b81c6910d161c4c1a986c320915c060d98c1aadff200c423871cadfb211c39156fb8a0212daab5d56b07a959f60ca967d0b795be62999676adef4de49af85beadeb14342eb8604addb0f54b45d16d07514ec6a0486b70c264ec2b0bd6172dd94d0e29284330a225bd4a7b84930fb25a2c9a156f5886614442a384c90fa61f72abcc525092616442199578ade711f43025673a846587c0bf84312dc259caab5d65500560b9c222956aade307140e480dd01115bbe0158444addb5bb42e685c317995bb65e785c718155baeb7091630c814efe30a93bea8471494a1156e98c361864b525165adc218fc320843f22ca5a92b73c43f0c895b66346949d2db21902b72c7070cfa19e48ad845b25854896912824f2dc70ddc1e754d9832206340ca80690c3618648a094d92d495b86374861b2ca95b7e37690d12d395b2e1e883d32d960ddcb5c56dd8dda247c1bc83c7228212f426d80672d3a02dc05c92c8adb704b4b5956d9847e5a92b6bc191123e51142c156d588e640dab69c0b12cad5b4627d84a309ad581eb03953aad9f14042fb542580ce01b405380b528495b362919376ad9701a400c96aaa2ef17148bb56c9ab425ae27c1d0c11f06180486556c3ad925a9400d853d2d855b26013853d123d5b1eb4e83cead8b007411482e701855b0e48f93852282011c02480b90d921a02b5cd6b92d495b0622e867aad5f01a40119654ad2703ac8d14be58b8656ea00fc0a90176007c2d4c51d09ad06ceaef85a9088206cc5f2852b294a1c0c48f88db2d492f962d484430a2a5a4c0d985ef17ca2d7ab49c52d2a5e06542df85012d1d5a2e2ed8b56ab77487c2ec95ba957b0f8c55e557387c62b022d6c5c30c0a55cc2d645a98b5214b4431952f032a16fcb2b85012d25579e33e867704d61b222d4c5a92bbf0dac85ac12707191cae2cb858b135916a60d996870b522d7c395851517cb45acaef90b50e02456c5f250b5966e2d645b384932169577e5a78b3716b22d9c5b285d92bbd45ae2ee85db168d16a6af3968b22d61374b57807f0aae147438980bb0b5218faa6cc5f529b12b261f18ac8ad7f2cdc5ac8b672d6a5af6249964aad770f8c53756b981720bbab5bd20b169d5ad61f18acaad6748cc1e896b183ca0712b57c6e70dd614bc9ab9163037e575285ec5db0d6e124c85e56ad8b9a170c59756ab87a20f4c035969cad5301a403583d2ad4f029c058820928395a96b4e802d03225952b51d6a320d2180c7af56a38bfe17f47ad56a19eba419c300906ead3b0ddc1bc802c8b5318642d480672ba95a568ad85828b5f20d43f5921f0b5e279c24989c6a467071491981c8abab575426e474f865e0bba089c1130e9e07ea877c8350fd643ba0d9c1b30a5a06542df952f0a025a3c43196572d275a1c2fb568f8886582620f84b68e5717bcb049686836706cc3959609888217bc29585d7226a21642cc8559023a247c016914117cf02c42fa491f86ee186c376472b83665a1c2f745a5807e1caa0d9d6950b4a06cc3798be7123e0f84b04858b12a65a3ab04d6090b9a20ec40085110c0a1774b0485cd0862133c9e5806f03e2071c034968f929e5a3c617560988862fa248fc4430de6247c1f39692923f170c41388352c961f9c87384932c12162c2218923123e5a3c5ef56098bb658842218923123e2fecb478bdf0df214a438e85690d6a113cacb51858b2e58225f3d695088616945f39185189d473e41d85dd0b16473a8c2c4310de6176c1f088350fd65a7428884cf230a01bc0f881c702fe16ac36a969f881647cab4ec44317f95a6e4f89183185d5a5e30986b727624fb2b4ac3e12d2a1694b4b86f317d2313c2e69687106a30bc87385dd2c42536c6265697836613741be8067129e16a4b4593570c7e06fc8b28691049d5a562d281b307c2176c2e186f3106a20ec87388012d2a5a5cb25962109265a6ab0ac2c92c295a6ea6d8bfaad2f170c37988350fd6439c41387e72d2d5a663458714ad2f176cb438c3f0a52487c905817f07d654b41e88bb10dd604e42ab859f14055a568b584dd0a1a18142c285570aba1b9c37581bf22c64d5ab49c5db15de124c28a90b58a2242d2b48c70904da18543468678abbf124cb17520d8e1248322d2c5a5188d16a6373861b0c32577c2ad45a58b4a16a462b568f888214acb38859926ba0474b278703005a0ddc376564f8c361854a2245a98886593a2d2cc57036616942d483e7162916a637985a8ad1b1c142cf87148b532fc424985c72d0e20d461b87eb0b51169637983e10b4a1372b02c63f2c0a191a797c4fd0a391696b4394db186e1b0cac38c550bc658bcb1088471006169479781bf2d1715742ad87132715593e58a8bf10926171cb2756878a5616642ab56778cfa19e4b32c50708b906ce03681b30a0233542fa9657817a07b48b850fd875a2e0a5f2c6150d165a1a585c3eb2a5906ce0d984912a5e456c87e8be52ce2579c25c85032b2e595c57f96651615595e2ed962f16392f9687e952f22b606cc379849107ce59c4af384b90a06565cb258be50b9a20ac40d869b18992f965ec966517c9) (q (ReplayFast.packedGroup 6 0x2f841b594d90de214941f18b7d17b620d40bf85e30fd616aa3f7c1b32c2e16b434b87ef15ca2f3459585db231e5364b4b83e3138a17bc2d081f918f250e23f7c1b32c2e16b434b86f10fde2cbc57483e329b2164441d957f17b11fbe37881b32c2e16b434b85910fde2af42ed883521ce1fac9ca967306e22c823f7c1b32c2e0dac8c794d916fa17bc2d0817f0fdd301e0fc94388fdf16442ed942321961fbc3f687db0ffa5bcca7b45ad8d2e06cc25f922506d6463c5be817f29b217bc2d085ad180e300457a8c19181627542f185290b1e0f8c63c90fe980f12fc8c781b32c2e2c4c5838433102e0f8c9a14b138a4a10cc40b917726ee124c1f18b12902f16242ca89e08b5b12fc0d98697244a53641b58b7d02fe463cb0b88172cc61444b4b85ad2b76124c60354d986d606cc5be818d03225abca6c95b12c0a0074a4fd49f2aa916b6b4b8bff0b595a5e2c5859713a1598e0d984bf2c2e304440b5605888a440432155b18a6a56c2aaac36b2d5e00b4b5c80b908064c82608c5db2309205e0d98697244a463c1b584bf2c2e555460889d303f214442cb860b0ffa1fec40b90e72d2e303cb6583b11705555625f81b30d2e48941b58b7d231e585c21985110b2255549af85152b6217bc2d094a91dc2422c85f84450ace107485055b18e06536437655558b224d0a9a2c591268a45a2a54c3e315fd4d0e378836b10761f7c2a78105071948965af84bf244a2cec37896bea44b12fcb0b8b450b224d0a34bc37d0d2d462609696f0a30b10cc288859121a34624a7b4b9b8fde1f6ca7b4941ad7a304a473cbfd17d2598c5fd4797832a25023bec51123091a5e0d987970d2e0654b3e85d710b24594b7b469787c21e5c34b81b321a2239c38096c3244a585c3be892f875a2e7a3bec6f310761fcc40188472c0a592c0bf84930efa2f5a473d0d10f2e1a5c473892e96fb5b84b86492f8de624bc0d996171006211c5be8c4d0d6e56c45cf4b7dac96176c2499621272a2df2497c1b306e25c3c0bf9617106a205449793b1189924be41d87f31006211cb2585db2846124cb108bd291cf43443cb8697125e06cca54817f00d2007caaa843f2dae2e6cb4e83ad11cd2e6e3798835102a0eb49d88b9aaaab1bcc2e188031076211c3f985c30bb6508cb1095852b622e1a497d0d10f2e24bc34b401f803e5ba431f492f86e25bac0bf96af0de606ccb5296d7106a2054b6c95552dd2536449755558e0a18fc8be84310a4255549bb56d9a762303ab6bc1b30b96304ab52c3712d5e170c2ed883b10b21fccb7485ab0a4245f2b02d64b2846176c249939516ed43463cb90d10d2d1df63be9604a44b1c04a4e861522ca190431f9425031a10fcb6c96a5244a085c8fe8678ad871c040d996c32d9718548be81b326bd5b0e1b896af293a1854320863f087e5b0cb6c96c92d4a489410b83f72dc9434686883ad176152a6b029165087e5c02868c6f306e25bac0bf81b3154759e441d87f32e12309a3cbc3e10d2206cc3cb8aa3032a59f4ab596e12da64e2437585bf0a0212dc20f92930c892a8e348971b2b11249eb8b97108f2f2a8c348869703665094389870d124e0654b0396e12da643449498645087e5a743cb938987aa4e241e84797832a5b4c2eb96e10e261a2c361869103660dc48be83d507a2458c29085330b620b241f58645276a17dc21884fb09b601bc3cb85cb0b224dda3cbcaf12b0a1c8c4238797102e0c1434e822d0c262a82493c6972e3652a449385cb0de620ec3f996d6a9531c3438994250d2206ccb7092930c8a10fcb65970b0dd65a74a5496dcae170f54b2a8339004e100cab096db2dbf0794b3456d78d2e249c2e5870d0e265094551868b0d2206cc0bf971928461bac3748377049e191421f96df2d3a5b5c497c8590bba24ba493d42515461a2c348869703665c2c3748377049e191421f969d10b2176c493571b8e1a2a8c34586910d2e06cc1b8971902fe5bb2b8cd70b0de65c5e2e58835102a20ec3f993b128463132b85c6f32e165c4641a881527623092b85c5c3076a2a72551c6970de606cc551970b2cfa175cab59711100617342e58bd4ae23211cb8b556b832a55aab85caa30d2e1bcc0d996171006309cb85817f2ad65c42b89c0272db55c46b8983f1176155ae0d983712ad52a8e34886970de606cc5519711032a581c2eb97158b96200c42397152e2f4e545d85715adc2172c1b8917d22c61484322859108624ddab88c69703661a4455185cb0e1a1bccb88817f2dc24a4c32296ed087e5b2c1f588032e27211c5d891910bb6313ab76c3712dd95c46379970b8b9620ec3f985cb2e13508c62749418dd614ecb6d469792820f8434b86f318ae5c24b85570fadc20dc4b86d1632caa5bbc321570badd60dc4b4256f7adc25bdab84c1b30d165c244018835108e2054b85967d0bae588462a570b988e2fc462a84930d355c260d98c1b2e0f17445f849418d2e2504b0296eb22ca10fc1b89701816e02e420196ca92831a5c37983e11282315c40188472dc21a4434592932b0e191421f96cb07d64fb462a49418d2e06ccb8089412c0e175c42c970722cb50948b25707928a1a44ac45705894e5a724a2c3710e0a5bb24a0c5c5128a2504b829164986b162461a4959865e0f3a34bd7072e021a5c62b477d88625554b0f469787c21bcc0ca883b0fe6) (ReplayFast.packedGroup 6 0x18ca568c2e702fe20645688af1160a2c344d3921f0b8607e42c6940091ef23dc3034ad18dde0b9c0bf8819128a170c9a189f12bbe0edc5ac4ac9a71a54b24a2c3e3100620d442387eb10864e544a2921f21d62e5436a89e3ab5a54b24a2c9f1185e07e42c694389087176c2ee8c2e85cf007c40c884305ce463c5b183e1128a1bccae589e3244a47cc1f88bac93c71be437d8b8e9087251440c82e71086278c1f583d107a61bac1ae82c913660f841f88ac915b21e9611987a49593172cb1b49e3903217bc17388430dde007c1f08ad113c62b241d68b9d1726170cab14ad190322bc460e86eb13662bcc2e191f30df21bec5684af395e22bfc57986f90b9647ca60ecaf1271207f40e2812317e21bd48f98b578b9658d2578c5db2389278e42183e10dde463c11989e30dd60d741bb825515923eb41e38f9b075a2bc42e1964b10061a64b7e4af18c221bbc5c586f9241647cc42485cb2c7e43f2564c5db0bba0eb45c549e384660f8437783d527120b240fe81c700de0c141d6879d1d162e7a421c6ef231e210c1b887052a5a2fc41f5963d0b3e2b2421887150d06518440390e72d6d210e8c78c1d231e210a4d9c1230a7b167c2ac42e7803e278c40c82e706e20dac4d996a706ee14f41f583d322e245b419780ad017a08240e3825515e1278e5ab82e706d60dc4b538377003e09544f180bd01560d5c8e58c05057a50ec16349df8bb617744ef49e3acbe02b48e5934b07a645b419789e2a6970cf419989e296af0b9c1b5837116ae30761f88b2496af2064173836b10871bbc56583e316b2210cb5b4af1a4ee278e15e8c0485cf0b9c1e883eb22c6206400f89e30e0a450c29e49e385ce5acc1e883eb07aa45b440c801f17e2049c1d4853d93661bcc1f08af12b96170c4f142e787a259541ea82270a7a45f49c48a1b0e020b9c05583570dde0fac8b69163103217bc60e914323962d5c38682c118094ceeaae8b4c983b14f43878a1a980b0edc1d683b5131d14f640c96b32caa00ac013853d0dc6154c1ea916d075259540158819271202ac05f851d097a135a5abc6c30e5645ac56493f121992d36308869c96873944ab249e3aac6278a578c3b713d92b265ab8b4d1592210e2e188429033065440c82250e064f6c29985eb0b7e286cafa84b706d60de420f96f12d0e04b42ce857e844b0654a7886e30dd60f548b682252da60ea49c44819832a2064381941f27b614cc2eb85bf10b2129cb4e8a1ba806595240cc195003e527c296853908922064b6996d10bed20660ca949f0dd65954296853b2aaa463cab083d107d60f54164801d0a42007c2de84911436128ca90945b038a071c082806f2696206499d8591183920660ca85bd020a44e4248931710321f6c6028af10b964e8c74283e12ae52bc698b881d0f3a2d0c1f0953115e1301608281950b7a1614602533b983a172c2a496890fad3076b1c8c1c980b124498b8c051032172c99d534ba6962d9a602c491184e4c5c40d884b241658e46025555832a527ca9ec6eb22c614ec29691432db508960ca82250b7953c60ca93410b7e5b4cb6754d9a27a51825a1cb432c722d023cbc52d0f2d527e0ca85bf2682128cb6985f6a687172c2e18c12a527172c2e18b3aa50b10f4b4e5225875a5942591c3b713f926ce59183b1136545deb89965496130f8c58449e393c60ec45c751658a06290c25e50ff80924a12871c685274942261d68b7a98f30f8ca1c4c77892610e4a7b91770fba05fc40d960d07a92d1e4ef83b7168d2af61f08abc97e359541ea802717e13046973846497e300ac29e9404979f1bbcaf74aebaa7a18d2540c1050b0a152234bc57d0afe14142fa41b3825a071200fc01f0d2e06cc5758b44803f1a5c00f8aeb16bd007e378801f032a1a5c0d98a8115d62f3cb0385d715925c525edc0af0bed2a062e586f1003e0654b70869703662bac5e796070bae21648b2868b0e261a4436192930b2219149f8843f2e063edcb55829507d65aeca048a80979f2bac00f81952dc206ccb3e96d32ad64e2437586e506ee0de42df8501096e17dc20f96f1025a167438a869129e12bae00f819515d52f3629a910096fb02fc28d4b2f8496450a595caaf077227c2590c3e30b26301a589c50109712a8e1258642928314d4376492782fe508a473c17f07d6548a3f7c43109ad16b60bf85ac8c735a7ca1c401f803e1a2c3488697036618e43898b5f168a2d9c1a986c327e216448248acb068a2a0a31cc01f06d61fbc386838b071a18e4122863d22c606fc37695e909b91fbe0d987ef18361fbc62387ef18ae007c3f7868b2b0e2fc43f781b315d605fcb0b836b231e007c34586c31626124c21995b10976111484447ef803e14540d9868b0fde1b0c613958517ae144463b90e312811fbe0d98aeb02fe585c1b5801f0d161bc43f7892715451fbe0d9801f0d16585c575817f11ce1fbc1f18ae88fdf06cc00f868b06d6585c575817f11ce06340c896af086614449a294a92b621fba473cc1128461fcc42688e695d70dac2d6d1632285007e34b85ad284a007c21f8aeb16be16b4a12801f087e2bac34b81b3168a16b4a12801f087e2bac218869716b2172c29285910a8e1f5c3f585db284621640bf916495d75b241b5932107aa07a40c887efa2860914a4f91008b5b16b434b81b32c2e1fbc5988bcf15d6))) (q (ReplayFast.packedGroup 6 0x896112852d29e1089624b837d032a04e4a7882250dce1bac29d96af07a20f54b2a916307d60b248b683392ac21634b2f96c5094654ec2eb85090a0a5934ac382e68b1b0654a7886eb07aa45b416483d107d65abc24b837d0f2e14e437386e302720f8405f81fd2cae2d0c0e385bd00de124498b881d0f3a54c4b1c8b10892f04e424b918f16bd125e0ca953d29e10d7e1af86ff10410d8e2cc935c86931c0cafa857f0b324622180d39d0e410b9e5a691b70e4504e600f881905ce04e4180834918960d8c5fb8c5b0b5a5af21b1c349189659b48c7918d06c6125c37886d1183e275c24981f9289e1fb428887fd224d125eb5e877d13f50d8e4e58bd10b2e176c0fc86f128710d26b3683e116120f8c5638aed162e4634abc8af68603206400f82e7027259b4180834906c6572c24b858d0b5b1bcc5b1458d90065af44238c39272a2e3c905449797ba2ccc37c86f323e60fac1f8952d16f50d8e00f881905ce04e4b3683010bde0d241b595cb092e0d8c378858d216a307a2c6c6d1092658bca278c730fe612ec215842d109a1bb48be93950e022ea21b1c01f10320b9c09c966d06020d248c795cb092e16bc1b14497a31e0dac5ee89cb03f21634a1c86f1216a2f421b2c5d903f21e921a4cc292b961be41a48b530de647cc1f583f12a5a2e621a4c36b231e27b40fc858d28721bc485a8c0c860304e400f83e106020c161f18ac68603007c40c813916120b9c8c783e315da2c5c3f289a482730b9c40c86ef02720c041828365092e5af42e186ef1006211c2ed9395106a1fac3818bb106e25a2c1a4449797fa2bbc2e186ef0e062cdcb0983b70d06273c21dc59d0e290c162e186ef060a176c1b296bd1006211c9ca8c3f0b861bbc401884724160faca968bb086cb0f84b5f43058b86176c3778abd1006211c9ca8bdf060a2dfa180c819165604e437782e710322fa42e6830115e22bfc56186f907c247cc1f583f12a5a2b4a180cbe90b9a1bbc1f18af31006211c421843b092e54b41f5920b168d04e637782e7231e0d9409c918d0bb616b418088e70daa5af2473c5c3230a276a180c5db0b860dac377877d07c60c048c28afa86030c0457e477d8b861df22d6c5c30b5a267c4e283e30a4a164421b93768b5b170c37781f90b2e50e430383e30ffa2b943ec85252c5104e68c786ef0b5a04e41b186d587c6269a1b1c5db0b86200cb5e884713ce4e549058b0b137d04e62ed85c303f216bc1f187e5160614a41b1858d0272181c36a8ad68fcb07e42ed8493160a1e962e1858d280243522d7c1f90bb6170ca1c858d2d7a30fa2d6c5db0b86463c2d689c7133e1be429483e30b5e239c8f945ad8bb6170c0fc85ad15ce14a41b1858d0272181c56786d595921fea2d6c1f907c650e42c68bde86cb2064627836510321bbc4a74365a31e0dac37782e710320d942e6838b22c605fc4a28b0c892f26ec5c58ad303f2163463c443b87e21bec9ca91f3109a0f8ca548801232626821b2cbd915d227242ee83e303f21634a1c90b52c2d0d8e37c85db0fca1fa43f6884d243e239c39043498bb6170c1e783d507d605fc8f986d521d50c16585920a8603164c63b42e79032007c173830118962c642ed85c307c60c145b186f32c36200c3f98847272a2eb41db89fd23063a2c4938c20860b463c8c689fd184207e43788c4c86030b9c25f88190dde2cac2e185ad1642460c1808b67163e309c1f38835075a1fac5d8830528450c068c1859d0bb6170c377870315a20c0456583e1100620d442387eb272a508c56c830582fe3a2a180c6110bb6170c37781a707c6586c40187191056592c60e87f3108e1e744068065092e1a64a11939502fe3a2c59288fb04661e949ec8301060a0d941b1843b069248e403c4ad18dde2d145688afc964316b440c82e71656176c2e186ef16422d9c58f8a0307ce07e47cd4b2190320b9c59585ad2d4e176c42c85c30dde2c8487e89a7159607e42c983e1287143f629f86110bb6170c37783e32c36200cb258c1d0fe6211c34c9423272a05fc8bb835d06e21e945924b218bb6170c3778b21134e2b2c0fc83e11f37165ca1c4b218bb6170c377870307c6200c4158847101a5884465852b0b325a1c9ae811d086210f49ec938504662d92465cb45076e27722d6c81905ce2cac2ed85c306d6463c8c685ad134e232c57e45ad85ce46348c788191656176c2e186ef0b5a280c5908c26989b164ca1c45ad85ce46348c7836b10322cac2ed85c30dde1c0c1f1961b10061fcc4239621189a16b4a114c4d87c6277461281f9077250e455285852bad2cae37787030abe2c34627894f16b20edc4f8969b0b3a4d0c568494f961a0f8c4a9894f0e060dac8c7918d26862cac41a881507160e349d89297189a4b9ca398535246e187c2174e8b8e065bb2465c1f90b2652ec3fe87d90fda232ca11810502fe5aca60ec5db0b86200c41a88470fd6205439194230d3a0facb0a4bab8e0614acb4394a5250a286a568d5932c250b9e173817f1032007c56895cb189630ec37c921f0fe621349ca872116162eb25c7c3eb2a5a2eaa568c2e702fe20643778ad1231e210c57985c3171e1fcc41d8b9d87c25ad25c7c5c3243e508c8758c090a4226ca579c843231e1bbc5868b59189e30bc1f182330c221be41d68b9f2a5a0fac8f9920b2686211cb1e88090862) (q (ReplayFast.packedGroup 6 0x2aea95ec4932c714aae22184de906f1c1c41b529780d200b2942c06900d60f528c4d18920a13fcead582ec90ab215402788929f2b36fc7f98dd905fe3e5291cc06d25793e660f683d09bbf377c7fd8def05fa3e8a6efcf9905f20bfc6ef4f999b8a0bec7cc4acd87e20fbc566523387de0f02912cb4722ed485e93592af0b7947de05380b306a1471630c843f0c7d46de05480b906a1464e08d819303914626849871b212d461637196f8958f064c56351778a66519a4f1c9e32d8145c619783350d592df60558b7c807700ec95550fd84320bca10dc21b049d38be7178161029632ca877c1e903494366013824ea1ab030417650b581e604f2814c33905e93f0634c82d69f3710ac25a4e8f824e156c375838c90b3185c42c4bcd989e2e2c5e6482181562082745c07726aa347619e827699ff5b3c2df4c9f8a0a117a63cc18b020531de2b38cb898e7129c26b4c4f86d2519a626c3bd132130e60aa91f6985f345c818846d2069307629b810297ff14ec0c98bff181b5bec2df4bff8b7216ec25b819322812ff62f6818f0b752fc63848b470dd92f765a986ec97b32d4c9c94bab883a2d4a542c3f115092e668138fab05f2400a5cbc0ad015610025c7d0af25fa43125c5c70b106d2deea0a864096db046c0164b5386da0dbc0164b1788822c5a5a3c373168d2d3605f845e90b321643564b4786ea00b228bc4fb0a2d2d0e5a18fc1054a33fa5a1c28d0526346a599c33f04ed0d1e195834696570104a6a4b17824e2c5a590c1f9163f173458f4acf959e48ca58fc5110c1527865ff89e087870fbc1ec8721242e0f0a58bd451071e0db40164b118e1614dc1ba86ec961b16442c58b38961714a42f1919c9613437c016811d0ab12c0eaa1857b0a6a117a57fc08309b52bee090839095eb1bac1d243c58de60f12579c3ef07e22db2578c40908163d324f5c3ef21b1278660085e31815277e4ef89eb0bc62782577c5912d2d2bb6576840908223d7a576d02908163d3a574cc1b0b1230da573c18f0b7d2b5e68e82a705460a446784ad581f603f43764ad3815e02fc1044ad183fe56ba567c1e703892b260e3816d039127460f381eb038d216630b89d10c82090c124863f0d62107c281806d1592216456786170e021b04a4e86ed005a03eca4880ff039216ec0f38e8e959f185c35889d10c7e190412482431592107c42c850300da1b2c05c80bd005a064c2dd85f70e061bb407d843b24652b2620f850300da12d4a41944d066a0d6405480e9005a4ebc07c81c693a3185c358850313a218f4a6d86170d62140c36582430c2e1ac4281806d017202f419a833f06822b24259802d0e26064c29d870d0b76540c2bf85f69593513430b86b102fa12d4014842b07462b222a1c5110a852b26121824d06f61c343764ac78a7616ea4e8c3150c820c4403e83352ab6445242cc50300da1b8c29d802d01725274365417d8c2e0b94356817d032a54dc1e9834103da4b222a1c4330b22422a112c3f1044905f630b82e50d5a1ac42818acf096a10ac20f863f158e191412682490b021ad456486e529b61c4c36591152532155c28a80ad017a0c4c1e9961700b217d40bf81bd037e15e40be854310b2274464f8c0513592746a8e89e10b2227422a1c17d0a86327c60289ae8a8754744f5854313a52b3e30b82e50d6201b43568083289a12a418a83350492090c1ac80a901d200b40c881c695930f541e7818d23f92b1e172837127824a641e74abda68254ec29c84b695030f9cad249e7886e53624f1c7070cf1275e7678cab08e63b2a4e4c2652925271e0ca85be937f02b4055840293771074230499f8a4a148c617494f8666100a4a2c7090cf1249e94a838a91f714d4a39842e91cf0d147d148598df2178c29493d10e39208605785f8903b0fc4173481996265a523f2c5c721dd1e9638386ed0f47187ca83479d8c42099c33e4797887a156a3bec1050862157237fc4392bfa504a36ac535278108962e585db284648448c841b3ab8e2d3209cd30109bd007e09c801f18a206cc09c8c56836704e458a86ff027216b411281b316be1b5460d91830da11b5611986d5188d1ca62cc87148dab171436a46ff844a06cc09c86ff231a463c1b587030dde311c4fc8c1b0b8a149441a8827102a1f6c9d88c550e520ee455947298d1e0e3454087148dff0f8c58a46d58dde57fa2a2c6110dde148c39488070f464f642a2838685cf1be429485e327a21c82112c139044a06cc17384972a5a0fac6238b5f162a08cc61b86f90bc61c84423880927b210c4b1e86d1876e27e22d6c3e12cb10b9e11281b30c221bbc09c82e70b5a0dc424b42e782722b145838af516020f842f182e70b8a1be44f145ad827206cc11284970e0a2fc40bf86d10b5a311a368c6ef2c361fcc6238c1b0a4a16ac2f18c36844b0dac85a81390da2089458a46d186d6463c00f870507160ea492f82ad0b5f168438a4225827206cc8c782248b1b0fc45cb42258b1a08942d6c5c5183516361f186ef106a439c5d38c47186e178c9ca4497974e0d7e1d68b5e86932a5c2e38aac85cf2b145838ad516020f842e2852506be209a112cb97076227aa0d9c22527b6175c42c8533032a1c0c50d837906e20dac2f585ed24da507cb2f80ad05ce06cc5d5834885cf14cc0ca87031436507c2ce97052bea15fa0d9c2090365) (ReplayFast.packedGroup 6 0x4b0c93696ab2b1e19ec2de86e704ea160c68882a90626245466f8d06922b329c036806915e650f46a58cc71aba0ef448a4ca780da01ac0348cbd1a16329c68780f7072e4522688c0b3014e019c03582c7062a0d5a682c701016a02cc05880a700da019c035802300d21a0cb1896d125824b0c9368359062609446828d071a1e1c6c68856d184da19f437483a4a6df01ac034936ea49f20e4927947a9a7b03dc8a48d0e9a0b019c035830f19bf22fc4b782cf123132266448cdf05fe3412660c5330b8125360348cc100d634240368d3d016a02cc05892c324da16f46a386af2da21a644a6572d805600a41bd572b848e2beaab7c315062e55bc92456bf805214e4528c5bf2d7e16e251fc5cf0b96294251dca3f0b92171451d4a3f947e174c5dc5729805a066cb555727887a129c26e57258c2e00a41728379265249cc1ea8503033612d2b91c06b00da49cab90c2e529f65c7e18a971d81be021ab8dc61b04864d5ab8cc24706215c26b849142ae2f1a0489c86aaae2b49fc0b9571386821ab2b33c50325312d6e2da912c961f29fc5ad822f15892ac69548448845b599c587822d15611de68e9810f0ef24a9a8ddd1bb0c5d5c46107831d04b95c3e3078eeeae1b037c0e5570b8c3a1ab2b84c2e505d60942b82c34f062d5bf634096fd073e1bb2b81c33d235a09d4110838aae0315c489c56fd867a51f22d8c42b0b6212f2b7ccad500595bde29685592a1716fca8585b8ade70b841ea56ed84921902b75c47f206555862218556aa77558401653e98a124fa27dec4ab2a753e660f58f989b9714cc7cd40099fb63f8c7de80091b955ba6193832306363f12b72c52b2dc31c2c2bf411381e60744089517391c6148c8b949ab8de21bcc4d555a581f203f42dd52b380d60cecad2509f8652098257ac6e315e93f9619d82f49f8713e42314fa79f4e0a8c14e82911f153e9e7d38283052a3f0a7d3cfa705123e4a7ecc4350c5d3bd637885d31005393e7278fd90c963f92727c64f0c9a427a6cdcd9b035e06a46d84d9b9b3606c477a4e399c7235ca718ce311ad1390636492b30d9538f66bc8e3d0356393a71bce370356392271cce4b035638e2718ce310356390211cc03905fe08e4a6e56dd8186008c13a4dd38516374ab61c0332d85059e0a8816502ce32cab6dc28b2b615b660138128adaf009422356d3a80a0bb2b68cd430b4e34f2b65c5a3033d5b262118446ad870a5c02856c1892216e2b5fc1eb03393fbe0ae81f11c4a3fbab5ec02d08820952b5cc06300c2365ab5bc63b04a929ae0d88a6aad6b00a422351c19ade35846b18d69238235aab59c02b00520dec91b56158732585252fc63f04a5261652f81f913094a9e06b92a6ad435a8cb5056af8c2a1a2c32056ad843e0cdc13a56a581c60822b4dc0ab23955a5e27f842508c95a561578058802b003c00a914ead171774b44c1f903ea25f2b25c6152c9559f693b82bcace704941c853738bb24dcab36c5cf2871598e3748640acbf09ac061565b96a600b408b838cacb3187c22c867ca62f0da498b8e8aacaf049c8cd56518dce16ec2df842d2df5593637586e50af9212e86f85569027204c425564b8d1a19028ebc24b25a91ee625985b88f1b435c15f42e985d20b7400f42d983c601a407591d680f7078c0ce40098d320c8427784c300120bec003800509360b5c3c987ce8013130c17d869906420364277800900f61cec3c687b905b2060424e5637837e067a449c06b00ce0c3c4495633849e462c8b7562f842e09d292bc0e7008a07b492b562d884a456c9e3861d08c94c2617882ed044e1aaa94dc1df253520ce01b93091065145e07385169e9f1a9c7284e939e9e3d242b38e92ac53185c35647c58fb21f12b13c61d2651587e1b883a8a43f060490f5615872e3f22b09c46d211d583602480471d923a943288ebeac0f174c2a756058dd21b841d455ffa6520b94b234b338ce62ccaaf7d19b04a548be1cc922ea16b051c85a55d781061372ae3d6272c6528561f08a14a6c31a9c9b054dd819653729eec02b27b952262159488826700fc09955bb8dde50e2a56c041295946f601f91bca98f033ca6351e58ca24fec8f28260a16b074485a55b18f0e1cdc028800504b932e60308cb8a73718149cd8720ab5f1bbc40155ada2ce04aa292c1f30a4956ae123838aab4b03ac90351a1845618d23b6c247228514962e48525021615243b691a0a7d30cd49f4558183ea173c30350fb904e1f6c2a49377070210c4b1690faaae7176c8c8556d817a02fc3644b7b84962deaab5c06700da1372ab1c57f193e15f29a2c5cb268955865a38b8aaabb09a4ade555baa861bac9aa55558dc61b94081553d8e1209b4b3b553781b60222a98d6ad2cb554b689281ca95e32bc481384111eb9548632386410c321112a8ec5c52c3d541e37486e1074d53c61328228a9ab19c437649b787de26daa54c1ed0801529696e8172a93f1c2433e549d81ce0b12a48c52d0a620692a33d33703ca07a40e3544f84ee0e8aa1dd41b02465a9aa0fc61b04861902a0ac0ad2ad9504e0f181a4a807071c07c812ca803064c08a81c8a7b700b40c896aaa7a314d421753b186e201da4a0c70b12814e8e2ee91dea73b06ec9c6d523270b07949c44b9b973656029a5c24f262f085c03b52978396071c08d9296a5930da49e04abb87b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2433c919b2db92156010812b0162029c10380b300ce01ac011885710f60d640398313049d01ce05391cb00ce01ac187887510aa01cc655487b8162029c103806b1c46390c42881f9111121d60358067061e01a464d8c9d11be21d463e4133816602c4200806700d204ca0a4c293029121ce05980b107f6019c03488730267245471a407385fa0bec72a4009801202d405980b100da01ac03486cb24da1abc2de8c98801321ec9b781330012012c05a80b100da01a43418b7b0e0201cc13692c124da3444af385bd048e1b9c2c1896f123202cc0588403122a243c16788bd116e22ec45986ef07b2170caec490f80d611e47ff48f98dca1ba433b48eb84da0b1243dc87b0011235e96186ae90f723ac341804b10f61c044888ca090f702cc05888eb0806243c43d802300d209f446b88f9122b0fbc48a48f99e22193c77f48d791f2235a475c87b016a02c40368069129a259493685bd00d2254c48c895d0bb60fbc78c487b91b61a0c43d804b016a029c01288eb10fa167c28e9425088a22fa475c0b301621a0c4878401016a01b4035802312221c043819441194e09f436685f911f232bc7278be7075a41dc2d388ea91f30eb447c49118162029c033802100d21c542cf8ac9040e320a487c0b3016201ac034896508060f4a43dd6a710f522fe341847929c921ee05880a7040221ea43ec7050e2921ee010812900ce01a443d847911e921ee43b83b710a104ce09980088f9b02cc053806700d61e861ac83128b5736b40d78ef08a3702cc058928508010526010812b0162029c100806700d232f405980b107f621f443d885107da3a940a48e5a82670a9c45340738e021f32038c5290b55002665d8073190a01c448880b501665c8c3639425004602cc13b80b5014e146c4b58009198e340a039cc85197604cc03880b5016201b4034926d12ca25acb91890f00da509445f80b5014e146c05980b1080201cc363827f00ce01ac6658c9719be192c1968d0920223fdc6ed900f055603343d08f9699bf01ac80a84712039332eb918cde80e701a403680b501661b1c13f80a700ce017403594250a3625ac7278caf2dd200240398ccb0086193c2758f051baa3fc406582fb03b61e7a665c06700ba01a47f18f251c2242c402080cb05f6076c276879e801301ac657806d1c9e019c034864d0c9600247804caf995e19343258fb8992f01ac68382ab192d32be80a864f1f7532166578c8500e1331e3278d46990b02cc053806700d632141ab4cbd9b2a38c40d481af1b5132ee09980710d065314b9180b501661b22644c0b3014e0d5a099c0a7016632241ab8132991332240998caf8166029c1ac4c8980e2019c0358c8584920c5247acd9d1c7104ce47a813291bf019c0358c8911be321417c8c8a91bf0bec17e8ce0826701c446f81332e4602d40598c7f8d92565a46fd6a918fe237a64bc06700d63e5263fd723016a02cc033806b06261b24acb83ef00d6337c4b58c7f12dd237e34196a911be24445bd9418921f019c035943280e73f14327903a80e301c464b807291eb02cc058840291171b94a9341c380ce01a40e188f5111636044874cab80ce01ac6b58d6705f235b2039c0a700e60162653c06d00d21b8c2df407380da01a465386e3195616fc0394cab994e01b437180690b8251043808c99a84a1b0c64c4ca7816a02cc058806d00d601a496186af24da50942de8c9900d202cc05886830806006401296ab016a01b493685bd2b2601ac96186af014e019c3e695e7055e1b9c2c191cb224a05bc564888f016602c4201806700d238d4579943d15d9328646d83ad076e217264bc07112221c1405a80b3016201b403580690d064b0c93686af0b7a325ca128c9992d6248c036895d12de42f44a94c9784da1f3263fc6b72011253605980b112ca1002488c0a700b101c6038896b122201c44a6864b0d0a02d405980b1121e10041f786cb1a592446488896586e24a12488c0710267253405980b11222193c63f8c9712ca04cc20196a8826702cc05884050265325e036806b0d5d31fe05980b50d952446059802304fa02d4058806b00d233bc65d89110d9a0b44374950519e60f5c5f3c3bd122b0fc446f49118166008c13e806d19f201ac48a8d030c961abc4b242d180da01ac35841338166008c13e80b500d61a54366813305a2245432788f907ea244248accef0d32340a168cd070d3234b2099c0b3004609f40368d23195e33e4727839d11f101c605980b100d601a409980710dca1c24a8240718f7e01cc16881330c92253405980b100da01ac03486830f7619dc37386e90c3a160ca82839312de01c46a58567127d01c6033805d00d2245434c8c971aba01c4665491580d601a469e8cbc8f9b02d405988668f7f01b403485bd016a02c4036806924d91eee05a80b300da01ac96142d1929a0094168807310c611ac2248caa85a706ac0fd42d18c9225340368067004a01a46508c7f196a32bc2d384f103b6106c16884990f961f343de876308a651fc2b0846b193232cc655855508910b460368caf00ce31fc01284bf098a111c6554133929a341448a4073816a2f9a038c1d701ee106c27585670b4e452441c924b0f761efc3af87c9228e51ec0c38499027a0b44169807100e604ca48ac701016a009432480b301620064036806700d6008c03486832582) (q (ReplayFast.packedGroup 6 0x18c05780ad202235cc7f8827704fa09fc1c9805121c21cc419287511ade05041cf83a10abe3042808c0e518fa03b4807c4731aed3fc601580af08bd3f8e27184e509ce35d46b98d7b192e5a5a7efc1d1064637927e2c50309ee35fc6bb864b1afa0acc6a54fbb867a009c07f8fbb0dda2e2c383827c9f7700a4013833d0cd609f496b92b72aed3ee63a88fb9072635840aa81409f7343b486b8f939ae6198479bc4791af93c46a3c8d608aef07b435385bf0bf110661e585b3009207b428293c9018a10646b680e518fa15dc3a1cde51ad115de87b834f2d5a5044384839f0cda1bb220cc3cb0b6614140f693c9083235d489c85b52b3e15dc0d286a922f5106678883cb0b6614140f693c9018a0ce401f806509c61d343e887431af24a842b88d7127ae117420c849b00563c9634a82f48e8700fc1e5806b02a61d0c0d393ef2a924824014861d17e13c4601f937f193e4edc6ba80291af24fbc0a981a70e853c162af832b1e023bfc3268d7d24f254a46b34f018f0e451c1cc81409dff0cac1cc82609de309fc8854ea58cce4ee422f4e9b8c921b2a74bc04501ca030a691c3931a463582740c063064a47a273bc48d1af9396e27284e309ce13a46b98d751af635fc036969727d2331c6b64e55a56a393e23f8d709c870c741918d6d249a35aa71ec4fd0bed38e62058d649c6348dc0164e2d808e5b0c0288d67042e00d401692371ae1389628486c89c470f2c5cb4df19b0235942388ca29bab085c6b3805914e700ac11182211baa087c11580af01c6039c0728d6d061e087c6b582f91af235dc6b286030056117c3338d7d053229ca6eac573277211726e9cca11ac9371e899960e9b5b085c15582769a0313c46808d7a9b4736046bb4d9d9b2a358496d8d6d1b3a05146d18d69056636a607180589b470c842798d070ca20e6413087870f16451c3e194cd027d36768838ca7994e35da6cacd610aca35726c0c47308de31f46aed1251af1329e6538d4b88e631f21a5c2f905020d2a6a3c3371a7b02ac1ac4d2382a24732687c4111ada343c6b18061228a34461cc8d609a1f0ccc6858d6b079656f2685c06329a13426683832b0ca213cc35a8259089e49e46be867b12d211d46bc91251aca358406a81d107324512683c28d05020a2c6be8d6718fa332c93c8d76999711c46be847318fa446c0718c9c83ab03540ea8cca9a0b0a0417c88289a0707b427d804501ce4f241a0913300da4b0a680c4eb09ca35d46bb806d24ad33be0f680450c9a01042828cef1996031406c80d5279235dc6b28d6b068e35d466a81c9262533be326828d063a1ecc6b181d71ac11ece6778d6b23da1e2c3d986bd0d2a1a646ba8cf98b6a456a677c50503da01149e480e31aca337e0e88d6099971934146831d1996018c030800d1ad6358c8aa825d07960ce417b878b05e21ecc34a86bc99970c74020914f0e961e7c10682130fee0bdc6b586bd276645bc34a83c72ca9331e0f385050092197c6be800919764c2c0618d7701c6122c63e4cbda45e358265dc341195f10246b74cab8556497a653c46f1af2449464e4ca39afa4b6c650c4111ad932762088d6499371c6c6b74c99890235c220bc651082e13cc229465d8e3635ea32bc65d0cad2f8e03e81ca97a32f4469a847321152f46233846d1a9d2ed630185fd1e6d2926095919a8a4b272c5248be317a214945da4b7187e20fbc5b84b7387e20fbc5b945738ae615bc3764c978aea15dc8d24c87990e09ea64ace9b0bfa3a7a645cc8b19ae055474e4c8b82d2328a643c6c5058d32165a39354990719cc9f24c8182ca055474b4be7a7ae39da262cbe71d0213146bb4be7898e13046ba4b43829e0502506c507166619cc015846492e307442b2814092df03cc8de494d89ea438248ac3e52aa50a7614e8f93054e337214ec29b053a3402488c3d503d20f3a45ec8bd1222322c1468c8692230a4c1528dc6917b37c46e98c94917722f445d490f87de0fc45b748df8b96173c50648bd83f207cc50848bb932e07d44b848b78bea1efc06148b381fe0672457d39729ed22ae7128fef1fbd223e23984671a712226835840b1ef9221623e90a090f716742f748758d4e136a439d3790899215601584488f77354423c90a287bb049ca0d407380e6231c1ee88aa8e530484a0d45c18a4643ea1a8c06700d650a2099cda31c7901ce1ed83e7115d0066431801900ce0094010802302564a5c0964009801200940108023288a002405a80250d061c0422e807308765a9a039c0b5004a002422e87010d0610ec05a80250012117438086830e5201cc099826d129a0e8a099c0b1004204ac0538207016a14741a8936f0266223a1a8c0210256029c8e5806700d2215c1a8848b1aee38ec7268e2d248d0d4603380691936327463e81c38356223a039c0210256029c05882070166008c42a936f0b8209d41fd807306a2511c439868903851706380814986d225341d34073816a0094004845d0e0202cc058806d004601a4341827500e61eec33c926d225d01ce059885526de02c4011827500e6008409580a72396081c05a802500121174036806700d215bc2b885c110e605245a18c811112176c442407390aa008409580a70162081c00480b300ce01ac341887b0f42029c01280b30042008c1a8807304a2593cb918701016a02cc0588019014e) (ReplayFast.packedGroup 6 0x5546b0524d82ca35924a6c4f309ea13bc6b98d7b2e0235d232ec27f0cba07946b2894d029e32666508c7c8cbb35bc64c865c9bab49e46b24dc78e621d4497d465d98fa05546b78dc71aca079c32e4dc79ade0a646be82b124f125360f48d6300c2328463e8dd51b8e253495b4dc783da35ec27a81e91ac601849e281cd017e02f463e80cf1baa31dc6e38d729bab0c849268dd48b630e4c05580bd04ea5ab413d82171ad6359c0318327259a25342d88c7ca59b0e5c6b7529784fe31f45a18ea4a4af02ac33092cd28220c525a1c2991afa31f405e8217252e521c6b9846d1ae218f4af7429998fa0a9c6b78397053235fc63e80cf039a495c6b38033246201446b1873103d61d446bd8b430abe159c6418d72a4af0a646bf8c7d24ae4e5e23c8d7287570eac6b152eb881a35ba14ccc7d019e0a646b181eb0cba35ba92bcd6f0ce6503493c42999ade493414c8d7309e6495a95bc2171acd0a660f8817f03de018492680bf0d6a31f495b802b0446085c10f8c971ace119414f867521c2469427782991ae94ade6b7924d18fa495c27484ef1aee35d495b8d6700660a7c1cb9230a56f109405f80b7001231f494b84851ae2443c91c8b470cda4ac65c5845ca52f35bc8d59279881a35b292bc0f700c207341cb91bca49b02fc05580b718fa0244193832d064235ac6b78d6d28b607a40f68d651ac24f146bd814f1c7a359c019829f00a21cc43a8882f29d2157c6b992b5090a35c271ed1ab07f24f8a6e3c06119721d1c2af8035256a35c24a6c1e503da35944a68d7a8b63099c02c42998d5a16c200ec21f1ad6085c6b38023003a38f433982991b8e35ca71ec21f1ad6085c6b3855f0056008c00e916f1ae6159c6bd8509226607b47ef95451c7a03ba8b7c50708c9454e1938d7f063635b414c8fdea29f002418c88311ae63654788c47918f93c0618d83271ada35fc07684fd24853bfe2058d6e9d4b0a6c6b34e9b8be6393a6eacd7d056235b26cec2b31d4935761598d0f88e235f264ec20b1939328e1058d651a1e193c6514d0f841e082c6b280d702a20744022825f0f0e451c0a0813b1a1e10442b393c5065635b46bd80691afe0394899473f9b3a082c6b2815103a237546b4873f0f0e451c0a0813b0abe159c6ae93c48e7f083c39f951f04be35fc18c84fd1d3537561058d65221632861578ca09b3b0a0c14a8d691ada365607296949abb35ec0f592ae9977082c71c4ca7872e3582105ccbb1ae6329c1058d7c9977278c9268d6f194e35f400480e3197635ec0f3850524863c4265dc9e3249a35bc65d8cef8e3635fa65dc9e3197637545994cbb93c649346b78c99855e3c424f1cd5d194e35f464c8ca71afa36746538d7d13c611d46b949e393c613f43a48d611b2a05142c2827f1ad2329c6be8009229e443c8818d6b0c92157c65d91ed1e0235b40e68cef1061278e6ca827f1ad2329c6be8009008a35fc3269153224a35e43a481451ac20e6477f848708ea1e1c6bb8d73228e443c88184f9083a1c1c4f1855f0dce1ba409f80f12a11454e6538d7d1ae244942408d789b3b121c6bb4d95994e35f4a7f8d79090e442c6bb4cbb994e35f400480e3008a45bc65d80c2994f36746b98ca71b2936760718d9d1ad243ee15980589b3b454c6cacd6f21f636a2653cd9d1afe49346b48da9057635b46ca84fd194d49360718059056635f49268d73041736046bb820b08ea35e2926c04501c60794004833d018613e46bb84871ab9491e9588140a2a7454c6ca5175890a117c20e8d70a2df0794657514f8a0e038c022806b28b60cec6b780c30652079c0f18d611af60e749e2914f0eb21cb4a8f8d671e220ad41839174a29f4bac6ae50fb85763c462048d6c9b2b038c88d8d67041e096402281e528b635ac1918da904fe43ec12d8787228e453c6b98d9d1afe0d040618d9500d23c446b1514f808a038ca2d8d6b2236359c6d482bb1ada0c8c107827f04b2079487d825b0f0647bc9dd914f1afe1a646ba868f26fd454e8a98d6905664ee28a9c4ff09f21414270804501c607948a78d7f22a6455696d8d6ca2a70cac071911b1aea01946bd8d77051203646b3820f04b243ec6b0825b0e5a51da8a7c3412a06141c01280c2a1f734446b450bd881a3592858c1dd007e0e7447691e923f21e14008826291db002c00688ec8697036418c833d067235a46b58ccb1a0e359c8f69153069541de0318213292a09fc145805918f9404618c8331066635a46b78213073a3fc6131875728f13f8e6bf80ad09d213d46bb8d05a24635ea1a3c4ef068d33be324855f1ad2084c6bc8d611fe235bc1a0870703be35ec67786e70aea1a02677cd6103be35ec0eb8d63014219242af82131af23fc46b783331ada0d046bf8707018202e4059857f08b23f8c67c8d750d3234146b3913b005a03fc3318d7d19de123463e4ff1863202b40ee839d04c61e1c8a3814102ae05148e58c7c9fc70b24360970a8f3f122463e429980c619cc6b980430cc235f406280af015602b40538f9318fa039c0718e971aee35946b684e506360be414c8cdf0f3d3e4e3398f92850b0844191828504b93f7e0728c7d006603a46b280ed1aee031405681d1029e3f7c6b48ff109c613947f18d751ae609dc13e969704fe0e4c2af8051237e2d0a7f8c0c501ca31f40748d651fbe35a40a781d10066))) (q (ReplayFast.packedGroup 6 0x15cc2304ca183ba00fc3628001000600cc09d8d6723a650342398d730ce635fc64cc4e9065a47a262fc0410d8a0a3c1ca91b30f0a3a04626c1dd1ac12d0e2448d788eab141c00983351d2e00243aa8d7c96670cd490349e385760abc33d4575864e3f0228bc4fb01ce147220ccc9d22a901360268d7d0eaa0f5a026c04d083a35c420c847d1aed1066026841d084a137428b404d8a0a01140098c9f08ba15c46bc804d1ad2199c6be8009090e35dc073965f22150a1e00983190642278a026c50508ba35842ba855f193e19241058d65008a004c0268d77050e1b145998d7d0cb2197c3318d7f065632e485884191ac635bc13f8069079201645f891ae96670a1c0268d770a0a082c6b28013001205d420c8319063a278e74b8d6c8833327c324850508ba157c6b081d104be35bc3628d0b197235ac20c8d62850f01346bb820b1aca141422e8d6103a2157c64f8649014613a46bf95031afa05d41cc924684bf0e74a8a909e82eb0a1c1468d67223a35b2026c20b1aca141422e8d6103a2157c64f8649008a004c073804d1afe540c6818d7d1ade00241ce80c302820cec3ac8d6b00af1cb495d404d841635946b081d11de23c12009c04d18fa082c6b280131af607b477f4013809a31f405580571ac219746bb84e7009a31f41058d650d8a05d46b980131ad202fc12f81e91ade0ca41ce89e30c92118c9bf855f1aea01948ea425f802635a40268c7d16660c746b6911d1ace083c6b1865d1aee082c6b2860109ce05d46b981cd017e0e6495682830eb21d6c39687f904be1924231937f0abe35d42d385e89667358c03093c50cba35dc27386c5002635a40e683992379013632e8d770d8a05d46b980131ad202fc244847f091635e46b88d7d0be64ad495086490cbe157c6bd8d7f1ac2013493c832b216232e46b781e91ac52836a818d7c93c7004c6b4865d1aee1b144f181cd06520e746a3914493c719746bb86c502ea35cc0098d69017e019403080991aea358c21281e91ac235bc858855f08b91b1606980d7019d05d66b0865d1aee13940098d69039a1b146b280d702ea159c6bd81ed03d635bc6b193c506520e7403091bd028a053cb4d8c7c82eb19746bb86c51aca035c27281751ade07a46b189e302a232e24f1c0131ad20c746b681751ade19746bb84e508e631f40098d69223a359c1418399194505d632e8d7708e605d2362c65d1aee13940098d6913c6078c0f381e518fa358c6bd8d6f01a6159c41f4175997631f2026c4f11ae613d42768d7f1aea1094a81401da80a0bd2009c013003a35941059256803b013464c81650027013400987510d8a35b4157801d1ade05d471c465d817e02ac28e4175994e283206ac0d501a2033e6b2820b18f90076009875102ea01340e681e9019e35849e28d730cba04f46bf801d24411b1620884091aca07946b745b199de35ea067c1cd03d207b46b093c529ce35ea009c04d0e62004c0678c7c802701340098d7d05620ab46b68d6707570344b614013809a004c2d88d6d0552359c0198c4d08f20eac6b945b182ea013405e80d12d8611e46b38d730d8a0eae3398d7f0cba35820bac04d04da05d463e83ab055a35f42428d71091611e45a18d76875705d463e804d04da0e4c0098d67006616c46b682b11afa3134398875107562cca626c05101a6121423c8d771ae22d0e8878d72966735bc1c987511c7228360f18d61239a358a2d8c17518fa00cc1c9801301a201443988751195e0eae0f281e91aca0eac6b043d78416374a14cc4631ae505d602680cf841632846b2404d802635840ba8d7f009a16c406741578cce09da067cd610026073405e8c7d24f20f5c06782991af228340ab91470e6e01442468477006635f46b994871acd05d60ba8b329417055463e499182a235920bac0ab00b2358463e899118fa35840f8814f053235e40ba8c4c932305541ebcd6503ca35bc0f38d7b07ae2ccc67743d79aca07946b781e31ac6004c05f80bd016e02c462f8221043e35ac1eb83bd13222b445478a0b0b9e0f949a3429998fa004c067814f168635fc59982171ace00cc02887310ea238f46b78299081a4ada71ec1cd03d200749e2813c968731f40a780cf002607344a685b127d200040018033237a359c1908327168635b471e8d6aa7d3053c00985b1019e07349f480510016503a9f4d279007a004c0e680cf0b6248c440f8d63065a07a46b74a0d98fa157c00980bd1af24f4c2b185651af635cc0f581e727d228346b18d651afa35fc06794870b6248c40198d66a52f015463e401384fe02ac009814500aa495e93c8c7c802709fc055805900250a8e1518d6c9a8f09fc026c0ab00b1004e05e8c7d24ae35f400993fd1d49004e6b092571afa19846bf86671ae613cc63e8d47002635ec0f681e70099351e63e80bd04ea085c752404da52e3592009cd730ace35fc32481cd072605043ad87c308a601340078013237a0c841938d6d1a8e35aa92bc2a718f92cce05e82770cc22ccc92b8d72a7d307b40f38d610532359292bcd7d1e22082c6ca8dd2989b31f40e682171ace00cc9f48c4d1ade07940f481ed1aca35849e28d7b019e158c02891bf0279313663e821727d2087c6b5822107d6495c6b281e31ac60f5c626525787d6085c2068d6d24ae35f414c8d60a7d3359c14f8297256f35f492b8d6ca4f3) (q (ReplayFast.packedGroup 6 0x1e140a1928b25750a366b081dd07d60b2401f80f1005205fc3b081890b4644dc3b28d6904260d1c6ba915b0d2a47043c7828d141a34221a3c0f11ac207743b08189002e018c2d191370eca35a41ce91b11af6084c01f8029068e11942af91f928f2125490743478c920d1c6bf8cc7217944de28284ff1af6169c6ba476580c6005c6b081dd007e0b240bf9137014a451c9ff87f70052009c3b28d7f229e192433693c71aea1a6435e514f9ac2077400b80f1005211942af839723f11d9619f86730ec944de014802709c23424910867306ea30742324d0989c235fc27a84ef1af635d4b1693c70dd245823b0cd6103ba018c01f80170ec21d8c8e980a505aa35a4684833f1fc534262708d6101e200a400d8021004e004c06187650ce635fc2748d77279e427c6b2845d29da31f23b2c27d08ca0e4c2af947885ab1d943c987610f0a084c1ce82d5068a096a665c0d50ca2532c6b38ccb1a1235da87dc48d1af13fc61478c7c9f8b1fe46bb43ff89c203c401385070a12140c6b98d7b1aea169ca3d841b07fd3cde009828d052635b474b8c7c9e4b006c0108013018a1b1406184fd1aed3c4688e8c7c9e0336046b24d4ba79e03b46e94b8b9aba352a4f1c66d0cea1bb21ffc49f07763c92192c44f0416278c6e9409d81ce11c46bb409180264a6c0a18d7b0abe17da00bc0210632006c009809d07fe35fc0138017012209f435f80c30cc235f41928d7308e21cfe6bb80e71e2102461ff8d7f064a35cc04e801701e20084009839306ea024432486610cd61afc2bb8d7d171614ec6b085f91af645246ba86a71ad611c47808d7681230dd41c983ff1afe0c946b9809d0d2a005c0518091063200a400d8021004e09dc13f8fc51ada0c6c18f8d6b1ade1a9435383a10dda35d46b090df0202106c6b18f3718fa082c15982ab1aca359c9938d230ea61f2439f844909364f5c6bb4f3782aa48c40198d6727fa3cda7e2c0131f890ffe1928d73013a005c18c80270d6a0c846b683ff260a09dc7ddc2af05623cdc63e43ff865a35bc18c8013080602741938d6b0d520c846b6832d1ade1ad41928d73002e024418c802707260dd41d086ed1ac214ec0808d6307fe19dc7dd92db18f93eee2368d71220a403a1ffc277281a09fc1578d6718fa00cc0aa9230864b027400b83251aea1a8c6bf832d07fe35ba351c029004e488433986a306ea43ea1ffc0210632006c00983251aea13fc06189bf064a35d427f809d064e35ac354802906ea4ac2192c09d002e027c048831901e2009c24883ff07260dd41928d6f1fe235847dd8d7f064e0c846b58d6d27c6359c98282771b2a09fc63e8155006648fc09d4fbb805219cc8b785371f76040a192c375013a005c014832d064a35fc6b586730d4a43ee5c5916e9fe30eec1ff8393013e03c46b08ff118fa082c6b2815102761d4c3af90fb0a0e14146bf8d7b064e51ec6b583cb1ac543ee00b802900420a1c6bf867308bd427e00d802101ce496a7f8c3ff06ea00a401080131fe235dc78084f91ad60f2c081853708b93fc61ff801707420dd40148ff11afe19cc96b4ff1802e0c846518d6c87ff124404e80170632009c13e92212609027600b8319004e004c04e8d7f064235b41ff82751f8b0ac41578d7d18fa453c616c48b1aed1ae66bd947b1ae90ffe00b809d1afe0c9c6b5954b065a35bc1e58d630052008400d969d077603c400983931ac2040c29d86b91ae60ffc8ad8d7b1aea51ec3b091d3239a348c0aa80ce8d7300a4010801b002e02746bf83271ad6552cb4e832d1ade0f2c08185370a7635841908d6d06321ae46ba84bd226e02bc1ac8d7b04da3f142b38c3c8d7300a4010801b002e02746bf83271ad6552cb4e832d1ade0f2c08185370a76009c86f8d610726358c1908d6d063203c400984910d7235ec92c84db1aee119c8b38d708d73169c2b391490d7230b204ec09d09fa141c7e0cd771f2735cc3fcc4731f81027600b83190042009c009809d05ea35ac18d8d6d1d2e31f47c986c68bd34e5c6be409d80420c6400d801700525a7404e86cd0aef19aca6a409d80520eec00b831901e2004c29d81010a6e358425e8d631aea1b3432486731ae6493c2fc8d7a802f0c646b4832b1afe005c3648d69064635ac1948d6f013a0f2c014802100365a7400b832b1afe004c2f48d7b183a15dc29d85f88bd335a41918d6b065635fc3538d750d2a0ca46b7809d0796358c1dd831d1ada008400b801b27d635947218d770146027c07880290c02169ca3d87670fa21fe424f85e90836157cb328d72813b35a400983291ade0c8c99b8d6a802f35a41948d6f0632004c200832b1afe140c6ba85071ae6106c2848d7b0036390c6bb83231ad60c746b683291ade028c04e809901e200a401083bb2d3a0f2c6b185a728f61d843b387d1093e1a54a698d67041e005c0198fc19be231f2721c32b1afe004c27e8e429e033c041918d6884473f0411082230ae635e4015845f015e122487d8c7c9f8300ac2304f058656159c3288ff09de313a427984ef1aee35cc6ba806d106138f66b281d125f604ec6b78393137d32ee0ee8735007e1b147408d6b0e62002c3e38329063e35a46b68d9518fa32eca088e398562351e2458d7c9a07102c0748d64997719cc657c4731ae5328e23f8d71246e11cc24584891ae635f46bc948b0cce) (ReplayFast.packedGroup 6 0x75c030813d1ae6005c32884f3019e0a346b680d51996013c63e839d0d4635ba146c0cf018204f46b980911ad219446b081d701e2004c19783331ad635bc1099011077a0e74782855f107a35ec3c1875f29ea0622067c13d1ae602446b486511ac2033c1cc80a4819f35840488d690732013e09e8d7309e635840eb801700c200fc3a5872d012235a432880f1237a45141318d07041e35b46b3804f1e21029609e8d731ac203c400d80210026031436280c31aee13ec27b8d7b229235d2048c13d1ae63584078801b0042009c0098091014a031436280d51aee35b419892431666496413e827709ee35fc6bd8393056235d46be864b229102960bf8091019e35840528337067a0cc46b58d6f1ada0e5c15240a580c235840eb8017007e05fc04880cf014a451c09e8d7301e2009c009827d04ee0e4c1ba8b8b23f24a6c0818d770abe35ec29d84fb0be1033e09e8d7300360084013801309c213cc2788d7f1af60cfc13e80c306ea040c29d8537104102460bf813d1ae6006c01080270026024419e84ed0d7235b4146827507260dd4081853b0a6e033c27084f1018620846bd40cf9ac2075c030801701e246f43928151019d0a3635c8d6d02fe024419e84ed1ac2075c030813d1ae600fc00b86bd1afe0a3419284f3055a31f43e38d670e620554b6146bd8d7a35dc048833d027a35cc00d80210026198427e8d7d0e7e030a35ec13d171635ca35cc0270d7235dc35e9213055e38e463e46bd80c235840eb801702fe024419e84ed007e04f46b986b91aee1394052914701e2004c1c98d23237a4ba46b246b982fe024419e813d0036008400980ed16660a3415892d289db192409e8d731ac203c400d8021004e004c06286c501aa3c940618d771ada0a3427d84f70562484c6bd8d7507264522048c17f2aaa009c0488d7d09da035435c44ed812235f40bf9555004e13b435ccd6d0562484c1ba83a689db35bc0488d7d0cc235fc653813d1ae613cc1f781859ac201840eb80f1002e46f40a2803f0e8a1d7c20681851aca069c10242a59ac201840eb80f1002e46f40a2803f0e8a1d7c96581a7081a08146b240919ade05fc09e8d73003600840098683051a0cfc04884e109ca030c6bb93cf01da35949758d6c812304f40bf8683051a0cfc7928d6103ae01846b9803f002e03c40529147194e4a6c6bd850901210a36aaa88f90cee04fe3738102827b04fc09e8ca71add04f66b0803f027a13b41528d690eae358c0eb801700c21d943a587f70e8a1d7c3398d7f051a09ac33a866d0c9204fc1c980f10052006c0108027002610141dd969d2af6278c29d81890d7a44dc34a915b0bf21ae23b2c28d09da0a946b4826b0036008400980c50d8a030c3b0c4f91aed1d5e07f810113c50a3609f8d61051a0d1a351c333067235b46b580d50516342a146c13f0726009c90996ad04ea35b46b5833d01aa35bc1f6828c854b35841cc813e827b04fc6b082a5259a04f463e84e10036008400986a301860d047f146a381ce01346bb84e71af50a9609e8c7d041635940a88d60827b3584152815502790a9627084ed027e0e4c010802700261a8c05687571afa0a941498d6d248635a23abc6670d9b0a3c6b446a384fe004c13a8d6905260a2c6be8d6d0cbe3bc46bf413d8126028427084ed0c92358400b80f1005211742af813d228e56c46b486730cce35fc6be894d21f5198e6b793c91ad5179e6b0801b0042004c2f344ed805213b422f45e7a58e03b46b79243073a35a2276c13f0726358401380c104fa0d1e1cc8d68827f04fc2828d7b1ac213840ef84f91aee1b14078801709fe35d403291bd028a02bc8e58a0a827f358400b80290026117422f855f0c9213b46bb813f18fa082c84f80e71aca01648e581d104fe09ac0a292471ad104fe1a38d6d0052117429b855f08be3584078813f0ae235ec0ef8143228e055406a86491ac2005cb6d8d6913c619cc07f8d7f1ac613d465c413f868e35b406a802908be192422e8537229a005c6bc857d27a604fc8a396db1ad2199c73b434789da35dc00d802100260d1c076883116663f8a276c02908ba35842768d7b0ae235e43cf820b009a054c6b245b19af615c45a144ed8d8a00a422f864908ba14dc2af8d61002e03c40ef84e723f201844768d631ad203fc4f1413f9ac203c42af857127a604fa1a3cd6101e200a41a3833106660cbc6b48d6f1ad6117422f855f0c923e7424ac75725750d1e6b0801701e200a400d80210026030c4188e97018a03a46bb8c7d1aca053c0e891bd00c2358c07f81010916198c6be428d80c6358400b80f10042004c0ee828d1ada0d1c6b48331106235dc2d892431d2e03a463e8d65029e329c8de8ef109c635fc6ba86730d461b1a1a3c5b11ac20e74109828d1ada0774031803f002e03c4014801b0042004c1a3879123d20b6c34a86bb1afe0cd43aa80c30d9a31f4074865f1aca35f40a78f370f110a366b081dd00c600fc00b80f100520a346b184951aea179c6b4839d0b620d1c8f4840d09c613b46b28d771af64c4c0c991088bcf179c2d8c5050a0e16c22f3c28d1ac603fc08089e324e112561468d63020203fc01484ff092a35a44f1845e892b13fc1468d631ac20774031803f002e03c40148213073a0d1c3c891e905b6486434a834519f246cc6bd87870bce451c7ce4347a3a6)))) (q (q (ReplayFast.packedGroup 6 0x8400981431ada49946bb801504fe083c6b281d108e631f474b80e50a0201546ba814500ca4742107c057001e35ec00d804f1ac6050c6b692651aee033e09e8d811ae5005602b800f1af6006c0278d63028635b49328d77027a35cc0678d690ca202940eb8d61002e00540e88f00828704f46b980cf1ad219440078d7b00ae02940eb8d61002e006c0108d07002a07441468d6480af075c0678d69027a35cc6b08017041e015c16a8d7f0ca242c46b78333067235b46b58d07069647b46bb878b0f864fec20b8d75220a35c202bc0c103ae033c6b4800f1af604f46b98d6101e2023c36280d51aee35b42f38335065e050c6bf8d6b0eb2194402b42d583ae033c6b48d61002e03c41a0833b1ade35ac0ee839d24a1083e0eb80cf1ad2003c6bd804f1ac6358400b80f10b6a35d4032820f05aa35fc1a08d6f03ba48f216ac20f009e358c0078d7b0b6a35d42d181d7019e35a409e8d731ac2005c32890b1249635bc34c83391ad5083e06081d7001e35ec6b080f1011e1b1406a8d771ada179c19a832f028635fc6b587530f920b520ebc0cf1ad2003c6bd813d1ae6004c2af81d70d8a03540528d771ada03042f38335065e17c46bf8d6b0ca24aeca5b82d483af04f46b98d610abe003c6bd801b0042075c0e88d65041e0a369858da2841f0304aa241d79ac2033c6b483991ac2157c0078d7b002e03c40eb820f1afe061414689912379083e0eb80cf1ad2003c6bd804f1ac604f46b98d61007e005c078801b0ca20b648f491bd228a1e140a28d0704c635b410792651ace35dc239915f18f90b660078d7b009e358c00d8021002601946ba85010b6a208406141d7801e35ec0278d63002603040eb80651aea16d42fc41d783ae35b405680cf1ad2358401f801701e247a48de8785028a0b646bf833b1ad646cc13f828b252d0b6609e8d73002e1944683826083af033c6b4813d1ae6358401f8017066a0cbc6bf8d6b0ca2018c8da92ba819f003c6bd80cf066e35ac19f8d7f00c6005c1988d6d01aa358401f833d1ade07743a687d105aa0304078801303ae3594152855f0bf10b560278d63027a35cc2d185b5108235d20ebc0cf066e35ac0318017066235b406a8d61007e0cf46b781dd0e9a1f4419f8d7f0182003c6bd804f1ac604f46b982d50abe075c8968d750b46210216ac20b18fa033c1988d6d01aa358419e8d6f03ba0cdc6b58063015a003c6bd804f1ac604f46b9801701e247440a2911108e6064c8848d76819f033c16a8c7d009e358c080813d1ae600a400d8021004e357413a827717e2196c68742d5827a35cc23980ce851b1424aa241d78a022d6a067c00f1af602940278d63027a35cc6b0803f002e03c4014801b0042009c0098d77261613ec6b280c303a2039c63e814f019e157c2f885a30b6a35d4032841b0e8a1d1c3e480350066126439f8d711ace12fc97b8d7c819f003c6bd804f1ac604f46b98d61002e03c48e8806508da35d46b885b52209029600d80210026031436280c309f635da007c13d1ae6009c0678d6903ae0cf4007839304ea029406a8fbb1ad902960278d6303ae003c1c98027019e35a419e827d241235ac031864904ea35840ef813d1ae6159c01f801701e2006c8e8874d17161f0c6bb88391aea054416c8d64801f033c6b481d7067a35840ef813d1ae6159c0278d63020203fc00b80f1004e4a6c3ad87c3014a47e40318065001e35ac6ba845307961924aa5827d0d520e8437640a5827a35cc01380d51e4a02946b6828d1afd075e0678d69027a35cc00d8021004e004c6b78ca703ae031436280d51aee35b459983311afe0294146c64b0c9235f4158827683af35bc09e8d7301e23584653929b23a6033c6b481df0ace00fc00b91f91d0235ac19b818519dd033e68880cf1ada04f46b981d71afe19441468d6103be159c00b80f1014a23b48fc428d827a35cc6b080f1065e0ccc6b58d6f073a125494d41d7819e35b46b081df027a35cc2b3804f1ac6005c0788013066a3c940c291d123f2075c0a28393073a35946b780e907f606441004185809e358c014802700c601946b581851ae9075e0678d6d066a3c946b081df027a35cc2b3801701e20a92067cd6103be04f46b98567002e03c406a80cf18fa082c6b2828d1afe075c152c15123a1075e013806300ca35ac6ba81d70d4e3f92146c0d51ac2077c09e8d730ace005c3288d070029075e0278d6307964baa067c0d5019d061628186a705ea066c25e40cf9ac2005c048c1df1bc900563e0801508a5013e067804f1afe02446b48d6103ae005c0108013066a3c940c28e971bca31f20c2c04f1afe04f46b984fd1f89033e6b080911ad20e646b680cf012235a409e8d731ac2006c0108013030a35bc14684e109ca340406193cf18fa20b46b2428d9ada03540278d7f1ac2075c030813d1ae6005c078801323f2157c2b38d7b031314242fb4185819e03540278d7f012235a46b081d700c204f46b9803f002e006c0108027002606243a2883f054a06143af87c90abe159c6b583bb1af60ffc17a80c30d2a1a9c6ba841b093e168c4104189827a35cc6b0801b0042004c27084e5018635dc07393cf18fa537c6b240cf81aa013c6bf80911ad235840eb813d1ae6005c078801306820cec6b78d6b073a0ef416a82a5031213c42d192051af5013e0488d691ac2) (q (ReplayFast.packedGroup 6 0x1e2c3e180cf01aa01440038cdf08a635942af8d6103be35ec27d9544844719440abc13d1afd033e027808f1ad20104067408f811e0cf46b78409009d023e0238013011e35dc8ec8d750446055c6b94223811e35dc023801309f2030c01280091afa199c9704157811e35dc682808f1aee013c0208c7d08f235f409e8d7f054a0c84275806501aa010463e803d23d21ef416a832101aa010463e803d26221cc4009864927fa359cb618091828a47d4926408f808231f46a38f93009e010463e8667051a35ec273808f1afe088c190827d07260a949bf8d7500ca1c946b0408f8cce004c283809c809f010463e8d6d009e35f404882a31aee023c6b483310cce055a047c04118fa0a3c1518d771ada0244024808f008231f400982851ace0cdc6b591ed0f0647bc1a582d91aea01b40618335066635fc6b784e918bd0b661428d67066e35ac6b6808f23da1e0c8f7834b05b20a8c6bb80910092013c6be804118fa004c24884e318be35bc19980c31142196432f86b31afe1a64451434b84260b646b68091018213fc2838d751afe48b42ba4337854635dc6b6804f1afa010463e8325aa22393a142c2a31aee35b40488049011e010463e801305090b661518d771ada0244024808f009e35f40208c7d002609fc15b82b11ace35a4142c2d90e624724142948d1ad635fc283924885b3010463e86c524f2476a151cd6d221a0242143c4d10a3102467e080910a39097e19794a284175ab48d5831483ab01047f840919ae6023c027809101820d62048c0c1017602d46be804118fa004c13f82b70562359c6b480911afe52343c587c308e635dc92c84f705b1024602081d518f9023e0208c7d011e35a40488d730ca235fc0eac13d201d024632480911aee551c887937f09b902460208c7d011e35a436281d50a0a141c6bd8d7f065602446b041d5808231f43248e9a82eb1dfc39c409d8092030c012845e811f19240278d7d05620cc4a069411062a0d52027c04118fa004c004804f0c92023c6b4804704be02746b9864b1afe005c616409d8662010463e81570ec1023e0278009002619343278d7f1ae60cd487f404f809e010463e8049272d013e0208c7d054e02746bf80090d06010400981d5009e35a433d81752492030c6b5808f0666018c8f68d6f0f0a010463e8485091a35c46bc92a1129a4fd46bd404f808231f49cb804118fa0cc40048013009d07de8d2827683ab010463e8175272e01048ba8c7c82eb00240208c7d0026030423c804f1ae50276004804118fa004c00b83351aee030c2838cae808301046b984191afa02740ba404d866a0d62020c0411afe1d541eb4041808210646be804d0c9219346b481d51ace36b4056805883ab10646be804d0c9635cc3268d690c9201040ba80ad14e609da026c04d1aee0104885404d809a37c46b9417580820162026c041277210646be804d0546013420c8d7d0012004c072924302ea35a2026c4191afa0024009804d1ad232746b680e5248501360268d7b193613d420c8d7d0012082c6b2801303aa35b41998e96809b10646be8009050e082c6b2804d0142074c0e78d6f0f66358a026c3d7083235f40048287008a004c07292491d2e35ac1998d6f23da1e0c8f78213041635941f782db0d76342c0fb804c808332746b680e500821b146bb910d193a35b400984191afa00241058d65064a3a5c1998efe864b35cc13f8c9d1ada0ad46b382af1ad2004c20c8d7d0012011402086c51aee005c6bf864d291a1e2c3e184f709f60b666ba8d7b05ab20e46b04041993a35b41578d69083235f402280411c860cac6bb8d7f0eaa0b52020c4191afa00240098c9d1ada01140208d7f002e1d546bb82d588e235ca020c4191afa00240098c9d1ada0b5474b84e1055e35a402082b51ace09fc1058d650c9a52343c282d919be47a216ccd7d1ad2193435a806512d235d427f867a85ab32746b682af1ad209fc20c8d7d0416359418c833506660cbc6bf8d6f1ad619340e98d0b09d213d46bb85171af50a960ef8d6082af351c158822302ad0a369db8b4284bf004c0eb9242841f0a9c14d8d7d1ace1984a0641d7a81a359c0eb8d7d056250446b58fdf1ac1075e0768c2c830b10a435541438c2e191209ec0a51e5e14349e78dd2819f32f463e40a589fa024e076851c811f31f49cb8c7d1ac203546b683311ad20a4c19a8d7f0c9a0ccc6b786c51aee023c0aa825f0abe12148818d7080af015c2368d7280af0cc400981571afa36540048c7d009f20c4616401b834a358a00bc0ed1665005663e80930142028c00b801b0026005419a92588037003c011802500da00246ba8d7d09d635cc32f9444802f011c3a140159aca35b49758d6518fa006c6b484e1002a33546ba84eb1ae619cc94c4015802613842fb855f002a053c049800f278a358c00b83bb105e10148a3839f07421cdc1508e2c8037024c05080a31bc9005e05084e10bee509c2af85a3238e20ba00ac33f068235a4a6f8d6e801f04f46b9804f1ac6003c27884eb1af633546ba400f809e358c6b0801701e2006c0108013001e35ec0eb8057002a35fc0c28509018602946bb93cf24ca039c6b28d6d18fa053ca7940a580ae003c6bd80151afe061405281d71ac2005c07880cf1aca07441524015801e35ec02b80a503ae013c6b1813d1ae6358400b80f10036) (ReplayFast.packedGroup 6 0x35940a7801b018a003c10f804f1ac648c40198d6705520c1cb194057803603b46bb80351ad2004c6b0804118fa00546b2814f000a028c04f80c5065a32846bf80510e6232eca5a404fa7de2f8c9d94035802a00140078329064635bc6b580351ac6072c9f740359ac20e6400283231ad6006c0548e431aee0c746b68013008231f400a8d65029e03149188035006635c46b395111a8d004e0208c7d0d9a00140208c7d002635bc18f832d1ada083c6bf4013808231f404780131d490056002801b008231f40748d6d063a0c7c6b48d6f002a023c14b80131acd005600d93cf008231f40748d6d195e001418f8d6f063635ac1908d7f063a35a404f8d610036031405780a7008231f4007867321da0e7c1d08c1102aa157c7168fb90e6100166b0801b018a010463e80050142005402793ce802b359402b8d6d002a006c20689bf1add015e00280a11ac2006c062804118fa03b46bb804f809e1d0a00ac005002a35cc0508d610036031405780ad014e010463e839300ae35a406a84e909c635fc6ba8425026a03a46b2814f0f123cdc5064135800a0e4c02b8d6901aa139c6bd850d002a35cc0508d6100360314054804118fa35b4077828b1cb61e242b893d281ab358400d804118fa35dc9e780ed1aca20b46b640578036013c6a58d76809f00546b9804118fa139c2748d7b1afe19cc14640159ac2006c02084e509e613c46bb93cf1afe00546bd4013803602b410b827f04ee1c2405480a7008231f4007839f1c620a846b880571ad9001600d80a9014e010463e800f009e00146b4801304fe023c1cf83a105420a6c6b68d67042e024606780571ae1023e13f801b015a010463e827b235a359c14b829f1ada35f40768667195e35da009cd61008231f40aa808f009e00146b480131ac2006c062804118fa00f440f8003006a00cc8de8d711ace0e4c10940139ac2006c06280ad008231f4009806300c2025c000800b1ad6358c02883cb0e621d44948813a800b010463e8d6102aa07540278091000a023e00d8d6103a235949e781df1af6010463e847f1ae236042448d73254235e2002c08f1ada07546b0801b018a02bc0208c7d007a47a440f8b2b0f0a00142af825d08a2192414c40919ac2006c062804118fa018c03080971ad6358ca778788811f358400d80c5008231f40748d6503a23792027cd6100360314057804118fa00f46b781dd011e35b407680e91aee35940a7804f1ad20e7433f82930f0235f40488d66809f35840208c7d0036023c6b680e91aca053c0278d6f018a46ac6b3803301aa4384028800b1b8d03560208c7d2356359c00d81d701da35dc13f829f242635f411086651945023e027804118fa023c14b828b026e359c10b8d68811f006c062804118fa00f46b08d6f03ba023c8f4878523a61f1c39880af026a35c40c18d69073a451409e80d50c9200442398f9d1ae6157c9464183809e35846b781dd008231f401e801b018a023c3e38731026a35c40c180331ace084e10b801b015a02a4053804118fa003c13a802d083a0ab42f441839ac235bc0ee804118fa00f400d80c5011e477209ac04118fa00d409a408f809e35bc6b0801b0152010463e800f00c60194000800b1ad635d40478d67043248e46b88137026a1cc43a8815525f504f61ce825a826f006c056804118fa09fc14582751ad104d600d80c5008231f423f8051279e4932047cd6f008231f46b08155008231f40058d6103ba006c0628397026d013e6b7808f1ad2013c09a8d71001e018c6b5821f00ca35d4980801a826f04ec8df96c2826b006c0208c7d026a35b4076847f1aed04d600d82a3279e42f206ac01b1aee4f3c0768dd4809f35840ee804118fa0e4c02787251ad9033e10b8e30812302448f491bd0f0a004423f82631ae211cc32485f31ae5024600d80ed1aee010463e8063064a35aa047c2590745013e681801b826e35cc067801b0a0a0a9200dc04f003635dc09b8d730082395463e404f819e006c6bb81371ae6010463e8d6103be16c200dc13d026e35cc27c8049008231f4027808f1ad20a2c06a801301220b549e48d6b003619248878d71006a060c3e587350f0a014409a91b2830704dc6b984f90036192422f8415050e35d46bf80130092024416a93c91ad61a64111849b097e4a9200dc2871aea35fc09b8d7309f2004c024809105aa4f246b58699011e35a41098223009e0c740208c7d0516003c8f6878323de1f2416d83bb0a3212fc24e85a30306006a048c2871aea019409b8d7309f2088c024804f011e35a418e804118fa0a2c06a80130122342c16c86628123013c0478d69063a03541438d7500ca010463e803d044604dc6b9828b002619248878d71006a024440f42d98446013c0478d69063a010463e828b01aa45141ce8d6085ab31346b74287826e35cc9bf8649050e35bc09b8d732272088c02780d5011e35a418e855f21623582143c1371ae613e41118049008231f4027808f1ad2035400993c91ad64dfc324828720ee35c42418d792e020a966b081df1af50a8e020847f18f904de09b82238142033a09bcd61026e023c1a34135826a358209bc0cf0ff235dc0208c7d009e023c6b4831d051604f46bf846d1ae2088c09b91e51aea0a1627b8286826f04dc6b04223811e35a43fc8d770446010463e804f05160c7413091c90e62))) (q (ReplayFast.packedGroup 6 0xc4a6a3c247072116ae20583eb081216ac7224d23ab0e315a688c53b0205343e1598d9d0cce00ac02c80ad04ed04f60ee839d2a2a04f2685c06b2a6934260f483c911652fce5e9843717e5341e5d18451171934162f18b489a07188c31295d29a03147cb7a934899f3426c8068699210d2eae5d5912e9997332c7be85fd1f0533be02c80ad04e933b61cc8ec699bf0114b7c4ccb8bfe3e0a663d18b23360ff265ec3fd2d3a4e2247bc8b311ee02dc4508b5299771bb41c680fd1c6132e61b4919b0dda154c95c4cb5842e094c023806b2d5a0da48cd8e31023e4ae2657c06300be376a653c6eb0a5e14c494a932c994715842b18ebe99431b943748678993b299426d47c581065752247d1690f8a123a64dc6850c1e3f62645c2e30c4a53c263ed5610dce4d5a294c58b0a5217649404c778dee176c3904c5f834606840808029017e313622f858298871bbca6c43c18f561fb41e086dd21d530b68bc933c90630edc4bf46718a4219c23bdc52b02c6166c41895d3083a155a11bc77b046d30ae5a3802d0c4a51a25ffc45f26c92fa628184b497a31004aad4bcd805204ba09fc6e9027d2eae64f94be97171b049824b7b83aa0cf43b14b3381662d1c5994b5b87de494a5a1c23b00592cee8b3812e96671c2c8dc8c8493a7031c77641098212274c08789ae8daf0fbc41a91f30f521b5c3cf44cf9dea1ff437884330a221644261860b0362133a595c5cb145129ce0fa966c949b2934530c999076e2a0a526c3b5077226d2513c0ad172e513a50bc617141b1a44b764a0b8562552c18749c78d521bb24dbc34d069e22da3afc75f14c207cc4fb499193f207d44c449718dca1bac00e494d8dd21b9437594052a963f9433c48f781fe068a2b4c5290bc615a21edc3f523210b4e1ed8802839f073c16947538b121d4a09ec3290279054e0a9897091db172cb1548a38df2582a447c471111d228625396be9083079c104483f8b3a05e241ec02717fd1e9e37387a687d3174c1f443d7808a0f5a143c707050d20e60339244843b0874b5b48318b365b92417c7072cb120b62818f4e902f017cb5c47f98d222dea3fbc02527b91f4638594888a8b1c5c2a247c986ee5b1236fc6f10dbd13c62788c768f830dd41d447bd884a560a3d9c7012ac91e9e29c91848dff174437f43e987d24caa3cfc3d924651e462e295788f1f1714a11478b86e659823c2c5b72bd11e0e89c910309b51e0635586b10a0e54ca169c0c905a51dfe01f81dd0e951d9e20f84d5088d1d960f493c88ec71b8ca924187830e2f4423b846f08d234ca0c3c1870ec6120c23d8d3e8ec741ec2448d2e830f061c83e47618dc21ba4192475f83f2573a3acc5dd27351d5e10c8fe48eab176c9cd47538b9655fa3a8c7030e291d360fc859329751d1e37894168e8b44e426b47438dde1a143a0c60f227a3f6214fc23f053d1cfe38496d08ca7183c3428652830f061c85047398a5a4a72392c66321ae0f3a366c10f2c0d0e1e31887a7070d1b16253843f09b91af630e862105e91aee35886ab0d730cec36546a395de205c4ea858f180112562aa84948d3b018c8ff443b8e0610ea34ad6ad04f60cf41e7468785d608a233fc55522ce04b21c3c36107b60e1a338c5d72a8519961d383a9067a07da331c33d04f9190e0f484028bd30da45e645e7a34e2d1c9a545b58a664d222d8d31725a915de92f92d48a33161cab44517886e130a27dc0790cf113d61f7920a85ab49d4358429185220b521bdc26d0ce215dc8d2837a89db10dc21a8bd689d70f8c1ec8a1689c701245d544c38de24dea24fc19d034607ac2dc449d9a66130c69844999b0e3b3224ad5b908911066973845c882f009c095440583a247ea1ffc02700564cfc22443fb82361e8a1ebc0e328b50efe05380b1040d0ef607e95b487431a74a1683be86970da49649456868f4ccc1268644866f03e40cf4325a5ce1182191c5db11ed0b6e2888be8853b1ac418a850329050a46148829c85b31a143438ab485ab0a74147828319d90a9601582ed05e60ceca7e42a382de441a14fd3330c850a661728314852710b425d428d96a60e3a143c61f08b219da12ec36900ed043601481288213042c52681091675042e085810d144d096e036850127cd088e2ed8c36844330ac2ee8c428427210c623420f8bb631520ebc1d71d3e055466c41d782ca054465a41d58dc61bac1d3418797a211fc6a040cf808e033a0c1c0ed2245059e0b38c8a82c7166c9ae414f86e2053a0abc4312341053e9a089c71f325b3a09bc3e32b5d04d60f685f681df0b9435840d5805a189417580a189561ac2048c02d21be1e5a047c4d709ba038453240798dd21b841d240578492592a027ce2f02b205a40b1404181f258da01ac3f1136d001e27380cd0986169c0c387670ec61f443a08499000e01e200dc5a724a9005636186cb0a061ac2009c06727b5003e26a8088800b358402b92cd00ae0e4c01a8d69002635840208c7d002a35940a7800500360314007808f2356359c019915300a235ac398821f0ea2013c9e28e3c811f010400a8005011e006a02bc041002a001400d8057011f35b4077832102ad015e01a8d69000a358400d80a9014e010463e800f03ae015c6b7808f1ad6454c1938d671afe46ac10b82a90ce20e7c048408f80ae35bc01a8d69002635840208c7d002a) (q (ReplayFast.packedGroup 6 0x1640568dad0e12011405386770cb60c846d4801108f63d92008c141223a00442088d6e80230aac93f8059018a085c677839300b6051401d80ad1b5a1c2402280a70cee196c190831b0282074401f805f09d246f42d287c70e9603c4008873b0eea1e4c95381a7014611ec73940a38556085c677805b223a01640568dad0e12011405386770cb60c840e780a305ee4bc4208902e839f05042c282ab042e33bc02d8059015a36b43848045014e19dc32d8321039e212c09741cf8556016c0a0858500b202b46d68045014e085c67786770cb61c240a2911d1b5249fc1b48d811be2027c78481cf1e3e0bec2ba41418556016c88e8da90282106c0b7903708223dca20dc2ab042e33bc02d8059015a36b402280a71c9e19da18dc1d100be03cc41991bd09d238ba0a0c2ab00b202b46d6804500b6029c10b8cef0cee49fc6d4911d01ce1c2432d8321063605046f684111b6d05061558059015a36b4022805b014e085c67786771b52447406280e707261c2432d803b0642050418d841b028a017c2298e4d1efe03cc27991bd03be38f47bd839f1aee2504410445380be0aac02d8145042e33bc1c9805901ce031488e81d10822410c73484f312dd106e0b7903f08223de2190c2170c7a32e4129431b88ce0c8410b82ab24fe33bc02d8da9223a0164062803b02820c6c2088db08643085c155927f19de016c6d4911d00b203140568dad0076050418d84e5008a029c33b865b0e1205141c9805f08ce0c840b784111c9203cc8de81dd03be3d547b5839f2dfa15b46bb8820864310447b4431b863605bc2339032863705141c9831b08ce379a18dc4e500be119c7a38e6503a225ba0a0c045055601640568dad00b6029c10b8cef0cee039c88e814106363adc75c816f2bde18f42338eb28637397c1558da908223a720a0d11d1d6a0aac6d484111d3100ee1558059015a36b4022805b014e085c67786770cb60e4c88e8da924fe00ec72180a305ee0c6c0a0832d064238448568f77260e05bc73f432da06e3d246f4816f1ae10c6e88e803b1c860aac02c80ad1b5a011402d80a7042e33bc33b865b0146039c6d4927f06361a2c10b8e4305ee1c241298cb51af60cb4853847b21050cb61908dd308f640ba18dc03b223a050676e83211d69027e10b82ab19de01640568dad0e1236a402d839f1c7205da01dc2ab00b202b46d6804500b6029c10b8cef0cee196c04f803b1c8a028e0228217055633bc02c80ad1b5a1c24053922306d235dc02d919f015643dc05186ed21ca0f4201dc045042e0aac02c80ad1b5a016c0538cef0cee196c384809f24460da46bb919f195618f40a280e7015644746d4927f1b025bf487280a32c52106c0a0832706423c1c6eb8ff91e7e3fd40d5875d007505060a0816f23350506824831b203d028e1558059042e33bc9118369195602b46d687092c6645b471c934e813f01141558059015a36b402d80a7042e33bc33b86490726039c88e8da924fe0bdc72d832d0bf2027c05184111f0a05bcaf7863d08ce3dba051d0c31efe38740b793071d0d027e051809f028a0e4c2b281410eb61f0c234845308de424420a863d2cb6094a2fcd04308de37ca196c045055601640568dad00b6029c10b8cef0cee395438480e7223a0c84196846f08d240c431e8cb4865b0c8472d8045055601640568dad00b6029c10b8cef0cee395417b865b0e120e4c07380af015644746d4927f065a0e7cb7e8d771282397c6ce8cdf1c7210846bc84d9079617e400d4e5f855601640538217008a02b46d6805b19de398433b432d86420cb49868f45204e4c1c0b78e629cb7396c1908e5f055601640568dad008a016c053821719de19dc88e8eb91cc305bc7274e5f9cb60c84155805901ce44742378eb69cb7447475d82ab1b5210447514e5585ee0aac02c80ad1b5a016c10b8cef072644746d4927f2e16106c7228e55064e0c8479f8dd71ff64c1c0b78e5e9cab37cc18d901f1bc63d0c0b793071cc137ce8248df31ea605bc9838e6c9c8b4474722441b855601640568dad0cb6085c67787090c92016c0a280e7015e029c88e8045083639167228eaf06363aea727c68b2bdd391688e832706423ab220dc0a3013e0e4c2b281410eb61f0c2298415083611bc5a38d77097a42e419390169c87390c81d83271fed390e18d8321202937c66f896fc9c7b07440ee8f5a9b3f017c0328d9e8b4b01842d24e3980da1bb42158cde9c5f420c2638e109c5b425c26090ba9af31aac6bc4df180d243c46bb83369ba7374c83d4dd581624dbc200401ba06e40cc822903d207e3c3c260801a9ba700fc81a8e0b213a3dc419084ef03a2455a6e3c70b0afe52fc375894081af033406b8db89b47437c2ad4941928254ea6cecdef1e9a4c1c73544f180c213c26c3cd870ace158c82e4d87a0be15948374d818e1235fe1b483a69afb102c2088eb09af701b46b9965a9af3552c1894d778dda35d629d85390059297e129861514bd35ce21592c88933361c24c8d8b098e3b7a6b8d3071ccd073e81b8f491e1a37a430181ce8cef1c2410b94c50cee094c30f965a9adf11bc81d4d6d9ada159420690349adb3b042b2905a9ad70a6ca804d699f123dd43288f3c9acf4b4c06080929acb185c5c5cb8b0d75358e07785032651358622888f496472c8c5b14d5d8c4a0b8c3564d4b85ca) (ReplayFast.packedGroup 6 0x20c24e4e438d7e1b0406144058066101271ec6bf290a13fc9824e39a80a0bca393c6ef1ddd0b2e16587269c630b240504e2f996e1562648c1252335131e1a6834f018513060569120893b4dc42ac85311149126624c8155093a324426084c7191d229645281c89c1751942ae430f86b20c3a703c55d28ca1562701d6b3088d37ceb21932e9be30c4418a80df81be0d626f6c2c3257e0afa6d1c1e92d6101160228da29a1701146854153808a054a6e3c0451b8d35de0228d769aeb01146ba4941808a2502681c0451a051dee022877a985701146154de7808a4652653c045194d2d0e0228b42936f01144db4dd7808a574a599c045166532f60228cbc8f0301143c045e7808a179a3b2c0450ec90a36022828c868f01141a3425b808a096a1ffc04507fd0ef602283bc8f4701143d147a5808a1e921fdc04507f52f760228bdc869701141a54013808a004a6e9c04523b136de0228e30802f011400b4091808a0242642c04519092fc60228bf09b630114b944dad808a4cca45bc045116d367602296bc909701144254d87808a4aca6c0c0452d8d2f660228bd89afb0114b2d4d7b808a4f6a568c04515a135e602292389ae3011491245e9808a17a2584c04516112d4e0228b52962f011458b4b47808a2d1a6b7c045252935b6022969c9a8b0114b554d05808a4cfa679c04524c133b6022945a99cf011492447f7808a1fda670c0452791337e02293ea99b701149854cd1808a44ca65dc045222d32e6022910081870114061402d808a00b265bc04521bd32d64b393289957020c18a4ca5a132421c2d38f1c81ab10f406a42d5808a4d640cd84ab07960b52646c2e52c8e03ba5dbc37705d60f3a5b6d17101be0d5a5a8c50924d915b602281950ada4d02587c10523151ee60228d750f7200b206ac045088e4d640cd80d494bf259c3764971876e2d9a4b3c04524e9251608b8927808a249a49dd1872b0123f6022823d252a188c6bb48f1840e05ea14fc045053d2306022953926820b846ba48a5a826072a100c1e30376080244bc43d0aad06861e581a0911f01145b64885808a352c17280ef0d5e1ba4488801690df009c1709412904303a419783588f8709c44a2449d893a32323baccb702ca3a82335c15502a2336a327c5230e8d02de09380b72659146614d828f1f210e1e67d8ce70502345a148c46d1ee106ce16781b2817704141c340b98b4612d205bc6eb0ab502a683c8fd10c9e418a024cd871d89011e1f88518808b529c47e80a9008a0ebc34788a4808b02e405b840311fa0fc402283b10176012402386cb12ce21bcb0683992c2a11dc2288fcb0b3a24ea054c0b9016e100c024804701520a44335804508f219deb0a8ebe808b011c0228cf3073232a2148c049008e011433b8397072a329423c8ea6815302e405b84030eea011c02288f10152225c1da829115ae230412691b6815302e40548047008a0b0c162824906ad1dd647e8ed907e2259c342866a8eb70a24670474b82a2334233bc047072e0e54755466b808e33b47e745f98d5a007a2d2c5671dd50a5e14b8cfc8aeb361c761456d8dd635d42b2c2eb07a913ce172935307a61ba41b881ed23fa4ca2229c52d21c9106e37683cd2da50e7e18d8d532c26429216dc5db05b50cb635586b106765b4a190c33912e10c6e92e888f1a890aae2888bb6845b167438194bc83f741e48328699200d073e30d82170c8106be1168b0e835306a40d781ab1c9906a600281a91b6d054e034955681eb45ac6828b5080771674895401b9f0e180c86240119c0e3b447b593071cf1001e022821705560164677805b014e02b40578dad000e343c3368011083a2d1c4a0845c80231c24053804514be0da4973965a800f085c1558cef00b202b46d6870900b6039c05580a7223a36a493f804500221984335803b000e0da48cf8d7712821bb4872882101ea462c65d8d7b02de136400d80f3082245620a0c46b110903d602c8d8101564a0a079d0952156119c860401b80363ae2003c03b223a0aac02c80e7015e00440568dad0cc2085c6778709072602ac6d4805b24fe093c17b912b0d9205bc2ce8be306260b94a4b85f725de4cdc0a080f31d1a2bb40038d7d082240ac19684712049001e7798e471eb63d646d780f5000d050620584091ea23d242388f4a81e716ac71a40a3a15242fc23890ca813f121c01fcf75082240e201dc2ab00b202b46d680110cc2562a008c217055633bc02c80ad1b5a1c2402d80e7014e36a402286770cb600ec1908141002211bc01f84691ecd00fe32481450726031401f856502a61d6c3e1809f09e63bdc8ea409f88d2424201fc4691d9d00460228217055633bc02c80a7028216146e380e7015e02ac6d480111ee200fc2ff85f7214500fe155805901ce00448538da91ee2447481a8045015a36b402d80a7042e33bc33b81410b0a196c01f84ef213a027c206905a807f01141558059015a36b402d80a7042e33bc33b814101ce004476a8da91ee2074493f8e0b00be00fc01d865b0e1205141c980c5223a47543e391bd0b4a1dd40798f2103f639ec0d38d6d073e37c2008c045055601640568dad00b6029c10b8cef0cee050493f87090cb60c84008847b1c05004602282ab00b202b46d6805b014e085c677867702821c2432d8321002211ec765401182820aac10b8cef00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c0165087a6fa51349fc8aff043201ac20f8d791af62b1cae14ffb8d6e2eba5f7cffb0ba2172c5f7454d8c5e1b642a64f2588865c6c0224347a88e09347928117068e10fc72a4f25849a0e3c79286e92dcd3c9612694470519310697c8f2497c707fc5f14a5d9882172452e4ac5957e172c562507ba4fe4b6c18b507782464a146eb906586ee0b84824c3d512220cda81ed1c51972341281dcb53071930362968c0d2a1940d61f283e312e540ae2e785d313a925d61f283e112e9409621f8c729d5f256c98c888c83e707cc757501f8c7a4fe280bd37d104232aa808c511166d403e18a95c5062d40368d696ad2641401e9fc8d7915fd287e1f283e1143d2e0e5c28b8718ee2e0a7fdcbd50b9a3062611cc2319362f524d2c9a502552b6e1ec83e315b52e065c08451170d3fe6198827c945f0f941ec8a2e945351c45144f93845637b205bc24b016d3d9e188831721ae59f2522cf6714893abe0fc8a629b3f11842138556962f3e4c50a494586d62512460c6151d5d13ee19884fa8adb36342b647c39b1a23022b4c6f90ad10ffe01183fe816f2c5c1ee80b68c4318843e141a183d206826b5c0331ad5329e1ee8ca6908303ac420483d805220f21e3c0611b3d0c861e383208f2f14bc3cb429d853a1ab27fac6ef104d207e01e881e836b173c0da47d180521f42191c5c306451f2601187c89fe30ca48584db1ad5236c21a3d447068d3606b548d80930757844c181f914b928a6aa68a28947b0f6451e4add87c60f6456e4b1787ba2c5a570c3e307b22b827f2c3d9177d3f8e04097049fbf10d45ea4fd9a0c234ac23690548d031c1c374868116a53f0618b8fc106293f16655937d1f830d3417a4fbb869a0afa225d2370895271621b843513892ece21b843517653c1e3108f069a7f34fc5c44dd58f522c5462b8ba721b62f126b7cba70b962e22622c9f10b8627e25e1c0b31ba91a0622c868094b30da438490f28f4b138c3d24a358b86173c52c4a339466174c2e28a3494672e0c2e48a32977731147dd4bb99cc235bc1c84b07960e2ee462282cf17852ee67dd82cf1772170c5dd4fbbacf230627b8cb531ee13ee625095e69f3b0f84b5d4f93803e28da7c8c3e514a53e1e1f08b4e9f0b0f844da430587c20c127bfc50d15fd3dee1f08b449eef0f641f08b289c4b38942c14adf803e2b8a54bc01f15bd2a4e54b8a9f0b9a2a4a7b8cd7d004e249a69fcc2715fa436c5df40b7824e02dc69f855a9edf187c9e84f6b92da4c744b0435b9ed6153a186c30d06b53dae2a585d10a462f7a4a2c94523153d9e2e18a4697432e842e78a389ea73d4c52985cf18353d4e2e585d314c53d4622983d49e9f13f43644f4b83d247f27a2c3fd040a07ba618d5cb18613d0ea919321031a0ba40614f3fa1ae0c420ccc1991e7a16f43758f989e7b06642df4f379f324e22643cc8705893b363738ecd1b5908861108c338bb630ca797c3e507c62812792d38f07193c8672a823d15753c7e29985829e3b3c141c783bd0afd3c16375857e9cab2d4c1c54b7983da15ea55dcb53111e0e3251bc3e107c62aea518ca310b9e17545bc49b9a8d626e2321c36b228628dc3219162946f0dac8a1931f079d28c651885cd146d28fe51f8e551829237e78288df153d3c460c881029a7f091465b48bf917e530c697847d1a7d058e2cd852b112e375c0b14f0d9cfe16e2784cb531e0f39841c648b38a5616e42df8e970bda22ca571c3d907c62b8a782c5d30b96284256fc3d907c62b7a780c31724ee0b1a77fc43317ed3bde056826b2b913bd63d1867896af02bc1ab4b0796ae58d42e28b069de70cd41624ef1869e014c1634ed9a8223b62777cad502552cae30a949b083a59da512cb2b144a173c59e46658dd2199276ec53713e91a6eb108edd0d352fb64fc85cb13b92f4e5e98bed0ba2305a5ebceed183617345eb4eed8b965c1a249cb3716ce124c5ac454398aa30942a18bfa9dd71c2c00486830c2e4c9c9678ec72dda591476f8d791b6e10841b8832c9dbf08fc0164edd8bae5b0276cc27706620c42768cab30b962a922f4c5e925a93b3e9de8f2e9d9b04742ad4ec78c2e2c42760c3e114fd3afe1fc83a29d774b741d149f58e16558a4c2c98503e607d44fa4b1f83ea2c7a75bc1e925053ad6221938b2ac13416323843f1a093ace0bc8da902ed3ac630d8dd69d5f18645d549cb815e02fc10349a58ad62b5203ac983139601d44d24bd38b9617345e94ead94923aae2b58b109d4b107c6eb49fb803e188c4a049ed93f627b495e89ca83ef07540fb4ea38a56160a618cc3118812ff62998bfc9d434c243574e9f8a5a542a54bc5cb0ba22a5a5edc0ab17b53a6e00f88a4947b0f9451e4e978a5a1bb2746ccb717e13a1e1fb83f901853a0665b85590aae10f46eb4e7b8c4239ea73fc5f703d616fa73dc6e70c3e375c2ac4e799aea16e273bc371074d39b695c84d689d70f942754bc38b8a172c5e14a7387ca29ca595c5d3165539a607c81a29ccb1774b364e6389ea2efa730c11f005913ee3848333066a13ea688c1931a210d2e6ba834a9cbf099411e82c29cb72d1c3764e55947e174c52e4cbb86d2466c65d838a9c9f14d43d243df86d60e2c8b1918b078303e40954113828e044a0c0c3df07ea55cc2ed81810782211a724c4b30d55391604181c69c0f176ca57449d9c0e) (q (ReplayFast.packedGroup 6 0x22c125823d19f632f403a91cb1dc702b47b640758a2a081445580351962413c6fd84ed00e932f63478459105e001c1cf4b4d997a2d345bc4ea39156447457841ab807208f47848623005232dc0d58ea306d61bb477191cb01562f6c3dc819e9dc700a43118cb71dc612cc79e87b90bee14243554ee3805208142f7819f017a02fc0e6865d05da432438089df0e4a1b2c2318c8729fa1c448828cb11fb63544771922f20813a8e311823d1d46472c15c8007015a3fa4380867d22720cb27f4c6231ed93eb665890689d473c6401482051d461e5c7b0c8ab011633fa78cc0291e593a8e1fe82051fd217bc864803513be26447af4c7182ce22ce01a86b2835700e411e8f090c4632dc0d5836b2c210bb605e80ab06ad067e0cf938883573c24014820518e20e343cb86e5011622cc67f88ab239602b405580af05da17d40d548b38c4612cc4594cff806a0ff410281a31c6a26222d5c5ab16b531c67848623196e0e24b084b9f87fa081401a89911ec100e61c8803925891ace2f789df20dd10162fa8ea280730e2c1c8914306da39847f483fd0dd21bac01c80ad015602bc17685f51efa022c0d5840513be25cc01a8dff200a0bf47d64405a2860bb4202967b002910168a182ed07fa39847f485f50aaa101413e86cb19fe12441b2c2131f9a2e9c5cf83651729101628a9143040a1a3c6f6867522721d2c6ca839b840a0ff41098aec83571ba43728ea3084a116436586b280730e2c1c880fb22860db47308fe9034613ac1fe820504fe472c5329031006a43542f789df18e23c646ff8d291f5a3b147af80390356031c918839b080a381c4bf50d587161b9437585990afe138cb43503187220e2c1b68e612062472c1c5839122860db47308fe9040a43262f790b38426075a278c46321aa13c23bace430d1e1dd4650503187161ba437286eb228640c4212832ca0630e2c37285991e093fa62598e9e9efb1ba46ea8b528e9f1d3c8b682c49eeb22843df802c9edb0bb400a4f2d89662942748cf2d02b23a4277fc2d11281386e311909522821b2a6eac4a90d610e8616786b7074133fe31186b2982f1bbc3788c20981f33fc2dd4881984222046254b839706305cab98c0e9abf084c0eb89e913ba4e644fc49a3a3be26866ea883489431284217499da92e10ba4cdc4a1095a20624b9c99b12e626744d18181134126e64dc8cb11abe05447ba84671ed9357e76984671db526e67728fe91efa386c1cc815113712aee72a824115752c66943882493af2c6462889d71759305677f8c2097d730542198bea95cb10d421b8ae497eb307c2198bf499b3314421b8c1a978f13644f9849917d5275e6108c5b286e2f1a0d9cc511a462f1458a81b318ad1d2e4eb874a8a33146466c466d9abe0e2411e88370cb219b41624d5f858e199c15e4245848a136a6a6d0b32192357a69acecf277a327268bc39f1a6a2092689c44d073d33d667a90ea8907120c1448cf4890735346898483091240c2689cd1708f6344a6a6d0f11a3134e64fe843713b934d62aa95ac9a67419c23f9050891b169c6a644819a7234d42468481090e34ca817d02f22134424236847f20b540be8278d1f08e6412a727c61d106f20dc727802c9ceb520435d4be788fe11cc81744c5898a2f9c73a4d539ac64a6269ccd351a72120c23d8d529a7334e4244908ea1872acc2888a9887bb0f748618e8ea0770f74093903a9c5f1134b6b929f024e38ba886cd192daa40fa03fc515227213e426e807f0a39355e32e85150052129c26984a1034a569a69acd35221a11f423f8d56a21b353c24290c0a21334842338d2493c701b420f8f088ceb187421789e30cea320c1b596d30d6544162f78cb113be42fa880c661057932c67e989f889e344e4278474b99a61d2c0a88cb119593f4e28889ce9e5301b42548f709e47147405a84fd29fa3dc2770c6e3085d33ee2268449083e53f401486230d620cec176812b23151dd6721826b260a12bc06144f1a7ca1aca0edc515014a53f2065c77519f6076c6628d41192634646598d5501960c7427841db88e63c8c76b90a9206e076c9174cfba07e353c77090a11e5242fc18e930f09e133d667a8cfb09063f4a67ac48908f633d20bac17527e5005600a86aca1ff34dca7c8d42a1f70cec17650f3a12a445400a86232281425635686af00da259a69ad0952116122c69a4297852e52ac674828b1f450a5e7df82971f1d43c6b75903ea1d733f47ea847f1fcd3f6e7ed8cfb08de33da7edc47709123f6a870d0e105120a3c68c50e199fa0a847df50dfa1be0e641ca8ec2a1bf4e9c7e5477599fa3f742398fe68cd719ac3ba47618ec226ec31f4fe189f2024a122cd79083e09142244f8b9fc211cc7f44ed585420a6c1478f8a917f344c2338d14873f22fc1cf49d782aa3b544eb474b8e96275a76ac47f08da3b5286dc5052569432623990c8a187155481dc43d207542f62218514a17714540c342139086084a85cc6e9085d3c1e374861f1e0d2ef68f08b1c95ef2ef41678af6a16310dcafe9462842730dc2f18212a14f1bbc4f34c35a14e164461a50a7aa9e3062575c43715d6559a84fc0290255295e378882b101a10dc31786d926ed17562e685c70baa295a606c52d181a107c2df4a478b92171c5234a1194221724556509da7821e8c5f85099a6fa32ac197801ca123) (ReplayFast.packedGroup 6 0x11fc69442a39a8e15542cc95ab06d608143a584251d3e4322065d5ab048e1bac0d586e9094226f47b340a38b9e2f8203ac03901460f7c051803900ea032c1c8838d0dca0a8c15c871485472d4c1b786e50dd60ff41028715056e0a8c57886a31e0a138c2128a51093e023c0458364854708140b340cb8196472c07292c505720ff410287150e0609163518af081970ff41028167006a1fe4b3d812b0ad62b5438186a313223d7203ac0a3007216843fc80cb07220e34115836f16a601d48e59277057202ac9de80e713ae0a1c62082a3048a137a151c4eb040a1edc377882b101a0ff407090e30c222dcc71a8a6880eb2d4c1b7823d04561fe42d0858509d6081403a88f71eea571c1cd8a65010a02b49de82a31156321c34189d714ae2f3c4ed439b840a22ac1b2c3fd040a00d44b98e3512f626044c38979286e25da151c68f050d01d63fc83fd089a022c03a40cb814600e43fc85a10e0613ac065927705464b1411583891dde4ae430684df0f6e275c070c6ef105613b440686328197028c20b85a10e061fe401c820502560ef401484490196597453280e117ba1d2c336856a81971fe4065812b005211242c284eb07fa081426f850d2baa56942eb8365006a3d4c102839b130627cc632943887371bbc8ef89f886cb13ac1fe81db16e21bbc7a989a2819704ac01484490b421c0c10285150e963bbc2b8856b0cb219a406541ad85fa2b92051c03901460dac8a1918b0c8608f4125811f1cc202f40608cb7033e06b444b93871be636dc38185f6835b06b43878a42835b4cbc2cc85f6814700e41b2822b047a092c65b839b2396447415c800701ce02ac62080a32cf64ef405780ab09d60ff410287150e062f6c2318557181e10c40d68035173e2bc44ef848720d106b61fe8c7116e22d6c5b98bc7227e35a40d68e9081470e6c8e580ab18820d9411e8f09005200e407380070572447493b8cb704960ff410280a30b322f6c6078cff0b5631c2051c0ab277a02bc11583fd040a0e242aa80a30e0216645ed8463181e101401a8b9f13be414c23e9068880b0ff46388b73178e102c6b440a380520ff4275820525ce290c77a8e9f09b249b4202858d01450e6e1b2823d1e1200a4102858f07361e5c9b88f60873700a411e8cb707fa08140b3803507361c0c2ab8d79087a3a7c2f789df0a2a3eb22c7c365047a3c240148cb7040a163c3cb88ab011633fc9b58d7914a1163e387855506ca0e24125823d1e1232dc11584eb07fa08142c785990b1a076c9738a430e963a7c32e92af13be34a4829846d20bd16365b88b5b16e62f1c3078fe90b92173c5218e9f0b19163e78386ec86cb0ff401c820507220e2ca2886eb0dca0db45dc8e3906ca0e6c0b391cb24ee039405580af25f2155c6bc843d083a3034936857f18e22b346ef858f15e50e6e01a83fd0aae35e421e841d1d3e1454658857f0bde333a1b2c38b00720db4a288bb90722155435991cb24ee1bac3728e3901564be49de80e506da1ba41cd83fd040a02bc05580ad04fa16645ed8463181e10bc248836518e225cc4ef8dbf20090d961fe836500690e6e05592f901ca1bac3408bdb181e0e6a051cc710145333e4ef906898e3084c76281511ebd1a0634082b3050d1ace1c5836d28a22ee41c5836d0d66597453282bd137a2d36056827c8d670e441c5855506da081435982bd137a09f42cc80ad01821474231874a937b1a3c16346b38dd61554374820505da4be4250874b0d66166423189b981822d5a250c5151fc2128404946b385da15541fe82050e96109422b84591d3e137493690b3006a028e4ef8fac807300e41238d4701464b12292cd331a4d032e28a83fd019600d4658904f20d6121469240cb87fa075c06581db83b605940a88ca883b73a540aa8cce81972dc42768c810e3634ea051c0392b560dac375836d1e123c6412386e503560ff437482050146032c2f781672cf61c5401a89df1ece1acc0ed82b12d463f344de41aba39649dc0728316819715fc212845508b21aea051c0392b560dbc1b586eb06da3c2478c81a3048e166438985ef1bda3d14780836d069a0d3c3ba827c807300e42928c4d071a06ac09580fd01f24d64014824b047a33ec10289b92cf6028c9c483d10e4a02ac05f8f990cba0bb49008b4d2396117c35181670195028eb3d812b01f203f4014820507fa3f6c65e86a30146441c6384cbd8e0615fa4dcc12b01fa03e49ac80290b421c0c72789b91fb6160c889915114ca137a626c36b16a60a947be4525835600e411e85150a4a59ec62686a3197a2d4c0168461071a03e4051c6a3049608f467d818723960ae45ed80a30e2a54fc1094cbd81160814014812b071a462c66386eb1d463cb467f4c4d807206ac292967b047a1c0c65e8b53005a0e3429b80f913723f6c2bf45258072092c0d5823d19f616843818cbd16a600b41c68e4f0a6e03e456a860d0a4a26e69c480bf1f323132292c24b0a2a022c115820507fa14948e582b9000e02bc22f89b9178e3d6c4c18685198228027adcf5b08e23d5a660c68507622eba5e3cb730d0a2dc2292c4eb07fa16842c285150f6e08143a593b708be4dfc06080af19820d5c64386831fd214944c18bc716e212647e98f5a9fd31bbcaf6474b87fa40bc3a580349fb7117c96b937f01823a8265ec0290256331c8c586230a2a))) (q (ReplayFast.packedGroup 6 0xdb437285ab1fc6133c34083511ee219a4037816d0e2a56ac6a383510d060d94361836d0dca1bac12383fd09c607bc0b582bb06220bd405e80c10d2e17c428e8c352d46561c2b841ef86ca0ff40f78c350bde23c405f865d08c644243a38c310cee310c2c48a3c8cef4ea46218c2689c7138c0b5867585762bc2271c1ef11e202fc32e846300e907be37286eb03dd0d96372835d0dd619dc0f7c57f09c64dfc22a85a882db022cad5806f06ca0062037c6690032022c2d583511ee2351cad5836d048e1a047349673099e1b9408286e90dd60ff4347967b2cfe068c4a6858502da05bc43d8311062a0b0c0f7806f1072115c47c842f1d9e10c433a88348d6734ac835847320c119d65ad80e10a9e1f843b98a41081606e2334c019011616ac1a88f711a8e56ac1b682470d0239a4b398fe30dca1ba41ae86eb07fa3ca46ea8f2329fa0b7c33a86690d76499c4e585090b06214438a817b25b61acc33bc0e10cee21762c88ae890a316140b78677106b0ff43bac2130e8f34a482f847320d119de5b880e116e61bbc30782131782267c9404675acf61dd40b6887b03dd16ae04582472b560db42d5866d87ea0bd405680bd0182021cab7462b9a5a415c23f906c8b570064045824707ea351cad586eb0dca1ba4b3983511ee216ac16f844d0a2a18ac38a86690d5610940c3951305760c5a334c6e90dd61a9c97686ca8c5756ac1b2c36d1a8e091c0b783648b571a3cb3d967f02de1134161899d227243b435545719ec6104481644eba2020b1a1fad71f062105663778827179e44fc4058437184503861f783f116d5022e2b887f902b2275c00c85710116133c0ac84eb0dde20d4873882710160384b3d85ab045608f4871868116e62e0c1fa84370e06564c89f45ab89d61bbc38c87b1104e1f6c40583910716041437287150d0634fc21b854c899f571c45087bf1ee103862b887f902b203844eb41ad8de231bc57b8c1e81c3056400c8571011603842ce81ad045608f434083f589d61bbc413880b21c62dcc1fa41ad82b213ac37787190f6200642b8808b01c216141c8838b02de0db41ad868314ae34fa070c7f90d1e1c04a1280e1047a35f4340861f0346023c9338d352b1d068e30f915b1f7103861c8838b02de1ba416382c32cba0cc41ab80af01da579c27184de81171fe40ac857109d6022c11581a32cf6275c3db86ef104e202c07090e30c2229a46298c23099e2fe20d1c5710ff205644eb84eb0ae205643db808b0456161407086ef0db2184438c87b1034618ac9bb8d3e834744fc52b8fde81171fe42b8844d02b21edc27583fd07161bac372808b1c72068cb3d87150d0616344eb86ef035a1c643d88d3e835b06b42c886ef134106b67d58dfd200606b4828458d96e22dcc377885086cb1c4c1adc2c71ff20b0a0b4cb7116e605a45e3818083470e4400c859d0b0a056408287f90ae213ac4eb87b70dde209c38c87db0f6234fc276835a82b300640ac866907161bac37286e90b19056600c81a32cf619dc00c81a30cea59ec0ac87f90ae21134015862309e216ac1b280190a2a59ec3fc8571089a1edc1fe85ef10ba061c15c87150cda1b94b24838d20ea41540b58ccb17d516ae1fe81590c4600a40158019034619d428a967b0ae20e2c37585ab1eda17bc26091710d675a845748af08ceb59ec38186750cef1d1c11e8d7d00d600840598e1b05a119d601580290c4614d47b685ab065a02f4060842523cd068e0ac87f90ae211343db80190b3a19d43a3823d011635f401080b508ba1efc96081a28ceb00642ce81590ff215c422687b7005600a4311808b0a2a19d435984f103460d962598539085d068e28a83fd03462174817816f02e20ae40038e3506ca19dc51c485d89d60fd233ac1590ae200642ce8391071605bc37287f9089a19d2202c4050dde209c40584ed0c5d19d628a83fd0cea40ba0acc5710f6e1fe42758b710dde0564b3d8bc716e6214689e818082b300640ac8747047a35f41f789188e8f0e441c581170dd20db4168802c82b300642ce85710f6e13ac0ac822b0ff22dc422685150d662dcc30780e08d67188c34787010cea0e7c003867c8ceb188c89c8427065905663118029003216743fc8571089a13ac1c8838b02de1bac2d581590a2a1a3c1cf82c7058644e48b886748d033dd445080211af919b6828906708fa03ca334c23d1e52196431194251af9196635890fb0d5516ae528806d09663dc22c7cd7906591636794832c8ae300642b5c125071a1bac29e449f84263e040a88ee6880b1bbc36c860f10061d1c4238b8287eb1bbc4018213108e47cc8c886f90dee2e421efc5cb12f50e6e37382d1196d0dbe3078fe886cb075c44482a388ce41520ebc47108d6413a0accb7116e62f1c0c0815902d10606307862f193610dc5d983ed16ed05a6406938282b328cc1fa8a3a8197032c76181551a4d032e0ac8169195101d683380399a4e11cc82e4019840a00e4053936f1786472c03a8019016a02c410285f50196076c0eb83ef1212242a065c85d10d6217c428818110c901d60338069115600d471a8850807301d41238d47258a01d4ad582470dd60dac1b68d470072398406588972cf63d9c1a6971d05ea0c52065c0751a8e56ac1b68e61048e0dac0d583fd040a15542cc80cb0e96109474f85ef0546277c01a906920a6) (q (ReplayFast.packedGroup 6 0xff42028fe5086e413c68f8ebd02aa32c20c0cb7101c22dcc01a81810b2a201c39490e7102a0a8a217c01900de05a41ee841d1d1e1a3c0c2842700560bcc3898bd7003201bc3fc8e8f0d060c34217822b15c605644eb442f87fa3a3c0b6851507162bec1ae89d7085e415c8279051209a3ff465885970d32165460c430d96e22dcc0c0880721ce2054151830c885f10dc5d9843515ca501c5ea430d959a0f8c2c642a397de1a6cb0b41d78c9a192c7e441698ff2006403781690eda075c211866f084200a422681272636351cb78918d1366190c0e5953701120c340568c8683af1db40b482a3005601bc00c8e8f0cb256ac1c5838d05e6092c082877503ae1c5437186e1085d075e28a83fd0b0a075c5b880e1178e1ca421b8cf917dd1dd630f866e8edb00643fc876d0e2638ba3b6c51502d219641c587130572061a32cc6eb217105a6037842d0cde1fe400c841f1d1e00ac32c81690e97091cb9581ab06b505a628a83fd03ae0e7c5b880e116e62f1c21b908108a22bcc079953702d244940e3870f19aa517232cc5150032107c74782a30cb256ac1238d472e561b940d5874b0b42061a3a5c5150856107c40c899b17fa3c7c4db82bd141607043a546598a2a006420f8e8f08560a8c01583fd05e61c4c32c902f05722bec3a381408cb300647478acd030e0aec15c95370e8e377a151c06f0c461aac28a876d00de188c3378019083e3a3c259839f0546091cb9581aa8547145432c83fd02d2075e15181d7209611f482d42a3a0c20a8c8354169ac2e2b341f181688edb01bc311866f083e00ac00c871321760ae457d91cb03563b8a3a3cafb197a1a8a394cb7101c22dcc21b95fd030119de00c82b915f6472c2d091510b0519be347958e80df006403783dd0cde1a04790841d0cee107476784d68cdf006433786ff9e421a0639496a68cdf01bc01592210032141c33786c31ca21b2432f967b066a3bdc1629719024213aa337c42907ba141c35d841d1d1e109c21483dd08b219bcb3d85a12e560cb232cc24b02851506372832c87bb01b42128f20834720ac2619377101a1502037c1a300de00643fc86590d861a3c380967b07ba1a04224801900de068c32c86c30d1e1c04340879d2cf60f743fc83fd0052108421195e70cfa3b3c0608509200e16e437f8afb2cfe08ac00387470ee91c8e56e8803108e2784391474796e2038457985230e8e23b448747478dde1f743ef880d2aa22b845dd883a8dff38942d046818d8655ac26b8f2109fa187caf346598ff219dc81d8449005600a42118659048e401c052937c8cef55acaeb8f2109c7188c1528dd4834701bc00c806d1e4212a425386c30d1e1c040d1406f8ff201bc00c84e32726048437586e913661134217941b17b1138e3fc806f0032138c33b844d088e5ad40938ca7231a108c6a3838d2de21b9432181cb01120cb49de4677ad4e3c8401580290cee59ec38a85ab1dc119de74783511ede1682271c7f900de006434786c30cee56ac12384e32636113233bc68f0cd21fe403780190cee1134b5a8089024e329c8c696f10c86072a33bc68f0cd2472c28a806f00320d440c34669815a02bc365464395a6504caa285b886a31b0c74785a109c60e2c1c6823d023616ac16883511e4116ae36189670d4a02cc70d44e38dd61ba427144ebaa6e05c40e544e3885e0b44790436da1be032c4e0436586ca0cfc77943658d962d5c643406f803201bc9c98afb02425cac0368f210052140ca3783652de20db436586c3017a12cc0d2436d8dca00a4af3888b0966001ca09817286cb01bc00c972b024201b479080290a061a3c36586c3015a12cc04488a480df01bc123850306ca44547b3436580de00640368f210a2a091c0d5841f0d1e0e7a037c01900da3c8420f8e8f0a060ff403785a12cf61b2c88a80ad017a082412241ad952e2b7457086ff15b505b637781ac80df51bc00c806d1e4201bc0b6419f830e0ae4079416d883e0d42037c01900da3c84372806f1e0a107c74783fd0d4614540a0c18701e61d2433a406fa8de01bc00c806d1e42140c0a086cb0d8602f4259920482833354372806d1e42140c34795e709662b3c902915107120bb48e584ea80df00640368f21083e3a3c2d086e5003201b4790842b0b0500661b2816d00de4dbc00c89450eda05041b6802906d6067c29c85b90bee030428494fd0c850db6037801906ca4dbc4a2876d017a02fc321862306da1c0435d44cf8f76122c97e8d4286db01bc9b78019128a1db40b6836506d6480491b865d09b10506037936f003225140b6876d0e0605021b2c16d00de4dbc00c894500521db41b58f29094e190c05e819e82830dac5219237011d03ce079964906da423c237908081e70504079416d803201bc3b6936f128a00ac8c58b2f22fe0dac0b6872506ca133c214937f25ce1c0c23180c1015e02fc3c08642899f14542268d1302de1c5438184cf0a2a138c28a885d01e5133e28a844d099e138eb2481418282422c238907c899f03cc1b68fd71da60e645c4436d88f611a48524365a2862cbc9b7894506d60ae41b292e70e061c4423180af017e23c21b2c51522fe1134389818686a31c0c47d41ef81da0d5a0b6c01900de2cbc8bf918b26de25141b5868f0e0259ec226851525ce05bc1cf408b83ca05ea037c7f90032022c12396732b56) (ReplayFast.packedGroup 6 0x142435d43dd978a172c5df43a1ac865bda19bc6ef2e1d0bbeb2a82ef066d0a4666994c908fe0a42177c0bd05de24421cdc1951e6e15b21c4d31f06db0f3c488840282a315540a84365a6fe4a1c3554351818209f2193c0ed25b225641ab42379fb208dc68f8479209508de242846b1a41057611b873282a3427c224414b829605740a88e288297391c0a58e94836718940d9430d948600b216bd461248227fa15bcf570822408a152c3f107de2da20d5cfdb0356188c27842a38736156a143c9cb2b350916af284dc846b0ff445941db96b62bcc6b08b728367259c2d5806b212906ae9bf8fdb0852115435d4185a5ce4504608406f80de22920c0c409081633347a4846d1e8d02763428a0080df022405581a4806337b45a691ca80330064018936f1e420dacad5801f228608f49c9918b2bbe01bc04e81ab03661c940c081db0bde0f440c281bb0d46127a0edc1950a7212cc2df41b3acf606ae04e803100320dac9c995df0b4106162f789df1f9a27020c0c9bf25b2572204ec03106d600649b78f2100ff56ac00f8623028101be018801906d656ac00f936f1e4201bca7e862323164e4c8a1824b047a577c15b82b900fe113428a81410b421a8c04e816902db118c0c34169818257420a0c5352c2102761e881bb15e101be00c803126de3c841b595ab003e188c8a1823d2726577c037807f0cd2472c1b2407facf620dc2d0406f803200c41b595ab003e462c9b7868f0cd201fc1e88f4300de06fc27e945280ff4a641a095d080df006401895df2286092c226868f0cd20adc9b78f2106d656ac00f862323164e4c1e883cf1e8606ec416850706a24f441224031803200c437f4051aa6e54b2018c02b00de006404e94fd00fe06141528031238a0144218903b083a10840b4816d13ae09ac0a086851a46317458e8bc9286e2eba0b6c3fd20f240240b689d682d32dcc5b8868503010146037809d003200c403f8051238a00aca7e81851d1e275c747802b29fa061415283fd02d209ac21b90551ffa05b63428bbd18b905a61fe8e8f20f2415c0b493930dca1c542ce816d07ba3f0c26b416da0ae11ac8314169886e1a1466089d880a30064747806f013a53f401581850062471403f8b710dde03845b98437178e426c9208ae3012644f2018c09d003200ac03794fd030a00c481d843f13ae01bc04e94fd003200ac0c28031087e01fc210841d083e40ec21881ab0d060a941fe814120c601440ed8afb045618d440683fd02da05a40d941db8b421a8c83941b387fa2e0414385bf0b72063c76485f70732030413e8fd082832b8c1358093227e295c11585850e8d024e13585cb1a450146218868329fa00ac0c2843f07fa0a94028822b0c6a20340b68169005653f40c2843f0e064ae41ae8add03b50146381841d004a00ac3898f1c80630064747809d005601bca7e81850ff2275c0a0842700320f74037809d29fa00ac0c2807f1d1e06ac34182a5097e10541fe81b320ae3ff48268ae304d61a6419384ef09361f2c3e787350f2600c49da8c350b722c1c52b403184fe115438192e700a20adc15c83892042347c73780d10061014613f83911f5208449dd82d720420bf411a82bb012637d468f904f0382034c640805083670504213801907ba01bc03f809d29fa1fe474781ab0056061415281b3276a16e421b828787fa05b41358723160e40220d9c1ab028201bc04e801900fe1154a7e8e8f0d0600ac0c283fd086e09ac143822b036638cc6134287884e10a41ee8afb050e49f493b84d8850f18ac250959b0ae109aeac28c2683b7309c6128bbf15fa18441d0414187fa0064747802b013a01bca7e818503560a9403f87f90d06050432c838b272608ac15c82ad04d60a1c0ed89d6850f415c8258ffd209a3f1c34c865118b909ae2d086a306d9076e9e8860d0c6206ce40387a9086e34fa0a0c019013a3a3c0d583fd0856129c6ab81410e0606cc817414187fa0064747902f05722bec2d086a3028106ce012802b057219dc78e41ab8d060064015809d00de53f40c2807f0ff206ac218903b030106ae00c806f013a53f43fc8b710d0600ac0c2807f1d1e038421b8180830b091c7e2418181c22dc43778b73248220340b4cadf0366172c415407f80de1a3c143809d0032187c33783dd083a01fc26b409d830a05a4214841d013a2a8c00c8e8f07ba109c015806f035606043a583fd05e6076c4eb85150d0a2fec2768c550a22413a0edd05503f62fd421b8c2683032f1c1868d472e5604140c041ab82d210a400c83dd00de1aaa0c2c169013a0064037845708b210747478429004a1c04b3d86790b4209ac0908afb15a2001c0b9409d803201bc0b483dd083a3a3c347868307fa109c0158515030a1fe421782471a8e5cac08281ab0302076c04e8bd317de1adc31541db87ba5cac12381ab1a8e1fe428a8e8f03b63f040df85bf0a4a308462c859513d9076e28a93b70b7231644f681db038212645fb409d803205a4213841d1d1e1a0c03783dd0d1e06143fc842f2e56351c0828181048e06ac17b802b034e09fc1518f671f820d341588309069e07040df85bf0a2a10741fe862b0a4a33d43518455013a07342028fe5086e16442ca8fa91a3e531c7aa44058dde20ac401880d108e101421b89e71ffa4904414440598461adc5c142a3830216149db85b90a2a)))) (q (q (ReplayFast.packedGroup 6 0x58649498b3c906f2b1c2cd48358cca2c2236dc8270db63fa2414c2190579208e06084a50ff23a8240cc2eb00291fe625284fd09ad1f86ae681a4838b0714a48855a8f9f55b400b959915fd1f3607391a28f9753f435682eb0059066625594b31f7a06540cc8b508a3f147c6bd47bb85d61ab23bac775287d1ee683086511f9d147e1758d8081ab14b406a851e85ab1efc25580ef191a1b9c16a40b79422173c05b47a18f42170c2e48a628f43311c2e78a5a830b462c0c2836b20911a1e1bb86868f271ad4b7f478184ca01da3bac37f1fd11db630e8bf08eb30facaff474b84663fa2343c6250d0d1d1e2968f188e6b175452247338032016a394c0291db91c8e00c87cc8daf006480646818b86291a33bc6231ba9199629788968c4f1bbc8dd461f87b21b5a1bdc01906f50aa615492888b3736343dc429f80460a7a2b8c0c11ac915b637c87588aab175c665454181de358c25a452584622b2a278cd791cf109be1378ed889df1bac4a044eb8dda3ac42ac449f83363032085c2650d0d04262a794f7021604244bf423d9f1a08f4672446b8dce199222cc6451db201e2225c9bb2cea142a217c837005a1bac22c8582884f14ac2cd870b0d2d105e295935d021a27d220ac16f09d50f066b68b09196e00b42aa8f10853b0b9414e438b95e611445b94349984a1144604426fa82209bc6f8434184e25802187c11b06d209044478db71ae6575a186c067014e1e82177c06b00ce029c059830e8553006494e4291a1fa0e4211ecf8d19ee0a0468a42378c3a5c5a0c2c0192e11023e0478348830348dcaeb41598b22295a0a8c4392e1d04ae1c582411e1102de2e18a0e811f170c2e68a9480ff28d452e406f80de5bc200cc07f14b2006203fc159011e1a0479080b706d601fa05bc1590e06023c05b8019266a1fe496a86811e42467c1b4918d05de4ae4095867704d20aa42b692e70cba47d42008181046d04ae0ac870300320da496a82ad0751023e0ac870302564dbc1b59143231608f41de8019011e25142ce842e811f04ac0ac870306d64dbc8a1823d23160ef437682912b561fe405b8735134a0f0415683d50e2a1aa40a8808e8257056400c84270256097408b849e825700641b4842705220564381873504d24cd43fc812b0a6e0614755429182b202dc2cc852b023e225ca128926835b06b42088290849702b428e415982b200641b496570e0a467c39192d482b31fe405b8019266a0da4382842704960c3408b83410e2a05bc95c8e5f02b10d06292870506d24cd43fc80b725aa0e9411e8bc31afa4ae4521808e861b0064213872904971c141b49335016e047c1d4826525aa0ab438a855502b106b66178be7117d06ae6ba84a70b7e16e457381bf255e136a0c2c4170e160e9c20081ed03564d920acc08f2ad60c3205bc185016e4dbc1b591432bbe3c84ad59393047a00644fd824a816f061400c836923ae467cb2b92d5047a092c05b8e2f2d4e14544a08f210852067a05bc18500324cd41b4919f2cae4b5412580b70e0a0bbc0ac91772ca21c4c33b955d26a9056600c8369030a467c96a919b0e0a4cd48eb9657047a092c1778515089a02dc11581050b0a06b40ac96a712823c84214839e85df001c2b891ca82b3585c115868302b2305cb0b883b0fbe2202125c7050e45091eade92dd038d040e1a0849a816f061405b801902060da48cd92d5023608f477f96a712cd02de0c280b700324cd48eb919f23364b5408d823d08d6259c22685150b4213c40cf40b7830a4c6c0938e8f194e02dc11e8247071a278c30f8540830b13bc9b7836b2286462cad5823d04960bbc6ba8019030a1c2c4a0844b22c6189c973841507821674b70444b89de0dac00c914326de08f40c289410e160bbc47e819b07aa1aa493542ef89de462c082836b2b56450c125823d04564dbc177844b0032097477f82ad0c1a188c784887d0b0a305c41187b7107620ac3ef880d110213b4319444b89de0dac8c580190e0a1d1c8a1823d2b560bbc9b789450e661454973824b0896067c28a816f07520ab41cf474789de450c8c5823d06d656ac1778733003217bc38281050e6a08141d3800707d6357a399d36f023e32dc4b3917d0031127e1328269093d13be0c280190ff21ccc277873300321fe420a8ead03091cd6a4c80188e67109c20a8019030a1c2c1b493350206427c12e812b04d203f49aa94a91fb6160a20ac18500320da43fc94692d925a1a0c2c73300321fe4382842706d2113439481170a2a105411e87350e2a0ae40c281868e6b105411e8019084e1ccc3948515022e1fe422683690e0a05bc1d482ad030a0e7a394c72925a91cce00c8705084e0da408f81250752099420a8007055a061428a8d168e531c141b4872387520ab42d0887c8dff3db40608e748cef0b1432cc2ed0c87486c1d1462b84ca09a47b6461f8dce188ca1a45ab9b3638dc002458da46e53aa2b8cb97074915b6a398e6c89df13bc96a4525855a4b52277c23d26c60974134800725ba05cc755849f8e160da49b18bc3295225041de802d0852160a081c36926c6097424f8bc304d200a408b853702062514ade44a184d2126a24fc36926c609745e1826512ce250224dd5bd295216ea24cd09500d6259c724802c88d72f0ca8382d088ab48dc425442fa5ce5b82213d19b0031105696a8018880b) (q (ReplayFast.packedGroup 6 0x482a1c0c5cb186e31545af8ae90a461bf4307868524820e043134265803218cc2ce83570dde09942e585c5162a31545af8c4710c2517c29986f7100e175c31790e701261c72319c0190586172c58a8c3718aa2d7c57486850a461bf492082330db60e0640783810fbe152a2a1c70504da59fc34787c10a8602945a187a30cfa44e422b8545256a16a604085a88a8b44e43c184dc814b0afc3d18ef52cee19f4052841d0e89150e347967b0b0a59fc136870500321bbc22a82bd0456150c0d185cb07ba30dc62b8b5f06c21be42a245438c3a138cb3b42bd8cb20afa158c01101460af42a182b08b57162c21144ef8f0216742d584ef0c5f16acaa196e126fe10122d5c6231755150e61286850c1e1bbc3178807101a20ac276d0e7183630947a993430dee13ec0e084ed28bd13ee61286f71022439c1a48c090ca613d490586b504d61d645df42b1803230945a28c1b15fa1a14430880721ce0ac437b8a811ea64d0ca2f819909db175c99c8bbe8563306c604858b05610af600880a3057911561369602857b59ec2c2967f00321bbc6048b4518360ac415e84238df21774b4f95f6857b1a3cb3d967f04da3d4c9a1808310a21e9c46688eb029e190a158cc1b0bba1bbc5398a530562304c9a182bd2bb10ac657e8233183606645df836109ea211c40487ab0c664f644f5860d1c62309a085c6ef09860e140d14011814613b4051810b00220e8400c955f1ef63ddc0e084231f0d07062ce93b110fa0ac415982ad062e05e40e0817a88470e0c3428bfb18aa1056288934487071c5c2c488e30fba2034575924107050e8613680192c063dda1b7c5910a4617748ce40118146042c0088bd7058616741ab8629089a1bbcb8785150a850b0e377882b104e20343ed81710d0a49020b8cc3d22d23092008c7050c521134136967f2cf61a3c3e0858517ae00441158ef50d6a1bbc41581a3101a18cc3698c0918361774b7f401184da1f0417b83931de2249c1d182c302de05c477a960321ea3344941849b1b46021c1098010857b102cafb410b8146042cb3d84ed06ae00645eb8b9d05790d5e341887c857b0064377826590565c3c4068b1d10c22d92085c0a302161674136801909da16145ce82650d0a2f4c61e96cd184909962c28b9d0dde2f5cb87882b14ae20345a0886115f1042e31480a307421674085870504ca0d5c02983a30ec64b6415e43578e0a1454314844d058a0b0c1ab8371064a0e7a1abc2ed0e0a18a490d8af5055109963e0826500a63bd43b192d1057b0aa415f42658f820b1416182ed09f60d5c057826506e210644334265815e13ec9f18b97033a251457a873f181e1602085c68301460e843db8019142a18a422686ef0e221a3c085816f240605c41d183a91a1213b4132410b81461a3c34183a10f6e006450a8415057a08ac89f836f02151056388961f0cb109962d582652e1e28621d0c4150e260b1417687052c3e190a132cbd7227d055e33492d0821718a421a8bf2814726940858423133618a405183710b3e1c144ce906508aa41da051c6290216108c4cd85d50e8e00643778a210b3e1c14b4683a10d06028c415880d04ca00ac297866d02ae155a132c1191bae2d0c132940507e91d1e08c8d031342533c3a38371264a354c65a47478a5e00ac00c8a210e8e028c2cf968d0d06155c2188d790d561ad4377882b2e1e2034110862f0da65bfa4d0c1191bae2d0c5a38c8a933726844cd41eba69252cc050935917b607ac6854423884626962cf8705134719947408881968e22024d0c59f0ab2099474045d58b3e59ea211c6290216006450a859f0e0a5a34b3d8683133a028c211855704ca32da211c6ef0c5210c494f8447188648dc21183710dfe2d9cb8786811635028e2ea80a2933b14b41d093872d9245f24cdc59f0c52382c29e4987988644fcb878b6704662c6a4c1cbb51f651df62968c0e8217042c314877d0c6b048c2cf89b31d02127411d82e11391042e08586832d19042e3be8983021608ac8c189b30dc61bac29890f52c7a10c4067863515ea201c1f590e704261c84463c6f70df230f2132c2650ec5042e2cf89b31d021b9c37582652926231c57a93370216007a4c1c1230b3e4dc23bec6290e6b58f44d9929f196d1b6e37791f08d0308cc540877d0db5028e39a8681014526062528ea08db71bbc36d4577803215da3c0c3730f0106660cc801e92f3172c52b4977a7e22d9a4b9c2c3058e09a41ab91192e1925663848b47074d1a5e21b8aa48a6b1c2c39486970a6a00b2485cb331215253617096e2928b09b4961921b19424832493c2691f75242e20094a9017e2ffa1c1c38316c9196e3848369149203f4b0083a70cc2199c32d96fc921335cc98248fda3520ea247dc0ab2dbd23e61b487091492580407e865b0dd923de011825291e35c2c35886bf1f35234e28a8629089a2714658908a835706ac01648d185760ae49be48cd817a3afc123c2470745231e0918da3074522fe0918be291674b047218236914b3afc1d192dd02f521de43188cd10ee234c463921f11a1228620081d4912f40ac1ef898091130dcc440c265075121ae0419403275d21961718caa90bf095410c928e880b1014355485d895200b209cc083202e32ac9be93af038e0b7c17192d301f20d6409c84da90a305bc0b893ae83334d6c37381989097) (ReplayFast.packedGroup 6 0xaf6008822b25aa2932122c2450a29091e3778437034506be31481af045e0a5414d82311586176c68d41f78e0a07dc1d142219f4a0a84675414f9f3e0a84671410d821a3b543ad8cdc821b0a54141829b19e10246013802916223a342d040118122043400c896500225a9c510410d812202cc0588965021a100415e410d8022024401080190162029c104941d025218a405a806d00ce009401194450a3a0434224885709b21314491410d821a024405a80b110c6053c2fa9670821b024403680b5016601ac96086cb0d5d0246048810d048e0b5c1b8801100323e14264822108aa101c2078b672abe0dfc4bb86f727da58e499d884d09220b2440083d5032a2d642498f7f224d0b5e00c8f76857b09b41d14247821a02440088019057a0dc4992935305ca0fdc123801505ae557a123c26d2cf61a3c123861d0ae6527a16bc19112cd0af600c8f77012108861f08090821b024400c8b9c82171f040164103821a1e5a06aca43097502760de831281230244081810b0032027406a84c9065a0dfc2c9838081ab006406a809d0122040c2cc852b06ae155c2188c4312e1027604880d50206042c008822113ba280c04e90a6844316641ab96870862310c501410b80220064b3d868f0b0a166408586ef00320cb42c2826d002210dc7c981a2821718a44da89dd1a72042a081c0d50122040c00c8221057a13242e5832c857b1c1400880190b32105c15684c90b9a1532156c665110220d2110c103044200445f6422180221664295968706ae10c416b880721ce20546228a030d362802081c011003259ec347859917da040c156409181aa02440a7c2210e0a004444480190c5209b4b3d868f0b0a053c15e86ef076e03d460384c8857b0edc00c95312ca637b412a80830a8a19ec4458ecf22ca2bfa0a7c011188a0044b3d858513f21bbc21189e8812302440a741ab876e28920a7c0110b4259ec1c18434812300440a78019012213240d583b70e5506ae29486ef0845024600c862900221c1444484c90b9a173c2a682bd106a06ac24a843d01222d1c688410384da580cb0083a30ec6040c650414f8022053c2d0967b064a10d20a7c0d50e0a053a0d5d36b023a06aa0a7c52d0022006437789b513d227e4501858b084617342e78611139e26240a789c306c213d4424963f045608cc84c89a68a530edc5a742bd876e28b206ac0d5002200642a185290ade0cb426485cb057a0dfa294c52901a9150e06a8011003214a42b785430c522fb43428d39066d150e2a1809d13b216444bc456f8b3214ac394855706c630ac4b387d1083a1014a2a452984da59ec347861d293e20bc2b7876c81ab035400882470707004400c832506fe13241db85cb07062d3a1bfc3b716c90c963148a010a7e34e44fc89e917da194a156c3b7109503560088247086a0354110c2ad0032132400c801104420ab42cb83b703f22d645a793730fc62c2a156c019002208842f789df13f21a14307801100321bbc4f889b513d21c14228852906ba0dfc19283a91f620ab485744c9876e2d7a110c543044213242e18a010b2e07e4add44c993de0edc5aa443580220064465432d876e2d1206ac011048e1c1400c862901aa16a419685a90e861bbc4e783b716622cb43958422865b1bbc2a1832d1056200c3e987fd0a2210d42648491265e175c302858b0b2e27922d4c5a90b9a17463688b5e8b53273c2a6c3b7166d035629681eb26921ba45ed9123074e03548cc4543a8622d72196cb35076e2732123c7052cf61a3c136861d0cf21b041d483710dd6527c28392b500321684a9e91390ab6043419692c31bda0c2c12341518dde17440a844fb8952575a277c40b26e913b637787408023004405a80b30162029c27784ed0b3a22dc58144ed8022259400884ef00321bbc46d895d12d624fc48c860f06c214a44a98863125a172c21b84ec89df02d4059806d004a01ac136967f0d1e1174961867a874310dc1d044ed8b1219621d0c6ef227e209c1c2880b0fb615321c1c4370ca50e063428a56857b1a1421b8336833316440d140bb8c66238a051c3712649004605180bb0022006421b8f7a802302ec21b81990b3a0af41ab80bb0862004405180190dde30945a286f707422bf4277838304d65bfc3388380874330943078c1b0466438c7f488072686439c40a85330c5e1a6c6134199817610dc0088199057a02ec21880a318360e0c604858b09f61fec2ee95810c0a56cc5294383984a1a147a984ed2bae4fe440384f7274a14741158fe28333028c00880bb057a10dc00c86ef181230945a28c1b15fa162c11990e3100e439c2118c1b26863d4c0cc8e628703183c3ba42c38a46587432742bd817610c400880190c521c2413687c12cfe1a3c1328455057a5814b3b82b180560952132c0a516861e8c33e913908ae16a42a2417198122d1460d8afd177e309c27a8361059e211c3d589ea8177006405d8171173a0064aaf81c11eed05c605d80a30e2e00647bd8f8707420e0c342817118a902ee05180110562150c13282c309de16741ab80bb18860cdc62e40bb8b3a21f41ab878100323d4c2e580830382234462a8b5f1f820f7441f860f045602ea161c01901460ac4008854307020b0a32cc5230dfa1b7a329c5910dee1144321c5dd22e505c661e81710b2218ce3eb87d921ce1ff4313c5dd2c46))) (q (ReplayFast.packedGroup 6 0x2a7c2e28aac8707170c2e58a9c848308cc0cc92d50482466c1b48011023e0e0c09582332cae1e821c1c34b092908ce21a812b04660e0c2624233880e04ac38280110c52167c38a84c90466101c095801105ae13661da965289931c142cf871504660b5c05b4407886a00441964231880e08c221ac12b0b9610d420b812b098b004476844358e0a10d438a801102560c9431484c505ae04ac0088629076a08ccb2944c58b9e170c26282d782460b5a262ca0f046708cc349443582560044192859f081f10d47684407876a0ee44d74231932a0edc53e412b83321c140088629025608c41b4919b233e32ec64892d5022e00ac203840f0e2a44a4a2586d5069617bc574821319b2424a207d19b25aa32ec01581171922467c382859d1afe0e841f5834b081e30dc10995670df21cbc3eb440f8dde30045278c0b07ca5762203c199025608c465d83690e0a101c96a8c912336467c8948715045600ac08b80110c521a4c36a834b0bde210c20785912ae9103e34183691f222f3c1d48c270cc22422203c199046204ac96a8cbb0056466c08b81050e0a00446bf83a107d60d2c2ce85851922467c42192c90a42101c1fa854912762952203ca53181207d49cf43f5a732102c53643a186d223f46bf435d8b0e101a164c2c9153d08c6118812b06ba0fd4382859d0e2a1a0c00883831d822a7c1d08a7e87eb18a4008870502560d742ce87150d261a0c11883f5082e16442628f77081e4db49d887fd0cce52ec2eb857a898b105c2c8868314ad0fd6008868315062a940acc3e102b10d76118801106ba0e0c7608a9f154e559c3ed8ff486bb0d741fa84c507ee0fee1da8b4e87ef18ccab343f5882e0d721bfc3b516710d76008835d0b221a5c05d8aaa86bb00443778a7915360f842d542c9876a2cf2118c12b0e0a0044314859f0e2a1a4c1bf812b0b3e18a400887050e2a1a4c73d868305ae048c1ae8cb722fa155c5108431059244fc559823116bd0b2638281990256167c314801105ae1c5434982331cf6048c1ae8cb722fa3a04129866d07ea0b7c2ab907b1d1a107c9828661114a22cc28a85ef05920434074921b2d420ed4205916b0a310d7613887630f150b26095862900221c142cf87150d26066416b81231cf61bbc7408cb704a61bb48be83f506ba0fdc16487190f6227ac54842d78b3e3aca095c543064a066496a824106d21494727919b077a04ac26c82d70992041438283fb0e2a16141dc86890a510fee1b480110c52196c1fd911e8a4b150c26c83250332466c96a812b0e0a168435187150a4a23e22a1c011064a066496a824106d21252294d0b113ed13261dc89d485af0664192919b25aa090409584d905ae1ccc08283690e0a14a472784c90e2a16144a083fb040a150c34490b10cd6280a264d2d50482466c1de80110991150e1dc89dc8a5300442d842d7802206648cd92d504820da438285a115de0b5c38a865b0a4b0c3c1dc88d289b300445598199064a466c96a8241002204ac26c83bd045604141b487050c522a9434b89990b22153c0fc87dd0fb220343fe92b927b22c849ba8ab91532340455744d9a3364b5412083690e0a168416b87150cb62a9434b8aab061e430c9a244c98cb60fec62744078846101c9d0412b864a595c0cc83690256466c01580110fee125638282d68927124c53d40818102030a249c3b7132511561dc89ac87ef0f641f08a7687032d7c2e58b4483330664314822f86d21c142bb83a88333066411783810347004438281a30b3a1c541fb8ed1086a0e0a1fbc68300220fdc22a85ad076a563459e445580221a0c1fb83530c52095c1da83e31f4616445a243e3868a2b2a0d1c3530c52095c22a871507c6068c24983b5158a2cf41a2957d1f45124e1da8b0d11ce2b120d1cab30346172c2c58a9a87c71a0c24a849307c613161da8b0c892b1a0c1fbcf9d07ed115622a83de89272acc34483b516922bac59e44558b0a068c34483e3086b172c20bc3b516890f8e37783b5082e0f8cad787fd108e209c7f486270fb61b644768b38882f2b045758abe87ef1a5c89f41a39da21bbc7ce81a28703066438280110c52167c38a869306fe00441c083df95660e0e1da8b5e8703066431487050b3e1c540088693046617bc1a9822f04ae0e0c2e183810bf60f7c55743818bde0e021c1c1990c521c142cf871500221a4c11985ef06a61a0c117825707060fdc1da80f507bd0fde7ce913f0862155c2ae86eb0a5e0d046eb43df8442442c6d48982870717bc314801104ae0e061098fb4845f0044117437f8a561e2c3bd42338b3e39ec296938726e246043c5917d1d4a542a117c22f0a4a29d2117c22f04662a0a1b0c3a923520e9a1abc36925aa497c1d442bd8b9e0f7a0ccc2bd06ae0d841bf86ef0c520ee44d389dd17da34e41f1819886c30d5c15e836083471a5c0d18aa486c3004455989990dde165c53a8ed10d2e2a941f181a286af004415e832506ae0d841bfc3b913f10d8600883572cae0da438283b90c5240d410283530d12269c1a283610f6a26244c885cf1e62104c5e7873907de280c0c289c286c32024ad786310b86173c3068e9712fd0d5e55996571e5e1bbc4cc88bb040a1c14314859706ae284c7328aaa86af166429582a91e690cb619683b9076a26c2196c997076e29fa192c01114990b5e1d38d1d0751) (q (ReplayFast.packedGroup 6 0xec008826518a230ec31a80a5184231642e5809284cb004401d82cb147e0b0c052c70504da1a3c3e08265014a08ec6db926711150b2e38280870b3e268a161cc51187630840498c58810f00ec1778249010e1c14348959505862224b7696630e2a249c30c86e70cfe16846d6950718f20f04200408785960bbc01d851500ae092438286912b2a285c44496ed0e2a1b0cafd86190b420d3c043802d1f8239dc24f8e870bde112a165c03b05de0b0e38286912b2a1c5422185a084a3124c1da845484670dd460e421bad2e3f0c10d421d8c2e005210dc9bb09ad06ae23190a882e31bdc180414f899e2e3a047c753109a13d203fcb0b0fd206aa037c4a7029d014617e8ff6807701fc1ef807f00de103c028807f00de023c5ce803b034616742f388c10c8a10c4759810502e2086c20b85910985086e2188aa5155e1644a8e41a38222041c20b83b507f608745b2410795562a9455b80938b220872047c011016d01be03f80510e0a00442cf8353173a02dc01d8093299e084c2f78107011e01ba083c3fb076a162c1f1904480df2aac0378a82816f55c45b1408f811e5a0405b403b8d1600ec08341718e0a14cc6b8841d0afd04462c8858b06fe2a6a083c7050d165304a6d90d90436033c59540938a5a4e1c2208b4709d501fe028870500fe08b434882bd2d1a1c542c281070b5a1d84b228c1b186e094462a8b5f162a11440888eed1ea6171462381a30d86024c62b801f05e60f741679014822330dc37c8c1b02e2175c10982330222315a119d2cf0346459c2cd4171a9621fa4b0d410780a201fc348968d045a041c2e58f5317ae4d0c0d1801f02e1041e028807f045a1a4415e87050e2a5a34083421d8dee17743a9836f109a1f9c39087ff2c45044630982c2820f09440838c2506ba30f2083c251173a161410e85d70426177c2ee85e118122d3c49c893d160a0c14289851104662f7c23e81a309864ddc61f810702221b6429386b726620b3416543058dee59149e5891508162954a04942b158e30fc35a849884671774109850d0c0214445ef91c508c2068c3618c3f0d6e35348928f88843b1bdc31c41a3a38a185c99381eb0a763b7a03fc01118a2014403f967f299e004410e801100a201fc2ce967f299e088418294cf002230842c8801118b21bdc41d88031002211c0d18c4b0a66517c31785d72c42316a0d1c4ef1c0d01fe008807f18a200440d1821d8b9630820d5c84d0fce1ffc31341a38022068c1108305084630ea0d1c591180501fe0088c5100a2175400881a30b9e01fc29689b314cd01fe2e1859f00fe17bc6148c492c7a30c42c58451137642a20d1c011060a2d8c61d806f8de616aa028ca4d03461c141778691057a1c54b228585043a08cc0d58b17003e0b6c6d6863f128204b4120805100de13c42eb8bd70ba20944a1c91df1fde32c216dc0290a6e242c642423383460bbc10e87050d2216ba10ec7050d221c541198ecd043a110c33f805112e5068e38282ef03461a2ca6094db057a436410d80cf07510af6382868b29b65304136949b0f82107476f41a3834617420d5c6912c8a185c16d83711281068e52682ef057a1c141b886912c8a109c4a086170dce286c43e8599035604c42c28a15040a068c1c184068347185c30c86e7074a0c949e594390a1a175c2c1845f22b602bc8e58c9d0345109e177869110fa168415e837105de1a4443e8585142a1c1411986e70c2e286c07a8325833636b216dc3250a6610d215ec2ef0d2221f415e85990356285438282db0706200c42384270a6651742eb84350ebe58844c244358d22591438286171d8e163c9674427864a101e3af8803108e261437b86b708161c7a16dc2ef0d2221f415e85990356161450a82050e0a0b6ca2e85d70c0e200441d83a598d63bac20342db85de1a4443e82bd0b3206ac2c29645142a08143828325080e4f2ca1c83a50c7e250412082da880f1b0c378826b18d90e960d593cb2872175c62f81310c3204fc76f8d0505b50c9634896450e0a185c76392cf1b6e090437f42bd85de2854348887d064a16820d5c1ab05790e0e3798a28864b1a4443e85850466185c19280f581ea594c2e185cf106103d62f786c301ea5a2c1c186f312ee31ea1c1c4232d1103d62f7820507061bcc07a8c688707084ca1c43258dce541c250960484671a4443e82330c7d0bbe0088b2284a31bc43798b44848310fc5a342338e0a15442208e5a84431bc43798b3e834722ac6584199a2e243ca0a7c53918e64abc2dc412b8fee3982039c27329490046039812b002218a41b480b300d61c1428d830d0aee0e92039c1a3025606640d780730c52004447b82ef0f7e053a0d7c0b5016602c403680690b3a49b44b28bd0834701cc3148011025623dc0cc80b3014e0d641778893285e068a0a7c0b1016a17c431480250892029c02c88f723ee06bc0a78221287a10dc49240738c52004409588f7033202cc05880a70dde218c2cf9449084e2594a1d835900e608cc26c883b0fe60ed443b423390c618a447b8009112a224c05b8680833304ac01180110c520c9496a872304a105263828148830309c43b1412b848208cc0958181233e3d4a0c0c241046606641b4812b0e0a00441c18181080e2aec52192372bae2f5a203c3b9112d060646f8a931576129c0c0438387060ee462243838706) (ReplayFast.packedGroup 6 0x3434809846d201503d6060923a8167122c2388d20814f0db419993208123072c12c81c880ff4b9405e807280f34e141e84077948612d2039c0e906b101ae569959a80cf072c0e481e32d4900ee013825480231bbc4c34009807605240048011035e00ea008c009007602d405980250022019c039972308ba31fc01d800900ce029c059805900d60c3403b407391aa0ed444f406780760094033870904da01fc048406780e600ec05a802508ca024401d80b5016602c40538067004a01a4348887d0a3a50944b28ac9088a548420083bf2b2a18fc6448079000e06b2048c03b0022258a039c5d500e501fe30a868d2ced01ce03986912d1901ce01d8863002224dc4ab894912be170c03f40098012052401d4009807601ccb9180b5016601ac01180090d925abcb48830d049d0026526803b00e65c8c01086912d4e21f43df896502522884004858506c603d44ae4077814e02d405980b128da008c4538355049e0432004c0090162029c03380690406215c7298005038638fa039c03b002221b41db83b911aa006444f403b80e601dc01d80910c2a17a2048c07700760da403986d50122097465d8576812300ec00c8011156a0ee44fe4081a66e486c1894077807601cc04080770122045c0928369277e1a2c81e935e812300ec039808106d2580413886150e120da4b4c80911b6e536a040c03b00e60da4b00810700e600ec03b8117022232ec96a87a3024a467c384836904e6001c09592e7225235ccac7839f0a2a197427e808109b904ae96a8007233e0494384866722521c4c0bd89cb04810446117803a820f00ec08392d506d201cc8cd9601000e046c384801906ae595c2d087150cce033c18785a12175041e01d801900e61c2403b81070cb616ba083c07300760da4b0082710255024e2e99172810f093496a407380e600ea03bd19b007501ce382801907424b5201dc0930e1601dc01d87150b3a293201dc093010e1c2c01d807300ee1a2c0da859d08d607041348e8b06e22d1c6e3937f083a1914083926b037605ec1049668820f3a2cb26853522a207f4b3440b78a0217d2049c0870126185438481b5007601ccb5794db0d165a641218b2b0b3e001c05b9379088a459c9af841d2b2e041c2788ae70311041e28a887b029d02de30a8083238a2b24084810117e1024e01d8077010e024ca0f81b504ca1c1438a859f17ae068c1ef4093822206d401d808700e601dc3828713016e024c199835925a6545c057816c812706d43828077022200ec04380730e2602dc049927f1b5201641898e23038d024e03b81b50076021c03988fb0126347438281072c3e4cda083d63d289a041a05bc6370c7a09bc83d87c1016e0ccc1ac88a5080222fc5ed83710f86163205bd37d06220ce447d840106e20b8405b92e2822306d401d808700ee08cc0d081110e2605ec00383a2822336a438982770745041e28a810709060442083d0e115662a4c0834277812609dc06084630483566c0c34233810e00ec03b863d04de0e8a088c1110592162455340b7888202da0e0c70b06e6507c121868b038101ce0398373068201cc1b9803b010e090c03b8705038309bc1d44073810e08cc384969900e616740da40738382021c11986150e1206d401d94db0d165abc595800700e614549af916710e611148be8a51083a17bc0a7c213029d01ceb57870929b61a2c595800704e6185421f824117e204244ac8d7722620404039935307aa05cc18589cb0a8a31fa0e0c087038206d2134c59d1d6506a60d48efb0352368471d42338e0a01dc11983710752504468e83ce846701dc0da870504d208cc04381c108d6191431f80b7179a05cc104911a84d3130413482772c3d08ce04381b5038208cc38282ad06e24b8a156c077010e06d40e08233167609a40b98a2700b109a626082771d7508ce03b8087036a08cc38982658e0a471405b42338e0a070405b8bcd1d650296052966e816f2d1c05b41c1996e0702104c007172e0e8a0e0c59f0a7a155c2208dd6836b01dc52641a181261162084d41f005902de01687c11a3a0e9a052d0ff08e611fc83f40938c36090c3224087802202dc03bc08700ee08b401d808700ee024c38586912b2a5bb438a86190b321112049c03b010e01dc1248fe300ae1c2c34895950126598c38a8d05238a10c42c282db190a472c1fc8e8704121e544358131046622ac0d085d12b8e25d44d588270e321f6c08481b512f501de01d808705de1674b3f887d014a070403b81fd03fe099431796e12a864dfc28288b7136e546c9368269037a0e8c190831284cb2dec45040778f0205ec0bb82bb05720acc1de831100ee0e8c3178320814b59fca67859d0e5202944e58b0303ce081c029812f107d09660f192e4814b04bc0bb40938e1616641b1967b0e52533c1568128810f00ec04980570492021c38286912b2a285cb76968d2cc61c5449395210c1a1b9c2188d052a0e0fac3e082590b0a00ec0528c37187a30fc5a78c090b961bdc35b871f108e1f642a3854f0d9a267c0828a5526d2126a052c6f904ca02943eb90e72416348c38f42658df2306c1358c250692482c4098654814b148c2c288e30a963d4c0828f112131024e0498011014a314461d8bf7182a105461040a58126021c2ea859f0e6a00444ce8c3b2c76314462c8c4b00ff162c03f4093810e))))) (q (q (q (ReplayFast.packedGroup 6 0xc7497a8ec318723c5a03ac12100fd01367e58289204d00f6025803300ea48541dc8055009600cc0458035022e048420580a700f600f426092d2807b102c05380e9007a0a0c1478ce9198a021402680c7192500f620580a701d20ebc1dc8fe719fa3c0c75480d3007a01840ec91cd23a6013464c8fec818f076403083af07720ca41478d591966353c27480f7019a46f2053cf3b051e335a045cfcb051e349a02ac04b2642450c02a830706a501568c5804b2a460dac0198055204e3efc1ca832901162bc41f991e3273a078c68c8eb902aa1e2406391eb1bdd022e0258033231601d687091e315e10156025803300aa03148c5840915e210447e591e301ba0a2418e8d2721be3b0c0658dfd1bca263c4e981df22fe1cc40ff8a8b239205c413040558096548c8c5836b15e24e74934404b87fa012c1b5807506da01549c989bf00b213040bd407580aa26fc0b48ced2cd1015602583fd2286462c4df805506d604ac0b3803300ea43844cc407584be029a025c04b137e0162025d5890066012c19990e11505012e0458402806700cc4df833d2e06100c02c808a8067037c02596ad00ea05741be9321150a3eac5cc831114e20ec4578898b00662bec6938a050416480c8f18275071e3bf405e92f882bb01d406f804b2d5a05745cc83110421057603a80df00965ab4542822f02ba49fc1888ddf042108beb5696e2842329bc1d68a7082bb037c13a8279015a030489586670a3a10248864075809658bc10b952b000e02b4060912b0466199c28e8075150a1b5c12940338066400c1089027173205741d5420b912600ac72a404b81be08bc02582a105360a9c8238fa32c5e54ac05680c10cce147488640df8662037c1058352845f08bc02c8da9137e2bc2117cd19052a33a48d684091a4d022e0f2808b02ce301411742cb80122e141d683af167a006454f401b8aaa006c7c142c98402007a161c3cb20510ab673f85ee853b1a9c87c428b8b4612f2098ccb9025d03f6098812901fa155a11ac1b1238642d20ffc1ff046a0eb41c04235803207fc1d78ed083ff00246b741818e0a0da496a818106c104e60419459027252cc6ae86e90dc236da0fec19505ca0a2a0c0c369213a06041a54139832614ec9ac41158892468a084c3ad14f103ee07d83350f9d03ee9be87572899013e0f98990803b013c9d78e4501f20074655944d048609246b39006803b03ec02793af1c8a03e40fe806901060074100843f0d8a575c52183cd2b824f0a00ec04f275e391407c81fd00d200746d68645087e00b41708108803b4df4197804f1c8a01a49d780f91a0a03ec0fe8195003a16dc57f869125a503ee02793af1c8a03e403480fb0e1a3412084c1a5015602fcae0829c81f7013c9d78e4501f201a4100870d2389013e07d804f03fa185c56a81090e1a4b3a084c04f01f6185c0fe8ad5022a2b4c165813904924f7c08484d10c7a45343878824827303ec50b813883fb0424b91820110ca00b2084c43f09f5013e1668083039203ecb918f2502fa185c50b82c30202064c07f8da90dda1c0c382870f02f2013c351823481f7020c07d81fd03fe04249fc84db288610fc16481c9059e090c12482010322064c15695c3018201cca2642cf8106072426d8cab26fa339c80b84a310de3f040c89006859303ec08493f9087e510c08a82c2821303eca1282c905a60424167901682130b24a12941f021203ec16482d3010604540e481910202064c07f900f0f8a18ec376870f1d650b4e04182490d225124a0f8109201e0454aee42cf810618f410094010f890b268e2843f2bae13dc16442cd810600ac014843f200e5a4c12240fb95a60b2c16491c501f50b2e57f80eb053903eea1282c315a603ec25e42c98d22566c80f9016858704241008691202d03ee5698083032614ec56381c92a8a21040f380fb0e064fe497286ed0c764df2156c7e10d8a424214ec51d15fd0a2e279953884ef170c3aa4273915e55ca138c6f305a509be2ee858b2b0109b69608e4284d31b0c19f90d70029099658c848084a300646d4411180ea094408840a786d6029a12ecfe7207e0a2c6a74049809215d212cc3ad13690886377822084a3122423b905a849f168c2f742418026136a11bc4050b7108ce3809698846316740bb42098c2e05f41728143053a0284b9042058a56166438196870882558a101c00907f9033eb8596ad046d02962b085671dd101ae035859f2cf636a40bc406b840a0824119868f0a5614b4067855d29fe2b4c0358e8f225a029411882510bb20cb2067c2090d1e033c10186eb0aa2090407a83531042337c1e7849c8483082406782030a5e32dc223824f00d6082429785310a5614b437586e715a60902127c68f0432513497942418d1e405c1208661043e1ab474d42418f6608a419d8875035d08ce297852b15a61172117c9a9075e2632104d12b0dc614ac375855115a61064102959b00ce0e7a067c203019e1544a6d40cf8a5e1b8c29586e70d1659dc29886eb0aba033cb574203a8760efa100c2430059070e53d83ad151107067ee85631d4d06ee376913b01fe35e20dac14500b506be00f82f0835b00249c441a3803e43f20d0c21904aa0064a874189a4e615c49f0416d8b3e26cc3718714829f0f249e14149817a34f2095c201271901266518048822334842378d24820f) (q (ReplayFast.packedGroup 6 0x254447f881d1279022e0ca829a808b033c1858cd509a606f403e885912b60114563818f0b6e20dc84a913b047609b4386870f12d20b6400d404592b6033c1858859045606f40df808301163354051891b00c20114486894702ca24d2051c5810e06535c2c18077017e5382022c2430b020c2c02e8063014625a4380861d11e25c2c0dd86bf0d82011406a8177020d03563898e41000e05cc08340a38456028cb2082a281471bdc48d806100c624f406a85dd0786240a045c083048606fc03e805d031a06440458cb51af225a4b3380450146246c07a80d5124103d603088f3125208944a340d580ca017c30784cd087224aa067ccd5037e020c02e806100c6035407a8143019e24744aa80cb0dde0f649a687b10e3207fc2e382531286156c94f8836828701f404181fd031a064417294fb0116090c095819881ff002486b40cf80ba035407a8cd509a61d9c07f802b0052188c25984af085610940d28143061220b4067815504161c34382878c84170064014805d0856297c004972c82ab49fc14a40cf8e0219bc0aa80ce828702f41889095002a0524380837b0d1e390207fc05d01aa03d43b38cd509a606f40df808301fe0c4490e8143106e00b42c084b5041643a406085030dc21874a83858312d209f415180630425050e03e8083045e35740c784b104da445207fc1bd05c60c2416f86a9005a56f487480ff0dda1c3438287010e1e435c7d382bf150a5a8207ac08310b2050c99382e3083e1c4c584844481ab134c04180f501aa256c14dc9210a220a3206ad5f5032a0f34b3a80d50e1a1c3c079428d8b9a0184032805f00c6245c9a684cb0faa1eba07ac08319aa134c0df805d062203d425d84b7051a06540c785032436256c14d85cd12410a6e14d80630a22407480d871b20010a6e030806311920f1448140f58622020cafa84d3037a06fc03e805d005610b420f80450c8a03d40c784ad1072131c061927f066a578c14ac693073d03d620f842b085a00a401595f519aa018c25c80c1017e140c07a81a50cde1ef48be896904fa084e08381770e26084c47041078d4649dc2d08106851f374471086511c1d0a26ae095c303490a0e05989b484f31bec1e1427591ba0ebc44c426191de0ecc44e425f8b9e173443f4259801221e2129c5310a5a14bc121802c842b2d0400c8aa0825303044c040b3876202ca08ec083048a4fe2066d68723060d8c004852b0e0616642bf841d023a463406696a7025208546f394051956380cb578204819b14ac0348363023a06fc2cc87032d0e15fc20e802d1bce0332076c0ed048909469138316848700ac117c62505c6082a10ac02d1ada5bca108c06d10b9082e3568be90d6104a601696a7025108264a6801e82630f9c09841e9815a48aa0ecc53321c906e61888a64836b20944dd848080430084b5a41b3872e0e6482e86631fb905d6230846300560d420b8ccb31aaa159c6a0416782160ee41d789c082cb0fbc17340cf8012033a0b1d58718a5008601380211d02498a0a0c1910cee259c6c08f4b0d5901fe1d6807e8263183c3a541258032042a07ec0fd0ab9045e086810b808e0584541404780122a340b1810b14260f9455985cf024a2a448bf9143154a08ac2c8817515660494548917f154a462c08b836b0216284c0fa8009151a229c6d681310282011a092cab30216284c2e78009151a229c1dd83ed06ce05940828117024a2a943788171026206d454c83470366059c53a41b58b22173c58f8433297106ce1a384e2826304c472a4171956616440858a1307ca173c28b8ab482cb2acc0858a1303ea0f942e78391071a08ac2b58aa50de216440b2817102eb091c55a417180122a341b383ed1566042c50985cf06fa229c86e8a75189a059ea038ab882170024546810b024e0e341d886eb136626620b2d0c327962aca085c009151a042c4cc918f15220fb40908ab3154a16440b281f100661674023c04715550596b8a81ca82c70ec44cc404bae46012a0b0c0092b110576013829e829f07a40a741558e0e10ba095c61d0365042e1d880091519040e34896450e0a185cb918a17264e4b3c15e862b0312107c08540f787e22e8a06fc3d90e321ec430f879f269a179436e82150fca1a72068c6f307ce20ea025c04b0411032e00480ca819b501418a40cb819a032c54740cd80322c9c1d68b6e81970ebc5b740c782c6040a03fc07f016700241db83b9014f2a3400c8b248117390cb13408580122c9203fc009138101ee35980b320b611e4692407584b22702026c5b721c9012e30b80ef04865c94259802c807b14348124033809600cc7e5803d01160134141911d1f5500f6128802f009639c40198d2702c200f202ac0e9040d00f686f8179131d00be02a804b006600f45428fcb00fe349c042807b0196409c03a802e810b015401e8a85009601fc69380331eba0594017812121be263a03fc03d009600cc86f81b5131e0484017c04b0066015401e8a85005e349c8f18f5d21be28240fa8a8a805f012c0198055007a2a147e5802f204e01ec578402f80aa00f45428105009600cc1a1802f03e24bd486f8ec31e2e28bc504898f239a104c09291470f6a2a1c39b876b0ba6274c0dc402f809600cc02a803d150a3f2c1be8f5d00fe37f40a48353271e0bdca10802e80ff0214b2e8fab05ee05d46b5407b81a2) (ReplayFast.packedGroup 6 0x2c6fc8b970ec9002e032802900be0004005808b1c31002e0488073002e01dc0008029078e0204032805f1c2a3adc6fc800b0e06033400685830a6e0694a098b7d1b6a384c300807c801b157c032805f1b16018c6ee86b9011a026c032805f0c9219cc7f88dcc8017000402f8065005201dc1e38eb71bf201cc00b8d8b0102385408985671c124ad470293e50016536c618400b80be01940318ddd001a002c04b80990c9219cc32f8dcd1c2e0e7431682631b861e1c9f191471bd604ec2428145081a323c3a48db481230194014805f000201dc6c580811c2a018c6ee801d09b6575ca338df90122386419d92df0146044c88185671c11028e380864900ca017c6c5808d0136157c0668ff11b9a19cca6b92b881230004032805f005201dc0318ddd28ce37e4045c081012101ce00b8077000200a4040805f00ca018c6ee80c1078e02fc0d2802705ea04049e18d8b1c2a56f46fc80730a0e1a9470486ed0ace1c0c089407380ca017c0614029810201dc00b800100be00a406080bf0a0613fc20080ed01fe0a249e194e1094a1aa437680a30e0a1c0405b896921ae033c1474029810201dc00b8001011603b440b80f500be018c02e8eb71bb2041c655944d01f600a40c58072820f018c02f88171b0637842c080a3195e159c089407389522d0c0a44029834a131c01480f900e64ebc25a40f5866a0c4a076c001102e01dc076921d062503b6000808101e9022e0408077002e000402f936101161c0c382870107fa25a4b4b90d701da0a3a045c077002e4d84045933701fe4f0ca7089c7051103fe040800100c2017caf5408b810201dc00b93610002018402f95c10116519caf594fd1aba01740c5802c81db033c05b408b810201dc00b80010b0212d4014808b21de028c05b80df0255033e089805f0e3638442b38d90816f017c6ff8df71b0a159c49985db1261022e04080770002018402f8da51b4e1c6c1018d98810300044e8801700ee000405b9135078e4f0c2d986ed0bea017c03280631bba030428485050d7a03fc4b44077802e000403b8081019e02dc04540cf8102018402f8063015602fc0c68d9705ca12f420f811c8117000400b80770102018402f80630116365c6d282dd105a369c00484030e363662045c07701160f2ca268009129d022e4a681910002005c03b8081011602b46bc811c81170644000801700ee401c040805f09a213dc6e987cd01da51346a583cd0f8a56a43c28a4322fa1c0438690d7190e22f4085408180ba019402f806309b637741e3888505c20b741618f4f1bf23864889809080ef0024000805f00ca01dc0318ddd05c20b941e382c31bf20fc447f4077802e01dc1728b13052612ec215808a80ef005c0008817031a002403b80cf162612ec3de808080ef053c0b484b900ee352c382894e81eb017c0318de31bc21c6c6ec40cf80ba0a646a5817d05ca57fc991881728de140c0c68541098e4aa2061ce1901231c6c70a408b8f7a45f4040c01712b6033c490401780020174030805f00c6005c0ca81fd078e071c6cb82e105ba022c41e80c315a6020402e8195078e0184031805f1b2e0b8416e808b157a071c9b380912a89030e56884ad228102460ca96510e064e4429986ed2df617ac1b58ad12b71022e0ca81c726ce007425184a715a2223c040808b03ce336c08a88b681174d9c563812c8103033407a4017800201740458017019a5c9c29680f51366064c01682510122049c141800901660eb442d40178116000400b8081232601740e483c70242129c083408180ba063c04080c3094e2aea061c06500be050a00bc1ff011600040aa818f02ca007402e806500be018c25594590272136c6ee833b09fa4b7c6c3801705c6030c4358317106e11245ed967f25510596045816502e701840318913078a2d9a0b2c01d00ca018c7bb8e8512c10556030805f00c60552045c00100c2017c031808b02ab365ca3380d51b31050e6fc80d587de245a045c0d5011607fc030806301960b2c1ec934d0de24a8a095c3ef0195044e1f7890481ff4c0c07f8dcc820f2aec09640d58002033406a80f5838e54340f3877c81ab022c4ad407d80c20194031894301960b2cad1934c8003000403e80d481df0d7c47740d580c201944ad895101be4cf42ed87f10fe6206c426939511fe0dc4a4783d526a60fac1858f6b18ee020eb57896880fb0004041895b1242144403e83eb07e20fbc47f948f122d01f604180d500fa018403280631e4e3c2c78a8339051a1f0c28081ed116d03562698b7d242d011600c919b02360602000c0450002256c0ca8917037a06fc0308063269a1ebc3d88801109e13d449e80cd25fe24ac2eb874d046221c2000c045037a06fc04182f7034e035400080df80c20194031891712a230b49a6409580c2018c3d48095269a241a04ac7eb00c2019499e4001811a000404a809701320184032891d1286032c2e380df0de2319c631811318c103560228083032203bc06a85ef019a256c490896d12a21e4449540ef825603ba06ac04512b606fc041892112360354381895103220174030806500c64cf42ed87f12032206c18583cd07960b847b58d7b1b5a48dc32240d580c2019403180cf12da25448cd8e5707c22362022c08319aa01144ad892101160a4c25c84bb017e00a421581a522fa1ef4067c5cd00c2))) (q (ReplayFast.packedGroup 6 0x185cb9196451aea07ac28a8a17259e08dc1b284b31af24de404c808f02063db401a83fd015a472c03d407f80fe26d204ccdb12bf245f4019408f89665c8c30b8083011d005e00b8047803200bc02340918c4a009c175837701220284af840978d6e316a04ad01116bd02461bb8564811f375c9b8408d805e042a045c5610b490226024807d00ef01dc054408783ca253a042c2b70812102c7a440838b3e4de2040c4c11396054c103807907f20f4203ec081003201f45a54081805e2aa203ec009075a2e4203bc1d70f710006000896e80e700043bf406f8002207a032c0012995018e00094ac80c300048de405f8002474202ec0010f8d012e15580ca808b19a436192df09fa0a145c5403382d204d2017c3af00122e9c022804b0ad609fc004805d00be16745c48591005e462c1c88cc716ea09341f7835300662bc202fc009172a0114025856b00122e241fa808f020a462c5ba405d808a012c2b581ff04fe00245c48bad0b2201745ca859d005e462c1c88b7504560f64123405d8b160fda025c27f0012059a022c3b50109010600d8d06807b3ed41c28e888053176c2f18b8c802f2d64004892e801f0bec17f8f96801b03a4673400b99da05ea000c0010016003400488ac801b002c000800d115200641d788908017002c00c80728017042c004800f07ca017c03183450606003c3cd877126320ebc4774001802e002c00080290596002447783ad16be0ec42b588688053250c2e483e500c2019402f853f262a01f43fa877307d206dc5878b5e8003000444380178016000400b88830082096200bc3e50016005c030806526321da43f5933d119e0eb400488e8802f00642e7800b00020184032806326321da43f58095267a226c00b8087128e0614742894a802f0ebc474400b92b6002c0308063001e4c643b487a9269a00a41f285cf0ee6005c48b804b12c100a6030806312b6003c98c87690f524d3400582d5122d005e3778718801725b4005801700c2018c9a68916802f003c03280630f5a1ebc40d8771263a1a844b480170052236200bc01712c100a6014931912a900a602b8160801f0004446400b801625b4007895a802f0934b57400f8002097c446806500c60f9498c876f0ee6206c007400b802e14ec29c800a802f005c014837903363e640d64029802e175c01481ff0016129c332843d1e7a1664037402980020194031888d12b625b4757800b07ca07d43b98e85100a258401e8608802f57e42dc84a70017000402e806500c622344ad896d1d5e0f942e7876f1d0a206c4b086a10402020a000c009001600a402280090016000407780410b86018403288ad002e230a020c3f10081011647483ad119d01060308065267a4844ab9400b8012002c1b5838d001601140c6918f06d600640148001003e4e740208089011602040fc807681170174032805f00c636ac6da82eb0796290c6bd40898032019402f8063226a020403b81f91b5636ec6da83cb0d4e36bc38d8dbc8103006447783af11390116005918f06d60064000801f00c2019402f9523271a0f549c489bf05d6368c08d8077008a3be46c98211011101de42d83af10a501160fc826080530004005801f00ba01cc022802880e7002447f83ad11b100a61b5839a802f03443f9933c8017002448b800100160ff4030806500be018c9a683ef0f623c4c6fc884f037a3d6400b83db11fd005e0308063269a1ec442787af0fe601942eb801711de4cf427a88e925fe239200bc5d700c2018c9a687b1109e1ebc3f987ad0f32019400b88b9267a59ac45a92ff1161005e1ec805f00c61044181400b8012002c2eb806100c6005c00c827507861bec47f40178012002c2eb806100c6003446282791185003600483ad11fd002e031800d0016005c00483fd11ba0fc480240178016018c00683ef04064012005c95b001a0354005805f00c600241fe8dd9037a134c7a086012001003e34f86cf0e310036005800100be43dc14e95bf001a0a242db8e390e061c14380969712d2003c14780170e3637243288df6802f38047088d910ace2bca007c001035e0bcc11380bd015a068c0328063037e06f40078291038a191451b81ff12c23a140b9400d8016000400680170d522db40de95bf15d9005e006800b2b7e017c06a8dfe801b000400580170052003432e84f729c201cc380824b2da501cea7086a92b7e0a7428a94b327861bb4381871b2d2e02da006c029002e002c000895b2b7e01cc03b8601010253844ad805f001a0354381859d1b5e5054b694081831e037a03bc05f00e617f406a8dfc80e7017c38d8dfa80531aa4000800b037e06f4269895b16da01cc0148077037a06fc0bb40778b3a0032014c1bd037e43dc040802900ed02062fe8e4d10e2053464a407781be03540c793371eb901ce3548b6d21ee003411885ff0c0200a4741887102b649dc6a740298e2649dc56b82c50215005e3548001053a002c4ad8017037a134c5b680290c021044821402981be03540c793371ec5005e00580170e0600044ad86a9053a017c0148e1d0bfa180470f8dbd0b3a078ca0a94e1083500a6005800109ee1aa414e851d0a2a197405694b31fe5005e4ad800d8bba24f2005c06100c6002c4ad80df122e4e441e186f91279002e4ad80df0bba4e4449e400180e6000401483c700be01940318ddd00ee) (q (ReplayFast.packedGroup 6 0x4dc01487930d5505b600485d7080a5bfc7fd8bb082a307242cf800900aa042434881670baa06dc034824f005205420b3c0cb2a81054685f90a308d2111c846410380aa07242cf85d5001206dc03481370206093c01490bf2146341c2c58b94826f01540e4859f0baa00240db80690256011c09b815103da06620a8c1c900aa1754361859f001206dc03490bf2146431c683858b038904de03488c70b3e175c12780cb2302287c59286f32dfe3fec0e291cf1749040e081840502f904260238009164a1bcc0348b950012011c0e4816d143e04ac8e78ba680ab011c1ef8047016e0424034813703920b5c2cf812b0b1617742b690bf0812102c81f8f7903ce015209bc02f0012070a095c0b70392011c09581090b3e04dc091816707bd04de017804702a20eb409b8a0682a300bc00480471412173c1ef412b839200240a883f103ae1a3c09581f503fd075e0a883f10392002421d81ff0b3e17540b681e5175d05460e4804703ae10ec0ff85d502da07ac0ec83ad02a107ae0e481ff0b3e05b400481e5075a04c20f2c1ff14623ad45d08685218207ac5ca41d7839202dc004868f03ae0eb40f28b8903eb01a42cf81b703db2e5422890a103d7162c5d341e583ae0eb40ecc0b7024e01a403e81c90b3e00245d181990b1642fc019906683af02dc0e480470262049c2cf815102462d7c0b3c5c30241054609b8a2a826302dc0e48047168a01a42cf81b7169e1144850858b16bd02de29f81ff016e011c09883f10df6072400481510e0610ec2ce83df0b224e6c13b90670bae032400b80a907fa15e41e4884482a302dc0178047075a04c41f88a7b0b1215b41ef4131816e0eb40e4804707e204c40a88b6316ca1a140b38b4f0b1206b20b3c0090392011c0a880b7075a2d8c21b86fb07e204c4381859d16be16449cd827720ce422c2eb80c902d217cc2bc4151839202dc1d6853f008e0fc41168b5f161a02fa098c0472cf659fc2c28b5f017f15b45a740b7808e0024592802f021600240e481d703b20f845ca89012cfe10ec2ce822d174e2ebc3418bad0b220544098843718862dfc56c908b1762059c01090d1016e02fa0ebc1d703b314fc0ff41d78b120f84378800908462e9a0d6cb6316ca2d3c21b8451091d042601780090211049e01780090359033e00481271751015e3478057162e033a0e4c04700e907167fd8b928187030c12b41c19a1e10ec43e8174837f025c21b826a837735b417083ce836f01a44dd8d9e826f06dc5af85cf03821be42ee858b03ea09bc18087fd0ff60fac1f787ed21ce228c35a81bb12ee06fc9a78b63165204dcaff8aca838301a45a741bf8922434c08141bb96be1774b418a730dde2d8a0dbc0690506167c04a851516be288c5a7858b18ea557c9d1410982122a1a0d6cb87075a08520d3c46f047904960928b44834b0eb45c384ed16ed06160238165801205765c483ad1689041e0c2824f01da0f44375810682730ffc0ae40c78636122c23e84711a5d020e06381390106069424281651985069684285a71e35020e245847d010504e609c848b08fa34da09ccd51090a4232063c139194a11fc06341a3995a0e5c690419b8e021a2c59594da833301f42ee8ba281272bcc0708b5b071616240494197809200bc55341959db611cc772419383b24e220a7c3fd029d063e01a96a0831b428c85f84771aa1062e37589111ea1061605e825a830301a40658103055a05f6081811a82e706d431e8186817b02f48cb40f589222e6c08140bf820602fc9a880f482cf175c2ed80be82ab1644a7b40c79e5643142d390b680d30554381859929425a1c93780c700d2293429585990e0615f42cc86650e065284b3d8c9e822b079c08a414f806a053a0b2cd490b4e35420adc40b20b9031e29581550e061664b4380c724de15fa063c5990a5601a4381808d2cfe26cc0639562823f2dc404b906320da11bc839406daab22d8a034c0690b321c0ca054069ad0e166438183632942116c295811f0f4a01a403680b124da15f20aac2050b3208ca0a7d6a107bd0526348887c828f176c1ef4143804e00ac312802d05d642543588503017104fe2c58be481f70ba41ea83d30dd25c4a07ac0f501f622da09dc0c9015104e66ad848d199104d64df81690a3904ae0048bae824f0eb45b041218196156208dc0cb015104562d185f48227168c0d240178b76005a087c5bd002d041e2df8016820b128c00b41038956005a07fc197002d03ee2f5801681eb17b400b40ef8336005a076c195002d037e29d8016819314cc00b40a581920292063c025018d01d600480748137108404d40d185025c42067c6f10b8102960a3823480eb02cc03a405185a21f2a007c0cf001e376c17c8de8801f003c028408b8116029406893cc814b192c052408b81164f342b190ac81ab4abc04440d18382158c32690aa819f3e5c6e082fb1f41031e01580c6819b54bc00b4097812e3162065c52d002d030e93f911d245102fe2da8016816f0d3416f83110cee2d0a054c5b9002d028ea86801681431bccadb409b8aa6112204cc13f1b59023e565810f15f9020e65f85a71a6101fe1fe808915e6243c5b985d911c101ee58b88028033006400b4035805e2a1200cc08d003202cc01a822d00fd00d605997230c2e59146ba801903d600d43808e3d2cf601fc0418f0c806b) (ReplayFast.packedGroup 6 0x39402380c5015e02b410684492dde18f43148dad02721a2c25f805b016e051434382290d8e0b8400f812f006e018c706805d1f5d00de73590271bde3ae40d8803724121d74787406389ca018c70f8dc51b9e363c32881d100c9018e02e8fb71f1e39643288a6a80bb0bfc11c8281143a023c72e404f802a003c04d80db01ca01ac02789bf1eb9013e106802b08f611bc7b28f491b661124b77863d0c5204e425f8f33016e08e41408f388087009c035809b003600ac00a800f01ca011c10683eb00aa04bc027804308f611bc7b28e991c9611240a68139016e030a021c015001e026c06d80e500d603140158f731e9a3a746dc804308ce139418f81dd1ed2017422496ef0c7a1cec25f94dd1e69013e013800f0136011c00d83eb00d60154097801501b6039403980e501b602fc2338047018a013c0f9805300ce02dc03140bf881a40da039c47b08de180c1f58047004e0244165859500aa04bc03940558056008c02a407383a601cc05f840d1ccd02fe0e980a5081a37a2039cecb1b1238acb7784bf0e79018e031840d1d71018e031840d1f7d018e0e98329073a018c7068e7d1066143c0004063873a0ca40e9846709ca019c0398063000202fc39684511c4e034473540c388f611bc0488f651e923a6479c813d017e0a0479940918b12162c1654067a06610347b4404dabe6013482d8469209d013623d846f2095006e046809b01ce009400780db008e01ac05780ab0056009c09c80532cf61124096806708be137c0ce804d01210056007809b01ce01ac05780ab015a00ac3a8912b0e2a11742fb86e50e0a03cc22481392b420db406e400f8136039402380af015602b40158027004601a400a81210bee003c05196d9033a014c6b6801b10fa44ac4df827b176e06ec1c48fa70215006e0158023004e02ac04d80150242003c03480af0bee028c0ce8d6d008e5b64029811b0196155c056801b1b5a5a3c11988188037009c01186930f46447a007c0150242048c034809b01ce01ac02d8009005602bc22e81370156032c2ab80db01ca02b42fb86cb137e033408d80c302ce060484381af023e006c8ae80fd0716003c56640fd80923e54b508b008037022c00d80492d422c040038f9480372dcc48786850035022e0448b7315e6022c47040c38056009c01186911dbe4c9cb4740158136005406180fd0246016c348964481fb030c04d80db01ce005495580472db2014c0128161012903760568b9703ee063c09340c38136036c0738015255602bc03580ab00d200ac22e85590396114c02680250123298c2888a4a809b04cc47a846f035100560118027015e00ac04d80e701ba4a7c06d84db0516259c03580ab00d253d422e80e5008e02b408680fd0ab2072c1288091009a425400a8661026e030ca49404d972e02ac026802b015e117404d80db00d6087c14e95e315ea1a4c0ed80530092052c71a897c821b008c0138967015e02aca7a80ad22561c5436580150e0a014410f807e81fb03742a98023004e02bc015809b01ce4a7c06d84db0516259c05680fd1ada0bac0868657002903f606e85530136039c0118027015e00ac94f80db09b60a2c4b3806b015601a4a7a80470156009c08980e701b61c340e386ed2db20dcc029814e81bb02bc04d80e700d602ac03494f501b6011c013855709be03745cb8113038e03f402981d5029d037607280db04a2008c06e8143003e062c10f8762821b009c01189670f75037601580231ada02ac056802727120db4b6582eb035d026e035817b0391020e0bd8a4c80d702bc035802b0106540c3bb4083805602bc035845d00d2117c0a880dd01d6038c07480830cce1a2c42a84df04a2011c0128257021a430a041c02b015e01ac22e8069229a117c0a880eb01c602ac01380231dea1884b5681cf234a325c4df8d812e162154064811327ee020a035c0e301d601ac08b82650135045e035912a8137009c011809b00d206d43d1958e8137061c42a813107fd01ae03580eb01c6061c04d88550c7a054400480e301d202b413d8116813701ac07580e3030e026c31e8c7d00d203ac071818702a202bc0569545028e04ac09080a302364bd4b0482eb0439051e0c681471a8611bc6aa414789124eb2095c047028d026e03581510d2501ae07580e3030e054406e80e9015a1c04345885500d61e2c89d947d0256042a035c09b00d504ae09581a7052d054607580e3005602bc0a8806908ba061c09b81b50d22111c06e866909b6551400480e301d202bc4df816d0056009c84a8d810516048406592f5002d05b686b882882a3037407580e301d202bc056802b004e008c09c8855030e117c8a6845d0d1e099c77a82c10d92137c5a182190552372c46b41398d2208fc09c41378e021a3c3ce4131830e18f4acb875102e504ae12e823d08ee0e1a093c3fd121e065a084c0e10b22243a081c0e1086e2dc205fc63d156102de02c80ad19de09ec345885480ab147c1044025817e02dc0e4812b00aa00941d683f1020604c40934103808e59ecb3f8585167215b416540bf804a0eb40238b5f004a0fc402383ad00d204ac05f80690b162d3a012c009016e2e240e4859f004a040c37385591a0604da012c02528860542081c05502121a4400481c900d21754463859f0256011c08181510a5e46042ab8a1f2c822c94379816d0236)))) (q (q (ReplayFast.packedGroup 6 0x10c02085f308be109426b83ad0129010eacd8683008217cc22f84250852135c35d80950d864f5484b809707c21c9a020c7030afe15ec08a80c88053566c02080472cf6002401d84630052011476b81b32cf60024020803b08c6010a022c4510029010eaa28b95174e11442ee90a8808300ec00480172cf6011c03e80cf02ba10dc0ff88e30fb62d941f08ff48077002402380350073162c24b4035802a01a4015c4970b22059200ac015172900a6015845f001500360068ad32b3600343a8967b0e9206d2008c007055e3cfa006c029001a1c54371887d0ea2005cb3d8011036a14547e1865d255e03acacd82870076047406084fd1366215413e807e80231c5401493ab10fa1b9400680110dc61d4400b967b008e038c0b58559044200d40488039049e178c8378bc7219500e638a86e310fa1d4400b967b00760094020803916e22dcc1c586852155010689c93b5015100d6014887d0e2a1b9400680110dc61d44b3d8af3186e00d401d80250072144410d8bde80771974957851d09ee02a201ac75110fa00a457987150dea381a014c87d0e2a1b9400680110dc61d44b3d8047264a0f441e786c302fe078c16e90d705c2564407196a502d602040a98559020e06440de80ed03fe00a42a284f9004a025405087eb005e30dc288878f179500be2f18070805321f43a880172cf60224014850d005e01f409f80f6805f2384016c5e3044500a60799007089900461fe89bf02d233b40438079013a0202006c7150dc221f4014800d07fa26fc0b48ced0bf248d2006c0290e2a1b9443e80172cf600441e783d121ae078c0d082bf13720032014c1c90e2a1b84371887d0ea2005cb3d804702ae09a433486c3057e0b14a2082b1007605ac8b7802d10be156400585030a39004643e87512cf6004417689b901d23224921954508c6009a008c011008e005c15881c90e2a1b8c43e87512cf6095410b82c501c605ac2308559004e448c0054011808e28dc0e487150dc21b8c43e81f1002e59ec16382bf01c605ac0e090f70ab21ab40ff82211076200400880390052448c0124011946e2dc40818b730d0a0042014c1ff0e2a1b84356875100720124012851d09ee30dc305804b0085005e34896452cf6052438a86e5005e1c9400b83d10052013c32e8f9903c60102014c6910ea2052438a86e5005e005c01a83cf2cf61d84b2287250dc218fc5068641067601140ab86690d721b0c9c081732b9200640288029010901460a2801909c200948a580290002121c20490388003437c8548fdd1dae40dc73e81e1065203640004029804a1d44237847121be00a4865404f802e1a44b3d87510ec21c54372802f250a1b8431f8a0d0c8259140278051050e081c071817280a3007c6bd841f0d55013e34881490e2a1b94017801707a25914b3d87250dc218fc5068641009e030405789b907125724355817701f235e2027c6910ea2052438a86e5005e005cb22967b0e4a1b8450685f700820c9ca4e851c80831d443b087150dc219040128173223a0214237847121be010200bc6910e2a1b8432087512cf61d840a4813502e618fc4df91cb028a009450692d902d24a6401986e5005e591439286e3009e005c1ea93892caa0f5c0e686ab083e35e405c84d501e2014404f90ad215642a47ee864d041d0146237847109ca3fac77480d7219e432c195856700bd013e9428047276658a41b6801f098205dc07c8d9d2a3100d6348967b0ea21d84b2281490e2a1b9401787250dc218fc01c8025008a197406a402f8d221c54370863f0ea20524b3d83fd005e1d8401c8025217a1a443a8814907fa00bcb3d87150dc218fc3b08039004a19749578045141a5914371803509a24d3c17980a90086012c838907320de192c619404b986a11d40fd4043a0ba41648318fff0d3230d201cc039090e11bc8304039a0e211c482e40358d2207fcb3d875102921c54370863f0ec200bc1fe8a0d0c821bd402388730a2a062401281730d860254025800704e201dc423807d0e3e482c0b1402f8d221c54370863f08621bd43a881492cf6243c01781ff01c22bcc2c3838b0c8500be0a4869107fa1c54370863f0c821b8c3a8967b0ab206dc85e81730716452c88e8084804f0ff40454023820245ea005c02b004600d46b68047000a010c42a813900b25bbc0138dad00721a540b4929900a2013c0b98229005e002c530404f82d200ac0118d6d004e36b43818b79123e1f2416481928073011c002813900b200ac6a2805524d2020a01ac04310aa001409c805907fa009401c848908de00d4690403987fa00bc5428038808700140c380f300b2446c09c82b3004a006c34383fd009a0384081890f0212144415280f509ad006e0c380f3004a0acc02386c3001e006c84b907d1faa194401bcbaf075a2d9200dc6c308de420c13585911a4500561d68b4e801f1b0c233847b037e42b2002c0090136039c012809b01b6006c0078063008e005402e8043006e0014027846f0c0602440af8d8916be0b2c0e8877921690056035809b0036003c031802b002a02bc22f868f02ee016a031c027008e04bc4df805480bb00dc04d802b001e010c0278603012211bc23d805d089204e4759805a80bb3b2c73981d1014900de021809b01ce00dc4df804c806f010c02780270156026c00d802b004635b400a800f01b6) (q (ReplayFast.packedGroup 5 0x1a40ff801704fe0fc45d680a702b22e22006c047001259ec01b80050ea2157c004850d0002011c0068511007a00d400796a10026142428290730222417432882b31f95004e023800500120034000850d0a2200f4007967b0ea2157c01a804f0cea0442007c005284a01a4004850d002e59ec1fe89bf02d2013c5bc840319c2253c007801309be067c00d81b9028203ea009c0692c49003e5bc816907fa1c0c0348e6d079249b42bd400d8012002e0238496800b0024000967b008e001424b80370a1a0054228858b0bba0034007840b0015003e0b48033035500367b993b51f01002e02693b52d410016004967b008e00140228036800b011c000967b001200b44dd8f7302b659ec00b8009000226ec023802d1ee6001403a802107fa26fc0b4817b129e00cc96c929925b6365405890a9196a42b48558fdd0c0219340b14005882240da000c009000a0304b3d800b0862000436192df0ff200340124001801610c400289cb02d2000400b967b001e13dc27c85152bae004c0df801f0052040c23490628027145427b95d7015e1aaca7e8823048a18940094029837e007c0819072801f002c0028001002e59ec012800d0fde4dfc252800e801b0034000800b005607fc34180172cf6011c04a83e100524222015c4330a220b2a014c4370349002e002800102d2005c014800b0a0e14149339188801700144e58047005659ec00b8001092e144401e850d005205a406081f1001600e435a850327022bfc26d9475021e15ec4638322807307fc11080390bae1404303803b0ff900f604a83ad16fd00ee57f807b025253f412040398a1658948c4402b8052001400081f12cf6011c012927b09fa13dc27c81ff092e182c3fe87d900560054471815c805704ecace85db02aa1aac13590cc80530004023802a80030024002816900520004034800d008e2b4c01c812102f2093c159801521be15847e6403995a6048c4e540298012011c000967b00d201145d74001800201a40238029072600b601c801480530024000806904fe2e54053858b2d090006b3d81b7000a00240b4905d0002009493d84fd21521c6c8564001801a59ec0db8009000a05a482e80b300d213844e58ad3024605e409082bb0566093c0004005801a59ec01481b700d200ec00481c9008e566caa28025007a42a401680cb0146046c8c08cf3000a49a201ec1b700d211cc022801516ca05c40b582b90242178c01e40298076002400680172cf6011c014959b004a566c021804b0082013e2f9845f084a135a025c4970a222fea021d59b008610c4020845f084a10a426b86bb012a1b0c0df83ad1c5a2dfa021c1ff2b36) (ReplayFast.packedGroup 4 0x4c24580d3032a000c13e8c871f16055c176894f29c601da001c0d3011a002c002855f0d2209fc0238319017a42bc0ef84e70bba01bc5af8003075a0182009c0050dfa11440ff855f0002161402384970bba350c8b9803303462e22006c08d0016003c124869103d20032008c08d0016003c12480050abe1a440ba846313720b12007c08d00161a44b57964506b600c4000800b2d5e0234348964506b605bc32086470dc2598c2cf92e3284a02640bf8dad03fe10c437380050abe161437c800f003a00440c282bf11c61f5c87387eb005e03fc07784c7020a02a42eb80930e41003e000800b011a1a44323859f08624c9c0028047162e07fc00085852d9a0612006c1ef190d00160008047001e0012005c00b008e00340ff806d030a10dc00980010b0a011c05d8014801b003400040138002011c007c59d00e900362cf81c8800302340048000800b011c00a4001808e01d400280250002005cb3d827f026a197428a800d00d206dc3328015255e05ec0bb804901ce046420584090a3a450474980b509fa26e415d8d950376009a006c13503fe00345d68baf014e2e24342843707c20cda006c1ff075a2d7c5b18b4516ca1a1421b83f10b2206b41398af10e0603247f081830af10016004800d000a0fc45d34005800a002400687510d06))) (q (ReplayFast.packedGroup 3 0x36005808d0d22000c30a863f0862001413f80010b0a011cacb86b500ea175437c81ff001a1c7442387d911c62e241d68124801b07fc37c86910002161402385e30bba00645af80570595000e046800b000a1a44008800303d2003401240118abe1d82001c08d0392000c02980010016003c89282b5047e00142af8691001a009428a865d026a4abc28e8dd3238a450400885e315d9004606f80a8801b00040e48003011a002c0079125056a167c0ff80050d221614023803708a21bf401f847d092e17748b9815c800700040e4859f028a002c046800f047e0924002869104fe011c008800d004a031c218803708a2) (q (ReplayFast.packedGroup 1 0x44e4380800f00024ad405a84571dbe008c08785e30336320c9a78169049208fc003874f1b02113c21885850baa07fc37c856922e61fa416580e12bb5) (ReplayFast.packedGroup 0 0x12011c03a808d00161a44002855f0006185431f800d21b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39270 : (runProg 6 (evenMask 217) (s39270,get4 s39270 0) p39270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h56 h63 h64 h66 h75 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7655,(R u1 Z4 1)⟩,⟨(R Z805 u96 96),(R (R Z4895 u56 56) u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5754 u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2463,Z7008,Z2463,Z2463⟩⟩,⟨⟨Z289,Z4084,Z7801,Z289⟩,⟨Z971,Z5083,Z971,Z971⟩,⟨(R u36 Z1832 36),Z6715,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2665,Z7158,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4360 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1098 u54 54),(R Z5278 u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2018 71),Z6816,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7325,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z609,(R Z4744 u112 112),Z609,Z609⟩,⟨(R u28 Z1291 28),Z5464,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2240 u75 75),(R Z6901 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3498,Z7483,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7697,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4938,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7035,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4172,Z7823,(R u7 Z315 7)⟩,⟨(R u28 Z987 28),Z5152,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1898,(R Z6748 u75 75),Z1898,Z1898⟩,⟨(R Z2745 u61 61),(R Z7200 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z478,(R (R Z4543 u56 56) u120 120),Z478,Z478⟩,⟨(R u7 Z1139 7),Z5316,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7378,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z649,Z4776,Z649,Z649⟩,⟨Z1385,(R Z5488 u112 112),Z1385,Z1385⟩,⟨(R (R Z2290 u100 100) u112 112),Z6927,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3546,Z7515,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,Z7724,(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R (R Z4976 u56 56) u120 120),Z895,Z895⟩,⟨Z1746,(R Z5817 u112 112),Z1746,Z1746⟩,⟨(R (R Z2608 u118 118) u122 122),Z7069,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4254,Z7844,(R u71 Z332 71)⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1925,Z6772,Z1925,Z1925⟩,⟨Z2864,(R Z7260 u75 75),Z2864,Z2864⟩⟩,⟨⟨Z518,(R Z4622 u112 112),Z518,Z518⟩,⟨(R u71 Z1175 71),Z5377,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6865,Z2145,Z2145⟩,⟨Z3376,Z7425,Z3376,Z3376⟩⟩,⟨⟨Z689,(R (R Z4810 u56 56) u120 120),Z689,Z689⟩,⟨(R Z1470 u61 61),(R (R Z5556 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2347 u125 125),Z6952,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,Z7780,(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R Z5038 u112 112),Z942,Z942⟩,⟨(R Z1815 u100 100),Z6145,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2646,Z7117,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,Z5231,Z1054,Z1054⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7283 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4683 u56 56) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6884 u75 75),Z2194,Z2194⟩,⟨Z3445,Z7459,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z4869 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5725 u112 112),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u63 Z2411 63),Z6979,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3715,Z7616,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7659,(R u1 Z11 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4906,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5758 u56 56) u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2478 u64 64),Z7016,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4096 u112 112),Z7807,(R Z296 u66 66)⟩,⟨(R u28 Z975 28),Z5093,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1836 36),Z6719,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2682 36),Z7167,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z452,Z4392,Z452,Z452⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6822,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z7336,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,(R (R Z4748 u56 56) u120 120),Z625,Z625⟩,⟨Z1322,(R (R Z5470 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u36 Z2244 36),(R Z6910 u75 75),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3505,Z7488,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z7702,(R u65 Z32 65)⟩,⟨Z859,(R Z4945 u112 112),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7044 u75 75),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z4191,Z7827,(R u71 Z319 71)⟩,⟨Z997,Z5160,Z997,Z997⟩,⟨Z1903,(R Z6755 u75 75),Z1903,Z1903⟩,⟨Z2764,(R Z7223 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R Z487 u66 66),Z4567,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1146 7),(R (R Z5337 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6853,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7388,Z3321,Z3321⟩⟩,⟨⟨Z653,Z4784,Z653,Z653⟩,⟨(R (R Z1391 u75 75) u92 92),Z5494,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2316 u61 61),Z6933,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3589,Z7531,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,Z7729,(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z5006,Z903,Z903⟩,⟨(R (R Z1762 u66 66) u100 100),Z5823,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z4271,Z7848,(R u7 Z336 7)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R Z1945 u54 54),Z6777,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7264 u75 75),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z548,Z4628,Z548,Z548⟩,⟨(R u32 Z1196 32),(R Z5383 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2159,Z6869,Z2159,Z2159⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4851,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1485,(R (R Z5578 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6962,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3663,Z7598,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4023 u112 112),Z7788,(R u71 (R u65 Z231 65) 71)⟩,⟨Z948,Z5047,Z948,Z948⟩,⟨(R u36 Z1820 36),Z6337,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2651,Z7123,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),Z4339,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1064,Z5260,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z6802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7288 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4699 u56 56) u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1265 121),Z5420,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6888,Z2210,Z2210⟩,⟨Z3451,Z7464,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4873 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),(R (R Z5729 u56 56) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2423,Z6985,Z2423,Z2423⟩,⟨Z3722,Z7625,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z7668,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4914 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5764,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4123,Z7811,(R u7 Z305 7)⟩,⟨(R u28 Z979 28),(R (R Z5112 u56 56) u120 120),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,Z6726,Z1871,Z1871⟩,⟨(R u124 Z2707 124),(R Z7186 u75 75),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z460,Z4404,Z460,Z460⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5293 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u36 Z2041 36),Z6828,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u124 Z3105 124),Z7363,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z631,Z4754,Z631,Z631⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5476,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2253 36),(R Z6916 u75 75),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3521,Z7498,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7707,(R u1 Z37 1)⟩,⟨Z879,Z4955,Z879,Z879⟩,⟨Z1712,(R Z5796 u112 112),Z1712,Z1712⟩,⟨(R Z2582 u54 54),Z7055,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),Z4219,Z7831,(R u71 Z324 71)⟩,⟨Z1003,(R Z5172 u112 112),Z1003,Z1003⟩,⟨Z1911,(R Z6759 u75 75),Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7239 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z492 u66 66),Z4591,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1161 71),(R Z5366 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7400,Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z4792 u112 112),Z663,Z663⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5503 u56 56) u120 120),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2332,Z6938,Z2332,Z2332⟩,⟨Z3596,Z7549,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z162,Z3976,Z7772,Z162⟩,⟨(R Z913 u66 66),Z5015,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z1773 36),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,Z7079,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z4284,Z7852,(R u7 Z340 7)⟩,⟨Z1038,Z5213,Z1038,Z1038⟩,⟨Z1951,Z6785,Z1951,Z1951⟩,⟨(R u57 Z2936 57),(R Z7269 u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4639 u56 56) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1229 u96 96),(R Z5390 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2164,Z6875,Z2164,Z2164⟩,⟨Z3422,Z7442,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4859,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5711,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6968,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3670,Z7604,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4039 u56 56) u120 120),Z7792,Z262⟩,⟨Z958,Z5058,Z958,Z958⟩,⟨(R u36 Z1824 36),Z6589,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2657,Z7141,Z2657,Z2657⟩⟩,⟨⟨Z387,Z4346,Z387,Z387⟩,⟨Z1073,Z5268,Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z6807,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7296,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z590,Z4733,Z590,Z590⟩,⟨(R u121 Z1274 121),Z5425,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,⟨Z3456,Z7469,Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R Z4880 u56 56) u120 120),Z758,Z758⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2449 u112 112),Z6990,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3738,Z7631,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,Z7675,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5770 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7026,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4135,Z7815,(R u7 Z309 7)⟩,⟨Z983,(R (R Z5145 u56 56) u120 120),Z983,Z983⟩,⟨Z1893,(R Z6731 u75 75),Z1893,Z1893⟩,⟨Z2735,(R Z7195 u75 75),Z2735,Z2735⟩⟩,⟨⟨Z470,(R (R Z4412 u56 56) u120 120),Z470,Z470⟩,⟨Z1129,(R (R Z5300 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u120 120),Z6835,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7367,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z641,(R (R Z4765 u56 56) u120 120),Z641,Z641⟩,⟨(R u28 Z1349 28),Z5482,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u124 Z2271 124),Z6923,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3531,Z7508,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7716,(R u1 Z41 1)⟩,⟨Z887,Z4960,Z887,Z887⟩,⟨Z1729,Z5803,Z1729,Z1729⟩,⟨Z2590,Z7061,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z328 71),(R Z4227 u112 112),Z7836,(R u71 Z328 71)⟩,⟨Z1012,(R (R Z5187 u56 56) u120 120),Z1012,Z1012⟩,⟨Z1921,Z6764,Z1921,Z1921⟩,⟨Z2838,(R Z7244 u75 75),Z2838,Z2838⟩⟩,⟨⟨Z503,(R (R Z4609 u56 56) u120 120),Z503,Z503⟩,⟨(R u71 Z1169 71),Z5373,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6861,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩,⟨⟨Z678,Z4802,Z678,Z678⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5543,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6942,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3620,Z7571,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3990,Z7776,(R (R Z190 u66 66) u100 100)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1805,(R (R Z5854 u56 56) u120 120),Z1805,Z1805⟩,⟨Z2642,Z7091,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4303 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1047,(R (R Z5219 u56 56) u120 120),Z1047,Z1047⟩,⟨(R Z1973 u118 118),Z6790,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7275 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5394 u56 56) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6880,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3428,Z7455,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),Z4863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5717,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2402,Z6973,Z2402,Z2402⟩,⟨Z3708,Z7612,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z269,Z4063,Z7796,Z269⟩,⟨Z967,Z5078,Z967,Z967⟩,⟨(R u36 Z1828 36),Z6689,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2661,Z7149,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z418 65),Z4352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1077,Z5272,Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7301,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4737,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u121 Z1280 121),(R Z5457 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6897,Z2236,Z2236⟩,⟨Z3471,Z7479,Z3471,Z3471⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z4886 u56 56) u112 112) u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1591,Z5743,Z1591,Z1591⟩,⟨(R Z2453 u127 127),Z7003,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3757,Z7638,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7656,(R u1 Z5 1)⟩,⟨(R Z806 u112 112),(R (R Z4898 u56 56) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5755,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2472,Z7009,Z2472,Z2472⟩⟩,⟨⟨Z293,Z4091,Z7802,Z293⟩,⟨(R u28 Z972 28),(R (R Z5085 u56 56) u120 120),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1833 36),Z6716,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2666,Z7163,Z2666,Z2666⟩⟩,⟨⟨(R Z436 u75 75),Z4379,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1100 u54 54),Z5281,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2019 71),Z6817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7328,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨(R u28 Z1299 28),Z5465,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2241 u75 75),(R Z6905 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7698,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4941,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5779,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z7037 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4176,Z7824,(R u7 Z316 7)⟩,⟨(R u28 Z988 28),Z5153,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1899,(R Z6749 u75 75),Z1899,Z1899⟩,⟨Z2757,(R Z7201 u75 75),Z2757,Z2757⟩⟩,⟨⟨Z479,(R (R Z4544 u56 56) u120 120),Z479,Z479⟩,⟨(R u7 Z1141 7),Z5321,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7379,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z650,(R Z4777 u112 112),Z650,Z650⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5489 u112 112),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2295,Z6928,Z2295,Z2295⟩,⟨Z3563,Z7518,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,Z7726,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z5002,Z897,Z897⟩,⟨Z1755,(R Z5818 u112 112),Z1755,Z1755⟩,⟨(R Z2610 u122 122),Z7070,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4255,Z7845,(R u71 Z333 71)⟩,⟨(R Z1020 u92 92),Z5200,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1928,Z6774,Z1928,Z1928⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7261 u75 75),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z519,(R Z4623 u112 112),Z519,Z519⟩,⟨Z1182,Z5378,Z1182,Z1182⟩,⟨Z2151,Z6866,Z2151,Z2151⟩,⟨Z3382,Z7433,Z3382,Z3382⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4823 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1471 u61 61),(R Z5559 u112 112),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2351 62),Z6953,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3651,Z7586,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4012,Z7781,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R (R Z5039 u56 56) u112 112) u120 120),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z6209 u75 75),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2647,Z7119,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z365 71),Z4334,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,(R (R Z5232 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z6798,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7284 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4684 u56 56) u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u57 Z1244 57),(R (R Z5405 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z6885,Z2196,Z2196⟩,⟨Z3446,Z7460,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4870,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5726,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u63 Z2413 63),Z6981,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3716,Z7617,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7663,(R u1 Z12 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z4907,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5761 u112 112),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2480 u64 64),Z7017,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z298 u66 66),Z4100,Z7808,(R Z298 u66 66)⟩,⟨Z976,(R Z5095 u112 112),Z976,Z976⟩,⟨(R u36 Z1837 36),Z6720,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u124 Z2694 124),(R Z7173 u75 75),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z453,(R Z4396 u112 112),Z453,Z453⟩,⟨Z1108,Z5287,Z1108,Z1108⟩,⟨Z2024,Z6823,Z2024,Z2024⟩,⟨(R u121 Z3060 121),Z7338,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z626,Z4751,Z626,Z626⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5473,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),(R Z6911 u75 75),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3506,Z7490,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,Z7703,(R u65 Z33 65)⟩,⟨Z864,Z4947,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,(R Z7046 u75 75),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z320 71),Z4192,Z7828,(R u71 Z320 71)⟩,⟨Z999,(R (R Z5162 u56 56) u120 120),Z999,Z999⟩,⟨Z1905,(R Z6756 u75 75),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7225 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z488 u66 66),(R (R Z4579 u56 56) u120 120),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1148 7),Z5363,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z6854,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z7390,Z3322,Z3322⟩⟩,⟨⟨Z654,Z4789,Z654,Z654⟩,⟨(R (R Z1392 u75 75) u92 92),Z5495,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2318 u61 61),Z6934,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3591,Z7535,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z7769,Z141⟩,⟨Z905,(R (R Z5009 u56 56) u120 120),Z905,Z905⟩,⟨(R Z1763 u66 66),(R (R Z5825 u56 56) u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2619,Z7075,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z4276,Z7849,(R u7 Z337 7)⟩,⟨Z1027,(R (R Z5205 u56 56) u120 120),Z1027,Z1027⟩,⟨(R Z1948 u54 54),Z6778,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7265 u75 75),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u28 Z549 28),Z4635,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1205 u56 56),Z5385,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2160,Z6871,Z2160,Z2160⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4853,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1487,Z5708,Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6964,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3665,Z7601,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4024 u112 112),Z7789,(R u71 (R u65 Z232 65) 71)⟩,⟨Z950,(R (R Z5048 u56 56) u120 120),Z950,Z950⟩,⟨(R u36 Z1821 36),Z6341,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2652,Z7124,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z369 71),Z4340,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,(R Z5261 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z6803,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7289 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z583,(R (R Z4700 u56 56) u120 120),Z583,Z583⟩,⟨(R u121 Z1268 121),Z5421,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6889,Z2212,Z2212⟩,⟨Z3452,Z7465,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z746 71),(R Z4876 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R Z5732 u112 112),Z1553,Z1553⟩,⟨Z2438,Z6986,Z2438,Z2438⟩,⟨Z3733,Z7628,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7669,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z4918 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5765 u56 56) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 Z2518 57),Z7022,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4124,Z7812,(R u7 Z306 7)⟩,⟨Z980,Z5138,Z980,Z980⟩,⟨Z1879,Z6727,Z1879,Z1879⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7191 u75 75),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z462,Z4407,Z462,Z462⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2048 36),Z6831,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7364,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z632,Z4759,Z632,Z632⟩,⟨Z1341,Z5477,Z1341,Z1341⟩,⟨Z2255,Z6917,Z2255,Z2255⟩,⟨Z3524,Z7499,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7708,(R u1 Z38 1)⟩,⟨Z882,Z4956,Z882,Z882⟩,⟨(R u36 Z1723 36),(R Z5797 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2585 u54 54),Z7056,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z325 71),Z4220,Z7832,(R u71 Z325 71)⟩,⟨Z1006,(R (R (R Z5175 u56 56) u112 112) u120 120),Z1006,Z1006⟩,⟨Z1914,(R Z6760 u75 75),Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R Z7240 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z496,(R Z4595 u112 112),Z496,Z496⟩,⟨(R u71 Z1163 71),Z5367,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z6858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7404,Z3352,Z3352⟩⟩,⟨⟨Z675,Z4793,Z675,Z675⟩,⟨(R u28 Z1402 28),Z5532,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2334,Z6939,Z2334,Z2334⟩,⟨Z3613,Z7558,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z184,Z3979,Z7773,Z184⟩,⟨(R Z914 u66 66),(R (R Z5018 u56 56) u120 120),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1791,(R Z5843 u112 112),Z1791,Z1791⟩,⟨Z2634,Z7080,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z341 7),(R Z4288 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z5214,Z1041,Z1041⟩,⟨Z1954,Z6786,Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z7270 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z553,(R (R Z4640 u56 56) u120 120),Z553,Z553⟩,⟨(R (R Z1230 u96 96) u120 120),Z5391,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2171,Z6876,Z2171,Z2171⟩,⟨Z3424,Z7443,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),Z4860,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5712,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6969,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3675,Z7607,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z265,Z4052,Z7793,Z265⟩,⟨Z961,(R Z5066 u112 112),Z961,Z961⟩,⟨(R u36 Z1825 36),Z6661,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2658,Z7145,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z4347,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1074,Z5269,Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7298,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4734,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u121 Z1276 121),Z5426,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,⟨Z3458,Z7470,Z3458,Z3458⟩⟩,⟨⟨(R u32 Z770 32),(R Z4883 u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5738,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6991,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3739,Z7634,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,Z7679,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4933,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z7029,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4159,Z7817,(R u7 Z310 7)⟩,⟨(R u28 Z984 28),Z5148,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7197 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z4523,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5303,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6836,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u63 Z3231 63),Z7372,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z644,Z4769,Z644,Z644⟩,⟨(R u28 Z1351 28),Z5483,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2272,Z6924,Z2272,Z2272⟩,⟨Z3533,Z7509,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,Z7717,(R u1 Z42 1)⟩,⟨Z891,Z4969,Z891,Z891⟩,⟨Z1732,(R (R Z5804 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2596,Z7063,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),(R Z4228 u112 112),Z7839,(R u71 Z329 71)⟩,⟨Z1015,Z5194,Z1015,Z1015⟩,⟨Z1922,Z6766,Z1922,Z1922⟩,⟨(R u63 Z2839 63),(R Z7247 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z514,(R (R Z4610 u56 56) u120 120),Z514,Z514⟩,⟨(R u71 Z1171 71),Z5374,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6862,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7419,Z3372,Z3372⟩⟩,⟨⟨Z679,Z4805,Z679,Z679⟩,⟨Z1447,(R Z5544 u112 112),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z6943,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3991,Z7777,(R (R Z191 u66 66) u100 100)⟩,⟨Z938,(R (R Z5033 u56 56) u120 120),Z938,Z938⟩,⟨Z1808,(R (R Z5857 u56 56) u120 120),Z1808,Z1808⟩,⟨Z2643,Z7098,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4304 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,Z5224,Z1049,Z1049⟩,⟨(R (R Z1974 u110 110) u118 118),Z6791,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7276 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,(R (R (R Z4663 u56 56) u112 112) u120 120),Z557,Z557⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5397 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6881,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3430,Z7456,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),Z4864,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1507 62),(R Z5718 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2404 63),Z6975,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3710,Z7613,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z270,Z4064,Z7798,Z270⟩,⟨Z968,Z5079,Z968,Z968⟩,⟨(R u36 Z1829 36),Z6705,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2662,Z7153,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4357 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7302,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4741,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1282,Z5458,Z1282,Z1282⟩,⟨(R Z2237 u75 75),Z6898,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3489,Z7480,Z3489,Z3489⟩⟩,⟨⟨Z780,Z4890,Z780,Z780⟩,⟨(R Z1600 u96 96),(R (R Z5744 u56 56) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2455,Z7004,Z2455,Z2455⟩,⟨Z3758,Z7639,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,Z7657,(R u1 Z6 1)⟩,⟨(R (R Z807 u96 96) u112 112),Z4904,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1605 u127 127),Z5756,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2475 u64 64),Z7010,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z294 u66 66),Z4092,Z7803,(R Z294 u66 66)⟩,⟨Z973,Z5088,Z973,Z973⟩,⟨(R u36 Z1834 36),Z6717,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2669 36),Z7164,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z440,Z4387,Z440,Z440⟩,⟨(R Z1101 u54 54),(R (R Z5282 u56 56) u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2021 71),Z6818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7331,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z620,Z4746,Z620,Z620⟩,⟨(R u28 Z1302 28),(R Z5466 u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,(R Z6908 u75 75),Z2242,Z2242⟩,⟨Z3501,Z7485,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7700,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4942,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z7038 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4178 u56 56) u120 120),Z7825,(R u7 Z317 7)⟩,⟨Z989,(R (R Z5154 u56 56) u120 120),Z989,Z989⟩,⟨Z1900,(R Z6751 u75 75),Z1900,Z1900⟩,⟨Z2758,(R Z7218 u75 75),Z2758,Z2758⟩⟩,⟨⟨Z482,Z4556,Z482,Z482⟩,⟨(R u7 Z1143 7),(R (R Z5324 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6851,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z7382,Z3318,Z3318⟩⟩,⟨⟨Z651,Z4778,Z651,Z651⟩,⟨(R Z1389 u92 92),(R Z5490 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2304,Z6929,Z2304,Z2304⟩,⟨Z3566,Z7519,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,Z7727,(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z5004,Z899,Z899⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5819 u112 112),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7071,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4259,Z7846,Z334⟩,⟨(R Z1021 u92 92),(R Z5201 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1931,Z6775,Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7262 u75 75),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z546,(R Z4624 u112 112),Z546,Z546⟩,⟨(R u32 Z1193 32),(R (R Z5379 u56 56) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2154,Z6867,Z2154,Z2154⟩,⟨Z3384,Z7435,Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4849,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1472 u61 61),(R (R (R Z5569 u56 56) u112 112) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2354 62),Z6955,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3653,Z7587,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,Z7785,(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,Z5042,Z945,Z945⟩,⟨Z1817,Z6313,Z1817,Z1817⟩,⟨Z2648,Z7120,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z366 71),Z4335,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,Z5258,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z6799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7285 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4696,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1245 57),(R (R Z5409 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,⟨Z3447,Z7461,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),Z4871,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5727,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u63 Z2415 63),Z6983,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3718,Z7622,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,Z7665,(R u1 Z13 1)⟩,⟨Z811,Z4911,Z811,Z811⟩,⟨(R u32 Z1614 32),Z5762,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z7018,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4111 u56 56) u120 120),Z7809,(R u7 Z302 7)⟩,⟨Z977,(R (R Z5099 u56 56) u120 120),Z977,Z977⟩,⟨(R u36 Z1838 36),Z6723,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2696,(R Z7179 u75 75),Z2696,Z2696⟩⟩,⟨⟨Z456,Z4399,Z456,Z456⟩,⟨Z1114,(R (R Z5289 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2030,Z6825,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7346,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z628,Z4752,Z628,Z628⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5474 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2249,(R Z6912 u75 75),Z2249,Z2249⟩,⟨Z3517,Z7494,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,Z7704,(R (R u65 Z34 65) u66 66)⟩,⟨Z875,(R (R Z4949 u56 56) u120 120),Z875,Z875⟩,⟨(R u65 Z1704 65),Z5792,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z7048 u75 75),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z4195,Z7829,(R u71 Z321 71)⟩,⟨Z1000,(R Z5165 u112 112),Z1000,Z1000⟩,⟨Z1908,(R Z6757 u75 75),Z1908,Z1908⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7227 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z490 u66 66),(R (R Z4580 u56 56) u120 120),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1149 7),Z5364,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z6855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7393,Z3326,Z3326⟩⟩,⟨⟨Z656,Z4790,Z656,Z656⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5496 u56 56) u120 120),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2319 u61 61),Z6935,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3594,Z7536,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3885,Z7770,(R u36 Z160 36)⟩,⟨Z908,Z5013,Z908,Z908⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R Z5829 u56 56) u120 120),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2620,Z7077,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z4280,Z7850,(R u7 Z338 7)⟩,⟨Z1030,Z5208,Z1030,Z1030⟩,⟨(R Z1949 u54 54),Z6782,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2877 u127 127),(R Z7266 u75 75),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z550,Z4636,Z550,Z550⟩,⟨Z1209,Z5386,Z1209,Z1209⟩,⟨Z2161,Z6872,Z2161,Z2161⟩,⟨Z3390,Z7440,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨Z1490,Z5709,Z1490,Z1490⟩,⟨(R u62 Z2362 62),Z6965,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3666,Z7602,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,Z7790,(R u71 (R u65 Z233 65) 71)⟩,⟨Z952,(R (R Z5051 u56 56) u120 120),Z952,Z952⟩,⟨(R u36 Z1822 36),Z6345,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2655,Z7127,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z370 71),(R Z4342 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1070,Z5262,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6804,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7294,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z585,(R (R Z4711 u56 56) u120 120),Z585,Z585⟩,⟨(R u121 Z1270 121),Z5422,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6890,Z2216,Z2216⟩,⟨Z3454,Z7466,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4877,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1554 32),(R Z5733 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2440,Z6987,Z2440,Z2440⟩,⟨Z3735,Z7629,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,Z7672,(R u1 Z17 1)⟩,⟨(R u1 Z828 1),Z4921,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1659,(R Z5768 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z7024,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z307 7),Z4128,Z7813,(R u7 Z307 7)⟩,⟨(R u28 Z981 28),Z5140,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,Z6729,Z1885,Z1885⟩,⟨Z2719,(R Z7193 u75 75),Z2719,Z2719⟩⟩,⟨⟨Z467,Z4408,Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6832,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7365,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z635,Z4760,Z635,Z635⟩,⟨(R u28 Z1346 28),(R (R Z5478 u56 56) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2257 36),Z6919,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3525,Z7503,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7713,(R u1 Z39 1)⟩,⟨Z883,Z4958,Z883,Z883⟩,⟨(R u36 Z1724 36),(R Z5798 u112 112),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2586 u54 54),Z7059,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4223,Z7834,(R u71 Z326 71)⟩,⟨Z1008,(R (R Z5180 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1919,(R Z6761 u75 75),Z1919,Z1919⟩,⟨Z2825,(R Z7241 u75 75),Z2825,Z2825⟩⟩,⟨⟨Z499,Z4599,Z499,Z499⟩,⟨(R u71 Z1165 71),Z5368,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z6859,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z7407,Z3353,Z3353⟩⟩,⟨⟨Z676,(R (R Z4796 u56 56) u120 120),Z676,Z676⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5536,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2336,Z6940,Z2336,Z2336⟩,⟨Z3615,Z7561,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3984,Z7774,(R Z188 u66 66)⟩,⟨(R Z915 u66 66),(R (R Z5026 u56 56) u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1802,(R (R (R Z5844 u56 56) u112 112) u120 120),Z1802,Z1802⟩,⟨Z2639,Z7084,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z342 7),Z4292,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R Z5215 u112 112),Z1044,Z1044⟩,⟨Z1957,Z6788,Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7273 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4651 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1231 u120 120),Z5392,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2177,Z6878,Z2177,Z2177⟩,⟨Z3425,Z7453,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4861 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5713,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z6970,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3677,Z7608,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,Z4056,Z7794,Z267⟩,⟨Z964,(R (R Z5070 u56 56) u120 120),Z964,Z964⟩,⟨(R u36 Z1826 36),Z6673,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2659,Z7146,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1075,(R Z5270 u112 112),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7299,Z3018,Z3018⟩⟩,⟨⟨(R Z594 u75 75),Z4735,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u121 Z1277 121),(R (R Z5428 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,Z6895,Z2226,Z2226⟩,⟨Z3469,Z7472,Z3469,Z3469⟩⟩,⟨⟨(R u32 Z774 32),(R Z4884 u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u63 Z1566 63),Z5739,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7001,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3741,Z7635,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,Z7681,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R (R Z4934 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5774,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7030,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4163 u112 112),Z7818,(R u7 Z312 7)⟩,⟨(R u28 Z985 28),Z5149,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1895,Z6733,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7198 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R Z4527 u112 112),Z473,Z473⟩,⟨(R u7 Z1135 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6837,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7375,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,Z4770,Z646,Z646⟩,⟨Z1358,Z5484,Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z6925,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3534,Z7513,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,Z7719,(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z4970,Z892,Z892⟩,⟨Z1743,(R (R Z5808 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2602,Z7064,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z330 71),Z4232,Z7841,(R u71 Z330 71)⟩,⟨(R Z1017 u92 92),Z5197,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1923,Z6767,Z1923,Z1923⟩,⟨(R Z2848 u56 56),(R Z7257 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z515,(R (R Z4611 u56 56) u120 120),Z515,Z515⟩,⟨(R u71 Z1172 71),(R Z5375 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z6863,Z2131,Z2131⟩,⟨Z3373,Z7421,Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4806 u112 112),Z680,Z680⟩,⟨Z1461,Z5545,Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z6945,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3645,Z7581,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3992,Z7778,Z194⟩,⟨Z940,(R Z5036 u112 112),Z940,Z940⟩,⟨(R Z1813 u100 100),(R (R Z5863 u56 56) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2644,Z7103,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z362 71),Z4315,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,Z5225,Z1051,Z1051⟩,⟨(R (R Z1975 u110 110) u118 118),Z6793,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7277 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4664 u56 56) u112 112) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1235,(R Z5398 u112 112),Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),Z6882,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3441,Z7457,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4865 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1509 62),Z5719,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),Z6976,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3712,Z7614,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z287,Z4068,Z7799,Z287⟩,⟨Z969,Z5080,Z969,Z969⟩,⟨(R u36 Z1830 36),Z6713,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2663,Z7154,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4358 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1082,(R (R Z5274 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6814,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7303,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4742,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1288,Z5459,Z1288,Z1288⟩,⟨(R Z2238 u75 75),Z6899,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3491,Z7481,Z3491,Z3491⟩⟩,⟨⟨Z785,(R (R Z4891 u56 56) u120 120),Z785,Z785⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5747 u56 56) u120 120),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2459,Z7005,Z2459,Z2459⟩,⟨Z3759,Z7652,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7658,(R u1 Z7 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z4905,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5757,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2477 u64 64),Z7013,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4095 u112 112),Z7806,(R Z295 u66 66)⟩,⟨Z974,Z5092,Z974,Z974⟩,⟨(R u36 Z1835 36),Z6718,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2676 36),Z7166,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z450,Z4391,Z450,Z450⟩,⟨Z1103,(R Z5285 u112 112),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6820,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z7332,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4747,Z621,Z621⟩,⟨Z1313,Z5468,Z1313,Z1313⟩,⟨Z2243,(R Z6909 u75 75),Z2243,Z2243⟩,⟨Z3503,Z7486,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7701,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4944,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R Z5783 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,(R Z7039 u75 75),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4180 u56 56) u120 120),Z7826,(R u71 Z318 71)⟩,⟨(R u28 Z990 28),(R Z5158 u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1902,(R Z6752 u75 75),Z1902,Z1902⟩,⟨Z2761,(R Z7220 u75 75),Z2761,Z2761⟩⟩,⟨⟨Z485,Z4558,Z485,Z485⟩,⟨(R u7 Z1145 7),(R Z5333 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z6852,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4781 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5491 u56 56) u112 112) u120 120),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2310,Z6931,Z2310,Z2310⟩,⟨Z3568,Z7520,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,Z7728,(R u71 (R u65 Z126 65) 71)⟩,⟨Z901,(R Z5005 u112 112),Z901,Z901⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R (R Z5820 u56 56) u112 112) u120 120),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7073,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4260,Z7847,(R u7 Z335 7)⟩,⟨(R Z1022 u92 92),Z5202,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1937,Z6776,Z1937,Z1937⟩,⟨(R Z2874 u120 120),(R Z7263 u75 75),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z547,Z4627,Z547,Z547⟩,⟨Z1194,Z5382,Z1194,Z1194⟩,⟨Z2157,Z6868,Z2157,Z2157⟩,⟨Z3385,Z7436,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4850,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1484,(R (R Z5574 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6960,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3661,Z7597,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u112 112),Z7787,(R u71 (R u65 Z221 65) 71)⟩,⟨Z947,(R (R Z5044 u56 56) u120 120),Z947,Z947⟩,⟨(R u36 Z1819 36),Z6325,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2649,Z7121,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z367 71),Z4338,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1060,Z5259,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z6801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7287 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4698 u56 56) u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 Z1248 57),(R (R Z5412 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3449,Z7463,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z740 71),Z4872,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1518 62),Z5728,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2418 63),Z6984,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3719,Z7623,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7667,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4913,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5763,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u57 Z2509 57),Z7019,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4112 u56 56) u120 120),Z7810,(R u7 Z304 7)⟩,⟨(R u28 Z978 28),(R Z5108 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1839 36),Z6725,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u124 Z2701 124),(R Z7185 u75 75),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨(R Z1123 u94 94),(R Z5292 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2031 36),Z6826,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7349,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z629,Z4753,Z629,Z629⟩,⟨(R (R Z1339 u94 94) u122 122),Z5475,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2251 36),(R Z6913 u75 75),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3519,Z7497,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7705,(R u1 Z36 1)⟩,⟨Z877,Z4952,Z877,Z877⟩,⟨Z1706,(R (R Z5793 u56 56) u120 120),Z1706,Z1706⟩,⟨(R Z2581 u54 54),(R Z7049 u75 75),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z4200,Z7830,(R u71 Z322 71)⟩,⟨Z1002,(R (R Z5169 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1909,(R Z6758 u75 75),Z1909,Z1909⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7237 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u66 66),Z4590,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1158 71),Z5365,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z7396,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4791,Z657,Z657⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5500 u56 56) u120 120),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2320 u61 61),Z6937,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3595,Z7548,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3886,Z7771,(R u36 Z161 36)⟩,⟨(R Z911 u66 66),(R Z5014 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,(R (R Z5832 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2623,Z7078,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z4283,Z7851,(R u7 Z339 7)⟩,⟨Z1032,Z5211,Z1032,Z1032⟩,⟨(R Z1950 u54 54),Z6784,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2935 57),(R Z7267 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z551,(R (R Z4638 u56 56) u120 120),Z551,Z551⟩,⟨Z1220,(R (R Z5387 u56 56) u120 120),Z1220,Z1220⟩,⟨Z2162,Z6874,Z2162,Z2162⟩,⟨Z3413,Z7441,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4856 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5710 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6967,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3668,Z7603,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4038 u56 56) u120 120),Z7791,Z247⟩,⟨Z954,Z5057,Z954,Z954⟩,⟨(R u36 Z1823 36),Z6457,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2656,Z7137,Z2656,Z2656⟩⟩,⟨⟨Z386,(R Z4343 u112 112),Z386,Z386⟩,⟨Z1072,(R (R Z5265 u56 56) u120 120),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z6806,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7295,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z587,(R (R Z4712 u56 56) u120 120),Z587,Z587⟩,⟨(R u121 Z1271 121),(R Z5424 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6892,Z2217,Z2217⟩,⟨Z3455,Z7467,Z3455,Z3455⟩⟩,⟨⟨(R Z754 u75 75),Z4878,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5734 u112 112),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6988,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3737,Z7630,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,Z7673,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4923,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5769 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7025,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4130,Z7814,(R u7 Z308 7)⟩,⟨Z982,(R Z5141 u112 112),Z982,Z982⟩,⟨Z1888,Z6730,Z1888,Z1888⟩,⟨Z2731,(R Z7194 u75 75),Z2731,Z2731⟩⟩,⟨⟨Z469,(R (R Z4411 u56 56) u120 120),Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),Z5299,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6834,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u62 Z3193 62),Z7366,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z638,(R Z4761 u112 112),Z638,Z638⟩,⟨(R u28 Z1347 28),(R Z5481 u112 112),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2260 36),Z6920,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3528,Z7505,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7714,(R u1 Z40 1)⟩,⟨Z885,(R Z4959 u112 112),Z885,Z885⟩,⟨(R u36 Z1726 36),(R (R (R Z5799 u56 56) u112 112) u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2589,Z7060,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z327 71),Z4224,Z7835,(R u71 Z327 71)⟩,⟨Z1009,(R (R Z5184 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1920,(R Z6762 u75 75),Z1920,Z1920⟩,⟨(R u63 Z2836 63),(R Z7243 u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z500,Z4600,Z500,Z500⟩,⟨(R u71 Z1167 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z7408,Z3355,Z3355⟩⟩,⟨⟨Z677,Z4799,Z677,Z677⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5539 u56 56) u120 120),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2339,Z6941,Z2339,Z2339⟩,⟨Z3619,Z7563,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3988,Z7775,(R (R Z189 u66 66) u100 100)⟩,⟨(R Z916 u66 66),(R Z5029 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1803,(R (R (R Z5847 u56 56) u112 112) u120 120),Z1803,Z1803⟩,⟨Z2640,Z7088,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z343 7),Z4296,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z5218,Z1046,Z1046⟩,⟨(R (R Z1971 u110 110) u118 118),Z6789,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7274 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z555,(R Z4652 u112 112),Z555,Z555⟩,⟨(R (R Z1232 u96 96) u120 120),Z5393,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6879,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3427,Z7454,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R (R Z5714 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6971,Z2401,Z2401⟩,⟨Z3707,Z7610,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z268,Z4060,Z7795,Z268⟩,⟨Z966,Z5074,Z966,Z966⟩,⟨(R u36 Z1827 36),Z6685,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2660,Z7147,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7300,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4736,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u121 Z1279 121),Z5454,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6896,Z2232,Z2232⟩,⟨Z3470,Z7473,Z3470,Z3470⟩⟩,⟨⟨(R u32 Z775 32),(R Z4885 u112 112),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1590,(R (R Z5740 u56 56) u120 120),Z1590,Z1590⟩,⟨(R (R Z2452 u112 112) u127 127),Z7002,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3756,Z7636,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7684,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4937,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5775,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7033,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4168,Z7822,(R u7 Z314 7)⟩,⟨Z986,(R Z5150 u112 112),Z986,Z986⟩,⟨Z1897,Z6744,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7199 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z476,(R (R Z4542 u56 56) u120 120),Z476,Z476⟩,⟨(R u7 Z1137 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6848,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7377,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,Z4773,Z647,Z647⟩,⟨Z1378,(R (R Z5485 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u124 Z2284 124),Z6926,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3545,Z7514,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7723,(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4971,Z894,Z894⟩,⟨Z1744,(R (R Z5811 u56 56) u120 120),Z1744,Z1744⟩,⟨(R (R Z2607 u118 118) u122 122),Z7066,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4244 u56 56) u120 120),Z7843,(R u71 Z331 71)⟩,⟨(R Z1018 u92 92),Z5198,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1924,Z6771,Z1924,Z1924⟩,⟨Z2863,(R Z7258 u75 75),Z2863,Z2863⟩⟩,⟨⟨Z517,(R (R Z4612 u56 56) u120 120),Z517,Z517⟩,⟨(R u71 Z1174 71),Z5376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6864,Z2136,Z2136⟩,⟨Z3375,Z7423,Z3375,Z3375⟩⟩,⟨⟨Z683,Z4809,Z683,Z683⟩,⟨(R Z1469 u61 61),(R (R Z5548 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6950,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3647,Z7584,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3996,Z7779,(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R Z5037 u112 112),Z941,Z941⟩,⟨(R Z1814 u100 100),Z6029,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z7107,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,Z5229,Z1053,Z1053⟩,⟨(R (R Z1976 u110 110) u118 118),Z6794,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7278 u75 75),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z559,Z4676,Z559,Z559⟩,⟨(R u57 Z1239 57),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6883,Z2189,Z2189⟩,⟨Z3443,Z7458,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4868,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1510 62),(R (R Z5722 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2409 63),Z6978,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3713,Z7615,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z288,Z4079,Z7800,Z288⟩,⟨Z970,(R Z5081 u112 112),Z970,Z970⟩,⟨(R u36 Z1831 36),(R Z6714 u75 75),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2664,Z7157,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4359 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,Z5277,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6815,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),Z7323,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4743,Z599,Z599⟩,⟨(R u28 Z1290 28),(R (R Z5461 u56 56) u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2239 u75 75),Z6900,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3495,Z7482,Z3495,Z3495⟩⟩,⟨⟨Z795,Z4894,Z795,Z795⟩,⟨(R (R Z1602 u96 96) u127 127),Z5753,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2461,Z7006,Z2461,Z2461⟩,⟨Z3760,Z7653,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39270 ok39270)
