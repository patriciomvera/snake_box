import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s22878 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117656804900950) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 981883681256456244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 118756383326230) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227941) (lf 936849882931986454) (lf 3227941) (lf 3227941))) (node (node (lf 81000834017446539126980612) (lf 864776898818342940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 864793389479493690) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 999903580008464446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359063) (lf 6272640672762163413028) (lf 3359063) (lf 3359063))) (node (node (lf 117110136283269) (lf 112155286896680) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 116554675683400) (lf 1515577) (lf 1515577)) (node (lf 119860996178076) (lf 6272631652368769122316) (lf 119860996178076) (lf 119860996178076)) (node (lf 85768349646859) (lf 7453340383171314171946) (lf 85768349646859) (lf 85768349646859))) (node (node (lf 4228112411) (lf 94566456295468) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 117656200675414) (lf 6644392003) (lf 6644392003)) (node (lf 1712305) (lf 7969732111551181389844) (lf 1712305) (lf 1712305)) (lf 963870384875814966))) (node (node (node (lf 7158066364012550996100) (lf 8456503307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 936836692550746144) (lf 5436465223) (lf 5436465223)) (node (lf 3211569) (lf 6272613645666841002010) (lf 3211569) (lf 3211569))) (node (node (lf 1433745) (lf 963856090620674076) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 981886980193992762) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 999913475613114448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375461) (lf 7969786163542802956324) (lf 3375461) (lf 3375461))) (node (node (lf 5973155863) (lf 116554944118824) (lf 5973155863) (lf 5973155863)) (node (lf 1531963) (lf 128649974808648) (lf 1531963) (lf 1531963)) (node (lf 122609909481630) (lf 6789194529629104635916) (lf 122609909481630) (lf 122609909481630)) (node (lf 116557561364520) (lf 7305793459875714990136) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 106113677910173) (lf 94564711661612) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530236715013) (lf 128649974808672) (lf 55530236715013) (lf 55530236715013)) (node (lf 8523800663) (lf 7453313349478921994260) (lf 8523800663) (lf 8523800663)) (lf 981886982677020730))) (node (node (node (lf 13221798021) (lf 85768618180636) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 981884780365283382) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 828753600028540966) (lf 16040845519) (lf 16040845519)) (node (lf 3211583) (lf 7453277323980437848090) (lf 3211583) (lf 3211583))) (node (node (lf 3288604689) (lf 94564442800168) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 8043699256020504772672) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 8191020978444014092300) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 8781532974780047196196) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 8456536104) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 8634058123372137234508) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 855765297221779476) (lf 15772442819) (lf 15772442819)) (node (lf 963864887586111532) (lf 7969885260326791331908) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 11476983971) (lf 819754096684089396) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 891789701160681484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1040449) (lf 909811792090447894) (lf 1040449) (lf 1040449)) (lf 117656804573256))) (node (node (node (lf 106507) (lf 810733701679185948) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 963870382527004726) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 891809492369981488) (lf 6107603027) (lf 6107603027)) (node (lf 3162443) (lf 7231916398394055458848) (lf 3162443) (lf 3162443))) (node (node (lf 10403094675) (lf 954863182198259752) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 1053947873035288640) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558297154224209946) (lf 6789095450437302304780) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 774704907143184412) (lf 7969822193439333613606) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 88521223397517) (lf 819749696624312364) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 116554944217172) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545428901930) (lf 7010483405318030360596) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 981883680853491723)) (node (node (lf 94569074278532) (lf 8043699249423435006004) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658452036) (lf 936830095480979476) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 3260687) (lf 999889283538255894) (lf 3260687) (lf 3260687)) (lf 963886874261880843)))) (node (node (node (node (lf 1204357) (lf 119856096346202) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 98962758172724) (lf 31339370061861) (lf 31339370061861)) (node (lf 1495239061920104460) (lf 891797397742075930) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3375401) (lf 909831583300042774) (lf 3375401) (lf 3375401))) (node (node (lf 95118293049477) (lf 85770363273244) (lf 95118293049477) (lf 95118293049477)) (node (lf 91880723694654925561987088) (lf 918836583665827898) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 972885280779075652) (lf 119311307530389) (lf 119311307530389)) (node (lf 3539287) (lf 7453232293481722200100) (lf 3539287) (lf 3539287))) (node (node (lf 954862087049461892) (lf 6711476264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558569) (lf 117654187327560) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332690001999) (lf 7453223273088327909388) (lf 53332690001999) (lf 53332690001999)) (node (lf 94567328481320) (lf 7969822198936891752496) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 6375858207) (lf 8633995055385167888428) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1053959969005453398) (lf 15235326147) (lf 15235326147)) (node (lf 811091) (lf 7231871355800711905300) (lf 811091) (lf 811091)) (lf 100062001020939))) (node (node (node (lf 4630618117) (lf 8456552459) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 837769593094619190) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 765702105733611556) (lf 6375989323) (lf 6375989323)) (node (lf 3391797) (lf 7305631313796454940698) (lf 3391797) (lf 3391797))) (node (node (lf 1695883) (lf 85768618639388) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 102263037886522) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 5903624713299868942348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3506533) (lf 7453313358275015016484) (lf 3506533) (lf 3506533))) (node (node (lf 5973155873) (lf 117654187327528) (lf 5973155873) (lf 5973155873)) (node (lf 1414162721943142426) (lf 7896161338824648720460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 7231952416195958210572) (lf 53332690018337) (lf 53332690018337)) (node (lf 6442778635) (lf 8191237175415384080440) (lf 6442778635) (lf 6442778635))) (node (node (lf 105563922088092) (lf 94564845912108) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111747289283) (lf 128651317035104) (lf 117111747289283) (lf 117111747289283)) (node (lf 7986667575) (lf 7453340371076686266388) (lf 7986667575) (lf 7986667575)) (lf 1053944576715079738))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 7822338321638029361206) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 909818393321357350) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 10805715085) (lf 918833285130780712) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 7896161332227578953792) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288983) (lf 738667307118805004) (lf 6510288983) (lf 6510288983)) (node (lf 3473779) (lf 8191291207615796346916) (lf 3473779) (lf 3473779))) (node (node (lf 8043618171440365453450) (lf 6862999537914772619308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 1053954470105055308) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848542244) (lf 6125012668180596998164) (lf 195719848542244) (lf 195719848542244)) (node (lf 94567328956460) (lf 8781623064364780814404) (lf 94567328956460) (lf 94567328956460))) (node (node (lf 15235113123) (lf 864790090944610356) (lf 15235113123) (lf 15235113123)) (node (lf 963883583311200390) (lf 81372987441172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3318163) (lf 855771894291628054) (lf 3318163) (lf 3318163)) (lf 9060483144))) (node (node (node (lf 1155211) (lf 7822239228152575868956) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 981884782781349942) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 855785093397463096) (lf 14430150867) (lf 14430150867)) (node (lf 3490125) (lf 7969786161343779700768) (lf 3490125) (lf 3490125))) (node (node (lf 14161240211) (lf 100062403674152) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 105561572802624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569931) (lf 7453178237092054122508) (lf 14698569931) (lf 14698569931)) (node (lf 837755301926486044) (lf 8191210143922015158310) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10537361549) (lf 837764093523214380) (lf 10537361549) (lf 10537361549)) (node (lf 106115691323553) (lf 116555078467668) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411765419) (lf 7674566191972782178324) (lf 131407411765419) (lf 131407411765419)) (lf 98965375451188)) (node (node (lf 1368103) (lf 8633995059783214399540) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 84671522357270) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3227927) (lf 792726996127137814) (lf 3227927) (lf 3227927)) (lf 116557561462868)))) (node (node (node (node (lf 1335431) (lf 9060515936) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 98962892423220) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 738678308946083872) (lf 13758980293) (lf 13758980293)) (node (lf 3162411) (lf 909834881834975254) (lf 3162411) (lf 3162411))) (node (node (lf 7527046280383705464964) (lf 8043735265026314502172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 102263037689914) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564368533) (lf 936857583271673926) (lf 14564368533) (lf 14564368533)) (node (lf 3473755) (lf 6789167521225479897124) (lf 3473755) (lf 3473755))) (node (node (lf 5838725143) (lf 981896874993221672) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 117656200593480) (lf 4362543157) (lf 4362543157)) (node (lf 52232909938719) (lf 6789149493632830849036) (lf 52232909938719) (lf 52232909938719)) (node (lf 102263909990440) (lf 7674755358550294872112) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 12819095707) (lf 954857685848326188) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 119855223930970) (lf 14161633475) (lf 14161633475)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (lf 100064014286859))) (node (node (node (lf 10000343173) (lf 810733698323644444) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 7896071254737473241142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 882795696045457444) (lf 14027448523) (lf 14027448523)) (node (lf 3522869) (lf 6272631660065350516762) (lf 3522869) (lf 3522869))) (node (node (lf 1433759) (lf 85770363502620) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 954868679756546112) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 6493920523659648335884) (lf 135804250415303) (lf 135804250415303)) (node (lf 3424615) (lf 8781478931584518651940) (lf 3424615) (lf 3424615))) (node (node (lf 1261056277933719572) (lf 119853210615848) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 104466155454634) (lf 954875279644983372) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510288977) (lf 7453367388276404027404) (lf 6510288977) (lf 6510288977)) (node (lf 9060728872) (lf 7305793463174249873470) (lf 9060728872) (lf 9060728872))) (node (node (lf 2885984291) (lf 94566456541228) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 666609719791747084) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023641) (lf 7969876226739257507860) (lf 2023641) (lf 2023641)) (lf 963875882433953856))) (node (node (node (lf 1630343) (lf 8633850931400998748188) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 918834387998048310) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 1071947979906990118) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162439) (lf 7231862355198526914592) (lf 3162439) (lf 3162439))) (node (node (lf 11879456905) (lf 98962489376808) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 8634040102376557953088) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 828739301008392204) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7453250308979743342630) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 7822230229749414133804) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 112158642569292) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231)) (node (lf 98965106786356) (lf 8781650087062056714310) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 55528357437477) (lf 954862082686779444) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 747678911131074580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3195149) (lf 747687700647411734) (lf 3195149) (lf 3195149)) (lf 9060728904))) (node (node (node (lf 1155085) (lf 7084387479601361141788) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 100064014630966) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 936849886690279480) (lf 14698602707) (lf 14698602707)) (node (lf 3244369) (lf 7674674284960909033504) (lf 3244369) (lf 3244369))) (node (node (lf 5704491029) (lf 102261024309288) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 954875276826345544) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 6493974566855176880140) (lf 120410684874907) (lf 120410684874907)) (node (lf 918820090991050763) (lf 7969885243834116915238) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 10537312397) (lf 8043645201829859950636) (lf 10537312397) (lf 10537312397)) (node (lf 106115624206496) (lf 1053958869493825620) (lf 106115624206496) (lf 106115624206496)) (node (lf 129207784521898) (lf 6272631656766815633428) (lf 129207784521898) (lf 129207784521898)) (lf 864791193073483830)) (node (node (lf 56628540203047) (lf 954862083492184116) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 93467615510550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3522841) (lf 891809487940616214) (lf 3522841) (lf 3522841)) (lf 116557561708628)))) (node (node (node (node (lf 1597579) (lf 9328967776) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 98964503052340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432077) (lf 855771899257929760) (lf 14027432077) (lf 14027432077)) (node (lf 3309867) (lf 936859778536783894) (lf 3309867) (lf 3309867))) (node (node (lf 81605370723245044590002182) (lf 954848891365916700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 954865382027067450) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 972888579313958986) (lf 1761367) (lf 1761367)) (node (lf 3342687) (lf 6789194542823244169252) (lf 3342687) (lf 3342687))) (node (node (lf 3825393685) (lf 112158642372648) (lf 3825393685) (lf 3825393685)) (node (lf 12416639157) (lf 6711672904) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982670) (lf 7010528436916257636364) (lf 122610177982670) (lf 122610177982670)) (node (lf 9328721960) (lf 7305766438277950718008) (lf 9328721960) (lf 9328721960))) (node (node (lf 4362346525) (lf 963864886713696300) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 1053962166686498906) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763)) (lf 918836587893719098))) (node (node (node (lf 11074117765) (lf 954848888546983964) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 864791192469504054) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 972867688593031204) (lf 14966972619) (lf 14966972619)) (node (lf 3359035) (lf 7453232287984164061210) (lf 3359035) (lf 3359035))) (node (node (lf 1187857) (lf 864785690750451752) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 105559961960512) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 7305577262904345001996) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457387) (lf 7453367401470543560740) (lf 3457387) (lf 3457387))) (node (node (lf 85231410240267290920763402) (lf 6711672872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 963882478899740748) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 693635708220522516) (lf 1859683) (lf 1859683)) (node (lf 837764098019508268) (lf 7969885257028256448574) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 11208532131) (lf 7896026217641687826484) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 765688911594078220) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523735135) (lf 8191327227616722354196) (lf 8523735135) (lf 8523735135)) (lf 112159514787912))) (node (node (node (lf 9195012228) (lf 810733699665920028) (lf 9195012228) (lf 9195012228)) (node (lf 96768634421388) (lf 954863183406465078) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432081) (lf 909820592344612906) (lf 14027432081) (lf 14027432081)) (node (lf 3408201) (lf 6789149504627947126816) (lf 3408201) (lf 3408201))) (node (node (lf 1204243) (lf 837769590141796392) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 8634058116775067467840) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 972854491231731724) (lf 1794139) (lf 1794139)) (node (lf 119856096296967) (lf 7231952430489609371686) (lf 119856096296967) (lf 119856096296967))) (node (node (lf 1279039888305635348) (lf 6863008545114027376684) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 963886875335639124) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1925227) (lf 7969687075554907602964) (lf 1925227) (lf 1925227)) (lf 954862086377865268)) (node (node (lf 99517413499043) (lf 98962892193844) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852101) (lf 855765302188163092) (lf 48933703852101) (lf 48933703852101)) (node (lf 3326221) (lf 855774093314916374) (lf 3326221) (lf 3326221)) (lf 112159514951756))) (node (node (node (lf 42334217674757) (lf 7822284264148849655836) (lf 42334217674757) (lf 42334217674757)) (node (lf 12819226795) (lf 864793387868880954) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 882809989696618558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3424597) (lf 8781532972581023940640) (lf 3424597) (lf 3424597))) (node (node (lf 99516339626131) (lf 981890277923356712) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287311026) (lf 112157031759944) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794205) (lf 7305631306099873546252) (lf 1794205) (lf 1794205)) (node (lf 963856087935844363) (lf 7010555475006696325162) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 2214846487) (lf 963864884029227052) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 981902374967394390) (lf 4765294659) (lf 4765294659)) (node (lf 16040943791) (lf 7231862348601457147924) (lf 16040943791) (lf 16040943791)) (lf 918834388602028086)) (node (node (lf 819750800901554310) (lf 8043744285419708792884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 107761266884630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3473693) (lf 855785088431357974) (lf 3473693) (lf 3473693)) (lf 117654187327499))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117656200593419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 981883681524891700) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 122054918258710) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162407) (lf 972878680487821334) (lf 3162407) (lf 3162407))) (node (node (lf 81000834017453136398098442) (lf 918820090991411228) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 864793389747929146) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 891820487486259268) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3408215) (lf 6789149506826970382372) (lf 3408215) (lf 3408215))) (node (node (lf 810733704834072708) (lf 116553870278696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 116555078336584) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 6789140486433576091660) (lf 1826911) (lf 1826911)) (node (lf 85771235885084) (lf 7674728333653995716650) (lf 85771235885084) (lf 85771235885084))) (node (node (lf 6375596059) (lf 7822338316140471222316) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 117654590095446) (lf 13356277955) (lf 13356277955)) (node (lf 15973613744) (lf 8191093040436098662420) (lf 15973613744) (lf 15973613744)) (lf 981884780365135883))) (node (node (node (lf 1089541) (lf 9329164384) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 7896044233139708969014) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 972865489569775648) (lf 6376005711) (lf 6376005711)) (node (lf 3244337) (lf 6789122479731647971354) (lf 3244337) (lf 3244337))) (node (node (lf 1695889) (lf 981870487116922908) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 981886981804605498) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 999917873659625560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391845) (lf 7010591500505180471332) (lf 3391845) (lf 3391845))) (node (node (lf 3825475605) (lf 116555078336552) (lf 3825475605) (lf 3825475605)) (node (lf 34638576115755) (lf 8456536136) (lf 34638576115755) (lf 34638576115755)) (node (lf 1004422578034032798) (lf 7010555458514021908492) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 117656804573224) (lf 7453367412465659838520) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 106113677893777) (lf 94564845879340) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 8456536160) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523800631) (lf 7674674278363839266836) (lf 8523800631) (lf 8523800631)) (lf 102263910301754))) (node (node (node (lf 7231862348606289805445) (lf 85770363011100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 100062001168438) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8781650092566125297862) (lf 855775197792813094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277119) (lf 7453313352777456877594) (lf 3277119) (lf 3277119))) (node (node (lf 5436088337) (lf 94566456066088) (lf 5436088337) (lf 5436088337)) (node (lf 1387139475112869924) (lf 918839883542921280) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603593) (lf 8781316788803793485836) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359091) (lf 7969885242734605287460) (lf 3359091) (lf 3359091))) (node (node (lf 6862900449933387776138) (lf 8456552488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 981896877409255500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 972858889278242836) (lf 15772442787) (lf 15772442787)) (node (lf 981879286095626284) (lf 7969930296323065118788) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 12013854883) (lf 837768493180338228) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 909804099670196236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 794689) (lf 999883785980035094) (lf 794689) (lf 794689)) (lf 117657073008712))) (node (node (node (lf 221195) (lf 810733703289798684) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 963870382661222454) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 909823890879496240) (lf 6107619411) (lf 6107619411)) (node (lf 3195211) (lf 7305703374689027883040) (lf 3195211) (lf 3195211))) (node (node (lf 12013707411) (lf 963870381587218472) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 105561572769856) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558295504352788506) (lf 7010456379322219577356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 810733698323546123) (lf 8191183122324250886182) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 10805813403) (lf 819749696892747820) (lf 10805813403) (lf 10805813403)) (node (lf 35737953509409) (lf 116555078434900) (lf 35737953509409) (lf 35737953509409)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981883684142137396)) (node (node (lf 98967120789636) (lf 918833286473154612) (lf 98967120789636) (lf 98967120789636)) (node (lf 1663051) (lf 972858892500008980) (lf 1663051) (lf 1663051)) (node (lf 3293455) (lf 828753594659684374) (lf 3293455) (lf 3293455)) (lf 981901273039798283)))) (node (node (node (node (lf 1335429) (lf 119856096378970) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 98962892390452) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495237412451287052) (lf 909811796251590682) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3408169) (lf 972881979022753814) (lf 3408169) (lf 3408169))) (node (node (lf 112711552966797) (lf 918820092333621276) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681343016) (lf 963872580610621498) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916693) (lf 999906878543347780) (lf 14295916693) (lf 14295916693)) (node (lf 3359067) (lf 7674593222366639472676) (lf 3359067) (lf 3359067))) (node (node (lf 7822230220957683957892) (lf 8456306728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 117654455763016) (lf 4362543159) (lf 4362543159)) (node (lf 69825498701911) (lf 7969732107153134878732) (lf 69825498701911) (lf 69825498701911)) (node (lf 98965106622504) (lf 8191183127821809025072) (lf 98965106622504) (lf 98965106622504))) (node (node (lf 10805829787) (lf 918828890439909420) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 119853479100506) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 7305658332095684329492) (lf 811059) (lf 811059)) (lf 100064887046198))) (node (node (node (lf 2483200005) (lf 128651317035019) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 864791188845625398) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 792723703497883684) (lf 7449731147) (lf 7449731147)) (node (lf 3424565) (lf 7453205266386399789082) (lf 3424565) (lf 3424565))) (node (node (lf 1302663) (lf 85768752857116) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 102263037919290) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 6051198665889813790732) (lf 122610110882003) (lf 122610110882003)) (node (lf 3539301) (lf 7674674287159932289060) (lf 3539301) (lf 3539301))) (node (node (lf 1261038684136980500) (lf 117654455762984) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 105015911276715) (lf 954875277631717452) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338129) (lf 7453313345080875483148) (lf 6510338129) (lf 6510338129)) (node (lf 9328918568) (lf 8781532985775163473976) (lf 9328918568) (lf 9328918568))) (node (node (lf 105563922088080) (lf 1053936877919043628) (lf 105563922088080) (lf 105563922088080)) (node (lf 116561924366530) (lf 8456552548) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023639) (lf 7969849205141493235732) (lf 2023639) (lf 2023639)) (lf 102263037575179))) (node (node (node (lf 581639) (lf 774704904257503260) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 7896125297933001785398) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388905489) (lf 936839991085629478) (lf 44535388905489) (lf 44535388905489)) (node (lf 3178821) (lf 7674755346455666966554) (lf 3178821) (lf 3178821))) (node (node (lf 11879456909) (lf 954862082686615592) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112755220) (lf 954868680561950784) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5973401673) (lf 747674506507763724) (lf 5973401673) (lf 5973401673)) (node (lf 3506547) (lf 8191327236412815376420) (lf 3506547) (lf 3506547))) (node (node (lf 8043618172539877081226) (lf 7084360466799689891884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 112158642536524) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603336999258325028) (lf 6272586620770541846548) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 819754097288069172) (lf 8781650085962545086532) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 8338730055520019054755) (lf 864790091213045812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 693635715602530324) (lf 113263053914246) (lf 113263053914246)) (node (lf 3514795) (lf 891800691847462934) (lf 3514795) (lf 3514795)) (lf 9328918600))) (node (node (node (lf 1269899) (lf 7896026204447548293148) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 100062269800502) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 882806691161735224) (lf 14698586323) (lf 14698586323)) (node (lf 3539277) (lf 7010591498306157215776) (lf 3539277) (lf 3539277))) (node (node (lf 1220629) (lf 100064014286888) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1053947873035337792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698504347) (lf 7674539165976971395084) (lf 14698504347) (lf 14698504347)) (node (lf 864776899690758172) (lf 7305793449980110340134) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 88521223348365) (lf 7822257251347178405932) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1053958868151599188) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857656139978) (lf 7969714097152671875092) (lf 130857656139978) (lf 130857656139978)) (lf 98965107228724)) (node (node (lf 56627600613411) (lf 918833288486420532) (lf 56627600613411) (lf 56627600613411)) (node (lf 129206509478091) (lf 87970057289750) (lf 129206509478091) (lf 129206509478091)) (node (lf 3293463) (lf 909820588183601174) (lf 3293463) (lf 3293463)) (lf 116557561495636)))) (node (node (node (node (lf 1597575) (lf 9328951392) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 1053941275965554740) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 747685508200841248) (lf 13758980237) (lf 13758980237)) (node (lf 3195179) (lf 936856480001851414) (lf 3195179) (lf 3195179))) (node (node (lf 7527046286980976582794) (lf 954848889352650780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 7822338323837052616762) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 972886380290703430) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490139) (lf 7010528450110397169700) (lf 3490139) (lf 3490139))) (node (node (lf 5838921751) (lf 112156629106728) (lf 5838921751) (lf 5838921751)) (node (lf 3825639465) (lf 119853210615880) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451407) (lf 7231871351402665394188) (lf 69825364451407) (lf 69825364451407)) (node (lf 105562176487464) (lf 8191264192615101841456) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 14966579355) (lf 8634031084182186917932) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 119853613351002) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 6494019607249497178132) (lf 2023635) (lf 2023635)) (lf 100064887291958))) (node (node (node (lf 11074084997) (lf 819740897712603164) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 864791190456238134) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 891802895300214820) (lf 14027448519) (lf 14027448519)) (node (lf 3359031) (lf 6493992588950267789338) (lf 3359031) (lf 3359031))) (node (node (lf 1695903) (lf 1053928083168247836) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 963875879145504832) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 6789068428839538032652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359083) (lf 7453340379872779288612) (lf 3359083) (lf 3359083))) (node (node (lf 1269787) (lf 119853479051304) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 8043744298613848326220) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287299617) (lf 7674728317161321299980) (lf 53332287299617) (lf 53332287299617)) (node (lf 8456044555) (lf 7674728344649111994430) (lf 8456044555) (lf 8456044555))) (node (node (lf 2886000675) (lf 1053936879261270060) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 693631317556019212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023609) (lf 7969885233938512265236) (lf 2023609) (lf 2023609)) (lf 105559559241739))) (node (node (node (lf 79174032212100) (lf 774704906270769180) (lf 79174032212100) (lf 79174032212100)) (node (lf 96768634470564) (lf 7896161326730020814902) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396644407632502292496) (lf 792727002032767018) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211591) (lf 7453223284083444187168) (lf 3211591) (lf 3211591))) (node (node (lf 14026940553) (lf 98962757812264) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 963875881829974080) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 882782497342144524) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 6789194543922755797030) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 810742497369554988) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 112158642585676) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219142) (lf 7305604288900155785236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 98960878764043) (lf 8191291228506517274698) (lf 98960878764043) (lf 98960878764043))) (node (node (lf 55528894308389) (lf 963869282075738164) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 765693309640589332) (lf 44535120453701) (lf 44535120453701)) (node (lf 3244301) (lf 765702099425329174) (lf 3244301) (lf 3244301)) (lf 954875276826345483))) (node (node (node (lf 24740957921293) (lf 837755299040804892) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 100064014663734) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 972878683709308984) (lf 14430134467) (lf 14430134467)) (node (lf 3342673) (lf 7969822190140798730272) (lf 3342673) (lf 3342673))) (node (node (lf 3556941829) (lf 102261426962472) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 963882476215304264) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 6789122472035066576908) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 918820095219302428) (lf 7969930279830390702118) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 720662262378037388) (lf 864785692898099244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 981902372954128470) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999)) (lf 100064618414134)) (node (node (lf 88858040197222780681601030) (lf 954862083760619572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 96766150443030) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3277083) (lf 909823886718533654) (lf 3277083) (lf 3277083)) (lf 981902372551442443)))) (node (node (node (node (lf 1335443) (lf 128649974775819) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1053941277307781172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 882793497022201888) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3440941) (lf 999917870841004054) (lf 3440941) (lf 3440941))) (node (node (lf 1187979) (lf 8043744272225569259548) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 954865384040333370) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 999910177078231114) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408225) (lf 7010555471708161441828) (lf 3408225) (lf 3408225))) (node (node (lf 5972877333) (lf 963886874261880872) (lf 5972877333) (lf 5972877333)) (node (lf 12953526455) (lf 6845890632) (lf 12953526455) (lf 12953526455)) (node (lf 1004422578034032798) (lf 7231889365801174908940) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 116553870016519) (lf 7453340390867895566392) (lf 116553870016519) (lf 116553870016519))) (node (node (lf 6509830173) (lf 981879283209945132) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 119855223980122) (lf 55530505183301) (lf 55530505183301)) (node (lf 1728691) (lf 7010591491709087449108) (lf 1728691) (lf 1728691)) (lf 954865384912748602))) (node (node (node (lf 13221601413) (lf 963856087935942684) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 918834384642572342) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 999889286357303332) (lf 16040714443) (lf 16040714443)) (node (lf 3473723) (lf 8191102050933888303130) (lf 3473723) (lf 3473723))) (node (node (lf 2214731789) (lf 954857684640038952) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 1053947873035092032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101254) (lf 7453151215494289850380) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3506539) (lf 7674728330355460833316) (lf 3506539) (lf 3506539))) (node (node (lf 85232590831888008332066826) (lf 6845890600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 981896875395989580) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 720657306387398676) (lf 6913040483) (lf 6913040483)) (node (lf 94567328710700) (lf 7674755366246876266558) (lf 94567328710700) (lf 94567328710700))) (node (node (lf 11476967587) (lf 819754094670823476) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 792710509358350348) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604031) (lf 720660604922314774) (lf 8523604031) (lf 8523604031)) (lf 116557292929096))) (node (node (node (lf 9664798854) (lf 8043591149838238384156) (lf 9664798854) (lf 9664798854)) (node (lf 1433647) (lf 954863185017077814) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 1071950178930245674) (lf 114912791199888) (lf 114912791199888)) (node (lf 3424585) (lf 7453232291282698944544) (lf 3424585) (lf 3424585))) (node (node (lf 1543675923) (lf 864791188308672552) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 981890280339488832) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909840411) (lf 6051225687487578062860) (lf 52232909840411) (lf 52232909840411)) (node (lf 85764591550471) (lf 7305739406784581795878) (lf 85764591550471) (lf 85764591550471))) (node (node (lf 1279038238836817932) (lf 7084369473998944649260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 981901273442500692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 6051252713483388846100) (lf 61030076604459) (lf 61030076604459)) (lf 963869285364187188)) (node (node (lf 99517413499013) (lf 1053941275965325364) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 882786899952435220) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 3162383) (lf 882795691481792534) (lf 3162383) (lf 3162383)) (lf 112159514984524))) (node (node (node (lf 42334217805837) (lf 864776896805077020) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 7527136375461634375738) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 891817188951375934) (lf 1744981) (lf 1744981)) (node (lf 3473749) (lf 7453376406470775062560) (lf 3473749) (lf 3473749))) (node (node (lf 117110136283283) (lf 105559559241768) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986675685277862) (lf 1053954470104891464) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1745101) (lf 7453205258689818394636) (lf 1745101) (lf 1745101)) (node (lf 963856091493089308) (lf 7453277332776530870314) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 4228128799) (lf 981879282807144492) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 117654455844950) (lf 5033730115) (lf 5033730115)) (node (lf 131407344681134) (lf 7305649324896429572116) (lf 131407344681134) (lf 131407344681134)) (lf 954863185621057590)) (node (node (lf 95668720124038) (lf 963869282746941492) (lf 95668720124038) (lf 95668720124038)) (node (lf 1679437) (lf 108860778528790) (lf 1679437) (lf 1679437)) (node (lf 3490077) (lf 882806686598234134) (lf 3490077) (lf 3490077)) (lf 117657073090646))))) (node (node (node (node (node (lf 1106053) (lf 117657073336406) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 981883681659109428) (lf 31338833174565) (lf 31338833174565)) (node (lf 1495239061920104516) (lf 720660611901685786) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3227943) (lf 999900278654697494) (lf 3227943) (lf 3227943))) (node (node (lf 95118293082253) (lf 954848888547246108) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 864793389882146874) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368595) (lf 909834885995774020) (lf 14564368595) (lf 14564368595)) (node (lf 3424599) (lf 7010510435711887654948) (lf 3424599) (lf 3424599))) (node (node (lf 954848892909928580) (lf 117653516124200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813353) (lf 116556688949320) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332690034775) (lf 7010501415318493364236) (lf 53332690034775) (lf 53332690034775)) (node (lf 85771235917852) (lf 7453313364872084783152) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 4228112407) (lf 918828888426643500) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 117656200708182) (lf 13624713411) (lf 13624713411)) (node (lf 974931) (lf 6494001592850987663380) (lf 974931) (lf 974931)) (lf 981884783653765174))) (node (node (node (lf 1409392645) (lf 9060532324) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 837769592691966006) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 999887087334047776) (lf 7449747535) (lf 7449747535)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873))) (node (node (lf 1302667) (lf 981870487385358364) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 102261293056058) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1071978766232567902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424613) (lf 7231952429390097743908) (lf 3424613) (lf 3424613))) (node (node (lf 5972959253) (lf 116556688949288) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 8456552520) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 7453277316283856453644) (lf 53332690018385) (lf 53332690018385)) (node (lf 119856096297000) (lf 7674728341350577111096) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 864779649745649808) (lf 1053936877919010860) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 128649974825056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798679) (lf 7969822183543728963604) (lf 7986798679) (lf 7986798679)) (lf 102263910334522))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 100062269603894) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 882796795557085222) (lf 1712209) (lf 1712209)) (node (lf 3309887) (lf 8191183115727181119514) (lf 3309887) (lf 3309887))) (node (node (lf 5436219409) (lf 819754091852234792) (lf 5436219409) (lf 5436219409)) (node (lf 1387139475112869908) (lf 8633995066380284166208) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5973401685) (lf 693631310174011404) (lf 5973401685) (lf 5973401685)) (node (lf 3391859) (lf 8191246171619522560036) (lf 3391859) (lf 3391859))) (node (node (lf 8043492070650799079562) (lf 128651317035048) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 112156897706060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128658095751330) (lf 999880487445118996) (lf 128658095751330) (lf 128658095751330)) (node (lf 94567328907308) (lf 8191291225207982391364) (lf 94567328907308) (lf 94567328907308))) (node (node (lf 15235080355) (lf 837768493582991412) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 936825697434468364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3195139) (lf 747685501624123414) (lf 3195139) (lf 3195139)) (lf 119852807815179))) (node (node (node (lf 352267) (lf 6863008536317934354460) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 963870384271835190) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 936845488643768368) (lf 5839151171) (lf 5839151171)) (node (lf 3440973) (lf 7453277327278972731424) (lf 3440973) (lf 3440973))) (node (node (lf 14161191059) (lf 100062001020968) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 105559962189888) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070923) (lf 7231817308207136849932) (lf 14967070923) (lf 14967070923)) (node (lf 810733704162213916) (lf 8781478932684030279718) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 86322065875085) (lf 819749698637578284) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1053958868151566420) (lf 106115691389105) (lf 106115691389105)) (node (lf 13355938164155175485482) (lf 7305631310497920057364) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 98965106982964)) (node (node (lf 810742502000967812) (lf 918833286741590068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 999880490264281108) (lf 58829979623499) (lf 58829979623499)) (node (lf 3326223) (lf 909818389160312854) (lf 3326223) (lf 3326223)) (lf 981901276328181844)))) (node (node (node (node (lf 1597573) (lf 1053962168901124186) (lf 1597573) (lf 1597573)) (node (lf 1333096278779019300) (lf 1053941275965521972) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027432139) (lf 936833394015862810) (lf 14027432139) (lf 14027432139)) (node (lf 3457321) (lf 999903577189629974) (lf 3457321) (lf 3457321))) (node (node (lf 6346382602072256233604) (lf 918820094346887196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 102261024423994) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 1071964472581406788) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391835) (lf 7969741127546529169444) (lf 3391835) (lf 3391835))) (node (node (lf 954862087519248516) (lf 954875276826345512) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655849) (lf 117654589980744) (lf 3825655849) (lf 3825655849)) (node (lf 52232909938767) (lf 8191093036038052151308) (lf 52232909938767) (lf 52232909938767)) (node (lf 98965375057960) (lf 7453340386469849055280) (lf 98965375057960) (lf 98965375057960))) (node (node (lf 12819112095) (lf 8043735273822407524396) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 119853613318234) (lf 14161600707) (lf 14161600707)) (node (lf 679987) (lf 7453232284685629177876) (lf 679987) (lf 679987)) (lf 100064618643510))) (node (node (node (lf 4630814725) (lf 128652189614186) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 7527136373262611120182) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 828752500516913188) (lf 6375989319) (lf 6375989319)) (node (lf 3473717) (lf 7674566195271317061658) (lf 3473717) (lf 3473717))) (node (node (lf 1433735) (lf 1053928081825988636) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 102263037935674) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 6124985642184786214924) (lf 119311441748167) (lf 119311441748167)) (node (lf 3359079) (lf 7969822192339821985828) (lf 3359079) (lf 3359079))) (node (node (lf 10330573028833030750228) (lf 117654589980712) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105015911211163) (lf 954875278034370636) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 7674674273965792755724) (lf 53332689952801) (lf 53332689952801)) (node (lf 9060515880) (lf 7969885253729721565240) (lf 9060515880) (lf 9060515880))) (node (node (lf 105563922071696) (lf 94566456524844) (lf 105563922071696) (lf 105563922071696)) (node (lf 954875284410613892) (lf 128651317035108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023607) (lf 7305793440084505690132) (lf 2023607) (lf 2023607)) (lf 102263910547514))) (node (node (node (lf 1122439) (lf 774704904525938716) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 918834385984782390) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 972868788104658982) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195205) (lf 6789140497428692369440) (lf 3195205) (lf 3195205))) (node (node (lf 14026940557) (lf 963869282075574312) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 954868682575216704) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 765688905285681164) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 8781623046772594769956) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 810742495758942252) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 112157031956556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 6789095454835348815892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 819754097556504628) (lf 7674755370644922777670) (lf 819754097556504628) (lf 819754097556504628))) (node (node (lf 1351717) (lf 864790092957876276) (lf 1351717) (lf 1351717)) (node (lf 117661100425350) (lf 720657313366802452) (lf 117661100425350) (lf 117661100425350)) (node (lf 3547567) (lf 909815090625380374) (lf 3547567) (lf 3547567)) (lf 9328951368))) (node (node (node (lf 1400971) (lf 819740900531290140) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 100062404018230) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 891813890416492600) (lf 14295916739) (lf 14295916739)) (node (lf 3178833) (lf 7231952427191074488352) (lf 3178833) (lf 3178833))) (node (node (lf 3556941843) (lf 864793387331960872) (lf 3556941843) (lf 3556941843)) (node (lf 93696104703966975552176150) (lf 105561572819008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245066907) (lf 7969687071156861091852) (lf 122610245066907) (lf 122610245066907)) (node (lf 85766739034123) (lf 7674728331454972461094) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 10805813397) (lf 837764095133827116) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272048) (lf 116556689080404) (lf 106115624272048) (lf 106115624272048)) (node (lf 130857656139946) (lf 8191075026037589147668) (lf 130857656139946) (lf 130857656139946)) (lf 98964502642699)) (node (node (lf 56628540153895) (lf 7896161325630509187124) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 90169080578070) (lf 129206509461699) (lf 129206509461699)) (node (lf 3408153) (lf 999892582073188374) (lf 3408153) (lf 3408153)) (lf 116557293076564)))) (node (node (node (node (lf 1204363) (lf 9060532320) (lf 1204363) (lf 1204363)) (node (lf 32438613270563) (lf 98964503035956) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027432133) (lf 792721504474628128) (lf 14027432133) (lf 14027432133)) (node (lf 3244331) (lf 972885277557686294) (lf 3244331) (lf 3244331))) (node (node (lf 7527046286980775231620) (lf 954848889621086236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 918836585008037946) (lf 12953460911) (lf 12953460911)) (node (lf 14295802005) (lf 999907978054975558) (lf 14295802005) (lf 14295802005)) (node (lf 3539291) (lf 7453250307880231714852) (lf 3539291) (lf 3539291))) (node (node (lf 84023517546408279781031942) (lf 112156897542184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543145) (lf 1053962166686400584) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 7453232280287582666764) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9060286504) (lf 8191327243009885143088) (lf 9060286504) (lf 9060286504))) (node (node (lf 14966841503) (lf 954857687458938924) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1053962166686482522) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 7453250299084138692628) (lf 2023603) (lf 2023603)) (lf 102259413696523))) (node (node (node (lf 13221568645) (lf 837755296490520604) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 864791190724673590) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 909817293809729572) (lf 14966989007) (lf 14966989007)) (node (lf 3408183) (lf 7453223280784909303834) (lf 3408183) (lf 3408183))) (node (node (lf 1695919) (lf 810742494416699432) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 981890277923422272) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962176198) (lf 7010429357724455305228) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391851) (lf 7969849213937586257956) (lf 3391851) (lf 3391851))) (node (node (lf 32437539397651) (lf 119853613269032) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 963882476886474828) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510223393) (lf 8781532961585907662860) (lf 6510223393) (lf 6510223393)) (node (lf 9329164328) (lf 7969876249829001691198) (lf 9329164328) (lf 9329164328))) (node (node (lf 6644097059) (lf 819754093060210740) (lf 6644097059) (lf 6644097059)) (node (lf 116561924366468) (lf 720652915320291340) (lf 116561924366468) (lf 116561924366468)) (node (lf 1777849) (lf 8191246162823429537812) (lf 1777849) (lf 1777849)) (lf 105562176995392))) (node (node (node (lf 79174032212100) (lf 6715425576528734748700) (lf 79174032212100) (lf 79174032212100)) (node (lf 96768634470540) (lf 954863183003811894) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396644407632502259728) (lf 828755799051796522) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227975) (lf 8191093047033168429088) (lf 3227975) (lf 3227975))) (node (node (lf 11879587985) (lf 98962892029992) (lf 11879587985) (lf 11879587985)) (node (lf 101167217918116) (lf 981890278326222912) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564384981) (lf 909804095509020684) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 7453277330577507614758) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 810742497772208172) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327662) (lf 1053954471447314508) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400242012121219110) (lf 7453178241490100633620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 918833285130780683) (lf 8781587038866296668234) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 55528894341157) (lf 98962489540660) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 792714907404861460) (lf 48933166964805) (lf 48933166964805)) (node (lf 3260685) (lf 792723697592205334) (lf 3260685) (lf 3260685)) (lf 954875280517398604))) (node (node (node (lf 42334217707533) (lf 837755301054070812) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040468655) (lf 100064014680118) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 999900281473581112) (lf 14430134419) (lf 14430134419)) (node (lf 3375445) (lf 7453340377673756033056) (lf 3375445) (lf 3375445))) (node (node (lf 5704687637) (lf 102263037575208) (lf 5704687637) (lf 5704687637)) (node (lf 855785096552530086) (lf 981896874993221704) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1794261) (lf 7010483400919983849484) (lf 1794261) (lf 1794261)) (node (lf 954848888546885643) (lf 8191327237512327004198) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 1302559) (lf 864785693166534700) (lf 1302559) (lf 1302559)) (node (lf 106115221553312) (lf 981902373222563926) (lf 106115221553312) (lf 106115221553312)) (node (lf 69826438324327) (lf 6789140490831622602772) (lf 69826438324327) (lf 69826438324327)) (lf 100060390408203)) (node (node (lf 88859811084653856798556166) (lf 954862083894837300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 101164197019670) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3293467) (lf 936845484885409814) (lf 3293467) (lf 3293467)) (lf 981902375839809622)))) (node (node (node (node (lf 1597587) (lf 128652189450336) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 837769591081353270) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 891800696276959264) (lf 1695823) (lf 1695823)) (node (lf 3522861) (lf 6051252716781923729434) (lf 3522861) (lf 3522861))) (node (node (lf 1187975) (lf 963856088607408156) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 963872581281824826) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 1071967771116290122) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440993) (lf 7305703376888051138596) (lf 3440993) (lf 3440993))) (node (node (lf 3825475607) (lf 981901273039798312) (lf 3825475607) (lf 3825475607)) (node (lf 12953526453) (lf 128649974775880) (lf 12953526453) (lf 12953526453)) (node (lf 122610177982622) (lf 7453250294686092181516) (lf 122610177982622) (lf 122610177982622)) (node (lf 116557292929064) (lf 7969849224932702535736) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 6510092321) (lf 8634058105779951190060) (lf 6510092321) (lf 6510092321)) (node (lf 42336097181701) (lf 1053962168028708954) (lf 42336097181701) (lf 42336097181701)) (node (lf 135255098540210) (lf 7231952420594004721684) (lf 135255098540210) (lf 135255098540210)) (lf 963872584167505978))) (node (node (node (lf 11074183301) (lf 981870486713860124) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 954863182198407222) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 765703205245239334) (lf 14966972615) (lf 14966972615)) (node (lf 3506491) (lf 6789167515727921758234) (lf 3506491) (lf 3506491))) (node (node (lf 3288473613) (lf 963864884028997672) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 105561572573248) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 7674512144379207122956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3539307) (lf 7969876235535350530084) (lf 3539307) (lf 3539307))) (node (node (lf 85232590957989897410068490) (lf 128649974775848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 981896875664425036) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 738671705165316116) (lf 7181475939) (lf 7181475939)) (node (lf 918828891312324652) (lf 7969930293024530235454) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 12013838499) (lf 819754094939258932) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 828739306377379852) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438225983) (lf 738675003700232214) (lf 69826438225983) (lf 69826438225983)) (lf 116553870278667))) (node (node (node (lf 9664798852) (lf 810733701276532764) (lf 9664798852) (lf 9664798852)) (node (lf 3288719403) (lf 8043744286519220420662) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 828759097586679856) (lf 1728595) (lf 1728595)) (node (lf 3457353) (lf 7453250305681208459296) (lf 3457353) (lf 3457353))) (node (node (lf 1812111379) (lf 100060390408232) (lf 1812111379) (lf 1812111379)) (node (lf 101167217803412) (lf 105559827939392) (lf 101167217803412) (lf 101167217803412)) (node (lf 1558297154224275530) (lf 6125012663782550487052) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 85764591550475) (lf 7453313359374526644262) (lf 85764591550475) (lf 85764591550475))) (node (node (lf 1279039888305586188) (lf 819749695013699628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 860289795624386718) (lf 981901273710936148) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1630363545429098570) (lf 6272613642368306118676) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963869282075574283)) (node (node (lf 810742502000967812) (lf 98964502806580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061188665412) (lf 891794099207192596) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3211535) (lf 909817289648668694) (lf 3211535) (lf 3211535)) (lf 112159515197516))) (node (node (node (lf 80999653353768227677749252) (lf 864776897073512476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 7822284280641524072506) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 909831587460890686) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3490133) (lf 7674755349754201849888) (lf 3490133) (lf 3490133))) (node (node (lf 99516339626117) (lf 105559827677224) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974287311014) (lf 112158642372680) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1745053) (lf 7674566187574735667212) (lf 1745053) (lf 1745053)) (node (lf 981870486713761803) (lf 7969786166841337839658) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 6375612447) (lf 94564443029548) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 117654590062678) (lf 5570601027) (lf 5570601027)) (node (lf 1958097) (lf 7453223277486374420500) (lf 1958097) (lf 1958097)) (lf 954863182198259723)) (node (node (lf 100066766635142) (lf 963869283149594676) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388921925) (lf 111059801817110) (lf 44535388921925) (lf 44535388921925)) (node (lf 3522845) (lf 891813885987192854) (lf 3522845) (lf 3522845)) (lf 117656804687958))))) (node (node (node (node (node (lf 1138821) (lf 119853210615819) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 981883683269722164) (lf 31339370061863) (lf 31339370061863)) (node (lf 12248998395249496195084) (lf 828747002958774298) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3309863) (lf 1071957873766367254) (lf 3309863) (lf 3309863))) (node (node (lf 112711552868493) (lf 963856087936204828) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416572945) (lf 864793391492759610) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 936856483760046148) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490135) (lf 7231871364596804927524) (lf 3490135) (lf 3490135))) (node (node (lf 954862087519248530) (lf 6443040808) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655861) (lf 981902372551442504) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701915) (lf 7231862344203410636812) (lf 69825498701915) (lf 69825498701915)) (node (lf 85771236130844) (lf 7674674293757002055728) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 6375596055) (lf 918828888695078956) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 117656200724566) (lf 14161584323) (lf 14161584323)) (node (lf 974899) (lf 6789149498030877360148) (lf 974899) (lf 974899)) (lf 100064618610742))) (node (node (node (lf 2483134469) (lf 8456536075) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 837769592960401462) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 747687707224096804) (lf 5302214727) (lf 5302214727)) (node (lf 3375413) (lf 7231844337501482516506) (lf 3375413) (lf 3375413))) (node (node (lf 1433739) (lf 981870489130188828) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 102261427273786) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 666609712141336588) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3457381) (lf 7305739405685070168100) (lf 3457381) (lf 3457381))) (node (node (lf 5973155861) (lf 981902372551442472) (lf 5973155861) (lf 5973155861)) (node (lf 1414164371814629418) (lf 128651317035080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338137) (lf 7969786150348663422988) (lf 6510338137) (lf 6510338137)) (node (lf 9060483112) (lf 7969876246530466807864) (lf 9060483112) (lf 9060483112))) (node (node (lf 88521290514576) (lf 94566456492076) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681079912863791333380) (lf 8456552544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798647) (lf 8191183112428646236180) (lf 7986798647) (lf 7986798647)) (lf 102263910350906))) (node (node (node (lf 188423) (lf 6715389547731715719196) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 100064014434358) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750412361) (lf 891803994811842598) (lf 53331750412361) (lf 53331750412361)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 864790088797028392) (lf 9731940489) (lf 9731940489)) (node (lf 11363446580124630417428) (lf 918839885556187200) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348809) (lf 720652908340887564) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424627) (lf 7674755351953225105444) (lf 3424627) (lf 3424627))) (node (node (lf 8043618172539944263818) (lf 6715425585324827770924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 112157031923788) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542276) (lf 6051225691885624573972) (lf 195719848542276) (lf 195719848542276)) (node (lf 94567328940076) (lf 8781587035567761784900) (lf 94567328940076) (lf 94567328940076))) (node (node (lf 12013887651) (lf 8043645206227906461748) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 972854494453497868) (lf 118211393151171) (lf 118211393151171)) (node (lf 3293443) (lf 765699900402040854) (lf 3293443) (lf 3293443)) (lf 119856096297032))) (node (node (node (lf 614411) (lf 7084369465202851627036) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 981884780768084022) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 972874285662797872) (lf 6107586579) (lf 6107586579)) (node (lf 3457357) (lf 7674638256163890004000) (lf 3457357) (lf 3457357))) (node (node (lf 12013756563) (lf 100062269456424) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1053947873035321408) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070875) (lf 7305604284502109274124) (lf 14967070875) (lf 14967070875)) (node (lf 819740903416971292) (lf 7453340380972290916390) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10537361557) (lf 7084387488397454164012) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389089) (lf 116556689047636) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411962027) (lf 7453205263087864905748) (lf 131407411962027) (lf 131407411962027)) (lf 98965375418420)) (node (node (lf 98967590576260) (lf 918833286875807796) (lf 98967590576260) (lf 98967590576260)) (node (lf 99739700883462732043010058) (lf 1071938084302340116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3211543) (lf 1071947978161569814) (lf 3211543) (lf 3211543)) (lf 116557293027412)))) (node (node (node (node (lf 1204359) (lf 119856096591962) (lf 1204359) (lf 1204359)) (node (lf 1333096279248805924) (lf 98964503003188) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 114912724082829) (lf 972862191034892314) (lf 114912724082829) (lf 114912724082829)) (node (lf 3522857) (lf 1071961172301299734) (lf 3522857) (lf 3522857))) (node (node (lf 7526974222789667537028) (lf 7896161312436369653788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 102261427077178) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368581) (lf 909835985507401798) (lf 14564368581) (lf 14564368581)) (node (lf 3440987) (lf 8781397866791225835556) (lf 3440987) (lf 3440987))) (node (node (lf 5838659603) (lf 963882476215304232) (lf 5838659603) (lf 5838659603)) (node (lf 35737953542185) (lf 1053959967663112264) (lf 35737953542185) (lf 35737953542185)) (node (lf 69825364451415) (lf 6272640659568023879692) (lf 69825364451415) (lf 69825364451415)) (node (lf 100064618266664) (lf 7453367408067613327408) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 14966595743) (lf 954857685445673004) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1053962166686449754) (lf 15235342531) (lf 15235342531)) (node (lf 1666396739890462770) (lf 7674593213570546450452) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064618856502))) (node (node (node (lf 9463472261) (lf 774704900767809564) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 7822284278442500816950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 855774098281185316) (lf 7449862223) (lf 7449862223)) (node (lf 3506485) (lf 7969714100451206758426) (lf 3506485) (lf 3506485))) (node (node (lf 1695879) (lf 85770363469852) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 918839882200711232) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 6272559594774731063308) (lf 122610110881991) (lf 122610110881991)) (node (lf 3408231) (lf 8191183121224739258404) (lf 3408231) (lf 3408231))) (node (node (lf 1261056277933637652) (lf 117656200593448) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 102816351084699) (lf 8634031101774372962380) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338081) (lf 7453340366678639755276) (lf 6510338081) (lf 6510338081)) (node (lf 9328951336) (lf 7674755362948341383224) (lf 9328951336) (lf 9328951336))) (node (node (lf 2617548835) (lf 1053936877919060012) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 128651317035110) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577650871) (lf 7674728321559367811092) (lf 16577650871) (lf 16577650871)) (lf 105562176553024))) (node (node (node (lf 1368199) (lf 774704904660156444) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 918834386253217846) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 999890385868931110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3342661) (lf 7010501426313609642016) (lf 3342661) (lf 3342661))) (node (node (lf 10805715081) (lf 981883680853491752) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 963875879816708160) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288981) (lf 792710503452557324) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 6789167522324991524902) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 7527082324569524437036) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1053954470105088076) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 7010456383720266088468) (lf 195719848296484) (lf 195719848296484)) (node (lf 837768496066019380) (lf 8191264204709729747014) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 29140078370853) (lf 918833285130944564) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570228358) (lf 738671711876317204) (lf 117661570228358) (lf 117661570228358)) (node (lf 3178765) (lf 972865486348091414) (lf 3178765) (lf 3178765)) (lf 9060532296))) (node (node (node (lf 1663115) (lf 819740902544556060) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 1053942375477149750) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 909828288926007352) (lf 14295916691) (lf 14295916691)) (node (lf 3211601) (lf 7453313356075991760928) (lf 3211601) (lf 3211601))) (node (node (lf 3557007381) (lf 954865381221548072) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 1053947874377547840) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 6272613637970259607564) (lf 122610245001371) (lf 122610245001371)) (node (lf 85771235688476) (lf 7969876236634862157862) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 10805813389) (lf 837764097147093036) (lf 10805813389) (lf 10805813389)) (node (lf 106115624272032) (lf 116556689096788) (lf 106115624272032) (lf 106115624272032)) (node (lf 130857655943338) (lf 6125057704176870785044) (lf 130857655943338) (lf 130857655943338)) (lf 837769595577647158)) (node (node (lf 56628540137507) (lf 8043735278220454035508) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 91268592222230) (lf 129207314800843) (lf 129207314800843)) (node (lf 3490073) (lf 882802288551657494) (lf 3490073) (lf 3490073)) (lf 116556688949259)))) (node (node (node (node (lf 1335435) (lf 6845890571) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1053941275965571124) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 828750301493657632) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260715) (lf 972886377069330454) (lf 3260715) (lf 3260715))) (node (node (lf 253969) (lf 954848889755303964) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 918836587021303866) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 936859782294929482) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3318163) (lf 7969759141945038684196) (lf 3318163) (lf 3318163))) (node (node (lf 2214780949) (lf 1053954470104891432) (lf 2214780949) (lf 2214780949)) (node (lf 106115288719541) (lf 119855223881800) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245099679) (lf 6789167508031340363788) (lf 122610245099679) (lf 122610245099679)) (node (lf 4832165899) (lf 7231979461982978293816) (lf 4832165899) (lf 4832165899))) (node (node (lf 1318945) (lf 963864884968865836) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 119855223963738) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859795) (lf 7453277320681902964756) (lf 1859795) (lf 1859795)) (lf 102263910105146))) (node (node (node (lf 10000375941) (lf 864776894657396764) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 864791190858891318) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 936838891574001700) (lf 13893198023) (lf 13893198023)) (node (lf 3522871) (lf 6789149501329412243482) (lf 3522871) (lf 3522871))) (node (node (lf 7600842271574581133446) (lf 819749693805658152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 105559559307328) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568621101266) (lf 7231790286609372577804) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3441003) (lf 7305793448880598712356) (lf 3441003) (lf 3441003))) (node (node (lf 50031738724379) (lf 119855223881768) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 963882477289128012) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944728738332016672) (lf 7674755338759085572108) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 810742500255236140) (lf 7674737351848366751806) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 3422904355) (lf 7822239241346715402292) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 738667313829806092) (lf 1630279) (lf 1630279)) (node (lf 16510550200) (lf 7674755343157132083220) (lf 16510550200) (lf 16510550200)) (lf 105561572507659))) (node (node (node (lf 79174032212100) (lf 7084360458003596869660) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119165653132) (lf 954863183272247350) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448525) (lf 882798994580340778) (lf 14027448525) (lf 14027448525)) (node (lf 3342663) (lf 8781388857392947822624) (lf 3342663) (lf 3342663))) (node (node (lf 14027071633) (lf 98964502642728) (lf 14027071633) (lf 14027071633)) (node (lf 101167217918100) (lf 981890278594658368) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564376788) (lf 936825693675896844) (lf 14564376788) (lf 14564376788)) (node (lf 3383707) (lf 7010591501604692099110) (lf 3383707) (lf 3383707))) (node (node (lf 10477894764999764770828) (lf 810742499382820908) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144299327646) (lf 963886874932985940) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13208400238163494748198) (lf 7674539170375017906196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 954862082686615563) (lf 8781650092559614853200) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 88253503491431971867082756) (lf 98962757976116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852103) (lf 828743704423890964) (lf 48933703852103) (lf 48933703852103)) (node (lf 3293453) (lf 828752495148040214) (lf 3293453) (lf 3293453)) (lf 981896874993221643))) (node (node (node (lf 24740957888517) (lf 7527136358968959959068) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452199) (lf 1053942376819408950) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1071957875511640120) (lf 14698569875) (lf 14698569875)) (node (lf 3391829) (lf 7969849211738563002400) (lf 3391829) (lf 3391829))) (node (node (lf 46732801187861) (lf 105557948629032) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 112156629106760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794253) (lf 7231844329804901122060) (lf 1794253) (lf 1794253)) (node (lf 954848892238331932) (lf 6789194546121779052586) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 2214846491) (lf 864785694911365164) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 981902373356781654) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 7010501419716539875348) (lf 16040943823) (lf 16040943823)) (lf 100064886849590)) (node (node (lf 88859811120685952352403462) (lf 954862085505450036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 104462731952150) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3440925) (lf 972874282441244694) (lf 3440925) (lf 3440925)) (lf 117656804655190)))) (node (node (node (node (lf 1597603) (lf 8456503303) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 7527109351664846848054) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 909815094786474016) (lf 5436465227) (lf 5436465227)) (node (lf 3178801) (lf 6125039693076896153626) (lf 3178801) (lf 3178801))) (node (node (lf 1302673) (lf 963856089010061340) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 963872583295090746) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 972891877848842320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 7453277329477995986980) (lf 3514795) (lf 3514795))) (node (node (lf 5972959255) (lf 116554675683368) (lf 5972959255) (lf 5972959255)) (node (lf 105565532897460) (lf 8456503368) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610177917086) (lf 7969759128750899150860) (lf 122610177917086) (lf 122610177917086)) (node (lf 116553870016523) (lf 8191210153817619808312) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 87046201075363972919820304) (lf 981879285223211052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 6845923424) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800679) (lf 7305739396888977145876) (lf 8523800679) (lf 8523800679)) (lf 981886979388424203))) (node (node (node (lf 13221666949) (lf 85768349745180) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 963870381587365942) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 792724803009511462) (lf 16040714439) (lf 16040714439)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875))) (node (node (lf 5435957261) (lf 981879282806915112) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 7822338327135587500096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 8191237164420267802660) (lf 3285391) (lf 3285391))) (node (node (lf 102815008792731) (lf 8456503336) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 981896875798642764) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 765693303332192276) (lf 7181492323) (lf 7181492323)) (node (lf 954857688331354156) (lf 7674737355146901635140) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 15235063971) (lf 819754095073476660) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 882782501905924108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1040481) (lf 828746997589819414) (lf 1040481) (lf 1040481)) (lf 116557561364552))) (node (node (node (lf 1138699) (lf 810733701544968220) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 963870382258569270) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 882802293115224112) (lf 5839167571) (lf 5839167571)) (node (lf 3490121) (lf 6789194540624220913696) (lf 3490121) (lf 3490121))) (node (node (lf 1812127763) (lf 918834384642424872) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 105559962157120) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 85771235426332) (lf 7674674288259443916838) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88521223397525) (lf 7896026213243641315372) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 981901275455766612) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 6789122476433113088020) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963869285632622644)) (node (node (lf 98967590576290) (lf 7822338320538517733428) (lf 98967590576290) (lf 98967590576290)) (node (lf 1477229061658452038) (lf 909808497716707348) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 3244303) (lf 972867685371379734) (lf 3244303) (lf 3244303)) (lf 963886877550231636))) (node (node (node (lf 81000833945388945089052676) (lf 864776897207730204) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 7896071256936496496698) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 972881982244192318) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3539285) (lf 8191327234213792120864) (lf 3539285) (lf 3539285))) (node (node (lf 117110136348821) (lf 105561572507688) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 963886874261880904) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1679517) (lf 7969714092754625363980) (lf 1679517) (lf 1679517)) (node (lf 981870490002604060) (lf 7453313361573549899818) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 2080595991) (lf 1053936877918814252) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1053959967663194198) (lf 5033746499) (lf 5033746499)) (node (lf 1958065) (lf 7674584206371291693076) (lf 1958065) (lf 1958065)) (lf 954863185889493046)) (node (node (lf 100067236438150) (lf 963869284760207412) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535388921869) (lf 114358336749590) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178785) (lf 909828284765110294) (lf 3178785) (lf 3178785)) (lf 117656804704342))))))
set_option maxRecDepth 524288 in
private def p22878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x664287814d1cca3c4c067818f034907de1308fd100aa07dc6f58d1d05ce0a2610e8ff71d29087605e8049035e080c120860303e507de1308065036607dc6e08cd503020c9405e823d043e185430986190d9a1b4c34b86010c0a18842eb85f5208e08746e6815100fa000409c421d847a02f40d990371bba080c013828903ae0d7c15e831e83ef06cc0328261013207dc6748e2b017a08f41b0821b0c261b4c310828e83ef0b9c0c281b300ca0124130832501be087c30a86130c321b3436986970c0a19042fa8fcf203604e4103820306be0d847298cfb1cde054c18f82d31acd026617381b300ca0124130805319d208f410d86150d9a18147e78203035a00cc71a4053819e0b9c0c281b300ca0124130804d064a037c10f86450c2a184c30c86cd0da61a5c2f486050bba19042fa81151f9e07dc80d834502721264101835f050e143c0a68053034a026400680330166063c1df83d11d890156130804d1da238e46f28d1500ca060419280df047a087430c86970bea04e40a881531cb601546c65047809209848228dff040e3f3a2f5c5eb18f9402e33684528c8b018c82445eba01631222f0c0c91ed5144e2f08625022a144c2f5864506891786287850d0bc20d12805d047181609ac02480630302316419281b3043e185430986190d9a1b4c34b85e90c0a177432085f51f9e406c1a2813d18c613640c0806304d60124827413d8302018c09e900b01be37ca828c05107a1413e143836117fa026460f80df022a412c20e904d89323dc464d504b84d6144c2879020a09304f42f9c5f3043d402e135818100c60a1462c8bfd064a037c09e821d0be7402c2f9504785ce2ff2322c6970c8941168228de505c63b72822c2e705c237fa821c27f03f7013c0fd50419722170456a503f8372078281ec27b0af540ee2df8880a07300bc0d64fd1805e01347e85037806606b281ac03300ad40ce0178056a063128459948719fce0202432c865067e21c202ec03500b940be24c8522a05b1b14357502b84ca3f3a814c6530cc71b4c33143f580de0fd2813c29b016d409606a81a687f301bc1fc5023809e09c405b50218302018c06f82e70c493db606682588bcb179404c46d58a5a3db22edc5db013117862f080988d8b1b54362858ea03f0cf446c501d85320dc280dc32506851afe1b082908bc31784321c6bf0c853f4e00180991fa6171280cc6970c3140462969010a02f078c0dd82548caf191c32b4fe79fce026280ac039049a06ec0ee50138bba0262808c4231edb026422a8f6d0bb5403e231850509bd40362828ba29f87013c7e1421980ca0862805c6bf0c2d015601880549f0301347c046738ce6191c2ec50098c321a5c2eb4fed80d2032c1278fec83f309c40fc50078c5a1836360860c9f8709c47e150058b7e2832346c6d50d19400e2e18ba88bc7178c04c46778daa19da7eec2a505893e060688fdc8c2318447c08288a0030a941614fff83220d727fec4410a3d3fee1b380cf03493fe636886109fef00cc7c54ff5809a034c02d4ff38d9a181202cc04d006201627f8c35f0521189602380990c4a045231cc6d70c713fbe06b81aa9fbf02cc1ae428d8c263f7c14645d18da617427e5cfcb05191ad62c786b50d413fb601c808c9fd71b4c3094fe982ee054404c807f1fcf176c36885ce8bbf177c04c46558d9a19527f2c16b03493f8e0198f6e9fc301f414485d11fbf1b4c3104fdd8062014a7edc03103593f660378431016d3f5e36685e88c4b17a436685de8b9317243124f679ece160a7eac6bf0be5194636886509fa71b4c2ee414780d6051a7e8c0c700a51ad636b86c28c0f172430341e78daa1ad20efc1df0016079a7e7c1b303e53f361448fcb8132187c36885da9f93027c7e3c0a106b93f16027827d1f8706e40fc4fc1809e09f40dc81fa9f7f003400f81dc86af00d47b1414b80d6052a1aac35701620d5231bc0b306b117362e686369f573eac31c4fbd89aa16da7ddc1c3038a16727dcc13702b118a636a8628894716941de84a29f6f0aa416b4fb5832a0d647d9c0b50a413ec62d6831b0b6d3ebe7bb80209f5b00e40f046338dae18ca7d5c6d70c4d3ea608982ea8d8f1b1c2c746798bee17be36786788b97172c2f74fa78cea1a2e36b868a9f4b19d4340c6d70d013e8e07782c49f430ccc19a82b704613e7e1628f9d8bee18ae367862a9f370a7414a80b69f33006c00e85449f2f16a42648f95822612927c9c279045d3e4613b82309f1f130c22f847c837b06f40dd83369f1b0ccc19b806d037609e41184f8b809a01627c4c1a9034e06341b64f8785a2038c08144bb871612ea7c2c06f086e0e2c1fc4f838206006c0f14603851a180c7c0c6d10c3d3dfe04f80a30a3d3df605180b3034d015606780549ef70aac16a4f79815202bc0104f77837a06fc2ce43c980a210dc1e44f758b5614627b9c441016d36d62c88597096d35166dc8d45093e36d27b8c18f0a3506b60678f6e835306b404f81a880af013406880569edf013402b4f6d8da219b225dc06f086e0fc225ac4bb0b2612d27b5c18f034d3da6219851d80a20e0c1e545198a3a02cc28c4f67831e10d428f4f65809a10cc1e54f63809a034c02a4f61838208ba351c6d50d453d7e074814488db11b423780209ebb070413b82009eb7141423184dc9eb3131c22483bd07b5) (q (ReplayFast.packedGroup 6 0x32740ca80510c05379601b8f6e9acf3f4436bcbdf0c27045c5fe45dd8686000414682030dae177460f8ff71ca5177610382030366012412e80650c263f6c61a8c6f17860b4c1b385dd0da602f418f821b17fa053416f85b50c2a3fac80c817f01be32647eb85d72026045403e841d0932127c0148c8f190a21c61c190508c2709743098d2b1b4208f405e8153004a0efa309c25d0bba086c80c85d70c26031405e8de51786359c68446138c2606b481b8f91004621c468445dd847a177481b8bc29bcb325c81b8ec68daf1b5c7c18207207231ba438c14d00f918061698039011e13ec086428f887e1472146c34303660004147860119f608f405e828c8c0321c406280bd178634dc1ab8d310c02359c6958d0900563f6c65d4601836609741b390370bba342410d802d0c2a075e3008ff303ae07cc15e82df063d21c60d98de510e22f0a147c28f0dad0e260d9825d04760e2410d830b027b04f430a4f83819206341b381aa9e1b176c8054e6f836608ec14643c386f20f0a438c23d0519184e5e1861310e22f7a6f2c0cf1fc63792723c18d035537960d985dd051921c6012807c8daf3f4460f428d84ba0a32366c4ff012118861c183b08c070a0405b45f38d0e163a2f5c1171bc90d0e62483431cb63f4468a815104ba396c0608d15047a17a47fb8e888bd3009c0d883bf80fa402410d438980ca08ec0d88610868709741478d15047a02f462480cf1fb636340a9802500fa173c7fc821b03623f8c74442e981ae069a146c28d04350a3e147800085830e241c3859c851f063430141f785860ba431986268057097411d802b00ab06c4160821b03ae180430a400183ee0b7c02a80011e1a390477d8267064a06040d9821f0c2e190c1a185c1068902660188f6e80a7054c17e40018d9a015402980011e02316468e8e5d013238fa143c4fd021102660a8825f00c602f41b085f31f150006029805504be1b340d980991fd618840008e471c5633a41b080bb047a0a3a000c05503ee0b7c0d9825f0d9a026430a8ff303e6081c10186170c86014c1df80011cde0a1c78d43bf8bd631f2000c3bf00023fdc7594001817a08f47de800106c205342f48e530da70b4c35843bf99f634bc143c3611f79026610d86d3047a33a2029c1f700aa014c36680991a39087606b845a81330b7c62c825f206e087474a405380aa1b340fb82df00a6391c6e08099181504f67f98f9280a706cc12f86d30c2a185c7f58fd71fe63f5432181f300a60efc63e40538406019412f8049064a06047de8345050e404c20e805317fa04f406f811509b2412c8264053a06e014c6ee46d3843e086c192823d1a5d1b367e886cd18c51b4608486cf89fa040a366cfd118b201547e881f70d9a31f40d9825f05be307c6058361064a3ef4320c21f1fd61902366cc7d05be03240d9825f18162ff4192818101be087c09c86450c2a185c0a68fd70c8604541a2850f1ed6326a17ec0dd02710bd617a859505f901567738ed50d9a015462446cd9fa23122289c6170c860d0a0c4c1890a25184612e86108003099c00046cb80c221c2364c0bb1fd104e613381388d7f098435f46c784d64082360c4ff1f111ae627e8f888d6300f47c141f3809207ca040c0610101086e032821a8277018c09d43c380960f0a03ec06100f90fa603383e88783012c1e043c580960f120fac04903e90456023811487cf019c1f3407f80c201fa041c0610105087e032821e8d4b1b3c363469f8d9e1ac2342c6cf0d09196e367865a8cc31b3c35246018d9a18022edc6d10bb5192636886608c7f192431f46318c9218c230ec6490c39183e324860e8bfb19242fe45f18c9217c2349c69f0d251a1e34f86868cfb1a7c33e46698d3e19a232fc69f0cbd17ee34f85fa8d671b0435c46678d82199a32ec6c10cb91a9e36086a68b8f1b5c2e346ad8dae1aca34cc6d70d59191e32386988c9f191c32745c58da61712326c6d30c99163e365858e8d871b242c745c78d86163a001c5c7000517162e280029f7b0c940c0826706853e4e024902a83f3013c0fc4f91831a3fea7c3c5ab1f793d860368f909ebf01b47c94f5d807a3e1a1f8c06f07e102560348094812301a404843f380de0fca1fbc06f07ed0806027820083fb013c0fe41ff809e07fa11bc06d046d08be036822e846301b4118423380da08ca789c06d1ec108d60368234879701441e5405b809a016a047c069011d0236034808c812701a40494e7580d63d7a0a2c06b0289050e0358142829301ac0a443cd80a20f321e7c051079d0f261c583c89acf034c7f14697806a06b230cc04f1eb917d60b585f48c23184410d45eb84c2307c2f58bc28c272f7c0a98bc28c0b1504010460382de17d606481a68be7008c0198e95040609047f045eb817a08f40a880008bd317a40a8814f197517a667d81531acd00060328325043e186434b85d70272000403e45dd847a08ec684413980ca060419285f3027107de2f581f71dce3c347238f0104be018c0d983bf1cea03047e88d2f047a054410d86190d2e175c03e83d180463e2a1dfd0391a5e0efc81b8eb2877f097c03181b3047a086c30c86970bae02f4013807d02a63f6c6d441f783ee390476a8efb1be6018c0c0832501be012413581b305ce087c32286150c26186436686d30d2e17a432085f5022a406c1a2813906be) (ReplayFast.packedGroup 6 0x8c209ec16b208a04f477345eb8a7a158a2f4c46109c5177613c832d1ffd13b620486670bf10d1603480c9016d0d0e816855485fb00ec047421f85a600f40f141818ba2194a017c02f011d05ae8228e08827b0b9c1728f1a827313b473a409981a2017204bc0e10316057c0a1405583be078415682d680a702fc014840301010006000805303123162029c05500a602e402d8c0a80a7014c2c0800080a701540008053032e030c09e9033192d014e02a8053183e3f4409e405380a6015404c8001012e18443024097812e02e47c0836b17fa325c06f80bf178605ac67d8f6b043d014e02a80010bba015404c800100a602fc17e8611030240d41a18e091bfe3774102813886873f4465d81190c250bf602980bf012e02e41b585eb0bd2037417e80b1031a063c10f903520720d0a10fc265036631f464d832505ce087c32286150c2e3f5c32181150a1e0d1217ec36b05fa09cc2fa46139e5e02fc69546059fb606022f4c5e917f917ae5ef90391975177660f903302790bf605c81b300a602fc1b581a5029a365c81c8cbb05fa34ba291c5430c090f461e88423085a3d321e8cf5308423d3a1dfc01d20a10e2626c852283af15142ce419f816206aa02ac05503ae307c0cf8bfd023e32720ebc0010313034402d413984ca06cc6b34055813209940d9800101aa01547ed8c0b03ae06ac13281b3009201940ba818d031e31f45fe8c9b064a037c17381890c89015606a81b300aa302c09c814d1bca365a09cc0d51b520e240c0405584ca40d402a8d551c6a04e40a683d1207233a209ccda91c8604646e04055a06a09940d98055029a035481c8613027101566d48054830331bc13281b318fa3654192818105c20c542ee41d786d231f41928641077d015681a80d51fa20e2413280551afa17ac69781d71d6517ae0d986d7040a1b3209cc1391a5e0f44759413982721b3406e83d11975014e0d98c971c9636dc06a90390c2634dc0298f3a81330264624438d871e0e342ce40998002034404c8d8d1be617ac72d4df3800240d47448d8d1c7206c40688fd11a2a014c7738de586d2391a6d4c36b0351368621983ca99f706347f2413d827a02ec0618d36827b33ec05f8e7c80ab04f46d48d2f1e360154759413d83660c9409e86d69b2f31f417e8bde9afb35f41028da09b2b06cc63e8c6f1acf0c9409ec2e1027a087a692c27301aa0da414f424f8196093a684c2a905a9318e21185da986b006c08146d78dae34aa366cd0900a635f2127cfed049e00e436646d780a63682309c36904e640dc1a1461184e60da40c685f586ae0d622f4d03919a91776289821e8baf02d422d43bf86be0dac8228fbc87130da40c681a486af0d6c15883368687095c14f428d869602da015c19500550a26082810d01c60b520f9c533089d01f61bc83c080ab009402a40238aee02da000c00100fa008c7208c631e0a3b540f982050bad07ce7828ed5051202e40f98e65024602646cb41f381723bec13281f305190a2676a8efb04ca3c140f98d25051239940a885e885133b54132828883e737cc08e81191cca07cc6cb428d9a4a02fc78883571e1e00a47ed8f6f1b2e00cc74f8055847e0152144c1ad006200cc6cb8e9f03af054c1e8402380fa0d0c01181d718b1086e16083b083af3f4468e8eff1bd6097c172828880570a047b940238686097c03e8065036600ac11e80bd043618547f980231c86081c308830b1f25008e1a181b304be00ac11e80bd00ca01f42ee83bf0046075c10383630c21075e7c58c6e80570d0c03e800103ae33a4721820700560a3406083890c2500ae103818d0bea3554015861398163fdc71a41d780fa17740eb8d2b023a33520ebc5dd00fa3f440cfcc6f023a2ff203ec001033e01f477d81d718c6349476a82651c8239940a880bb0bd30f442ebcff71d3d0f4611f85e883af318c1b3818d019e06aa03ec19f068601f41e88c0b04be38fc67481b303ae01646aa41d78182055401281d6864f0a9419343d187a231646f5811700b236522e9c40300fd0f462e9802307a23e2c5fe43d18ba6008c0d980c104be045c08f83d117862f7c64c823d02a217a4014821b186a321480c82d30926175c0848083003a0fec1d645d38366097c1df8bc319aa097c0d983bf022e016465d43bf818205440ebc23d077d01f61a1825f033e000403e8e3f19d238ac11e80bd181640dc7c88e35029a17a203ec343033e00042ee8d1d1cba31641b380bd04be40dc7c88e95029a06bc1208203004e01f40eb85d2868738e41a18ed0833f3f440cf8c628c0310cc22d419f9fa2067c62c41f3831a17d20cfcfd10c02067c0f98203186a302c01c85dd0dae17fe06681710832023a2f1c6911eb5067e3008fd1033e03240f98203186a307c3098bdf02e21b4a20ec01f075d0a361468e2a833f18040d9804904ba01947e88069000207cc1018c351816325c01c85dd02ee031420e85db0bc617fc80c821b04720a14046814d033e14cc64ec5b51931180e7bb81e083e73f440f98c0a8c030d0c71c4321803607920f9c5dd0686000430080a1013e028c06380cd192e03040bb81b30092097403286030bc6181c80c85c903e6087c16f83211fe20d4a301cbfd0846108464d8c8f023e326425785208c030d0c2ee8d671bca03047378c3502e2180220ec41d084610842128c9b191e))) (q (ReplayFast.packedGroup 6 0x1f7203bc81d101a141c41640738256029c052806f00da15bc2bf835d06d9017e02f807309f2037a03ac07519ae0ff4669407587fe100470940738e9a126409580790152029c052835d0a4201b403583b300e60c940898dec80e73c7c70682e51dd1017e24c80a9014a01d428d874d01360064003806b20a23dbc0d383bb02262fa402f87030a0a1bfa02fc18300de01a402f806d026e04d43a186d9101214240cd8dc7198e37346e58213042a01cc03b837f1fa50eee0898c02877304dc1d9ce451b860b9471d40df81be2024287882281bf1414285880e80f3029c00b820080eb04ac24c84f30b6e12fc27a874d0b520a9c0348019000e01b427b83ad00ea1f2c3a287030fd21f641cc807b08be14e468d8217103901d627b84f50032001c1d680a90136116c3a680690b7e0ecc03a86f70faa1efc03d84490fd60e6c69940758fba1264054809b00d2017c00c800700da005c035905108b60eb403a86ef00f61f340f08719074607446834075873211247248e131e063cfc699817f01be011c109821507720eec03c80751fa50ece24c80a9014e006400380170e7e1cf43a383b304021c243a490510e760e8c0f683bd1dd513ce05480a500de01ac2c9852109e5341609580a7014a026c27c835d034e0dba662c44907323d12409cce1198a0b9466e453980de01b42b888130a720e8c67ac58f19df19f423e4c2f8cfa163a607cd5f1a9a054465947f18dc2029404d806b0e8a069c0cd8e228ebf077467a83250ebd1e4e2a4878b8d4e18b23c2c2a31f451da615182c48dcb1b9411c8007002e01ac0f2870503aa351c70e81171b791d7e034806b1cba33d23a7c1551b751cde11f823b1a451cbe682823d1d351c3638681cf03aa1cba386c7690e190bae37f880d042e07760368d4b03ba05440a98d5c83bb352c034806d195e053c677412b814e026c0038017063a3dbc10082eb050e0dac1b3874d02561d3c386878503ba1cdc3af876983a21da23afc06d0ebd1e161b5806d1af904ae18e828706ce0dac18084fd02551d7e718875f064a30ba3afce931ba60b9c7404725901216fc407412b850e065c0348015000e01b400b810909f209540ee812b0e4a1f943a180f5039e34f46b782e71aed04ae151812b0f363a243d1412b8546026c0038f6f0f0a18bc3af85cb0fd203d409547859fba0b0c07a8721039e1cfa3afc75f01ea16fc3f8477f87ca13723afc09b000e3dbc31785cb02551d363c585bf0f250bae18e877f05d61e143af80ef0e991d7e003831d01363dbc3af476389aa3b1a3afc4f500d603bc3a78763026e3a54089811b0ebe13546074e9580d62fa23c2c4f5000e026c7b780a900321b9c74a8ec70df6044c37d86ff01520294381851b0992141470d42eb8efe0054003831d0206026c7b7830101520064036806b0f0a1b9c37486e5054e0b1431386331d2a0bac37d8ec788d216ac1e584b885d70a9c1754e9589ea1bfc05480a509aa1bec28d87031a7f044c2828c028f0b0054003831d0206026c7b78785014a026c3d181a703362f323c2c7850efe0054003831d0206026c7b780a500d201b40358d3f0226069c5e6819b023e1fec26a8be28f0b1dfc18e83010ede1d3415282c50c5e17ec3c2819b0f151e1627a8159026e1e123bfc015000e0c7408187591da21b9c3bf8ec71d2a1e2a69fcd3f1a760d9c6a047599daa03c407787589dab1b9407a86f685d716a40898d3f05d53b4600a8007063a040c05380170402026c7b780a517a22f24173835d17b13b1e04d80a5034d04ae0958bd905ce2f4269dcd39194e054469d4d3f9a7e0c9469c4eb38b523ea274fc45f098a11fa74ac4cf033616d46b54deb842e0f947808deb05ce3b42744c461099e03d473ec47f1cdf0b14719c6310cfd0a1e0348015000e01ac14381729c6301a4036806b19b638c411e8e329ccb01a403682569cbb35241738d391b7605546624d4980d201ac70f8d4902aa337272dc6a70a8d394e0e88d369a9701a4036806b19be38840aa8d4a9c8f14f42a44e2580d201b414c825499eb01a40358ce399c6391c6b0815319e9338e6718e249c9701a40358e2319c205546a64d4f8b5616da675c155029e33aa671cd4f02aa338a723c14f02a232d2721c15319fd390613b8e3f838207ea71cc2710a65240e490890d0736240a0e3c1c703921672299c1b903f514a62948533194138d60c680b681ab03540c780b69c5710fc1e74e0984de15ac1184dff8a7a153210dc041043537ce1ff83fd196d37965f98bd50236319a5f8c11b17e1377602884b49b8300f408445d59faa175403f4db780da09e405b40e781ce052a14bc0410041021e14b808704a936a62578829887a0f3a21bc4371051365e1968f5e9b2b16b418c85b69b1b05b41b74d7d82de09526b3c34705620cc26aac1ed06123b5a69bc53b0a9134be22f84c108fd043634c86a0820f0434004810699f709e41ad482987160f2a40bc8290b7e205a1dac6610d6d0eae1d5800d076933a631882c2993b199c2054c9b85560cda63ec6770d46151c2c4847c98b30aac16d4c0b8b5e12f25fec5af05f11b5e23484968d9b3eac7ee464584520cda270c50709c1190e03180670bd21906230868f0bde11fa30bc64d0cdd185614990268c2708a42b6461184520cc2302c6670d2117e614c858286530a94194416b8376) (q (ReplayFast.packedGroup 6 0x1e84290470581561c4404e81ab0f3a1e8c3b78705009a1d6c39187d51802327c61181170e862f8c16987cd0f491c8e391804f009a1e9c08f812517de2ffc5e482d317da080c2c08bf28f4f013c0268c1318422fac08d8bcd05a63044101858118291d6e38880ab013a06ac3ce87a30e0a0134002801103c61d6c3d387a5193e308c3a187cd8406160463347a5809a30e2391c7270f4a13243dc87228f4f1e9c3d447bf97e6046c5ea47a78f461efa3adc0050022078c00787d50f9a1e9c08487b90eb61324393876503a620423eac04f009a3132388c79d0f461dbc382804f009a0c743888c4d001e00143dd87b902121f36027804d17de013c026811b17a11e9e027804d184d1ad615181d30a7634dc2d386b48eb7001400881e3009e0134391875b0ffa074c61347118e0a1e743d1876f06361c443d387bf8f721eee3dd87f709a61f023ddc4c909961f223dcc0510f5b11a425c47a98f52134426787c88f531f9c26987ba8f4f1e943d384cf0ef71fb40f6877a8f4f1e1c0f688148f4b1c9c267871c8f4702bc05585ab0a411c463b7831d06361e74382804d000a00446008c9f0f461c442c08c670406078c61c47a3815e02ac02885ab0f4312e4238851e8f3b1c143ce8051009a328c601849f19291e763828051096a1cfa3b7c70500a2013c026876f096a328c63a8c03189e3254172849f0f0216b42db479b8ffe1e040f687228edf02bc0558d4f0a411d265f58121182d1c1638287488e9f1d3c3b7879997ae04745e4476f809a048c3afc11717e91d3e0268beb179a046460b4705815e02ac28f874f0b6a02bc04e870509ee116a3a7c0af0156147c04e874d89f2069a3a4c04d0b6a1d24650874b813a02bc22d85810d811d262da804d0e8f31d4601811d18491d166018c25022e2f923a1c727033a1c4a3a0c1d31d7d1cfe40085bf0fed1cf63e885bf0f911cee3e4819d0f5d1ce627f81a68e4b13f427f83ac8e43092414f471981ea3f74317867d1d3d1c4639181130e1d1c3608282dc8e171c34183830d0e151c3638783130e951c1e02782a905f51c160268c71009a2ffc08e8c208be716942f984a28e07117c3818fa51f2d1c0e07a8d2e8dff13ac1f846fb8016080237bc23705620cca379c37907aa0f02372c1af04da07d2370c0351f151b7e00680130032007c23684968db310fc1e5458b8166028c0d54587814602842bd45859f76080229cc53901de03d444a453990be03c44f9451b9af6360424f8d3c8a1311a4279c5af0b390eee1cf84830cf619fc35386310a9a162c16343b9873e0ece29e8546868716142c38e7c864b10dc25e42eb8736151a0eec18d1b6d04f61cf8c7c826b14ec2a38405025719a435440798a0e137203bcce90d55017e7128001814e02941ae80010ede04ac03c805f0f4e1ce400380170f4a078438881d103da3a0c039c2e31d09017e095807900021dbc05480a7014a01dc2db805f0f4e0d743d687a90af615d4039407780021e8c09580790ede02a404d8019000e04d43ce8f870f3601dc3cb84ff0f320eb422d81dc826b12fc00087a30ede16a409a82eb027a13f43cd42eb8a0a13e43d0413d88be04f40cb8069094a1a0c34286770d1a1a7427c847d0a6e1e841ca84451eb601d427f8798827b01a4035817301d613f427c879b0f42117c69785050cea1a042524135893200043d1876f0152029404d8007026a13d43d0851b1ede34fa09ac00100ef1e6c37480a5013601a400a800700d6069c08280f11a7501ce7078e0705c2379a02fc06f00da16442b840018e9a04ac054809b00d200640038079000201dc27e805f1a9e341425f84ff08b60eb409a87e90f9620243ec8461073211f403986750d1613741ff8075027a3bb20eec44907323bb4709813d85ca3c9209ac07709fa006400384ff075a02a404d845b002e04d439f87bf0faa11243f581e10e420e6c0ee413582561d3403c807709fa006400384ff075a04d409e83250f720bac1d187cc864b0bac1cc839f0fb50bae003801703c20854386816d05b908567528ddb05ca3a1a09ec09b000e3dbc00c873b0e8e0ec4384839f061a31aa09ac12b014e02941ae836e80bf017c3fd85bf100901de000805f025601e43a6813509ea3e1c03b86fa826b04ac052809b026a1c0c0d3813d042716041ba413d827a1bbc37b86e10032001c00b87050762078436f839f03bb074475d413d8dde01bc0348019000e112437983b1083504d603c874d014e029404d8015000e069c082835d0ebd01de05480a500d61fd428d83b880e7334c69482e51a250006682805f0e9a04ac052809b00320054003807300ee000440486ff0fea3e1c3f281a7020a1f1c1d8880b033603c41cf8d62800301e4037806b00da0004052809b002a001c26d8135034e041409e86e10dca015416e413d80d601a44098d491c960b943a78d38826b029404d800700d63e1c3fd86fb034e3dbc0cd8be91c460b9470f4077814a026c036806b0ab201dc09a8f870e821fec37d81a7042e04dc0cd8e20826b01e4052809b002a001c03581350dc204dc0d381051ede1fc45f482e51a9104d610b80a50136005400381a7020a077438185070e0d01de052809b002a001c3a187f51f0e069c08282ea80e701cc27f812b00f201dc3a640df83da0d0a03bc0a7014a01bc1ae813d00ee1c941f287d90a0e) (ReplayFast.packedGroup 6 0x118403c43b58a7a0ed41dc4add88c217a47d3847c81bf167c2ba80de950f0a644e683f9001a104c12c822503c5273622b88958876160a42fc9f70b7e27c2426c84d0b82170c5d1484d95d216fc56e482f950e16fc54043b5876a158a416c0110376185412c47798ef21592411c823104b17042e18b6690472b2c2df8acc8acb14fc2ba8564903b2b4c2df8ace8e6f1cdc50785c1139120561cf8f8e901f203c2e09002901f203c570481386061da2407c5bf15dd1de635286b68983130424147378b8616fc4e641c1838209dc11b472f84f6160a391c7370e5d04d61cd81348523031414843bf887e0efa272c18b09c9020625f8722804f009c04045d3817e174a35fc18f0a4117fe06086be8387070c3bc43e7883e0f9a0b0c1930bfd00960128160901b0aac19847a189aa1e8209cc1930271202e13b8f1290131ffc048880580160034400c231016a0fca194c06300ca0ca23ffc0a1014608c400f83f28ffb10f425788708cd70914205861d0cd51fee15882f68fef03d474f47f58cc215223efc27103fd1f660e8820d1a6e1f36351860a8f53006c00481e28ef30bc40fe41b9837207f23a7c59b05f51d2e15583328883110439cc1950a3d1c961d18dfe815f02bc7218e2e824f049c5e446f387460e7c48046c7964a0e6c5a9402f818e00ba32bc1bb03c10f9e1bd83fd07cd193619b835c8c4b07047b04617819e016a2ffc4390fb114a629485ff108a074c42645ff839e074442f4529905e21040ea883089cb058c0d3449d8b22165c7dd827103f50eb61ec8403005202fc2108379075a1bcc32986550c9a19c41d284cf089d0eb61ec8403005202fc26284c9074a185c227404580b63e2c051800d20a1004e00983ad009a0114600449b87a63282216c46108f9004e00983ad8b6a0eb20d9c1b320250f1603080671a2902be0aa814f19d9011605787ba8027011408d8012815f014425a85030e09004e02680af008a045c611801319120f4c3d48c9e802701340228117184602ac04e8013000a1c940d343ad808a01341d683c5023631ca1e2c04d17e90eb61d6804d008a03ac3a780af0ef20f4c3a58c70875b004c00283ad008a03ac3a780ab013a1ce2057c04d00a22fec0228c6d078a02bc216416182aa05820d9c065036617120b0c0bb00fd02be028804d17f6036c057809d0936058464884ff08b505863e6804d00a22fec1b38c7b030a013c623836b18c2097c173849b018a127431286c700c230240b08bc0893b013402880af0156108c20f8c95191e139428f449b815602740d3442d822e30721e2c04d00a231b424c804d00a21eec2da8c92808b126c2da8529093a1c14028804f009a01140028bd718da31045fa8c6b085a061c25083790afa160463b8c5d0aa20f1432b87df0bfe2ef2294c49d00a2013429487e998da31ac1e98c708fcb306c61083d318391f7e030825f017a17923eec3d317fd1ea6057809d08b602ac39c4081848202021d6c48f0759127624e85298b6a126a260c67f0c620b2a24ec49b009a123c3ee8bd689371c142818ddd09361eec0268be289371f9438287e90f52127428187a91bba013429484c107ae126c1ea87df092a321a3f4c051009a1fa45ee45298a0637740268c23193e300429684a10fed12762818ddd00a2013460e8c930a522fec24e87f68fe31e2c2a747ed98da31cc1eb8c708fd7325c2008bc48fbb004c00287dd07591fa65f183d717c11836316860d04191f96057809d0fc91f9e2cb859109711f9622d84fb0fbb003c00284ff02091f6e2698c9e8fb313bc28f46c980c61b223eac62905951f36055809d03551ee63dc8e2902a633e23dcc155029e339a3d4c0ab013a05b40d347a586fe0f9a3cdc4ff02891dee3bd8bcd176205445e5477b8ef62ed40a98c048ef705540a78bb28ea307542a7474d8a7617ca387c3150e1d1c7629d85468e230a641ba47058e2202bc055809d00a2013c00780050b6a16c438e870705f6166c38281090ea212f428f874d0e9d1de60268c6b02322fe23adcbdd07a62f6a3a7c04d0e9d1d4638287a88e5b0c4c6d347058e2216d438280af01561354290873d0f4a01341e98c751806322c08c849317c91c76388871d0b6a1c14055809d00a2013c026872d188e31045f78119023a2f446098493034e311407f83d30ea20c1c3b9472d8e221c7426a872d0ee61d6c3e0472d8e221c7426a85b50e0a1cb4224879b0eb613ec3bc475b82261c4426a80af015601342908c028e5b1e1c3fb87cd0e4d1c7638885b5009a004c00287b907621c743c387c90fce1dec408471d8e22004c0028705076216d43ad8715009a1c3c38e872d0ef70e7c63582e517f11d6e009800507620144026877b0eb61f5418681ed18d631b41e987ce8fab02ac04e804d0ee611241cf877918d62fe408e84ff034e306a3e6c04d02260c345fa477b8ef61c723dcc7110b6a013c026800f000a31045f78119023a2f44609816d02091ea626b87108f4b01440268c948f4703d424147118f4a1ea43d187108f53013465147078b5a0c6438347a58e0a01440268013000a1e941eb83d919060ec43d3c4fb075d1e9629887c88f4316ac3dc44c18f42130426687c08f431f2426187f68f3b0e7c743478d83a61d0a3b7c2c50f16151a3adc78d03da20923a1c0771a6d1c8e3dd87b90f511c4605780ab00a2)))) (q (q (ReplayFast.packedGroup 6 0x40ec43d44eb8b8213aa276c53d0a9222ac274c6a10d5a222a222c2cb05920c042c685b7097e11fc6478548881714f43c9430f83aa24fc18782cb0c5a1a9c7298ba686a339bc3fb434b941e15d450542478c56204a122c6a7076504ae35b862b059101ee27c82451002091435e824506a20f8c42f812b0b7e2d8429e88ad03aa2cac03d87f50c36199435b82470812157414184450ae6160a095c24507c60d4442f8b31132a2db403d81d5160a0e6c0958dfe848b13e41a5880906a2091427c834b0a620f8c20584e90ffe13b4335853d03aa0e8c39286a10d5a15742dc81df07563afa276cd67116221bc0ea82a30e4a1aac31880f5059113a61f184e909da170443e853d03aa0e8c60e872507e61a8400f800d070a1ab40f28ebf0b721572276c88109d7170c45744e9911a170443b440b90a616fc425434b86a209141a58d4d01ee0f8c33484e900f613ac2df880f1ace2e840ea83a308161994537862b09d913ae07b8bad074632746b3880e89d326cc2df89a486970d2c07b824506a20f8c4c285350b7e13ac19b82a10562204403d84e914d634cc162862d0d66222c5cf4d33860a24e2408c5bf1aee20440ea862d0d4e37fc2ddc39f15ed14d64c283e306a209141a580f709d60cdc15082b10b7601ec2748ba314e633b4162862d0c5e199c2fd84090a6a0572676c305128116ee5a885bb03aa18b43538dff073e2bf24c2c3e306a209141a580f7130a13ac19b82a1056233b42df89a112c234cc162862d0d4e1c946a5c1d3118134ce18288c099db26b44d3896507463454162862d0c5e199c33e8cec9a2b0c144614985931616fc4c244e983aa0e8c2744c1d816a028c68a488b8a7e15d42ae434b86a20f8c69f8d470a7a0e8c6a4807b0816307433242458696091427c8801913216fc449424586960d4440082450d7b2dc42df8b64848b08441f1888b0bd61af430e88ad03aa091403d8b310b7e2caa456c9950b7e263a445cb6d0b7e2d82400c85f06970d4410883e3069613e44008809916620162df88ac900313e433585eb0d6e19843ff85290e491ffe44685bf111519ae45885bf115114c643185bf10b90d2e69983511002201440487ff04220f8c0a6810b1a9603dc29884eb069634ec33483a3193a16fc4d281d500f619aa64ec9b30a5e01ec64e862c8cd32d242df8b548a5f26cc2978a768a6303dc10883e309d634ec1a585eb0d6e1aec31586610bde19a440883a30e4a101424181d303aa14c446048118b7616fc526852f130916ee4c58a510a5f0754276c2a305910d2e03783e31aee13b42df8811134201ec66085bb0b7232d46618349069610ec05b44ed974626b403d8cc10a5e14ac276815c9aef2d146aec5bf16a1352e6a58d4da00a286a6a5c3e31a7e17ac35d86691a8e0e8c205807b1a93255c2df89529a8f27ac2df89e29a7f28542df8a089a770ac41a383329a670d443ff8d3307e6007c118826f04f634e622d85829a6702d468ac29f1129200600d801d1001344e01c808e86a313dc27c835109d60cd419b82b7056234cc68a8d1306b534ce04f80b307e6003404781e304ad348e3c582c89a0f1aa435586310cfa341c1644d15814202d414983f304aa00340474d138532225412982550072023c05080cd0af617e2683c58d09013416066808e8def19f424144e98e4a04ae095840a86a313dc1a886f710450d4627b84f909d213ac37b8351101d1bde1128299112a0fcc81e800d0bf2078c7b6845a86a308441f18737109a17ac35b86bb0bde19a46828351115e170443d435181ee0f8c108884d0bd61adc31582251a0e08841a88a330ed20c1447d43518b82204c5384221844a088415886f706a22fa2683c3930a8934162e185bf11022b1c07b83a319db120c2988404983b19842a34895886222524e6c1d31a6d04d622481348ac33cf479c83d31e69104e2b084f7183a2734209825504ae0a4c3d48cec939b104c4e6825699db0d5c059819107f206f466b4357828a0d5a4e6c331066a0adc4e681e2983b0a6420982548ac313dc2b047b78b8616fc3db4bb38aea2eca5bac0b306b52a1e2858b74939b0024006814501660fe2416c6b70cc20eca2b0c4ff0ac220b4411821107c620b447bc84d0e6e203c29e85eb076a1adc330854903a6241c2e188f6905b3074612806f053217e44e6840f07f220b466b82588ac315845438822903b3e1425a456184222a1c39b8f85101e0f8c20684110ac220742e085c317222e04457846101ee2e9c29f85630d6e17bc23f84c3163d207640e845f19da2b8c56a850f09ba1a44359856515bd33b62df888115b603dc6024561820e06a425a84bf0ac217042e180f5163e22bc0cc8d631aca0f4c6b44561835233b45718ad501ea118423f867b0cea1acc345856119f316e426e4ced8b7e220407a819b1ada14ac6b44c1d816202cc60e4ce984f206441ac4ce7803a00340844cd7801a078a669c4730041331e2d584b28ef314fc2cf877899431204647c67d0d51309621d827b183b08dc00f83f89813118429f859f0aca1adc35d86a50d260a8460185e8980b3d6c7d38d2e980704cc1994641899a190403c4bcb8b6a305a5d9c50f179525164598b71128a2ebc5d98a7701ee07b46b74be98b3a0ccc2d6835a97970ef47a84bb59e0e397c2968f0a976725140e98bac95df0e442d584bc80f3) (q (ReplayFast.packedGroup 6 0x2c7428783bd1d8905660cd8158841701e41f1834b1f0a13ec1fa83f7086210ec00f800d07220e4c1c2861b0cd6078c35d82210b7e19941058245171a2df458d893b0a1e0e6c3a042458a7a222c35b86611a6e151c0e9839b120d088635d853d088a0d0c35e85c304421b1c5c382450bc5088636185f9076607543fa874d0d1e04d411046bd96962e9c5c08b1f127e0ef41cd81d31d6d1aee35e8b8516460d0c5d184c70d751d365238b110a0a044c6f046c3957a04d456346bd8b7e2c645bd8b9f17662e2a35dcb97170a2eac5918a7317461414231853f054617ca349c507150d082e4ea8a0b041627ea332cb35168e082c57b464183aa352a30dc4d5198d13b600e800d020513a60ea88be881b13ec03c43f98a1e2dea1a5c4f500f1056e15180ef060e3e7c0ad420b8b4214f42ba888b077a186a03dc03f075d01e603c86bd069613b403c807b0cca1a4c206862507c6082c21d857b07f20074320420b8b060a0c456820b0b7e2d840ea84e884172db452d8b6f124a075469b830503da1f34105434b869613b2332c07910bd13b603c807b07c60fd41fb80b5086210ec00f800d07220e4c1c2866b04021a4c2fc81e50cca10ec21885f907c61aec2df86c316d226445818b2d03aa0e6c27646c391161adc33086a48d772db4598899514b62c145b78925073607540f68e868d4b2d844c78e53123d1a4e03c88228cd70ac42d6859c8ccb27dc4f989df13ea2744445839b10591906058834904f61e6c19a45b9873e0ee467786a88a5f07540e988b882d305a412b44ed9d8216e475f40df8b862b6a03cc07b00f2037c297880509fe0fd42188f8507c60fd41fb80a3001a0e147b784ec8a5f0f8c45984ff082513b6276852f0bea322c287850715de2dfa2fac3a3073e2bea297cba1169e2c842838cc48a4f284c50689e9142e04d44ed44ed972a2e3c5a08b99026a2c52209cbad17522d545d78135164d092607a847e80f3037c03d83e300f213fc209824886af0c1416142498cd614f429485490d5219f412485bf09d9092645788a711121184118c4cd073e11f203cc07b07c60fd41fb80b5016610c421d8895003e00341c2807903f6078c1248c1d0c4a14041ab853d046216fc20581d50a921a84356855d111616e45a383a31d7d08c61fb800d07ea028c048801f016a08c403783e3076607542a486a10d561a2c31884450bd204cc7d0833706d20a840b980eb059111165c88b43162e04d45cd43579aee0d5c2df840b12722e7c58c81cf0aea0e6476042498bf2140447b821104ae05a412443b3934e26044d8813513150d5e5d18b2316a225045d58a73073211240f68eec869713fc209407986860d2c03c86a107660ee41d189ce80f31a2c3568078869728244f28a0313ae284428384490aea3d5a1a1ca0f142a27ac50c813513b90c3e02083b0849317d419a42478cca1012110cf5b167104ae1d18c7c82170e8c122867b08f9037e08580df00f604ac31282470b7e092450680f7044229bc0ea82a3127a0b2431686a71ca62e92124c5bf1741091e1f18b9d175a286c23080f70a5e189c317868b0cfa137423f8527175108861f1899d134a19044bf412b81be203a085c07b029a104c1fb801d07ea02d40598431087617e41ab800d021605141c9839101be3e1444a8be915de088412482a10b2a161409585c115b22b9c55d8ad115d61184261850f0e9904ae4a28a1a81bf01ec123830f06960d0c2df80f707c61894205812b0a7a0754409839f16261184521890716360a8c06f412b9272073c095440b8b7e266c4b089a108c20a8c2d1853d0d861a94359868f19f215721a1c07b048e0c3c1a580f707c618941a184450a7a0754409839f163e102c58b444587c62e8c5cb8a73180a11841518b85103a12fc6768e7c86870f8c4cf89a7135a25942308c050a7a0a8c4cc881d097e345423f8343185d102e2a484610d421aa4345867d09ba149c23f430f848e0d2c07b830f0b8216fc42689730a7a075420582c9088a0a8c2d68a32861f21dc123834b00f610340a68c1d07f2007c00e800d03ca042c07b884d0d2607546c18d7f0a560c3c571469392ee170c4d343b5814602d414f42478696053403d8f8507c6104c1fa83f7016a02cc218843b003a00341c883930bf2051408583570422091c2e08be915de0a841958693076a2acc55c845f0ef11a4e56b8c0915c9091e0a683f5016a0fdc00e80b306ae08440a2838507260e4407b8f8507c62bbc11086930bd60ed435b8a47048e2af2349cb51170a2eac59183bd073236b2208c0c901190d2e0a6807b10ee104c39b8411081a0d2a208c73707c615cc21d83f907220e4c69f853d0aba1adc35d85ef0d26189420885bf137628042d1846109ba1a9428782a113f616ac2ce4411940e283c23084dd0a4e03c423f434b8b0634fc0ef862508221f7c6a4879d0b7e2344505834b137607440f68e8e8f3b235c50c89c113ba07440f6879c90ef053403d850086af05141ab40799116281403c8a0a86af0d5c19a4853842217aa425ce6f090504ae5358b9f054604ac445481381ee341c6ff481181ea1bde37b86a89013074c46146258562359c1a385ad0636189417b4801801607e23ffc5ad06360bda334c3a30a8d186e35b869f0aa5171e15185a70b8d01ee27b807a89d314f42a484e916c514d615182c28a63) (ReplayFast.packedGroup 6 0x7242b5473f8e7e1c9c382850b0ed61e3c00983130e611ec639387050b561ed428587b087e715a41f9478f8f82142c3e847818f02142c3c747c9809e16642c882fa8f0f31042a88c6c8ecb04342ab47278e4e1d9400987c88ecb1e1c38383130ec92ad6114880c8f0f0c343c3429184c60a421e8c50307a12ac62b48c24804f02f40134aaf856e0cc2543c6a30a9d19e623080f108fe19e47dc4a7d897225fc25b4a778b32164417c4a2f832a0d624f2ceb513ca3b320cfc0a1033d288e01f8108943706340b943358042050419a4a1784ae096414982368e971d2c0c6852684eb15e413a85828487085c121475f982e1d7c5eb4a139dee3a441208d1694233c5c79485bd1e551c8e3918ef91a32090474941618a3e0584506c195066527ce4f98efd1a4e08fc75049f393e608ec1208d1e93e7342c11e8e9693d30cfc19e895893cb16f4765429f8136029c14f49df84de08ca13ac26f04ea15b24edc26f045d1ade04f86b68ba700a42e949d7837608d24d9c2ab05ad26c663989a797c6046460049a5814202d469c499f8322052a4ccc99917c5267648f81ed16c5266e14c8258933330044cac11718450f4621483d0932309e411b498b84fa07ea4c2c2810af525fe21e83ca89e70aa427949738b7e241a4b8c33d143925861c188be928b073c61648db91d623d419d88fe90fb21f480f88da90ef21dc616493d839e400247bc5710af208ba476c0f9004122fe15682af004122b615988ac899b013c05684cc9173161c2c1487790ee3172456c2b50041222e21a845a90fb0cfc1a088ec90ef080c620480f88920f8207fc0ff05b920262d78475056a1672402c4630a1e128a3fac59b05ed1f3619e833f14451af626786bc8f5f142c28389268e8329f41a08a2e81c7038c072859c8e4b0ad417b46c7831a0d62362c2a505462892361c1ab02e51a2e2da8f24869311241a444cd81560d6417a4349873213347a1428d86920a3230dc68b09a2186a345cac909962ac230dc4c515650b0e3f882c28c0b028404f835a8beb3a44758855b1d51178e1c183cc8b77143c2318f94877703d41dd44538ce6114a2dcc2a30949168e18e836e8217143c231810a8a9b16d46fd453d80261eba1fac1bb1f590e461fa8390881716a428284630d8a1a0c7cb434b803e0782123cc8f0859079606282631f95042e2d481e480ef13f4085861b00ee189469f824714d62d841518d3309fe13e458c853d08c21292123c10b0c3601dc69f86250b7e29cc5b684f9100a2e5a03bc4fd048e042c312861b09fe13e403b89a516ca2d245068a6f06962e3c0ea846107460a8c07a82c300f338cc24040778216186c27f84f9048e18941d5853d0b4601dc23080790a9a293203cc3e500f2075420589a68a9b0a8c57b8307094901de595898f14aa075418382a300ee16e229ec6c716b513062f1862683cb044c0f2424789fa091a222c1d51011091e2df810b0c4a186c27c84ff0a9a1304123880514a2111453b42478b7e22b45b88b31160a075429e83e508920e6c3fa8246898329a44cf8b5f09822c5a2a6c5bf13ee1b0c50344dd85460c1c1a8410b82162132252c0f509a239f2085c10b09fe129427c90410e6e190427e8741101e208c1d5807988c20e8c1f28dff0d421a2c26e850300f215322dcc72510f915361d183e503be3ae226fc3a30b75129627f810b055612942e084f909fa2ea4411887709a22c7a0f2c1e509bd129615584ff02162b8456184f909fa2b5456587cd09a22ada085c4fd021510163028404821713e441184ff0b8617d42e1853d099e1294230810a894b1534560410b8b8616e40858aae84430b1411084a48b4714f44f189f1141e26ec4ea83a308c2168c2688cf505421f3243ecdff07362c0243bcb9116961f345b3485f85460c1c07a82c489d3074c27448538cbe1aa230dc2ab063a186c0b382d6901320244ab454d8a9a2ad22afc53d0abd20b631485ec903b07b42aa4813822616a42318505201e07960f284a488f3007c23c480585460c1c744479d83aa14d2260c4cd073e03d418384c08beb17d42678abb158a112463e865907c11536224839b0f3a134c2a686a90cbe0f823e6c3e5074610b456e867b02661acc42983368b7313342dc44c183aa1302105c46304151e764b881d111f1082e282820b201d1e6e1d1842d0ef3323c2a746c78d8e2cea3a6c4b7097210f428f461b85560c7430d4741958617045a546c794ce2804589830709a21b1a381c2a308c239f2363ca6714022c4c15180f50732212a222c445148d1b0e2df8d47143611144ee46bd89a6132457f46bb89a2131458445218146148235bc0b308b5199626889d48cc307947ad43f588720fd230dcf8d05a9178e34584de86af0a8c0e783568a8f118c2828f968a4f0cdc67d833286a303d41a8444588c20f942668399089211f420284138cce19ea124c5ef04910ae615c8330881b142c38143e387c6281c28289fe87c7142c28389f8866b0ccc19a806d05710ece035806d06690ae615b82b900410e467c284bc86970c1c537434383460dc2122c1cd05950886314868284171a3c3428f9683cb1a14347407984160f8c2068527069610341fa843b0862082c03c85f9101d01e61a5840d07ee0e44006801f1f0a082c03c83e303ca08842df841284432e3c4d28ba11752186c0ea8b7f174a))) (q (ReplayFast.packedGroup 6 0x101645984fb111a13d445388af09aa222445084490a0a10141cd88b091571f34518485b83a6216c16545d5982230541018c12827700a405d81510baa04ea42ec01b001207821c9c39307ed1a2e3458f428ed703f43b540238af2008a18bc3170431216e3c5854a8ed7076c62c475f81e203d442e47498e42224407789ee8e4303c407a885a824326c40908bf502362f5a38bc5930b360be2372c29906d91b5651a8c928c4716b417c440587ca10143bf412982521d222efc2290ae10bde0ed810105b5049e2cc859105ed04864d38121024d139e1408e34881f041c3af43e981c21daa1e1c4db20610a460c88a1a8187030c631427f881e024a015c02b176109de273814484df0aa418c82d684b709bc39041f380a202dc00c83ca83cb3eec0fd402b83e6330c0158cb90db200347c5402b831232c412d8ff5197a2ba430b8ca9194e05e402384210dc23fdc65b8cab07a609dc2ef865503ca0d8c6568203005509de0328717195e080c13b41f3831232c430b8ca9194e07cc36a8ff5197a07946568aab052107ce0f98067086e32ea0f9cca703e6330413f8da9197d07ce7fa8cbd15d210946538047031232c412d8617195205e42f286470a5a3c341fd83c319760f240f984ba87873fd45e98cbc86c710841e983c2852332e430b8ca903ca32b4541855119561b947f9862305220d8c2da8cb286c315a45a3427f8c2e2fc20f9c49909b21452015cae90092185c65486e1196e00ac1e98cc10e2e4042015c617195207cc65d843900de0fa40158cb101a2408c2bf8cad0aa2330a015c02b1fee32ac1018cad03cb016c7c580a1146d00ae30b8ca914e6301412d8617195207cc65d842115d2012c026802b181232bc0f28cc30aa209de7208cac83cb15a42c3402b887201bc2108ae900960fa405b81e5195a1544661802b04f632d46578361115507961f4827704fe32bc661806504760792604c06504763f2a602cff719550fa61f48bb097e3047c6544ae981862ba203ec3d300f92fa60e3823695d332a430b8bb087d3027c02d437b883e0dec1f44a37801607ea35fc4af0d7d1b5608f8cbe852f28dc7b2417b82f609842ed425f85820a5a0f9cae90186012c20f8067031232c412d81f314e6177a0f9c41f0186012c033825b03e633040be86d483e729cc12d804b00ce107c06190130cc6176c336865504be030c20f8cbf03e62f4e3708df284bf36a465c86e100b632dc04f80a307a60f9c1bf84d9205d096e12d825d04be32bc71f8cac95d30f4c3708cb6955b13f426b480190023dba555c20319562a0e7fb8bb094e705e46534a37801a3d8a51acc8907a6327a514c2d51f6e289e01e810482ab055460749e9946e2ab419d8a7492df29cc574833b1555259e4b38a3506822a0a4b3c33f067a289a4b2ca37067e0cf451444b1896212b42ce495b92ca256c4b3834112ed25964f48965067625ba3a4c74918452eee519834115012ee65f88bd2976f2edc11f823b199d2ede664823d1ba921165db884901ea21125dbc0ef01e225425d9c00d079519ce0348b8f04ad11463398450912f0cdc0c8833090c3225c07a8860974303d407888629733033420c888a8acf16642b3864c959b16741958570953f0cf419f8a24906f2a7c0ce819b106d2a7e47d8199107d2a6e2e185bf11fd29962e0893e910f299444784d1110d299626584c5110925c619f897094b7296c54d833b159923f654f8a6506762b4a463c8c70a5e23f23ccc75f0f322f3408c8bea972b2e5455e85c3163d2e562e085bf156d2cd6005801f076102be0578b34971f001c00b81e2971b08fc11e8d72964301a40358173014a026c0d547b98f722c824d0c9a1171a2edc11d8bba971b08f411f8c2a96ff01bc036857096f730f42ad8c5096e3124c1d84b6d80da01ac64d49a1977230a41208c528c1b183416342bb803e007415d465184ae032c047449d9c8212742b6464b91a228240e889528c8319044d081cf1271105e328864a85fb105c17e481d8b4e2072042c08504b12da625783c8883b002c20e4b67855a0b525adc0cf034d28360c98a0c963b011c0258bfa8eff118c3bf4a85807e040a0aac155163a054c711415582aa2c723fac5930fe928de5768a85068228da5a4c27d04012d1e13d8236886710cc1e74b419682054c0a78cf6968333940aa8e2696432c8465c4b35997e35640a88d6a966335440a88d62964335940a88d52963b33cc0a78ce092c72c744de81cf12c52c760e981d1128d04a6094811f023a31ca094cbf50252300258acbf3023e319a57fcc39023e2fb2179c1ff03f60bcc7dd421f9eee087a577c1c7045d2bae08f8bc895cf13640a24ae5838e3d7a56cc00915b11e66091879895c301940318cde95b300741d748ab80ca097411d8fcc8ea3348c3a842e19bae0b846e8464f99960b8466845d98c9e176243fc8ab033a21fa568c86d107e07b44554ac983be40fc18bc2a9062e00f416b4ac588d212da561cac315c6066c4404ac3833a066445741f387ae07ca55dc27f03fd2ae607884828f8310e41f847b58b36165425b45138aee15b2217c47509710c8e18b8fb684330c5c68441b7864606dc2898218885310a4211842f1ea9062e0c581428f1f0314228476b82ca0512384cfbb03f90f06036806904a21c2213bc06d04ee02da1bfc42706fe0f020e4c233045e) (q (ReplayFast.packedGroup 6 0x184a121ce4704861aaa2eac0eb1f6d11e600d8478859303d416445238b3a0b86002852284430cb40a34073800a03f447640518a6e2efa027c68700e60b846ec404d854a1d0a009c2a3058d00467268eaf0a5a3aaa007cc1718ea14b463840058026013c38387050e4e16fc0028781061a1cc2002c04d0026013c382850306020144007800500221e842d584bd0b360b5c16a810503c202b60b68710809f1c1428183010e7e013c38540ab82260a8c110401380261cf2026c0ad0b6a013204ecbef04062fb2040c5d5162a047c57f820317dd01360568301002602ac04e804d03561cec61180810b561eea17fc2ff0b3612e2387c4d907e114f65f5811b179913361018c4c809f0144027874f18150c2e2cd82d6815b013c056874f0f9219ac26643098e263a9a056c53d015a02ac1ad870f06160cfc184430b8e2a0c2c0094715809e1f3c6aa871486131f44398830900251c3e3b980130a7a0c2c38747b1840e30aa3b8c11d18351c4e2a88eb08a7b14f45838051009e1ec438285030e260c343b887070e9e12f439f4b07860214f2500c46b1ce9269e0208054913b15ac2b8827b15dd192e13c89a682a71904325414f829e054c0a88d68829f00ac0a78cfc8c3b228c44e850f115d0f8e1f18b071401105e20b8d2d018a348220bc0bd017e3c1a121c61d0485052e0b98077029508ee11d8d02874f100c01483d306f20d8c20b83a6967302945b683588897019403080671a3901d603a844b19aa100c70c4b33884a1152596c65d07b9177e2ef843b0c252c9e2a182270ad921d6634811917b10fce1148254830310ec1f9407d80fa0604029486595f22cb41cf8b4c905f21944178874964314ec0e9854a960f283c28789fa87f30fe45d14ae98a0e1414588407385ca01ca3f3c7e71b692b8622288d7157b07440e9895695572e340154a839b4639c408b8e00933f05cc27c899e884f109c814837e94e70b2c803820e946f0e8c37b866885d714ec1754a35898e118c28285f28cf3066c26786788ccb28d433289f0946b134c26789d081d305240a380e9003a02cc1e584bc8327064c0a34a3189a604c250dc38312fd27d64b88a9091333ab478482031dc1107e05f841e910310ec1f848679742226407789f68fcf25fc3f3427d8e2e09f43a7462180821882432c865105f20bc440834110cd107e1ff841f0d9521be7a58e790a5a3d1a417c33d067621ba298c82f0b82170c55444eb89d614c24d8c599103d25be6cd8e6b022e37e2164c4831c660b224b3c96712dd269e2ca859b17d126564ca8b4308922e424cac50b08922cca35ec59f0d79037e27e80de8f4b0c74590478f884a1e3a213c4270f490dee1fe837a80fb108403e43f5849a0fd2400c0d110011afe21e86be93030a64129497d80c22b8217ec0cd05f9058621c81608b770ad417d45a18b4216ea222c2bd0889258608d899492332c1c58b850b1625245601e8fae84ef064c070816704ed1d3e2c9874e8dab1b5451a83d707aa321a36ac6d519060f64648490984fa07fa481c69b04b1214e4298f58916716a41de853b03da155a153c2990d36266a09cc139097104461538eb2821f04440878fd2916314ec40e488d8b6a1c422f8c5f10d11222672d867a90f3075469b46bd8a7e15d42aa46bb8d7a1aec58084cb16ad1446249851090c300fc5b8407180e22edc666482d85760e321c9c11307250b2615282c8903f0be417d827d03c91dfe1d785b305811cb618e86f28d3b1a744be46f385aa1a7e2ca85b68d3b16fc4c0460b8c1608322ecc3b709710e9601483a50bb201fa34dd01703bd1a3629185708d0f3a0c75182e71bad1a0e08f8bc68cb713e4220458f81de03d443c456389da15147cc800b02050b0e15282c28abb01444b04537990e0ffc642444b80ea38421f2c3e508962452288c03f19ce0ec2038c071176e374c1208de8847b01c411e8a128a1b0e3482844a78016006c082444b92060f941cc8908880b0b4c6e043e58de6240a1cec86101e203bc4fa43978192024a105c33b06822af20f3c0e519a506ce0708144826b00dc6824133806e023a06fc4f509f61a7406f8133026a0f9426a8b78826b13ec06f813309aa2e045888b85026a2e1a099c4d51671037e202849109f613d425f84990a32037c5a18b4b0a0a066c0998a510416044c09b8393152e27ac2da89b282672d2c0cd826f13d603bc6b681a90636369c189891881bf13d424c85190d3a101424880df162e0f942318b1f0a0a3d6c3478b950d0a3e5c523826f0636277448580ef0e59037e34e8499080a13d4242848f092213ec25f813317222e6c224819b077a079c53481130726281c1cb80df086606cc6e540df9722380418e80de872f29a41868936872703bc183812d105a1da20f3cb91033611241378a0701de2e5c1cd8d631b5e06ce7be821c826712641f284630a6e1414288850d174e14fc1de85a50366138c099813715520e4c5388113094e1a0c34381e70ac6084419b82a10b1d0e4e2d682b11a7619ac56181a9072639ec134c38d079906ce2d283bd0a7e208440f868f0d22196c342869f0d66129c2ae8563021e09a41ee83df0aae0e5c1ce844b036514de231877f0d1e1a34342869b09462e9c224819b0a6d1a7620284fb09ea12fc5d48b55173a13545938b890892066c28284630a6e1a7434284a3175d) (ReplayFast.packedGroup 6 0x1cb202ac1db00aa1254247869f05ad01560ed805509f6078427a87710d721f3c1e68513061616dc36a81011eea1d0c32b8747149e3df41f8451389ea13ec2d88485092226cc16b859904ea2274577851307e11ae614c87110dca2c7c35c818d01921e861f9835c8ee30c8c2488fb08887110c5fc400196da000224dcfc11c720db202ac0550e5a076c24882dc89132eac5a4444b8fca1dc408e84438fba2fea1e8c041075d07862c086b705d20dd202ac8b903b601542db8fb10b2a06e43e784fb05ae0f3408083af012a13d47ba83f703c21b543a183d083c3160435b82e91691037e0288afa80ab22e43e783cd1172303c0ed8bff0b6213d406f85190e8601543e784fb07ee07843d0803903720f461e1857f0b0e1ae45a443c3989e014464a8ca50aa22be206fc5b101be01560058f770912015206fc4f50f9e2ffc27d83f70fd221740f087a1000e040401c81b9136624644eb814900a2037c5a48c051efa3dc45f840df8afe146406f8443078605d434343c38a32112c58e849b177e014413283d1078602fc78685071329303e0ed8581169230367be84fb0439017e5b6805e981316fc4854bf197e2126a602c919040e318463283d318bd2ffe020849300a92fc6489890f0a0a24425f4c20517de04746094b89963e0dca45cc2990e221b940c681a701ae22e258ac70717110c2e185849695e332245e38403193d288e62383d5188915be62583d91889076e57981da877f3bc477783d31de5076e578831d17d2076c1df832313660b5c2cc856f06da0634174827506b915be14c8bfe877f2fa4253803d020a0074511836d031a0ba42c19043077e135c2b783b10da9288e14c8a22949f15c42a181e0943b0814627456f8d76287224dcc8b09363252170cb15149d01be2b6856f00de0b825a4c31d06e92bce18e8ba083f307e45a48370899b319c2668c38918700fc1d848c1918616fc46041db83b62bc626b872c87eb1d0c65141db9fee135c0ed83f4887726cc1ae43f5863a2fc20edc1db09ae30145f4831d1f6216dc1b68fc10b2a063416b8105003a03841e683b105d217e436a8281130a161c326843b0d8228741fa805115e213145794c0597d20a641b58bff89ae2fc62db8595144d2fa618e879905a60b443888a26948b24ec2df894284cb09941368c5a8e7f1cfc5914a1d922a31cc626820718cd25764ae8a45048628725e9c051122d0d2e1a583b0978300740068104963f028405881a68ab7346c698855b1a692ba66198c3707a630c248ccbc118951d0e3a1891915d22c7a5e2cb0516462bf43cd8b16978331141e98c46977f2efc5e283d317812f0e1e786d496f72dec6244bb798ae32342ad8c848ee31dc45fc43c39922325c60683c317fd2ec601f804105b92eae3b9836c97532e7c2df8baa974301647fb82dc973b0b6c2cd8496971b3df41e74b898c260b5a37bc8e10226246a33ac6990ce90ee61cf86f707712de605a8fde96e30e7c3bc881485130a2416e4b578a7628da2c4c5890901207629f8575103919ce0368672957f2afc2168ac0810b399430a8085016d27d64fa841a96ab160409a8258969b01dc54c453583a614d25a3c1fd1673002c7c5494b8fbe2aec2c1452f8a5e231c0e8894a966703c437b4a2981de0b2a3c2c0f101ea21620a0cb6d028103160628b3281cb1234072464b860e1e12110c1910441188e195864a8acf05b42488106821f011c08743b38636188a11ec2810acd05f61548a2882f70a0c11e40c1818205ea061c17d0185099e13882f2836f099c0db42b987660ae2144c03f05112ca61cf839b1492044c5944b15873e2922549c39f07362a4a584c0a7167127a673a852682230d04088469382360bb21fcc69307f125964b289e8958f0db41b781a10d0d2a5e563833b152d2c1e1b7819509792bfe23984b894f30b5416e80fd0e0d28ae0d08371032a12d2513c2d505ae288e42e8a2693eb003404648139026094a07bc0f71095269e064825492e7033468949718b822c4248ac973121523b6071810481cb039451148bf80a22402456c19910fd204e6898254901314145d3445788b2115c05b47eb886e368420d47d19f3220223e7c01f001a07823e4c05116990fe61fc8b8a8f7706841b741c9839215ba3d0c219062e078228bc4710a2e302a3c0c4e9119d148604f8520888b111446b46138202184a356c2530d5a09523b5c195016d1916158834705f113062608fdc8c2703ec010414185561dac32281410c2501e623080791fb91dce0c68fc7034d1d0e48c85070a1e2c2239fc5bf1631082e39f8a2b0e7e082c53c473f93ea0cec4b88a468d5b00e40f14235838e08d21c9c19b09920e4a09bc1371025130609b84c08abf1a84356855e8e7b2bfc608473b8e76047c60f8c1b07fa308239dcc89193e0ff464c40ab8b520c1c05547278e4e1cc639883ff07fa34a2398cf23080634aa028c0510fd60ff42018bc28e4f34b479784011e491c5658a8e6883670b344d34145828a06cc42e8c588e27032c0494005800a2452346c0050d19079e00281e680470014011470b800a3f6212fc00504bd139e00284e68573001415c4335800a0cd2146c00505191c1e00288be8e0b001445641dd800a077206ac00501a918560028614868b00141a24687800a3e6a05bc005016d0086002802088db0014236461385c2))))) (q (q (q (ReplayFast.packedGroup 6 0x118467a842d057e19ec353854a8e2b0e6c42982ea8e1b13ec1d784968a6b15043f341c790ca0e8c29a41b3838e06ca15cc2a505711c1e1128aae83070aa458482f88117161c04581a682ff05fc6df81871c8905fe0bf81831c091b0e00f8cd6845b08b419a46b995da23fc72989768d3b08a419142b98a7628d2116c22d05711a0e0a98442851b08a430885df010e0a3232bc1550a510c86285889a820700f41908102846f08dc50b465189b212ea326c39b058514d61cd8b0283bb07744cd4137899204da21dc53b0875051e1828534828b05140a3463786be22b20bbc14d0e9104ee0bb813a8c030a8c15288d883bb1c443728f7d01920772254c399101d11961d1839b1609043e1de84a3095211940874237806e08da2fac483085a1c822c2c0b50c6d15862cb89b08abf2c7c7be821d0e5915761a389908ab7034412c4555842a082c1de8964846f06cc09980a1046d154e1da85828a6f16fc49c45238916148a26fc06901361b0a1e0c069099a27cc1e044b1906e308a03ac73b00e912267e88ff508350ee604a809300120ee2225cc4704063182221c55f1c8d075e7bb81d68877169c0f687651ca50a4e050829304f2204c12a84190b050fde1fb888f08c62242214c1fd03722d9a1fbc46108be226a17bc2f705aa076458a4265877a09921e1cb41166200aa1dcc09f02850ede0f384b687232aac6b8434b8a761552127c24f153e2eea19ec3a3194219a213bca0d04ee149a192cc19023e2fda191c331112e0d6a18bc49305a10b8605a820085bb256c3418c3904821c52121c743190105d621b8175003e090a168cbc11185048e4b782d1024604746a042d19ac204646e442af98f231fc1ea8c7a855b0ab41a0833f14f50ab650f833d14590a262b082891e660f5c798428987aa0f6479b4271816a2dd2132c53b0aa604342a4424f95522b8c19d8a708487150406a4215842a23f211ecffd0969085645583410f9a29fa0d9c65104a5065652d8741067a0cfc510405f80be2dba0c8cb7f004601ba0bac3cb0db210dc05a81c881bf16f463b40d591ee15aa056d00d172d017e2df8b6280032bcc0004055871a12e2000c31d00be000419180ad00aa00042d782a9062e086418e80bba07e0bea000c05f063a000414c87110dca05b40b78255034209e421d400181760c741b6800100be0dd406a81a316f2139c27f8d3881ab05b44d940bb817600043e7805f063a037c16b8073037e035407e834b0cae0a5402a8fc3039a16042bf8d8d09fe15b4127836909f2059c1fb864d032a05d46a784bf09622f140c883c300a2141c57a4175825212c411e40df81760c7402f800105a21f3c3838039048602cc02a82ab16f206cc2cd82950b2a2bbc2cc80d5039a0a0c2c0857f09fe15b427c83910e9a12fc06f805102e9037e13283b701be08540288d5c842b08542a786a90cbe0f7210ac3e5042a0b8206fc2af01be0a2409e865907b909963f4844302321ae2121c68705222b1a0c8cb1316022c643cd8af682eb24045448a3b15fa0d0418688751bf103fe26f8b0081bf2d344c7824316c9035627e805e81770a0c000805f063a015407f8f7b05ba0b5453c80eb01fa166c2ca8599055a276c14a829d04e203542ae83c7071607cc563857102ea06840ca898503221ed425f84ff0c02024405d869d117e037c13281d10e7d09962fa830d12b902ee05d826510de0c941dc89ad135615d43e443b98852156c1dc8537130510a64d7899316ae2622192c3250f9210a42ad85750a6e2d42214c5bf17590c963ad81d1186109961f2826505c201444c342e187360e7c4c14265842a1f24132877100a20b82132cb6b07322d3a10aca9307360e7c0e88243165d02ee15782650512085405d8bd30772247a06ac0d516f23632157c41b00a22d12144c39b073e2caa132ca5514d60ee4537423d88961fa205dc97d00a21d1c2148be9182e31046388bbd017601241328f0c80bf0c7402a85ab1f0e017c19183170552129c4768a7702fb262c17d405f82fa0c7402f82990e221b943608b1f019206343d088b880bf01547c38489051201542d58f87144e166c27b805f16920db43608459055e0c9202fc0550b563e1c51382ab0b36017c27b829d0b02161406a823d1f0a27d2244c0550b563e1c51382ab0b32166c02f889d086e0fac06a848885132ec41a582888cf3249447a893f126e19e442145a3923e141c48e445988b2032420d42af88823d9a06ac29501aa1a1a0f0cc37040a312a0bec31d00aa16ac7c381e1055205f423a881e83c30c7402a85ab1f0e078414c8a270002166c15782ab0b0a08f400687cf0e1916165bc8f7d0b4508f614a8687079603520f0c31d16920db458f818d08760c7402a85ab16922c7c1b6818d1efa0d140f08f870b0a0db416a8a27007a22e42fc825511da177411e4585863a0db40c682ab06b915765d8855c81ab2c1c06a84bc8adf15bc62640e781ce05ca138c2710b091dc60f68b7a8eb701445db89168e5b15ec2c146b98eb62f82185cbcf04062f4202ac30b00aa3fdc02c8f8b00b63f4462c80090346034434fc99f06e11a0e66c868319fd0fd628c83f486170c2c02a851389fa13fc1d5430b80aa13f426b831d02420c74396805509f205b41ba87110b021f3c1e685190daa1d0c3a341db82de0dc202ac31d1742076c02a82dd0922) (q (ReplayFast.packedGroup 6 0x3a720ccc9990c36221c0cc853c844f0f3479642198ad215ea104cda31b3a0f4c6cf4207835204a20bec3b50b022f0a011c0230602022e15485ad011605f47db41eb8b2215820a7c3c30f720f4c0a78e2d029e33ac6ab41e1878602bc1ea87b883b3141c190418383062ba20e4c4ed0dbd06ae4d38812823b3ddc0d9410f8b5e16ea011c023023a043c18985bf1429060e102891882bb287461d413d83f611e40f2411d94120c4c49c410f8a6e250205dcf9d02b9008e0118301017600042d68182817702ec011809b000e3dbc0528069002a01ac0878109023a06ac26f877b039104760118015000e043c08480bb171e026c7b780a9014e006400b83b11c4a07ec1e587470b020fbc08e84f90eb22f3a08ec1e10152029428f8c3b062614ac3b3410f8046043c05380a5002e16b418081fb0ac21d6c3a7866b06b1043e05d8023171e026c0038f6f014e005c1808e2503f60bd43a38d2507d502ee011872b0b7e1cd205bc1d303a22532045c2a9017604740ec8d0880870c4457140238602008c02180879a12076408740238432010c05b83010b5a16dc25f82990dca1c441a38617027a008c1d5808b062627c44ea839f010d022e1d58299062607ac4e889cf0746021e1808c5f0412081c618849b1889008e1a7834d0532115c2fc802301161572011c4570bf215dc0118345010e0a9c4cd822706c2010422c41eb8b7e27dc50c839f0e3a1aa433e8483085a219c27c8a06827b0c042db84bf027a241c468891f127624fc07a839f0a76167c51b82bf122613dc498413d8e92302418085b7097e16fc4928943073e0466408871c816f010c18080b705520bdc00f810f855216b408e40b78086086418085ad0b6e12fc7c3871109ea191430b810f016e04641898a0e82330c4c4ee8a1913fe1c5427d89ea816f02dc49f410f86023e1c27a85190e22043c2df831313aa282c4fd83e3077a325427e8b8c821f16fc48388d1125224ec47889310a760a9428785f281fb2054596867a81770aa405d813d05b20bec7e082f881770aa405d40438232010c2d68301057216dc1a5810f03d60c5425f8ab715962b7c07e839f1a6e2ccc43d41eb86960c0418a8f870b5a16dc25f8ab715be2b3c5718d370d421a0440284f515a9043e15c8301021e0aa451380fd855216b405dcd091f6e03f405d410f8086170c5ca804302320ae41a583011f0e16b42db84bf0b7e1edc35c8aed15a61a84354853b0b4a0ef434086990cbe09941ee83df0aae0e8422684470a5609b40f5810e86970c042d685b7097e2a6c483893b0a7634dc35086a90d3219f41b4891f073e0d2a1b4c93b055216b47c389290b4a0ef42ab81e905f50d2e2ea84828573010c10cc21906261cda10cca9b04320c5418989c88433234418888fa83930c54189885682330c040e68d09023105f608e848b1f760bea08cc043023104f6253811d82fa0be208cc52f0b86054a05bc8f5128624dc49788d70572242a021c5ad0602010c154821915920bea021cfb1097e0c040ef8043016e04641ba8189155a3e1c0e4813d023907261808fb106ea06245568f870695046618080b70086077c7d884bf0c2e07247c38369027a1f4408c8d25052a1d6a08cc30106da1d1c1a681fb001604640848bce827b2af40e8820503a625546a6894d12a21af409e86ae86d30c040e48f870c2e0d2e0ef836909fe0d2a0e4caad1f61047608e8c10823304645f640b7860202dc0c481c907d6041c180879887d70c047d8818909221e620e4c5ad163e34943a640b786020dd458f8f7d008615ec1808f7d0956160a037c02b155609046c9404383be0c041a3817500de13fc39084fd075602dc14a857f0b02062424e8687039210e41f6804307d607841f78c11187614b457480ff18610fbe0e8820503a624644a643eb83be0d2c1b4c1530b7e1112021cfb102de159c69280430a2d02de390837506da068c1a680b680df0c041a383691f0e01bc14a857f093a0724273868707d60fbc28045178e0a1ffa273c34f05e90d2e1d583e5186101be037830106e901be1b48301068e05d403790251a4a063a037c61703be01bc3a38301068e05d41b48b1f1efa12ac30b8f87020e077c2d6834b0a2e11c41a28aef09ee0eac1f2873b17b512ae10e80d70d810d2e18083691f0e0d1c33c8f7d1f62185c58f849902ea12fc2c1834b0b460d3c39c84e7068a1404255839508b22ac43b845a386020db2255c1df1876168c3bc85f4869716fc0a9406f9f62185c18083691f0e041c24c834702ea077c2d681e91c821c5c3b2800b0036007c255847108220ec403785730afa1dc43c08741073a219c69b859f021a0d2a3c0c1070e7608245ea4771820e077c33c87710e761d023b8c10703be054c39d87810a0e2f921b4c301068e16b41b482950afe12743a78aef0ac215b21b4c30106ea3ec426b83470602077c2d68b1f0c2e3df43ad834f06d20d142428ae50eca1d1c4d088c08ecb3eec38b475b8b5a1d363a681fb05e91d3615982f88e8f1d1c3a6411d823a2fb23a6c7b1184d1d262df88d68e8f08241028c3e8e8300ac6b88d7b1afe35e4555807c8e772684422471783f6262c5c445f388c617ca1d9c5bf10cd063e0c7871718150d1e158834707651cb62df883e8abb095412c81bb0ab902de05b8023112a0722390c34f0f751a8e3518d36857f) (ReplayFast.packedGroup 6 0x176c0c38de281973b8c1b180cb1dba0e2c62080d11da6098c12e8ee51d9e06042b484f71f0908860a88e3681970c9476f8423019619bc33185d104420a3e76980d1188108861928edf04c2098c12e8ed71dca3b3c0638d1106a60f9c2e984d909b605341108e36819700941928edf0172113c1ff83fd1a223b640658ed304c60a3a1b1c3631a22031e0638c4086d300941928edf017211521b1c3251dbe3b8c21180250172028c0308de3008e061c2ed85e50cda191c22783fb08060ffc76c8edd0976136428a849910e10a3e1478ee486a70a3c76c4025804a3b846208179819e396408f8de2804b0d4c1928edf014600941478e2b1db212bc62084371bc63b8c06880c7019e3b7439883c5008e3b4c6888e590676173c32480c306f609742ac903d1d9d009677281791dc60d8c76c8de3008e061c62083251dbe109405c80d1018e033c7698d111cb2098c0308fe700490d8e0bc8ee3064a3b7c21280b91882034406380cf1da6344472c8403067614b42294179864a3b7c21283530172028c3fe8b69095e3b6476e905100ce0ff40068c41035a03440638e591da634446f1833b04c6011c0bc8fe686a70c9476f8c411db60f4c3708ed8869b0e141d74025806a0cec1ff8edd070a009219dc0271fee3a0a012c3af10c20fec0128d86864b034c62043238f16400217fc83901de232a05dc0ef0c96066c05d42e38cfa16220a0c69d0c220a040a042dd8046235c18388ea85b30aac19142d185a2216407889d085a31e140778884826f04dc26642cd8996128a15bc30d060e2332157c4350ed50a7e0228c0080df01bc1c8428d801630d2144c4d90a3108a60118313060e2372026c04d13a600044b88ab2800f0c64003404d961601340e98904809b0a241148a8b009a2c32114c28916222c3429d8229161e15d448281d30a92110c35082110d32207451f8d67053d08a6588829f120a0af458687c3037e25e472986ab0c621e741a38a3e837f08a414c898107e61ab43d486c3007206fc15b81bd0d1a177c14686fe85130a24482429f8b822aca144c023060a28fa136cc39186e0f5c619426593ba4004548425f8c9e0b8c1738d1084872bf451d8341151103260648d1283c316bc17f412380b207840cb812283c316d40f040e79fee039a0cec153033a14bc46389cb039e25d211acbb31f1508ce25c84b508e23dfa105c87f0c6e066c56f41e180b2078408b811f1b5507866a081251c1506963a388768077010401d8a16833301dc119417d98de31d426d8c06815b02b41fc8b8480a70d8c32985d100a607441d340ad87f202b209bc13702fa080c225849f17dd05f6619849f17d9053e4cc814f12c204945f5414f95d62f32052c0a51be237d466783ad1bdd05267658f1504063bd2052c11f0149051626284c9123d04de132849f17e5029e1928c7e814b399c6788e61075a398a040c0810999026e43e88da80db170c47f406b8a1a1b52003c5b5000d0056732829e800f051400080150f4a0b4c27e80a5014e001c7c5801703fa02a40368085053e1aec1e04015828a02945b68001014e0d4c0038f8b013601a403581a5002a16d44cc83250ef61b9c374833b0dd500562da8001028a2db40038f8b002a13ec27a80a90136116c1a687770f861f1c3cb87cb026e1bba00ac09b014a069400a8007020a16d40cc4145829213f426b814f028a00040a484ff07560b4c1668ff702fa09a435b86bb0a4e058c4cc417d828a05247fb86bb09f20fd20a7c5b5028a00040a484ff07560b4c1668ff7029e09a435d82d8829f00041aa820b028a3fdc35d8c7e829316d40a282cd02fa13ec0a7814505a605f427a800109f605241668ff7092e078413486b713d1078600081a91fee1d0c28c874482fb05141698ff705a105262da814505a60b347fb800102920da427d814f95b210742d9825e8293051416982cd1fee00040a784fb09ea125c36f846f079a06a40a4817d04d225cc0f08355105e0aba0bec20b06aa090a0a7c14505a60b347fb80010d76053c134843304d9053e105835518fd05160a784fd029e051402c86e10b6a2e720a2c5b5000206a40a28999028a3164188800105b905160a7849507da053c00084fb026a1adc07d8101059e10cc0d4831109ea0fac0a285b30b02122c29385230e120a2411a817c87db053c188834d000206a44cc8c5905b90d36167810104d213ec3bf417d810205f216ec355069a132c10a417d8996268445e414f862200040a784ff01ce0eac35d84d702fa10cc35b858105ba0b6616c899885bb0b3c0b8816d02ce0964293828986aa0b74157417d80021b5413483cf059e162c4cc414f862200040be8c5907da016c06980cf008a3f443708f8b0012027c0a180a106a616d40a7882f05110fb60be84d705a300041b4417d8622000402c82d1094e07f41f681a90d76135c0be83ef899a12c21f6c059059e135c13483eb08320f7a1f5cb5504d10f7e2c0825887630d3463f4369835206621a6cbd902362fda121c51904850d2e24a82d0868b2c8c2328afc86470c8c139880c864318643ef825081cf01647e8805b18b20b6c04f80cf09f2039a188c00117290be6472811312510bde7e8855b00b50b662c5821c857f02842eb426d86aa09b2134c6d50b6609a215cc46d092d09b6157882f12ca065410a83bd01e213446d942658896))) (q (ReplayFast.packedGroup 6 0xc1419ec025067724243ef836c864f16dc2ca80eb05ae03d419240fd8b6e165407582d71a9e3ec419389b9137e26d44de83bd067203f44db43398b6e164c090432781d616dc2c983270243125c3708120864f3ec407a832709fe03bc43443279f6203d452b8a3d14b2353c5298a490e2a021a07ec4c3073e03f2192c5bf01a90c867e88033054d083e7d882991336083c7e884cc861712641e68c011946128464943098a0a229a0afcff501ae053a04ec0e10f7e046c04e40e186162f5204bc0e1012e057c041410f861a043a052c0a51cd237dc08b8d98858f29345358a4306120b1a187c6e100b21b5a163c39b0a9e1aac31882c710da0c3c51442c786420b1c6a78a5f09fa021c5b88a42858f13fc27e808714da29341d1854f0d5618c4180853b01ea0b1c2c6833c8643290c18784bf155a13541dd8086863313f4043430f86262392184c1d311c90b8e2df8262828f14ec0a381d30f250b660e982cb10b60b8c317429383a62a1a147c4d309a2021a142c2ff01e203d4418407b89da01ea045c31901150a060dc8320831f06340c7427f8dc21222124c0cd04fd091e06b888a842f134c254419385020a4a02ac47300a903a60c980e880ff00a403f415981de0562108c4cf0cd20e8c123420d83120d0c02d41658d1e1184267824882830aac0a08ab50d3a15e4149410d86363e1a06ac0d50e6e23440b2810d1f62083c06c820c841f06e430c8980841b035439b88d102ca04347d88a0b137607b4106820f203a283c14c8767188631341a0866504c613ec27e81bf0abd083e1b389091826313408f8bee841b1b94484802482cb008c18689ba821b1cdc06a8a09111a185c2da89d50ace2f5c08689e3073631ac24783aa821b13ec27f875f010d0356505810d1412275446881df042e05942b8856b04f639042b9857d0afe0844142831b068e069459c80d482cb2824505895311a2394c355860f03be054c0b2810d0b32150c142820f050608340f481ed13760c6c1a387ff034a3d7c7e8828e842f2824505895311a2394c355860f02a6059410b816511a2282450589530fb2083c141843712a6077c0a9816511a2282c08681e903da26ec18d8309034a3f442b4828f82f6340a107ca091416254c4688e530d56183c0a98165041d0a165048a0b12a6234472986ab0c1e054c0b2821793920a141074165804605944dd410d941628246a68953141e1cdc2ba810d1376189410b8262821b35344a988d11ca6043440e42119376254c468815303be07fc21d821103da0f4c7454217842e1a0a131c30f05b20a3c4e18aa504c6008c47881d3064a1f5407a84fb010d0c965528263154e270c47881d31f6212fc18d80230bda13fc43980ef059604c431681970d4e1c44729896c861f23c416c89c3061e28945468aa505ee2a52187ca8d154a2a541cd82d91386008c47881d30a9e1aa432f8aa70a623ec418d84bf0776021c1ee8f87077a2a7217bc39b03a61fc40a3426384c60b644e1426391e2098c55342d980020a3e54085c11551098e51286c5060a1e3212ec1d30d45096e2c78856844319842a342119162043438e41f78c323f1412941d19d3e1e8c1cc804c830315f406e40c7818e23aa0bcc963118a22dc0ea88e682d72b844a089ad039e28520b2c30d11a105462df802313820c4c16e413b804628e418a88ea826703c407789b6821f07b401240c78b7e2392060c25b05b1021e060898f018e032c4f88319010d03763c38c7681972d84411891f03a6031c060898f0636247c14c87110196094c30b8e410349031e48f8a55018e27c418282a316c61e345b040c794aa247c4ce8823063a10a406340d99fee0bda065cb6301962d241b8837513e20ce4180831b14aa169c4ce82a303ed032e065831b0936008c18d8fb10c2e0db419c80c1131e0d1c54c800109ae27c408790011b82189c5eb863901de0c9c44982111af9032e5b1891f14aa06e42d3899d206e0c34012831d13e20a8c106860d0c1216d431986931899031e1868024818b06345ad40c1923e20945658239018227c40628a5500460d1c54c8b63127a1e2c35240c596c2247c06089f103a20d5c31686a71a6e2d8a060c82500022b2a05fc601058902e62ff80c10c3d01fe210840307a601fa041c107020a00f47bd40259882009402d407f817e114403f402782ca0fa427b8132804b310401281791dc1009601380831db6031c6888c41018a3b641928edf08060344769802501723b943c7866f0ba20cea05cc04b064a3b7c210840301963b5c05c84408197033c72c80d11da6018406085cf067502e61928edf08060de4210804b004a136405c8e3709de3b7421384990a4102e601483251dbe100c0678e5901a23b4c01280b902a21b2409d83a504c2036406e847b1dae361c32d8031020903163708c4081871e9c18740839b52009e01383251dbe3b8c2968082804f3b8c0658edb018e344401380839cb2033c620402780c2012c1928edf0846009405c8027018619b42278c4107f60ffc2018edd1db200d41a64027818a0c9476f8423004a31040688ed304c2097476b8ecf06d219c433786550ba2009c76e837f0942378a013c3251dbe02e405085690302009c74181bb02d60d8411c832d0442020a0c0c3fb080606041c28ed8818b3b94147806100960c9476f8423004a02e413180c50cda) (q (ReplayFast.packedGroup 6 0x46c5f740fd937203bc435407b809a029c03a8013063a0c047d8812102da13b41e6828d03fa01ec0f689b910d6297c269819b01fa308c2f6836b0c520914266407b820e01340dd84fb00f505b65f184d314be07b45e8816183fe052e58f814e824301340c486e11fa2016c02c8ff7008a3fd405080cf03fe029409081ed0406297c2698d808243363c6c883d91b1103f60cd8a30814f01340538013063a27f47d88a6301fa2cda053c01306020c7403a8fb114c613ec4fe889f0c9618bc33e80ef009a2d64268870303a22ddc27b8b3680eb004c18e8fb100ea029c4fe8a6309fe2cdc02680fd85ee2e0a053c07500260c7427f84fd075604f407e820d014e048436a85810d6e13e41b8816d096904864ec873f16062a3c09081d3038e0b22053c0fd1f62004c106813d09fa006418e843701a60f2c36c897f02ea077c05a84f9033207fc05384cd02430a3c58d84cf1605029e009820d063a0c047d8828306d6029c4df89e7140a27146a68deb12a9029e0ef80a703a6048207ec013063a052c0ef8fb112120d941b380fd0101052e009836506ce13f42d5801901a604f421784b502c205c4202899a814f30e414780a7024a29ca053c3ab1c9e395c7288e550b7a0d1204ec09d099902462d386990b8e155c22e85d880fb363c0158d8b00fa362203ac4ff0122052c009813d01fa13e400c84fd075616ac25a842f0f8201d4515816d02c21014053416d848e3ff42c1416189f20dc434f84411732160a053cfb102da060c1b8407580263ec41b583650b021b540a780a7048605c403a414b827a03f400c84fd075616ac009831d1f6225fc36c8da1079610dc06981751296160c5bc81df06d6277c3f384b70f6a072c23a8f79029e029c0a58037051e0144121413d803204f403b81610db210dc3f3856a82c304f403b84f90b5612e42cb81610ad615fc515823c82c316ac25c859b02c212d209ec4f9003216ac14c80d3145612d41198ffd111617e2069c6d91b4217e200cc5ab00260c747d88019003a00342398aff078e1b0c1c7838d0576034c03b82991302266c19581da81a710dc346856b159a08ac2bf8371068606840f9409181a604f4069800d1f163ec400f81fd009a13fc1e78e2b0bc610cc05184fd0bf215bc35d809103da2bc4525413d89fe0134009800d1f163ec400f81fd063a13f435d83ab0daa160436184cc81a7034c27c813c81a7004c02683cd09fa1aec7d881890dc23f4406c820d00b601647c58ff701a60d9c484800b077e05cc0f68d9713e6257a09ec01309fe01341e684fd0d763ec428986d50b660afc09e81bb03da32246008b2914c1060e484808082971cf462681ed12c5038e3f380e281fb004c7e880d9041a016c02c8f8b06ce0a44051817309f2002c004800d1b2e052c1f885350ae1017e12c80330d35004e7d88d4f0026017c00080fd1372233419d810e81fb000402f80d50b7e000402f80131a9e3ec44ee89c102260ef4265829f1c2d017e0d382bd0b6e164c6a78fb10452017c35d849709ea03f427e86b109da14641e6833b034a05742c0874303061fb202fc22900be0c4c0fb422980be353c7d88915045207dc18380c68453132c269892883ef369402c8c7283ab35e46c083d91afd06fe1708152834f07dc39f8d4f0bc63ec417f82bd0026075437287110ce606342898773034e0ba40df85870bf1075615e81df03aa29844958997056e25120eac2bd077a07540ef817909963b0a0fbc2d7057a3ec417f82290dca0a640fb80c7034a0104061c6c3018508a67d882ff05ae0af40ef833b0452069406342299f62353c009853b05ae0bfc2f182bd03be05e41ca854b00be1aac318858104da08a416542d7860e0b5a170c5bf02d50b5e15180130a760e5402f876e852f1e2c38e41d5860e132c79640fd831203f20ddca23189904461e683cf003e0b8207ec4971fb60dd2009c0fd057a017c6a78fb1002608e40ef8111170e29d45d3894302d60c1475684c71649044615e823903be16fc536893b0c8207541828ead16360f641ea8eab1d4e0a5c6164013948a3ec40098a750b7e29b2009c0fd057a017c6a783051752074c3ea80130c6a18b43538e4703762df440c8ba713462e940df811104c506ee07e83051752074c02f80130c5a1a9c723862f0cfa06ec2648d4f046106ee07e82bd00be353c6d28ead03be00f436181e3037608c62df8b86837706ec02f85b70b2234bc2df8baf16de2c9c2b884fb09ea22020eaca6d173e268c15181d50ea105760ae8c7480270c140094121839e26a207ec0010241017e02f85b70b2a03ac16b80fd02430c9450c405f867203f407a805e81fb03f42db859501d60b5c6a78fb10462048419c891b03da0cf418289ec85ff026434b8374824308c42db859501d60b5c193814d0672048417f433981d60ce2090c121061a03f2090c5b701d6164c0908327029a08c407e85b70b2a03ac16b8fb1067600940f682fe864f3ec419d8327069a1cb408780fc869b08c407e85b70b2a03ac16b8d4f1f6213f4043833b069a0c1c08788ca869b00940f686f70992380a193c23101fa16dc2ca80eb05ae0d3427e8925064e27da1a6c0fd0b6e165407582d71f62218c1a68842846303d411843279f620d32118c32701fa16dc2ca80eb05ae353c4ff80d511ae117c4ee8a15116619d4118434d83da) (ReplayFast.packedGroup 6 0xa47d8883300060c74075883100ea20f42318505015501d627a80788007004c015831d10623ec441982a3005201e427a883d00ea03cc076883f022616a436e86db0602151c20582210d120e042e68eb305da09ac0da80030c0e07d429d884080eb01d441940798056004c014831d1f6201e44198831107e20e4206884280f300a40098145063a00ac142810706023ec403c807d11c223943fb871906a2066c33f88d9054235ac2fe83671806056203ec39309ba021a03cc8c500eb044c6a1402b805200ac01cc4cb122900ae27f802b09fa0eaa015c02b09fe385427e83e4805700a40898fb111ce13fc46f849905f23ec401488e90e2a2452014c013060200a418e8019119a00ac48d8fb111c600e415189291d1213dc49340398052006401c892a809b03d41cc84d1109500e600c80290026243c015891b063a2334496853b01ea28dc2678928805713f400c804d00260064014892b1f62238c4968301063a233441d80ef0ed218b435382eb09f6243a00cc02900560064009831d00fa3ec403a84fb050a0c0401c80791246238449087690c5a189c353809110f222ea048c4fb1f62238449089230a761c7c38d85ab06be08e427b891d0b8e02441be846703de07c448a83a10532000c2e4828f0516366203cc03900260c7403e84fb050a004c1808fb1122a13441cf88e70e0613dc49940399f62004c18e807d00ea13ec14280391b620c0403c84d1122901e627d892311c202944904039802616ac3708395063a01f47d8807509f60a14180814f032e0d9c0548039097202742cd8471107220f41998079106902a61c18f7d0795027601c84b908ba166c2388333017e18bc2fd867d090224747dc88ee80fb027403e84d3122901f600985ab063a01f42d580a9050a0eac1f28db0815301f4070409d80260c047d8883f058e244c07787690c5a1a9c04e40a5852e1da204ec93b12720bac48a40198056004c01483011f62006427f84fd063203d409e8601122a0f94147884a803300a404e84ff0026245426983011f6213f41d583e5121a1124345857d057e00647a481ff1246368477785511e810276014802b09fe027400980f508f6245426983011f62237c15183e51095027600980f508f62454269830107f611241cc87a30cf619fc32e863107b63f741d5891507320fec2698fb1069215f415f813d1e9207fc47985511ddd00ae0098029063a00ac04e88c901aa235427e88d3119614ec10884f9119d027601484ff0057004c18e85ab005601f605e81208057004c48a802b063a01f404e88cb050a13445f1409d922a13ec46480d508921f6a03ec07d05fa004c48a831d106216ac7b480390f5a232c26880af01ae047a03ec013122a0c7436b88cb050a13446d8839f11a500ae009831d1fa21b847fa89150312016c02c8f8b1fee0c3c30b80a3001a0a144cd802b03aa0f2c45a8241014901ee19081de80eb13ec0834071829e0dac04e4039827212d2014c07500260c747d8807b005203ac03e80711fee00e406186d7073a0b4407e81ed0ade02a40dd40c380820a9c0ef403980e2004c18e80390186004c18e80711fee01f40758fb10dae0e7416880fd03da15bc06684191a2503f6099886901ea2152038c0711fa201f4075809d00263f441b580eb029d01c6075801300e20dac0c4814e80e3266c03e80eb00e2027402d8f8b0c2e0284005822f0b5601c403e83710656015407e805b01460f2c11940fd81d60272038c0eb0b56004c18e80e1108a27cc08d807081c311a436b84b9011b286c25b407d80260c747d8861903fa06e40ff87df0016007c05080b51f1601f414087630e7500a603d85ab00ea004c18e83011f6200a40f48abb0c32070c0fe8909037207fc3ef800b003e07141468331014202d47c583cb097212d43b1845d08e2140c2b6807d050201bc1d880fd011a03847ee8851109e211c313853f012103f64a389490682255a070c08d054a13044bd84a5131902364ac89690b7225aa03ec253011900a603d85ab00ea004c18e807d0052048407e80e100260c742d58121096a17840a740e180260c742d5812101fa038c009831d0b56048407e80e1023e004c18e85ab0242053a08fcf6b0969038609080e1005612e42cd84690436057c5ed8bdd17c60eb45f040fd83121b847e8805b1fee3fd406780a50406356c6c0811f1a7900a603d85ab00ea004c18e80bd01fa00a205ec4ed020e25fc56240a78afe15aa014c07b00ea029c36b807d0092004c18e83011f620d7c0a7836706d60ec40708de504c22f8c5e482e7030a00a401c84110192405411c84f7177206dc1478665148628f47448a40805310dc5ef8bdb005602f40148401024a3efc6d0841b17c20f6451d412584721b2c20f842b17c215f45f340a98d863682053c5ab00260c7428e80a9087a029c25b84690c420384071c36b029d029e146803f076d01f603d85ab00ea004c18e807d014e0e0c09280e3150904963708bd0814f004c37085ab063a049203ec07b0b5601d4009831d014e01f4092cbd102431eb4083407d83123f4402c8ff71fea3614015807d048235ba053c0a701fb016c7c580a31765029e053897f17a22b1408340a789da2f4203dc04d014e01d4009831d1f6201ec07e81ed02421b8402d80451fea028406781ff077e049408d8dc4824303ac7d88161189a)))) (q (q (ReplayFast.packedGroup 6 0x1c606580f50c8501ae00184bf00c6042a01dc03b00ca0d1c00184bf00c60184028806b09f213dc0388079033603c40ab85f70c5617bc55c847f0b1a0b143a983990ea901e603380610dc61bb437880f500eb11241cc84830826101a038c06300c203543c4815b0e0101ae03584f5010d01ae01d8065068e13d403087570efa02ec27c86f480cb0d1c18e842900c901a63c8810f0e65019640b8069021e0192034c7910b7e1e2201dc06b000200ea032c7330b7e1ca201dc03b000616d42d884f703be13e4031806100e201a4032880b00ea11ac1d5807919ca337466d83e5040a338203cc4770b2e1774278818b0ad615fc1b9407595de0a5415f872e80cb077c031806700c2019466f8d171a3a34042788179199a1c241728d0e80d30e5c3898069012501c627c806300c2019401180711a2e0ee471e407189f2202c03880b1069e1fd457740719016008c031806100e21c9409387f5028622745778ce1049209d2038c06300c22b947af84770016050c04a8ce0807713e400184f70b6a1c44372803b031a064c1ae802303ba018c03087a9049a050c670406b8002019c032806b01aa2084131881b065218ec3598565102d01ae03585bf0f5501ae03585bf0ed901ae0338065065218ec2df86b3104e17ac41540699f920dca028c069060e01443a48069060e0352034c051004623942df82dc80a30c4c06a830d02a100ee14c81ab0e2100e6028803b007216bc23484fb09fa1424160854503ae002c0d9405189aa00ec01c84fd0dae36542b18508807713ec01d82b505660ac4154803909aa014436886d6807713d427e803b05660ad4035806900420e0c1d48469011e123c2d78f7f096501ae15980390562285c15481e300770acc15880390075014627e803b0dae3d7411b404189fa06a201cc06b00820ad401c86cf00a101ae27d8051008200f42cc803709ea096426a8f8705e20bbc0f084bb014d014627a80710082166402884fb097615ac00686d880a3010415982b500a23994010806b070601c62d7846909aa12e2035c0410566014473284d50571014602082b30072078a020c4d50a6a142201cc26f08d213cc2a085430552184c7328e2516120b4c5fe402b8e0e01da014c36d018a0dd2009c16f06e9000e009831d005200ac02080391fa201ec4cd8003022606fc6ef4003802600e47e8831d00f6266c014802b00823ec424c800312c601146ef805900b6185c7618521094202a2020c4c900fa035201cc02b00f20eac015807900521264009831d1f6200e435d82bf03fe010402887a91b82053c123830a80a33ec4014849900f200e421982bf03fe000c2c081368083004c0158003063a339c3618070807300a424c801300561aec18e80390f52077c3618dc101a6327c36a80a5029e05340b78bc7192601fc6444039802616cc014849900561aec03c8003063a3ec4107804104d21b542cc81c310520f3471583c9079e133400f801d001a339c41680a301660d94704819100ee00e4048404189321aec39f80b71d7a0d142df80fe805713f4015403992c6054c2648038805700ac7fb802b00260c7403c805100821b0c1d74051802616cc009831d0052126403c802b039202f427a86b1092e166c0a78f7d0192087403583f10a1a01443a18d45139e03bc441406b9efa0874035402b817e004c05e84f500063ec403a802b02c201c2015c09d000600a424c8013063a3ec47e88ff5008a02040e9802b015a09646a2836b01de02a426488a88103146c07780c31d923b147658d0d075a3afa03ac05900ea004c0148fb1000602f418e84f5013a1cf405580c7010102ae009831d051a3ec40fc407580260c7414684ed00e90276014849900260c747d880d507c6132470d811310aa066c73f809d0155031e14c802a8187126430e850b061102fe7d880bf0fbe1b8424a800300e2004a05fc6e1002602fc2d98fb100260c7438481ff01ca052a05fc6e1000600a404084991efa21c409b40bd8052126427a8518815700a4009831d01aa132424c83e3194502a66dc8e1b022e39fa04ec02900260c7406a84c9000612647d8836b163e40dc0d683e30df6052203cc013063a01e401484f709fe13ec04e84f70052126428c409d820e0354264849907c60ecc6dc40919b0227944334079812213fc03c84fb000600a424c8013063a3ec435d80a9013a02ac6c080fd073a0b441de81ed1d86044474640ab839e21146cc820317c62d1c6c8402b8a5200ac4b1409d80f20244014849909f61aec0548fb10fbe062404e40a980260c740ef4091812213ec7fb80130052126418e86c30d7613dc28c830a814b0b445f1409181b213dc27f807909f600a424c851901210276001801301c61332048c00300521264009831d1f62024429c80fd013a1ad41ce409d8932118c0bb83f6812302440e980ad17c902460148d8100fb131426480ca80f313ec009831d09fe041a03ac003005212640098fb106d62c7c7be820120a204da01cc1131801000e01480390006004c18e807900ea03ac01483011f62031c03e83930ed224c431386810b4224fa03ec113119e03540cd85470be204b203cc003002600a418e8079022601f430b8c0080f33ec4009807900060c7446280ef11ce13ec46f8915073636c43708be280fb350c0778dcf03360352015c3930c81000e0158013107e) (q (ReplayFast.packedGroup 6 0x1640328581011e008439e402f807e125c27e8003035213ec057802f00b6027c500805701f502be27e80030352053a02fc4fb05e6099c82189a4806300fc01884fd01b202c202bc3c3015e03ac3dc403f89fa000c0d484950dc2053a018c4fb092e13f4018803f00ae04d402f85811205017e00c800680af000c7b18206807f13f401f800301b2081a01fc03f092e16cc10f403f803200fc00386f2807f125c27e8031003200fc02b805e807f019427683cc8063003400c80e1092e00c41e6803e81c300d407040fb800613aa070c00309fa06a424a814e807f00fc01e803707be0192058c0030352122c0a7408f800606a41f7408d81623eca034c03918e10186047850f101100e663580f718d9006601c801900d1008605c8152803313542d587ad08d2023426a80190b5601843d6805901f6040427e846909f63e1c36982cf071a0f2c6d0802101770ed405d406189aa16ac07040219cca04740104039811613542d78469021612e42348039012e13ec26a80610b5e13f408680191b420f2c36c855280c316bc2cc82b100c2194444e410b89aa13f4234810b00c21ed421e851d03920f2a085c10b09aa13f42d784690b3a1514086c2c10391042e26a84fd08d2002c00f828d0e1903fe218870e814f0f7405340f787a6029a079c447014d03be1eb80a681db134405340eb87aa029a074c4cb014d039626380a681c7136428040cd89b2147a026c471009901c61c380708033126400c40cb80a2103a064c07918d1031e03c8898818b0e6c05340c3905a0f2a05fc5110dc21e6205ec449014d02ee2c1843f00c902de1968ce8815b13e4026409789ea013203dc2df055a2a5a03ac0a70d7e091c3f44071891a230a035c001055626cc04b874a80cb1b5405340618b5e12e2026c061009a01d405380ad1582112456a4061809a01d456b807109fa029c026807500e2208c1cf84d107c2196433b812b09fe2afa026c00100ca0c940268061014e01ec5338b8b05ee24c2030c0ad00f62cea026c0bb00e2022c05384ff009a280c4f082eb0d52197c05b89ef042e0352026c06b068e01341718064809b01c427f8023014e0a940308b3d016e01345ae406180e201ac27f831b0046029c030891107360b0c0e684e900272604009899a80c302ec0118060817701c427f806b068e022c01180a7172628145508935167e074c326406b80ea022c4e380a711f22b5426980b700d6208a05cc4d3014d02de27e8070815b13fc038409d873e029a035c06b15ad01c603880b7013a041c05d8003017a0d1c18d85ad0046135c07480c317ae3f447fb86171336195c6ba409d817602f418d80030046043404e851900ca029c05b80ef018a02b405c81d3017e01643588c2c818b12446d3409d8a32027441e88a503a631d47fb8eae818703bc07a8890817f2f5c02286e11fea0822035c1d300d502f60538003097e02dc05e84d500f603544518a67010e0a8c02880f7073e2e2a05ec0bf017a019205fc0a7016e27e452e8b731136192c0cd80ef00a218bc2e58a30817b16fc00184bf016e03544518a6701de014432581130c5e172c09740bb80ca02dc19240b98f5e24c205bc00100e1009e1558337112e316412982570536009a055c08701ea0352054c3d9014f02a40538b2481530c44054832513b902a648a873f03a62e5439f891500f227340a386ab0c62400405485bf0156291a054c0a9148502ae1a3826481530d1c13140a78b7e2c6a031ca1300c608ec69040a580da24fa04ec0c30c3a07644504095897a135a049c27b112a0862048c0ef0261023e1188b7c807700ec05c40818076171203fc03b1f9501f627d841c8027092c0094079861a014403c8001027501e603c85bf00460c54519407b8b7e019203cc00100a101d62e0806480e301942df904080bf3f4402f406b80a20eea034cf8709aa000c18f406780560cd2032cb17172e24dc5cd806714d20c340348a070002019456d406983da09740e9860a80cf2e5c49b808b140e074c0458a07172e24dc5cd80670c5a1a9c59082eb073e2d0c27d8b5e80cf008c8008aa3068e2b6c0338b5f059613f407788a680cf24dc0338b17073e03d416c406780460c0c53440658b862e42031ca1302f608fc74c406183a60c8c4e6403b80761edc3d985c1104100ee01d806500c20c740458429102e16fc034406180d601c403a806700c601847ad84e11006000c26a87ee80c3000c031806700c21a3c34886950d0a199c2fe863f02b20ca440b807b00f2135437a87bd09fe1f4c224840880f7019c231850504420b343ba83470f2901e63f084fd0df101d600180630eae13543ae875308c61414807868f0d0a0b3440b4071800612fc321807101e21b8c03a84ff0ea901d600184bf00ce018c56e83990ea501c6033806302ca17a2035c003097e01843b0805100d61fcc26a87e30f8a03d4038879f068e1e0c03a80bb0fae13fc37e407580ce018403a40718d9a0ca2035c0510ec2018c03587e300f21e7c194863d0bf6056403840798ec2014403587e3068e1e0c1c9807189fa1bf2035c7f70e3219fc3cf8631068e217c3c140658076201c03587f908c6018c033807109c6035434a863f065201941314071863a022c2148729102e043c3c4406b800612fc00084d500e20352032c821000612fc1a380650f12035403587f909aa) (ReplayFast.packedGroup 6 0x32401d802f00be006a017c00700d236a421b802501121c9c01780df02b900ee05680071b5210dc007882d071a05f419781688067001c6d48437001e0f2c061838f015a15ac03b8615027e05f2014c1ff03fa02d415f801f083a00a200dc01b0181004627f800080130164004800f000200447fa80431fa21b840288f8b001600340fe805b0142027c0518091010a0f2c01f81791d4e03dc75240098002185c00440119fa200cc81a869a801313fc27e86e1001e014402083e51bf6045c7364001801e000400c807100a2012c0228fd100b2062402d86e11fee3e2c7fa8097082e028404f80a30012010c573838903fe05540bf8091004a2b4401d804901e62ed4008826b040606fc11c807e8097003c003800100a201c400c804b051a13b424981fd079a01a45e5818101a9012e03887988003003c0288000807f00940f68007009e00ec173825f0a9a014c6fe4001801e012c026839d01fa00040f68025007e2424064404d801e041c026404b801e041c03882850136357a01fcfd1001e18647fb880100c60944422400190ce03f419f800101e2000a01dcf1701ee3c6201ac94f01ea260a003cd4f00ae001a009c0c901ba029a003c035000e3fd4021803b01de02a42db85ad1e4200fc062801280771b8401ac00700de010c219806500fa001c0378043086610540324007801e16dc2d680991e1201ec2be8e2b1576010c796842100de012c07b8f2700ba00d434b80070122078c7398f1d018e00ea04cc581008601bc06880991ede3c9c00680f7044d01ee03d8c7280fb00841d5407b9fea160a03ac2b100e901be03d806f0bc631b203dcc73015231aa009c0ef1e4210fc21e8f2914221494009406f81de31ca032cc6d01d631aa015c2fb05ea0ac4059401b817a01ba00bc01f002e002c01540079672001c010800b0116006c0848065029d01be03d80bb14a1001e051801f079601bc00780070b6608ca037c06500de04a2032c0a3003e0f2c06b80cf00ca2cd406b80cf00fa0192036c0a5013a02ba01bc0370b8216fc03640018002096a03dc00100f50386000819c81ab000410540d38002161205bc001016d0336000819e802b000400a40c5800209c2060c001049d02ee00082ac8173000451740b380021b1a058c001105d02be0008966814f00044b240a58002065204dc001106d025600083b481230004302408f8002162a043c0011fdd020e0008fb480f3000456f407580020d62039c00106b501c600081a880df000418f406d800223ea035c00115d9019e000884c805708b4015405f845a019a02bc00f00a101561e783cb0032339a021c00f00a231c400780510c2e01645414007800e003a01bc001014900762e180139746004c0628b4b09f600da009c001006e006400e80d500862e8c009893f052617b427e88af1586024201bc01d01aa2e8c043893f01ea00da00ec001001e022c01380050062001c1278019010e16d40768c7e802703a405c8b808007208c000c0030b6a000400e801300aa0ecc05540558026000400e810700a201365eb80418dc23fd402d8f8b1b3a368c051800d01ee0f2c6cf403780f2027416c4029879601a2009c4ff0002007400183ab00a2004c01486170342068c03a8c2d03be1b0c0b782990dca034c2728255015a01a413c870b02f900a600080510e220dd40ef81891859004e0008051003a0eac00181cd002605ac014836f06ea0a1c0c48273053a02b401b8c750a0e054a01bcda9055e01a2014c001039a004c0b58051003a0eac001861700ea054c63a850701590076001848f000600740c485b509fa00a200ec097000616d427e800100320144144803700d20f241e783cd01660074573817c806f13f460680030b6a084a007c08b006e003c00085bf00f201b201bc00f00f2000453288fa801f00c4007802718d100c6000800506a900be5a981ed14a1003e000808b004e00144b3809b00f2093c00780191a9e065404e8c6b075613fc41783170352066c0788bcc801f009c0028967013601e41278031005e0f3c2198829001e13f47be4031842a093c0728555032a027422f847d0cf61974053402f804e022c000809b0aaa01e4636402797423f440458001000a0d540038ff701ce01647c5805b0c2e062400c85ab0012028404f814305b6166c12c8aef004e338c3918849024603b42da8e76804f0654417895b01e201ba002c0270b6a26cc15582d516da00bc27e8005007a059c0de81e709ad001601385b5136600bc07c84fd0116000415582d50b622db4002838d04ee0252017c2ab004e16d416a89b3007a16c4000808b005e167430181411f321244041402f8b2e12144764027804e00c42d9800700320aac02a8a7d008201340178037096a01945068435019900de000808b07961b646d080a30182160a013c0310b66001c00c82ab00aa29f4020804d08ea2db4000808b18b200dc02b8027044a01cc071405798b200c42d9800700320aac02a8a7d008200bc1558001011609dc25a83cb1b4202ea01bc01909fe041413b80370fd612d2020c2ab00e2086c62c4031805e00c4094403f9a9e0f3a018c00101160104035402f80b23fdc62c4021807e00842db8593092e000c27e81a900b204a2010c00309fa06a400c8021005e01140a7402189fa00fc00c8007039200c400181a90206122c14683cd00be))) (q (ReplayFast.packedGroup 4 0x7e0048019001e0eca00dc0150002002400c8023001e006c7fa8fd10312016413f84ff04b2160c020809300c6211200dc0010046003c0348c2d0b02005c60b80e10832096200ac009001e1b8400c83ab09fe01c40654011800207ac2d6800f0022077c25e866b1eee1ab47208015044602e417a40178002063c0434015800216b40e082fb0c460bd2009c001016a034c3ad4011800209f4299874e8013004c00085ad103e0ac4004808d01061d6a004c00709ae025c0098001002215f400384330046002426b85ad002a079463a80dd00c1005627d82be8027004c000874f04fa07ea009c001000e135c2d682b305f612147dd40118002002400384d70b5a008c0098011003e0acc1e682fb00d2121c0f24013801202d406683cf001e001c0008023017e01a2008c043000200242d6802303f60bec3ad82b101a600441e780388023003c0038511000200242d6802b0f31002600085ad00b63e2c050809f001607ec17d807505e9000601b80010012015c0088029001e005436187a909fa0f4400d801300d21b642c14013815a003c5c782bf0d6e368407f857d00e6004c00b8335007a1e64123816302f9006e1e88581001e01a41e5808f1b821e6200ac0010a260004004801100ae00a40d285810086001c2d8857f002a01a40198095018a) (q (ReplayFast.packedGroup 3 0x2c4fb842d157202b443140038006002e0008020801303b40008c7e800f022c01840018b6a001c00484990002005400584ad095e07ac3358011002e004c000802305be003c02a83cb001a0ddc7c58c6b17ea31d45eb802d008e061c06d81150bce02040d781b1004a390462a40178002008c61680130469004600786c300260f2a005c01500020024011800b1fee01a42c080108017005400080090032008c007801b001631ac0348c2d07ca160400b81a5182e390412980e08017036400080091fea010c00780190046016402080ab017a016c0508f8b001607ec30b81891fa216b400f8173006a018c11780b70ff5) (ReplayFast.packedGroup 2 0x6001c0068005004e022c00580ed0012003c27f80b1069603c40008be2801300046444007801a001c01380088017002c036400f80160eaa006c00d0b820072006c00d00f200342df806a801b019c001800d013a03b408c400d9a7e002c19289f71432027429d80ed1112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22878 : (runProg 6 (evenMask 217) (s22878,get4 s22878 0) p22878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h75 h76 h84 h94 h110 h112 h116 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s22878 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4618 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u115 115),(R Z5390 u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1931,(R (R Z6760 u4 4) u75 75),Z1931,Z1931⟩,⟨Z3491,(R Z7252 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z270,(R Z4990 u127 127),Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5514 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6853 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3716,Z7489,Z3716,Z3716⟩⟩,⟨⟨Z486,(R (R Z5127 u84 84) u100 100),Z486,Z486⟩,⟨Z1394,(R (R Z5665 u100 100) u112 112),Z1394,Z1394⟩,⟨(R (R u110 Z2396 110) u112 112),Z6947,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨(R Z4095 u112 112),Z7654,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5257 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R (R Z5801 u112 112) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7091,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4671 u112 112) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5421,Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z6788 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3546,Z7295,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z321 71),(R Z5028 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5561 u115 115),Z1235,Z1235⟩,⟨Z2207,(R Z6875 u4 4),Z2207,Z2207⟩,⟨Z3775,Z7518,Z3775,Z3775⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5151 u84 84) u114 114),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1447,(R (R Z5694 u100 100) u114 114),Z1447,Z1447⟩,⟨(R (R Z2452 u112 112) u127 127),Z6982,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨(R Z4152 u84 84),Z7741,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨Z787,(R (R Z5292 u112 112) u114 114),Z787,Z787⟩,⟨Z1728,(R (R Z5839 u112 112) u114 114),Z1728,Z1728⟩,⟨(R u57 Z3030 57),Z7131,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4915 u84 84) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5446 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z6808 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3608,Z7347,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5066 u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1302,Z5600,Z1302,Z1302⟩,⟨Z2243,Z6898,Z2243,Z2243⟩,⟨Z3830,Z7545,Z3830,Z3830⟩⟩,⟨⟨Z631,(R (R (R Z5182 u84 84) u114 114) u127 127),Z631,Z631⟩,⟨Z1566,Z5728,Z1566,Z1566⟩,⟨(R u121 Z2550 121),(R Z7044 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4220,Z7799,Z4220,Z4220⟩⟩,⟨⟨(R u65 Z849 65),(R Z5326 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z6724 u4 4),Z1787,Z1787⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7182 u75 75),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4947 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5475 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6832 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3661,Z7436,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z418 65),(R Z5092 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,(R Z5634 u112 112),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u61 61),Z6922,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z4056,Z7593,Z4056,Z4056⟩⟩,⟨⟨Z680,(R Z5215 u112 112),Z680,Z680⟩,⟨Z1614,(R (R Z5768 u112 112) u114 114),Z1614,Z1614⟩,⟨(R (R Z2743 u54 54) u61 61),Z7073,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4283⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5365,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z6743 u4 4),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z3386,(R Z7212 u75 75),Z3386,Z3386⟩,Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4624 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R (R Z5397 u112 112) u114 114),Z981,Z981⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6772 u4 4),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3508,(R Z7259 u75 75),Z3508,Z3508⟩⟩,⟨⟨Z290,(R (R Z5001 u100 100) u127 127),Z290,Z290⟩,⟨Z1203,(R Z5521 u100 100),Z1203,Z1203⟩,⟨Z2166,(R Z6859 u4 4),Z2166,Z2166⟩,⟨Z3724,Z7495,Z3724,Z3724⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5132 u84 84) u100 100) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1399,(R (R Z5673 u100 100) u112 112),Z1399,Z1399⟩,⟨Z2406,Z6953,Z2406,Z2406⟩,⟨(R Z4124 u84 84),Z7693,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R u7 Z725 7),Z5264,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5813 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2945 57),Z7099,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4707 u115 115) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5426 u115 115),Z1058,Z1058⟩,⟨(R u7 Z1992 7),(R Z6794 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3564,Z7300,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5036 u112 112) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R (R Z5571 u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z6886,Z2214,Z2214⟩,⟨Z3782,Z7525,Z3782,Z3782⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5158 u84 84) u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5708,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,Z6993,Z2461,Z2461⟩,⟨(R (R Z4163 u84 84) u112 112),Z7745,(R (R Z4163 u84 84) u112 112),(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5298 u114 114) u115 115),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1743,(R (R Z5849 u112 112) u127 127),Z1743,Z1743⟩,⟨(R u57 Z3034 57),Z7139,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5454,Z1103,Z1103⟩,⟨Z2041,(R Z6812 u4 4),Z2041,Z2041⟩,⟨Z3620,Z7372,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z362 71),(R Z5077 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5608,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2249 12),(R Z6903 u75 75),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3839,Z7558,Z3839,Z3839⟩⟩,⟨⟨Z650,Z5194,Z650,Z650⟩,⟨Z1581,(R Z5734 u112 112),Z1581,Z1581⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7055,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R Z4236 u115 115),Z7814,(R Z4236 u115 115),(R Z4236 u115 115)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5345 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u100 100),(R (R Z6731 u4 4) u75 75),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3326,(R Z7193 u75 75),Z3326,Z3326⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4956,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5487 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z6839 u4 4),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3677,Z7440,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5097 u84 84) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R (R Z5642 u114 114) u127 127),Z1363,Z1363⟩,⟨(R u110 Z2326 110),Z6926,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z4068,Z7602,Z4068,Z4068⟩⟩,⟨⟨(R u110 Z687 110),(R Z5223 u100 100),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1640,(R (R Z5774 u114 114) u115 115),Z1640,Z1640⟩,⟨Z2761,Z7077,Z2761,Z2761⟩,(R Z4292 u114 114)⟩,⟨⟨Z917,Z5369,Z917,Z917⟩,⟨Z1894,(R (R Z6748 u4 4) u75 75),Z1894,Z1894⟩,⟨Z3425,(R Z7227 u75 75),Z3425,Z3425⟩,(R Z4564 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4650 u112 112) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5403 u114 114) u115 115),Z1023,Z1023⟩,⟨(R u110 Z1955 110),(R Z6779 u4 4),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3517,(R Z7266 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z296,Z5013,Z296,Z296⟩,⟨(R Z1207 u56 56),(R (R Z5531 u100 100) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u110 Z2175 110),(R Z6864 u4 4),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3738,Z7502,Z3738,Z3738⟩⟩,⟨⟨(R u12 Z500 12),(R Z5140 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1406 12),(R (R Z5679 u100 100) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2414,Z6961,Z2414,Z2414⟩,⟨(R Z4136 u84 84),Z7718,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5272 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5822 u112 112) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4905 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z5434,Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z6798 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3570,Z7308,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5046 u114 114) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z5588 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6890,Z2223,Z2223⟩,⟨Z3787,Z7530,Z3787,Z3787⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R (R Z5165 u84 84) u112 112),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5716 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u64 Z2471 64),Z7010,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R (R Z4186 u84 84) u127 127),Z7769,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5306 u115 115) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6713 u4 4),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7148,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4933,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5463 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u56 56),(R Z6817 u4 4),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3642,Z7403,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5081 u84 84) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,Z5621,Z1322,Z1322⟩,⟨(R u12 Z2257 12),(R Z6907 u75 75),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3866,Z7572,Z3866,Z3866⟩⟩,⟨⟨Z654,Z5198,Z654,Z654⟩,⟨Z1591,(R (R Z5742 u114 114) u127 127),Z1591,Z1591⟩,⟨Z2632,Z7060,Z2632,Z2632⟩,⟨(R Z4266 u100 100),Z7831,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨Z877,(R Z5353 u100 100),Z877,Z877⟩,⟨(R Z1817 u115 115),(R Z6735 u4 4),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3373,(R Z7202 u75 75),Z3373,Z3373⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨Z247,Z4966,Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R Z5493 u112 112) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z6843 u4 4),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3691,Z7448,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5108 u84 84) u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1369,(R Z5653 u100 100),Z1369,Z1369⟩,⟨Z2339,Z6935,Z2339,Z2339⟩,⟨Z4079,Z7614,Z4079,Z4079⟩⟩,⟨⟨(R u110 Z696 110),Z5239,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5785 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7083,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4318⟩,⟨⟨Z935,(R Z5375 u112 112),Z935,Z935⟩,⟨Z1919,(R (R Z6752 u4 4) u75 75),Z1919,Z1919⟩,⟨Z3439,(R Z7241 u75 75),Z3439,Z3439⟩,(R Z4588 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4656 u112 112) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5411 u115 115) u127 127),Z1044,Z1044⟩,⟨(R u110 Z1965 110),(R Z6784 u4 4),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3524,(R Z7278 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z317 7),(R Z5020 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),(R Z5544 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2189,(R Z6870 u4 4),Z2189,Z2189⟩,⟨Z3757,Z7512,Z3757,Z3757⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5147 u84 84) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u124 Z1424 124),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6973,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨(R (R Z4144 u84 84) u100 100),Z7734,(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨(R u12 Z770 12),(R Z5284 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1723,(R Z5828 u115 115),Z1723,Z1723⟩,⟨(R u121 Z2962 121),Z7124,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4911 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5442 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z6802 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3589,Z7326,Z3589,Z3589⟩⟩,⟨⟨Z334,(R Z5060 u84 84),Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5593 u100 100) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u75 75),Z6894,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3806,Z7540,Z3806,Z3806⟩⟩,⟨⟨Z620,(R (R (R Z5172 u84 84) u112 112) u114 114),Z620,Z620⟩,⟨Z1553,(R Z5724 u127 127),Z1553,Z1553⟩,⟨Z2507,(R Z7037 u75 75),Z2507,Z2507⟩,⟨Z4200,Z7778,Z4200,Z4200⟩⟩,⟨⟨(R u65 Z840 65),Z5318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R Z6719 u4 4),Z1767,Z1767⟩,⟨(R u64 Z3219 64),Z7167,(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4940 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5468 u115 115),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 Z2072 120),(R Z6823 u4 4),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3653,Z7413,Z3653,Z3653⟩⟩,⟨⟨Z387,(R Z5088 u84 84),Z387,Z387⟩,⟨(R Z1338 u122 122),Z5628,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,(R Z6913 u75 75),Z2295,Z2295⟩,⟨Z3942,Z7589,Z3942,Z3942⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5208,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R Z5756 u115 115),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2719,Z7064,Z2719,Z2719⟩,Z4276⟩,⟨⟨Z895,(R (R Z5358 u100 100) u115 115),Z895,Z895⟩,⟨Z1829,(R Z6739 u4 4),Z1829,Z1829⟩,⟨Z3380,(R Z7206 u75 75),Z3380,Z3380⟩,(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z266,Z4981,Z266,Z266⟩,⟨(R u71 Z1169 71),(R Z5509 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R Z6848 u4 4),Z2131,Z2131⟩,⟨Z3710,Z7467,Z3710,Z3710⟩⟩,⟨⟨Z472,(R Z5119 u84 84),Z472,Z472⟩,⟨(R Z1390 u75 75),(R (R Z5658 u100 100) u115 115),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6939,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z4087,Z7634,Z4087,Z4087⟩⟩,⟨⟨(R u7 Z710 7),(R Z5249 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5795 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2855 120),Z7087,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4326⟩,⟨⟨(R Z964 u84 84),Z5382,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R (R Z6756 u4 4) u75 75),Z1923,Z1923⟩,⟨Z3455,(R Z7248 u75 75),Z3455,Z3455⟩,(R Z4595 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4619 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5391 u114 114),Z971,Z971⟩,⟨Z1937,(R (R Z6761 u4 4) u75 75),Z1937,Z1937⟩,⟨Z3498,(R Z7253 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z271,(R Z4991 u100 100),Z271,Z271⟩,⟨Z1182,(R Z5515 u114 114),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6856 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3718,Z7491,Z3718,Z3718⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5128 u84 84) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1395,(R (R Z5667 u100 100) u115 115),Z1395,Z1395⟩,⟨Z2401,Z6949,Z2401,Z2401⟩,⟨(R Z4096 u112 112),Z7662,(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩,⟨⟨(R u7 Z720 7),Z5258,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R (R Z5802 u114 114) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7092,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4339⟩⟩,⟨⟨⟨Z35,(R (R Z4672 u112 112) u127 127),Z35,Z35⟩,⟨Z1053,Z5422,Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z6789 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3547,Z7297,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z322 71),(R Z5029 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5565 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z6878 u4 4),Z2210,Z2210⟩,⟨Z3776,Z7522,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5152 u84 84) u115 115),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1458,(R (R (R Z5697 u100 100) u114 114) u127 127),Z1458,Z1458⟩,⟨(R Z2453 u127 127),Z6983,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨(R Z4154 u84 84),Z7742,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z798,(R (R Z5293 u112 112) u115 115),Z798,Z798⟩,⟨Z1729,(R (R (R Z5842 u112 112) u114 114) u127 127),Z1729,Z1729⟩,⟨(R u57 Z3031 57),Z7132,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z4920 u84 84) u127 127),Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5447 u100 100) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2024,(R Z6809 u4 4),Z2024,Z2024⟩,⟨Z3610,Z7356,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5072 u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5601 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2244,Z6900,Z2244,Z2244⟩,⟨Z3833,Z7548,Z3833,Z3833⟩⟩,⟨⟨Z646,(R (R (R Z5186 u84 84) u115 115) u127 127),Z646,Z646⟩,⟨Z1574,(R Z5731 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2551 121),(R Z7049 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4224,Z7808,Z4224,Z4224⟩⟩,⟨⟨(R u65 Z851 65),(R Z5333 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z6725 u4 4),Z1788,Z1788⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7185 u75 75),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5476 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z6833 u4 4),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3663,Z7437,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z421 65),(R Z5093 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R (R Z5637 u112 112) u127 127),Z1347,Z1347⟩,⟨(R (R Z2320 u46 46) u61 61),Z6923,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z4059,Z7594,Z4059,Z4059⟩⟩,⟨⟨(R u110 Z682 110),(R Z5216 u114 114),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1623,(R (R Z5769 u112 112) u115 115),Z1623,Z1623⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4284⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5366 u112 112),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1871,(R Z6744 u4 4),Z1871,Z1871⟩,⟨Z3388,(R Z7217 u75 75),Z3388,Z3388⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4628 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u52 52),(R (R Z5398 u112 112) u115 115),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6773 u4 4),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3509,(R Z7261 u75 75),Z3509,Z3509⟩⟩,⟨⟨Z293,(R Z5005 u112 112),Z293,Z293⟩,⟨(R Z1204 u56 56),(R Z5523 u100 100),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u110 Z2169 110),(R Z6860 u4 4),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3733,Z7496,Z3733,Z3733⟩⟩,⟨⟨Z491,(R (R (R Z5137 u84 84) u100 100) u127 127),Z491,Z491⟩,⟨(R u12 Z1400 12),(R (R Z5674 u100 100) u114 114),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2407,Z6955,Z2407,Z2407⟩,⟨(R Z4126 u84 84),Z7694,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5267 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z5817 u112 112) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),Z7100,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4719 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5431 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R Z6795 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3566,Z7301,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5037 u112 112) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R (R Z5576 u114 114) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,Z6887,Z2216,Z2216⟩,⟨Z3783,Z7526,Z3783,Z3783⟩⟩,⟨⟨(R u12 (R Z567 u4 4) 12),(R (R Z5159 u84 84) u114 114),(R u12 (R Z567 u4 4) 12),(R u12 (R Z567 u4 4) 12)⟩,⟨Z1484,(R Z5710 u112 112),Z1484,Z1484⟩,⟨(R u64 Z2462 64),Z6995,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R (R Z4164 u84 84) u112 112),Z7747,(R (R Z4164 u84 84) u112 112),(R (R Z4164 u84 84) u112 112)⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5299 u114 114),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z5856 u114 114) u115 115) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7141,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4930 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5455,Z1105,Z1105⟩,⟨Z2043,(R Z6813 u4 4),Z2043,Z2043⟩,⟨Z3632,Z7383,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z363 71),(R Z5078 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5610 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2251 12),(R Z6904 u75 75),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3840,Z7561,Z3840,Z3840⟩⟩,⟨⟨Z651,Z5195,Z651,Z651⟩,⟨Z1582,(R (R Z5737 u112 112) u127 127),Z1582,Z1582⟩,⟨(R (R Z2584 u52 52) u58 58),Z7056,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z4254,Z7816,Z4254,Z4254⟩⟩,⟨⟨Z859,(R Z5346 u114 114),Z859,Z859⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6732 u4 4),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3337,(R Z7195 u75 75),Z3337,Z3337⟩,(R (R Z4488 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4957,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5488 u112 112) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z6840 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3679,Z7444,Z3679,Z3679⟩⟩,⟨⟨Z440,(R (R Z5101 u84 84) u127 127),Z440,Z440⟩,⟨Z1364,(R Z5643 u115 115),Z1364,Z1364⟩,⟨(R u110 Z2330 110),Z6927,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z4072,Z7605,Z4072,Z4072⟩⟩,⟨⟨Z689,Z5225,Z689,Z689⟩,⟨Z1649,(R Z5775 u114 114),Z1649,Z1649⟩,⟨(R (R Z2766 u118 118) u125 125),Z7078,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4310 u127 127)⟩,⟨⟨Z921,(R Z5372 u127 127),Z921,Z921⟩,⟨Z1900,(R (R Z6749 u4 4) u75 75),Z1900,Z1900⟩,⟨Z3428,(R Z7232 u75 75),Z3428,Z3428⟩,(R Z4568 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4652 u112 112) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5404 u114 114),Z1025,Z1025⟩,⟨(R u110 Z1959 110),(R Z6780 u4 4),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3519,(R Z7267 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z297,(R Z5014 u112 112),Z297,Z297⟩,⟨(R u120 Z1212 120),Z5532,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2177,(R Z6865 u4 4),Z2177,Z2177⟩,⟨Z3739,Z7503,Z3739,Z3739⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5141 u84 84) u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1408 12),(R (R Z5680 u100 100) u112 112),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2415,Z6963,Z2415,Z2415⟩,⟨(R Z4138 u84 84),Z7720,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R u71 Z746 71),Z5273,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5823 u114 114) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),Z7107,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,(R Z5436 u112 112),Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R Z6799 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3572,Z7309,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z331 71),(R Z5053 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5589 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6891,Z2236,Z2236⟩,⟨Z3801,Z7533,Z3801,Z3801⟩⟩,⟨⟨Z599,(R (R Z5166 u84 84) u114 114),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5717,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2472,Z7011,Z2472,Z2472⟩,⟨(R (R Z4187 u84 84) u127 127),Z7771,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5309 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u114 114),(R Z6715 u4 4),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7154,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4936 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5464,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2054 u56 56),(R Z6818 u4 4),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3644,Z7405,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5082 u84 84) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1328,(R Z5624 u127 127),Z1328,Z1328⟩,⟨(R u12 Z2260 12),(R Z6909 u75 75),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3868,Z7578,Z3868,Z3868⟩⟩,⟨⟨Z657,(R Z5201 u112 112),Z657,Z657⟩,⟨Z1600,(R (R Z5746 u115 115) u127 127),Z1600,Z1600⟩,⟨(R Z2634 u52 52),Z7061,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4267 u100 100),Z7834,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩,⟨⟨Z879,(R Z5354 u100 100),Z879,Z879⟩,⟨Z1819,(R Z6736 u4 4),Z1819,Z1819⟩,⟨Z3375,(R Z7203 u75 75),Z3375,Z3375⟩,Z4515⟩⟩,⟨⟨⟨Z261,(R Z4972 u112 112),Z261,Z261⟩,⟨(R u71 Z1163 71),(R (R Z5498 u114 114) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z6844 u4 4),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3696,Z7449,Z3696,Z3696⟩⟩,⟨⟨(R u12 Z454 12),(R (R Z5110 u84 84) u115 115),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1376,(R Z5654 u100 100),Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z6936,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z4080,Z7623,Z4080,Z4080⟩⟩,⟨⟨(R Z699 u94 94),(R Z5240 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1657 u128 128),(R Z5789 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2825,Z7084,Z2825,Z2825⟩,(R Z4322 u100 100)⟩,⟨⟨Z938,(R Z5376 u114 114),Z938,Z938⟩,⟨Z1920,(R (R Z6753 u4 4) u75 75),Z1920,Z1920⟩,⟨Z3446,(R Z7242 u75 75),Z3446,Z3446⟩,Z4591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4659 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5414 u127 127),Z1046,Z1046⟩,⟨(R Z1973 u118 118),(R Z6785 u4 4),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3530,(R Z7287 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z318 71),Z5021,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5550 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z6871 u4 4),Z2194,Z2194⟩,⟨Z3759,Z7513,Z3759,Z3759⟩⟩,⟨⟨(R u12 Z550 12),(R Z5148 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u124 Z1427 124),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2449 u112 112),Z6974,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨(R Z4149 u84 84),Z7735,(R Z4149 u84 84),(R Z4149 u84 84)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5285 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1724,(R (R Z5831 u115 115) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2963 121),Z7128,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4912 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5443 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z6803 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3594,Z7329,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z336 7),(R Z5063 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1282,(R Z5594 u100 100),Z1282,Z1282⟩,⟨(R Z2240 u75 75),Z6895,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3808,Z7541,Z3808,Z3808⟩⟩,⟨⟨Z621,(R (R (R Z5173 u84 84) u112 112) u115 115),Z621,Z621⟩,⟨Z1554,(R Z5725 u112 112),Z1554,Z1554⟩,⟨(R u57 Z2509 57),(R Z7038 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4208 u100 100),Z7782,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5320 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z6720 u4 4),Z1770,Z1770⟩,⟨(R u64 Z3221 64),(R Z7173 u75 75),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4944,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1129,(R Z5472 u127 127),Z1129,Z1129⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6828 u4 4),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3654,Z7417,Z3654,Z3654⟩⟩,⟨⟨(R u1 Z389 1),(R Z5089 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5631 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2310,Z6918,Z2310,Z2310⟩,⟨(R Z4049 u84 84),Z7590,(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5209,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z5761 u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,Z7068,Z2735,Z2735⟩,Z4278⟩,⟨⟨Z907,(R Z5359 u100 100),Z907,Z907⟩,⟨(R Z1839 u52 52),(R Z6740 u4 4),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3382,(R Z7207 u75 75),Z3382,Z3382⟩,(R Z4532 u114 114)⟩⟩,⟨⟨⟨Z267,(R Z4984 u112 112),Z267,Z267⟩,⟨(R u71 Z1171 71),Z5510,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6849 u4 4),Z2136,Z2136⟩,⟨Z3712,Z7468,Z3712,Z3712⟩⟩,⟨⟨Z476,(R (R Z5120 u84 84) u112 112),Z476,Z476⟩,⟨(R Z1391 u75 75),(R Z5659 u100 100),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6940,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z4088,Z7637,Z4088,Z4088⟩⟩,⟨⟨(R u7 Z713 7),(R Z5250 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5796 u112 112) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7088,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,Z4330⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5383 u112 112),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1924,(R (R Z6757 u4 4) u75 75),Z1924,Z1924⟩,⟨Z3456,(R Z7249 u75 75),Z3456,Z3456⟩,(R Z4596 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4620 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R Z5392 u115 115),Z972,Z972⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6764 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3501,(R Z7254 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z287,(R Z4992 u100 100),Z287,Z287⟩,⟨Z1193,(R Z5516 u115 115),Z1193,Z1193⟩,⟨(R u110 Z2163 110),(R Z6857 u4 4),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3719,Z7492,Z3719,Z3719⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5129 u84 84) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1396,(R (R Z5671 u100 100) u127 127),Z1396,Z1396⟩,⟨Z2402,Z6950,Z2402,Z2402⟩,⟨(R Z4100 u114 114),Z7691,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5261 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5806 u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2940 57),Z7096,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4674 u114 114) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R Z5424 u112 112),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z6790 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z324 71),(R Z5030 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5566 u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z6882 u4 4),Z2212,Z2212⟩,⟨Z3778,Z7523,Z3778,Z3778⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5156 u84 84) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1461,Z1461⟩,⟨Z2459,Z6986,Z2459,Z2459⟩,⟨(R Z4160 u84 84),Z7743,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨(R Z805 u76 76),(R Z5294 u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R (R Z5843 u112 112) u115 115),Z1734,Z1734⟩,⟨(R u57 Z3032 57),Z7133,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨Z88,Z4921,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5448 u100 100) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,(R Z6810 u4 4),Z2030,Z2030⟩,⟨Z3611,Z7359,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z344 7),(R Z5073 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5604,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2246 12),(R Z6901 u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3835,Z7549,Z3835,Z3835⟩⟩,⟨⟨Z647,(R (R Z5189 u84 84) u127 127),Z647,Z647⟩,⟨Z1579,(R (R Z5732 u112 112) u114 114),Z1579,Z1579⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7050 u75 75),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨(R Z4228 u112 112),Z7809,(R Z4228 u112 112),(R Z4228 u112 112)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5335 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z6726 u4 4),Z1791,Z1791⟩,⟨Z3319,(R Z7189 u75 75),Z3319,Z3319⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4952,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5480 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z6834 u4 4),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3674,Z7438,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5095 u84 84) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R (R Z5638 u114 114) u115 115),Z1349,Z1349⟩,⟨(R u110 Z2323 110),Z6924,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z4060,Z7596,Z4060,Z4060⟩⟩,⟨⟨Z683,(R Z5221 u127 127),Z683,Z683⟩,⟨Z1637,(R Z5770 u112 112),Z1637,Z1637⟩,⟨(R Z2745 u61 61),Z7075,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4286 u112 112)⟩,⟨⟨(R Z915 u114 114),(R Z5367 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1879,(R Z6745 u4 4),Z1879,Z1879⟩,⟨Z3390,(R Z7221 u75 75),Z3390,Z3390⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4636,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u4 4) u52 52),(R Z5399 u112 112),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨(R u110 Z1952 110),(R Z6774 u4 4),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3512,(R Z7262 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z294,(R Z5011 u127 127),Z294,Z294⟩,⟨(R Z1205 u56 56),(R (R Z5525 u100 100) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,(R Z6862 u4 4),Z2171,Z2171⟩,⟨Z3735,Z7497,Z3735,Z3735⟩⟩,⟨⟨(R Z492 u76 76),(R Z5138 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1402 12),(R (R Z5675 u100 100) u115 115),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2412,Z6956,Z2412,Z2412⟩,⟨(R Z4128 u84 84),Z7699,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩,⟨⟨(R u71 Z739 71),Z5269,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5818 u112 112) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2947 57),Z7101,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4720 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5432,Z1067,Z1067⟩,⟨(R u7 Z1995 7),(R Z6796 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3568,Z7302,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z328 71),(R Z5038 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R (R Z5580 u115 115) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6888,Z2217,Z2217⟩,⟨Z3784,Z7527,Z3784,Z3784⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5160 u84 84) u115 115),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1487,(R Z5712 u115 115),Z1487,Z1487⟩,⟨Z2463,Z6996,Z2463,Z2463⟩,⟨(R (R Z4166 u84 84) u114 114),Z7750,(R (R Z4166 u84 84) u114 114),(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5302 u114 114) u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1760 u100 100),(R (R Z5859 u114 114) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7145,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4931 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5457 u112 112),Z1108,Z1108⟩,⟨Z2048,(R Z6814 u4 4),Z2048,Z2048⟩,⟨Z3633,Z7401,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z364 71),(R Z5079 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1316,(R Z5616 u127 127),Z1316,Z1316⟩,⟨Z2253,(R Z6905 u75 75),Z2253,Z2253⟩,⟨Z3854,Z7563,Z3854,Z3854⟩⟩,⟨⟨Z652,(R Z5196 u100 100),Z652,Z652⟩,⟨Z1584,(R (R Z5738 u114 114) u115 115),Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),Z7058,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z4256,Z7818,Z4256,Z4256⟩⟩,⟨⟨Z864,(R Z5351 u127 127),Z864,Z864⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z6733 u4 4),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z3339,(R Z7196 u75 75),Z3339,Z3339⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4959 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5489 u112 112) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z6841 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3689,Z7445,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z443 12),(R Z5102 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1365,(R (R Z5646 u115 115) u127 127),Z1365,Z1365⟩,⟨Z2334,Z6928,Z2334,Z2334⟩,⟨(R Z4075 u100 100),Z7607,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨(R u110 Z691 110),(R Z5228 u112 112),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5778 u114 114) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7079,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4311 u127 127)⟩,⟨⟨Z926,Z5373,Z926,Z926⟩,⟨Z1909,(R (R Z6750 u4 4) u75 75),Z1909,Z1909⟩,⟨Z3433,(R Z7235 u75 75),Z3433,Z3433⟩,(R Z4570 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4654 u112 112) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,(R (R Z5407 u114 114) u127 127),Z1028,Z1028⟩,⟨(R u110 Z1961 110),(R Z6782 u4 4),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3521,(R Z7268 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z298,(R Z5015 u114 114),Z298,Z298⟩,⟨(R u120 Z1217 120),(R Z5535 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u110 Z2180 110),(R Z6866 u4 4),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3741,Z7506,Z3741,Z3741⟩⟩,⟨⟨Z519,(R (R Z5142 u84 84) u114 114),Z519,Z519⟩,⟨(R u12 Z1411 12),(R Z5683 u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2423,Z6965,Z2423,Z2423⟩,⟨(R (R Z4142 u84 84) u100 100),Z7727,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5276 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5824 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2957 121),Z7112,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4907 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R Z5437 u114 114),Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z6800 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3574,Z7314,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z332 71),(R Z5057 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5590 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u75 75),Z6892,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3803,Z7535,Z3803,Z3803⟩⟩,⟨⟨Z605,(R (R Z5167 u84 84) u115 115),Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5718 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u64 Z2474 64),Z7015,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7772,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5315 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6716 u4 4),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7155,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4937,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5466 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2055 u56 56),(R Z6819 u4 4),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3645,Z7408,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5083 u84 84) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5625 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u124 Z2271 124),(R Z6911 u75 75),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3875,Z7582,Z3875,Z3875⟩⟩,⟨⟨Z663,(R Z5203 u115 115),Z663,Z663⟩,⟨(R Z1601 u127 127),(R Z5749 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2635 u52 52),Z7062,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4271,Z7836,Z4271,Z4271⟩⟩,⟨⟨Z882,(R (R Z5356 u100 100) u112 112),Z882,Z882⟩,⟨Z1820,(R Z6737 u4 4),Z1820,Z1820⟩,⟨Z3376,(R Z7204 u75 75),Z3376,Z3376⟩,Z4516⟩⟩,⟨⟨⟨Z263,(R Z4978 u127 127),Z263,Z263⟩,⟨(R u71 Z1165 71),(R (R Z5502 u115 115) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z6845 u4 4),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3707,Z7455,Z3707,Z3707⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5114 u84 84) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1388 u75 75),(R Z5655 u100 100),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6937,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z4083,Z7627,Z4083,Z4083⟩⟩,⟨⟨Z705,(R Z5241 u114 114),Z705,Z705⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5790 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2836,Z7085,Z2836,Z2836⟩,(R Z4323 u100 100)⟩,⟨⟨Z940,(R Z5377 u115 115),Z940,Z940⟩,⟨Z1921,(R (R Z6754 u4 4) u75 75),Z1921,Z1921⟩,⟨Z3447,(R Z7243 u75 75),Z3447,Z3447⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4660 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5419 u100 100),Z1047,Z1047⟩,⟨Z1977,(R Z6786 u4 4),Z1977,Z1977⟩,⟨Z3534,Z7293,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z319 71),(R Z5022 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R Z5552 u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,(R Z6873 u4 4),Z2196,Z2196⟩,⟨Z3760,Z7515,Z3760,Z3760⟩⟩,⟨⟨(R u12 Z552 12),(R Z5149 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u124 Z1433 124),(R (R Z5689 u100 100) u112 112),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6976,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨(R Z4150 u84 84),Z7737,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u12 Z777 12),Z5288,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1725,(R Z5834 u127 127),Z1725,Z1725⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7129,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4913 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5444 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z6806 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3595,Z7333,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z337 7),(R Z5064 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R (R Z5597 u100 100) u127 127),Z1288,Z1288⟩,⟨(R Z2241 u75 75),Z6896,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3809,Z7542,Z3809,Z3809⟩⟩,⟨⟨Z625,(R (R Z5174 u84 84) u112 112),Z625,Z625⟩,⟨Z1557,(R Z5726 u114 114),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z7039 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4212,Z7787,Z4212,Z4212⟩⟩,⟨⟨(R u65 Z845 65),(R Z5321 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z6721 u4 4),Z1773,Z1773⟩,⟨Z3231,(R Z7174 u75 75),Z3231,Z3231⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4945 u112 112),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z5473,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z6829 u4 4),Z2083,Z2083⟩,⟨Z3656,Z7428,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5090 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5632 u112 112) u114 114),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6919,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z4051 u84 84),Z7591,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5210 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R Z5762 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7070,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4279⟩,⟨⟨(R Z911 u84 84),(R (R Z5362 u100 100) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z6741 u4 4),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z3384,(R Z7209 u75 75),Z3384,Z3384⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4985 u114 114),Z268,Z268⟩,⟨(R u71 Z1172 71),Z5511,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6850 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3713,Z7474,Z3713,Z3713⟩⟩,⟨⟨Z483,(R (R Z5121 u84 84) u114 114),Z483,Z483⟩,⟨(R Z1392 u75 75),(R (R Z5662 u100 100) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6941,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z4091,Z7639,Z4091,Z4091⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5251 u100 100) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R (R Z5797 u112 112) u115 115),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7089,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4331⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5385 u115 115),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1925,(R (R Z6758 u4 4) u75 75),Z1925,Z1925⟩,⟨Z3458,(R Z7250 u75 75),Z3458,Z3458⟩,(R Z4598 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4623 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,(R Z5396 u127 127),Z975,Z975⟩,⟨(R Z1946 u46 46),(R Z6769 u4 4),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3505,(R Z7256 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z289,(R Z4993 u100 100),Z289,Z289⟩,⟨Z1199,(R Z5520 u127 127),Z1199,Z1199⟩,⟨Z2164,(R Z6858 u4 4),Z2164,Z2164⟩,⟨Z3722,Z7493,Z3722,Z3722⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5131 u84 84) u100 100) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u12 Z1397 12),(R Z5672 u100 100),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2404,Z6951,Z2404,Z2404⟩,⟨(R Z4120 u127 127),Z7692,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5262 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5810 u115 115) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2941 57),Z7097,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4691 u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5425 u114 114),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R Z6793 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3563,Z7299,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z325 71),(R Z5035 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5567 u112 112) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R Z6884 u75 75),Z2213,Z2213⟩,⟨Z3780,Z7524,Z3780,Z3780⟩⟩,⟨⟨(R u12 Z562 12),(R Z5157 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5704 u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2460 64),Z6988,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R (R Z4162 u84 84) u112 112),Z7744,(R (R Z4162 u84 84) u112 112),(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5297 u112 112) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1735,(R (R (R Z5846 u112 112) u115 115) u127 127),Z1735,Z1735⟩,⟨(R u57 Z3033 57),Z7134,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4404 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5453 u100 100) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2035,(R Z6811 u4 4),Z2035,Z2035⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z361 71),(R Z5075 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u58 58),(R Z5607 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2247,(R Z6902 u75 75),Z2247,Z2247⟩,⟨Z3837,Z7552,Z3837,Z3837⟩⟩,⟨⟨Z649,Z5193,Z649,Z649⟩,⟨Z1580,(R (R Z5733 u112 112) u115 115),Z1580,Z1580⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7054,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R Z4232 u114 114),Z7811,(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩,⟨⟨(R u65 Z854 65),Z5344,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z6727 u4 4),Z1802,Z1802⟩,⟨Z3325,(R Z7190 u75 75),Z3325,Z3325⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4953,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5481 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z6835 u4 4),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3675,Z7439,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5096 u84 84) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5639 u114 114),Z1358,Z1358⟩,⟨(R u110 Z2325 110),Z6925,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z4064,Z7599,Z4064,Z4064⟩⟩,⟨⟨(R u110 Z685 110),Z5222,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1638,(R (R Z5773 u112 112) u127 127),Z1638,Z1638⟩,⟨Z2758,Z7076,Z2758,Z2758⟩,(R Z4288 u112 112)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5368 u115 115),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1893,(R Z6747 u4 4),Z1893,Z1893⟩,⟨Z3424,(R Z7226 u75 75),Z3424,Z3424⟩,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4648 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u4 4) u52 52),(R (R Z5402 u112 112) u127 127),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨Z1954,(R Z6775 u4 4),Z1954,Z1954⟩,⟨Z3515,(R Z7264 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z295,Z5012,Z295,Z295⟩,⟨(R Z1206 u56 56),(R (R Z5527 u100 100) u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u110 Z2173 110),(R Z6863 u4 4),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3737,Z7500,Z3737,Z3737⟩⟩,⟨⟨(R u12 Z497 12),(R Z5139 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1405,(R Z5676 u100 100),Z1405,Z1405⟩,⟨Z2413,Z6959,Z2413,Z2413⟩,⟨(R Z4130 u84 84),Z7706,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5270 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5819 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7102,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4904 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5433,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z6797 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3569,Z7303,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5041 u112 112) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R Z5587 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6889,Z2220,Z2220⟩,⟨Z3786,Z7528,Z3786,Z3786⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R (R Z5164 u84 84) u127 127),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨Z1490,Z5713,Z1490,Z1490⟩,⟨(R u64 Z2464 64),Z7003,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R (R Z4168 u84 84) u114 114),Z7754,(R (R Z4168 u84 84) u114 114),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5303 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5865 u115 115) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z3060 121),Z7147,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4932 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5458 u114 114),Z1114,Z1114⟩,⟨Z2052,(R Z6815 u4 4),Z2052,Z2052⟩,⟨Z3641,Z7402,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z365 71),(R Z5080 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1317,(R Z5618 u112 112),Z1317,Z1317⟩,⟨(R u12 Z2255 12),(R Z6906 u75 75),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3861,Z7568,Z3861,Z3861⟩⟩,⟨⟨Z653,Z5197,Z653,Z653⟩,⟨Z1585,(R Z5739 u114 114),Z1585,Z1585⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7059,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4260,Z7820,Z4260,Z4260⟩⟩,⟨⟨Z875,(R Z5352 u100 100),Z875,Z875⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6734 u4 4),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z3372,(R Z7198 u75 75),Z3372,Z3372⟩,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5490 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z6842 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3690,Z7447,Z3690,Z3690⟩⟩,⟨⟨(R u12 Z452 12),(R Z5105 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,(R Z5649 u127 127),Z1368,Z1368⟩,⟨Z2336,Z6934,Z2336,Z2336⟩,⟨(R Z4076 u100 100),Z7608,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u110 Z693 110),(R Z5234 u127 127),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5782 u115 115) u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7082,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4316⟩,⟨⟨Z932,Z5374,Z932,Z932⟩,⟨Z1911,(R (R Z6751 u4 4) u75 75),Z1911,Z1911⟩,⟨Z3437,(R Z7240 u75 75),Z3437,Z3437⟩,(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4655 u112 112) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5408 u115 115),Z1032,Z1032⟩,⟨Z1963,(R Z6783 u4 4),Z1963,Z1963⟩,⟨Z3522,(R Z7274 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z304 7),(R Z5016 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z5541 u127 127),Z1222,Z1222⟩,⟨(R Z2186 u122 122),(R Z6869 u4 4),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3756,Z7508,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z547 12),(R Z5144 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1421,(R (R Z5686 u100 100) u127 127),Z1421,Z1421⟩,⟨Z2440,Z6972,Z2440,Z2440⟩,⟨(R (R Z4143 u84 84) u100 100),Z7733,(R (R Z4143 u84 84) u100 100),(R (R Z4143 u84 84) u100 100)⟩⟩,⟨⟨Z758,(R Z5279 u114 114),Z758,Z758⟩,⟨Z1713,(R (R Z5827 u114 114) u127 127),Z1713,Z1713⟩,⟨(R u121 Z2961 121),Z7122,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4908 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5438 u115 115),Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R Z6801 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3579,Z7322,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z333 71),(R Z5058 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R Z5591 u100 100) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u75 75),Z6893,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3805,Z7539,Z3805,Z3805⟩⟩,⟨⟨Z609,(R (R Z5171 u84 84) u127 127),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5720 u115 115),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2476 u46 46),Z7022,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z4192,Z7777,Z4192,Z4192⟩⟩,⟨⟨(R u1 Z828 1),Z5317,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z6717 u4 4),Z1765,Z1765⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z7158,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4939,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5467 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 Z2059 120),(R Z6821 u4 4),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3651,Z7410,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5087 u84 84) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5626 u114 114),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6912 u75 75),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3881,Z7588,Z3881,Z3881⟩⟩,⟨⟨(R Z674 u46 46),(R Z5207 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1602 u127 127),(R Z5754 u112 112),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2637 u52 52),Z7063,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4275,Z7847,Z4275,Z4275⟩⟩,⟨⟨Z885,(R (R Z5357 u100 100) u114 114),Z885,Z885⟩,⟨Z1823,(R Z6738 u4 4),Z1823,Z1823⟩,⟨Z3378,(R Z7205 u75 75),Z3378,Z3378⟩,Z4523⟩⟩,⟨⟨⟨Z264,Z4980,Z264,Z264⟩,⟨(R u71 Z1167 71),(R Z5505 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z6847 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3708,Z7457,Z3708,Z3708⟩⟩,⟨⟨Z459,(R (R Z5115 u84 84) u100 100),Z459,Z459⟩,⟨Z1389,(R (R Z5656 u100 100) u112 112),Z1389,Z1389⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6938,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z4084,Z7633,Z4084,Z4084⟩⟩,⟨⟨(R u7 Z707 7),(R Z5246 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5791 u115 115),Z1659,Z1659⟩,⟨(R u120 Z2854 120),Z7086,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4324 u100 100)⟩,⟨⟨Z943,(R Z5381 u127 127),Z943,Z943⟩,⟨Z1922,(R (R Z6755 u4 4) u75 75),Z1922,Z1922⟩,⟨Z3454,(R Z7244 u75 75),Z3454,Z3454⟩,(R Z4594 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4669 u112 112) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5420,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z6787 u4 4),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3545,Z7294,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z320 71),(R Z5024 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5558 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R Z6874 u4 4),Z2198,Z2198⟩,⟨Z3763,Z7516,Z3763,Z3763⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5150 u84 84) u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5692 u100 100) u112 112) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6978,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨(R Z4151 u84 84),Z7738,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨Z782,(R Z5291 u127 127),Z782,Z782⟩,⟨Z1726,(R (R (R Z5838 u112 112) u114 114) u115 115),Z1726,Z1726⟩,⟨(R u57 Z3029 57),Z7130,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4914 u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5445 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z6807 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z338 7),(R Z5065 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1290,Z5598,Z1290,Z1290⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,⟨Z3823,Z7543,Z3823,Z3823⟩⟩,⟨⟨Z628,(R (R (R Z5177 u84 84) u112 112) u127 127),Z628,Z628⟩,⟨Z1560,(R Z5727 u115 115),Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z7041 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4216,Z7798,Z4216,Z4216⟩⟩,⟨⟨(R u65 Z847 65),(R Z5322 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R Z6723 u4 4),Z1782,Z1782⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7178 u75 75),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4946 u114 114),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5474 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z6831 u4 4),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3658,Z7434,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z398 1),(R Z5091 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5633 u112 112) u115 115),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z4052 u84 84),Z7592,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z679,Z5213,Z679,Z679⟩,⟨Z1606,(R Z5767 u127 127),Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),Z7072,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4280⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z5363,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6742 u4 4),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z3385,(R Z7211 u75 75),Z3385,Z3385⟩,Z4554⟩⟩,⟨⟨⟨Z269,(R Z4986 u115 115),Z269,Z269⟩,⟨(R u71 Z1174 71),Z5512,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6852 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3715,Z7483,Z3715,Z3715⟩⟩,⟨⟨Z485,(R (R Z5126 u84 84) u127 127),Z485,Z485⟩,⟨(R Z1393 u75 75),(R Z5663 u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6942,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z4092,Z7646,Z4092,Z4092⟩⟩,⟨⟨(R u7 Z716 7),(R Z5254 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5798 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7090,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4332⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5389 u127 127),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1928,(R (R Z6759 u4 4) u75 75),Z1928,Z1928⟩,⟨Z3469,(R Z7251 u75 75),Z3469,Z3469⟩,(R Z4602 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22878 ok22878)
