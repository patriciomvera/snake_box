import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7453250299084138692628) (lf 90117)) (node (lf 1335331) (lf 1026930675532202056) (lf 909835983359918150) (lf 1335331)) (node (lf 14161584323) (lf 9150422824656682041388) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103489672657010736) (lf 15369789635) (lf 15369789635))) (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 999900282413105174) (lf 79791760533807327459983364)) (node (lf 10920940892388331929636) (lf 8486340027006813945880) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13758980291) (lf 954865381221548086) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 7305577260705321746440) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187981) (lf 954846692946640920) (lf 891813892027105312) (lf 1187981)) (node (lf 16040452263) (lf 15301640246) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8265060189303468556360) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086666477748278) (lf 7231916385199915925512) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 10805780629) (lf 116557561364520) (lf 891803992664358950) (lf 10805780629)) (node (lf 855787295844155546) (lf 1116987273641295912) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 134702523662358) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 828753600296828940) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597573) (lf 3162431) (lf 8781541973183208931348) (lf 1597573)) (node (lf 15235113123) (lf 1035951068658057312) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 102258474139700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304034852) (lf 16443179112) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1400971) (lf 3244399) (lf 999881587628425238) (lf 1400971)) (node (lf 1417261) (lf 8412697165899917639704) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1117002666804314166) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 675614717875765256) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 1105974) (lf 828753601907441700) (lf 12013707411)) (node (lf 12953460909) (lf 116561118134336) (lf 12953460909) (lf 12953460909)) (node (lf 14832803989) (lf 8486457149184428113996) (lf 14832803989) (lf 14832803989)) (node (lf 1007707) (lf 882780300735184904) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 3624304651) (lf 8191264189316566958122) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 139646432886824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 134702523744288) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 999900281742016524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 7305631311597431685142) (lf 4630585349)) (node (lf 125355869642914) (lf 109961363914776) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172896167501956) (lf 1144016568389681204) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 3506553) (lf 6494019610548032061466) (lf 253969)) (node (lf 97318390292621) (lf 17046683688) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695943) (lf 9150449853951027707962) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 7010483398720960593928) (lf 1007699) (lf 1007699))) (node (node (lf 954846693886673028) (lf 14227767307) (lf 101166076461092) (lf 954846693886673028)) (node (lf 1387172460461588500) (lf 119860458373196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577716375) (lf 134703328747588) (lf 16577716375) (lf 16577716375)) (node (lf 14093884496544902529086) (lf 6493920523659648335884) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375596055) (lf 116557292929078) (lf 8191264192615101841456) (lf 6375596055)) (node (lf 1144019321196232862) (lf 1026932871938015272) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114603743) (lf 134701181108260) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 6124994653782087483412) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 747680008495218710) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1008889885857480728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1026932871938015284) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 7010393326728413020168) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433735) (lf 3539327) (lf 7453223284083444187168) (lf 1433735)) (node (lf 4228259887) (lf 13422362676) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 9371981919621785370682) (lf 13758963857) (lf 13758963857)) (node (lf 1108019663920054450) (lf 828753600028393480) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 13745439023113) (lf 16644104312) (lf 855785095410728998) (lf 13745439023113)) (node (lf 32439015923739) (lf 139652607492186) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711852185) (lf 134702523580428) (lf 16711852185) (lf 16711852185)) (node (lf 17249067201) (lf 6125012663782550487052) (lf 17249067201) (lf 17249067201))) (node (node (lf 35736342700049) (lf 1026922976333217803) (lf 111063023288394) (lf 35736342700049)) (node (lf 106115288670369) (lf 900814488306352172) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 1071947979034574886) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 8191075026037589147668) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286727) (lf 3506485) (lf 792714905257377812) (lf 286727)) (node (lf 2886000675) (lf 1117002668079775816) (lf 1071965570348154950) (lf 2886000675)) (node (lf 15235375299) (lf 7527172396562072010796) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 1103492971191943216) (lf 1859747) (lf 1859747))) (node (node (lf 684626317392527492) (lf 3375461) (lf 8191210135125922136086) (lf 684626317392527492)) (node (lf 32438613270563) (lf 7822320290746845429784) (lf 32438613270563) (lf 32438613270563)) (node (lf 8043708269824413548682) (lf 1035930175722176566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 5682272789415183171592) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1035911486239457304) (lf 7453340377673756033056) (lf 11879587985)) (node (lf 35737416622121) (lf 105565599039546) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569923) (lf 9371864833728054919240) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 855785093397463048) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349897) (lf 125353654517800) (lf 8781559997477323096102) (lf 101715631349897)) (node (lf 12685107373) (lf 119852807651368) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 1103503964563554326) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3350935) (lf 999880488116797460) (lf 1597575)) (node (lf 55528894275619) (lf 1117018061242564708) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 119852807667764) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1103490773108179006) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 6125057707475405668378) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 426024) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 1144030862041055286) (lf 14832738501) (lf 14832738501)) (node (lf 17114718415) (lf 6272586614173472079880) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 12483387450) (lf 6494019616045590200356) (lf 14161207443)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 9150611993433217990732) (lf 1827027) (lf 1827027)) (node (lf 893021) (lf 891787499989942280) (lf 893021) (lf 893021))) (node (node (lf 981871590588432522) (lf 112155286732811) (lf 909828291610361904) (lf 981871590588432522)) (node (lf 106115691405487) (lf 1035930175722176552) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008927827197329612) (lf 909815093914058784) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326223) (lf 855760901994168332) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8781370837496880168982) (lf 2483200005)) (node (lf 125355869642884) (lf 123155503644696) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027628456416746422278) (lf 1026926274868150324) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 134703462809670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 3375485) (lf 8781442897289941483546) (lf 647199)) (node (lf 103915728511141) (lf 105564659515436) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 8412616119798322495546) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 8191075019440519381000) (lf 679987) (lf 679987))) (node (node (lf 116558434312324) (lf 14630469643) (lf 882795693897973796) (lf 116558434312324)) (node (lf 11437512784544503578662) (lf 136353133035596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745097) (lf 1103473177297993736) (lf 1745097) (lf 1745097)) (node (lf 141304358887615) (lf 7305577262904345001996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819112095) (lf 125351036895243) (lf 909831590682116158) (lf 12819112095)) (node (lf 175926223028256) (lf 1026937269984591912) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612367) (lf 1103475378334548006) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 7453160227091591118868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3359067) (lf 7453250300183650320406) (lf 319495)) (node (lf 126455515504774) (lf 1143997876691861528) (lf 126455515504774) (lf 126455515504774)) (node (lf 1646791) (lf 1008922871206674484) (lf 1646791) (lf 1646791)) (node (lf 66527500509225) (lf 8190984947447971807240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695919) (lf 116557292929035) (lf 7305658338692754096160) (lf 1695919)) (node (lf 7449468971) (lf 15033172020) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 9371846814931498893376) (lf 1843401) (lf 1843401)) (node (lf 958549) (lf 7453232278088559411208) (lf 958549) (lf 958549))) (node (node (lf 88520954929301) (lf 17046790270) (lf 999900283486847014) (lf 88520954929301)) (node (lf 11585104749883086422042) (lf 139653010145376) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1117015867118911640) (lf 1103492968776024076) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105569) (lf 7305604284502109274124) (lf 2105569) (lf 2105569))) (node (node (lf 10625756950164884619280) (lf 900825487650652224) (lf 7453367415764194721854) (lf 10625756950164884619280)) (node (lf 9445602264933595545776) (lf 1116987273641361452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321377) (lf 101166479269930) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 101165002719252) (lf 286739)) (node (lf 11208532131) (lf 1026932871938015243) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 8486421102795223040044) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930430971973) (lf 1071953476592713776) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 900803498022609030) (lf 3506533) (lf 8781532967083465801750) (lf 900803498022609030)) (node (lf 10994520702000933650442) (lf 8486403077401597247512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458688525) (lf 981890277923356726) (lf 51132458688525) (lf 51132458688525)) (node (lf 1648378493358686254) (lf 6272568599774962565128) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1543675923) (lf 327691) (lf 7453376406470775062560) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 119859250413626) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308438262509879364) (lf 8486457146985404858440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 999900281473581064) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6789122479188201341064) (lf 136348770959400) (lf 792726999885283370) (lf 6789122479188201341064)) (node (lf 35738356244535) (lf 136347495333928) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 765696607303057434) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 7010555458514021908492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3506497) (lf 6493947550754970746902) (lf 1335443)) (node (lf 55528894341157) (lf 1144040758518464614) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 136347495350324) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1103503967247908926) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 3506547) (lf 7453223280784909303834) (lf 112711552868493)) (node (lf 59926672416781) (lf 13422362664) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1035953265466703926) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 7453178234893030866952) (lf 1958065) (lf 1958065))) (node (node (lf 1220629) (lf 13422878792) (lf 828759099465662500) (lf 1220629)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (node (lf 2023647) (lf 8486529211176512684116) (lf 2023647) (lf 2023647)) (node (lf 2105533) (lf 999873891047030792) (lf 2105533) (lf 2105533))) (node (node (lf 2214846491) (lf 125351036878859) (lf 7453340386469849055280) (lf 2214846491)) (node (lf 140200686117023) (lf 918844280247222312) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 134702523777060) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 7453376395475658784780) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 7453223278585886048278) (lf 11074084997)) (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736546106338197510) (lf 981894675969933364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 5460866824533992112136) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 3473789) (lf 7453340374375221149722) (lf 1187975)) (node (lf 846773498580123812) (lf 123156845821996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 8265096210403906191418) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856673923078) (lf 15033524320) (lf 828755801064947750) (lf 10256632915856673923078)) (node (lf 12886417560) (lf 125358553464916) (lf 12886417560) (lf 12886417560)) (node (lf 2040033) (lf 1103489669972656136) (lf 2040033) (lf 2040033)) (node (lf 1153061708850118878) (lf 8781316788803793485836) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14966579355) (lf 136348770959414) (lf 909834889216999492) (lf 14966579355)) (node (lf 106115691389105) (lf 1117015860944044072) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 134702523793446) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293473) (lf 7453178241490100633620) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1368199) (lf 3539291) (lf 7305703369191469744150) (lf 1368199)) (node (lf 57727112241189) (lf 1026904284635496472) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 1008926169741606964) (lf 13490495625) (lf 13490495625)) (node (lf 16040878251) (lf 5903624711100845686792) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214731789) (lf 10200743947) (lf 7305676353091263610912) (lf 2214731789)) (node (lf 11879702699) (lf 17046683700) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 6494019600652427411464) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929289) (lf 9328558120) (lf 7453340380972290916390) (lf 88520954929289)) (node (lf 103916399648923) (lf 136354877866086) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 134702523645972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 7305631306099873546252) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454623) (lf 1035933476740448320) (lf 8191264200311683235902) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 918828887084285996) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843361) (lf 1103492970789290026) (lf 1843361) (lf 1843361)) (node (lf 3391789) (lf 738671709728833556) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 882786897804951572) (lf 1106053)) (node (lf 11476983971) (lf 1035944471588290644) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 8486529189186280128556) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 111063023394890) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 352267) (lf 3309929) (lf 8781541974282720559126) (lf 352267)) (node (lf 12550774955) (lf 8412634115505134338072) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285601153036) (lf 1116998268757737526) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2089199) (lf 7231799291609604079624) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 425991) (lf 909815092638990368) (lf 1812127763)) (node (lf 11215908654132547092496) (lf 136351925076026) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12544308438262509764628) (lf 8486529204579442917448) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130745) (lf 8191210127429340741640) (lf 16712130745) (lf 16712130745))) (node (node (lf 10404224882845061103626) (lf 900814492534374444) (lf 7305766430581369323562) (lf 10404224882845061103626)) (node (lf 69823350956087) (lf 119852807667752) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 909811795379175450) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 792710507210866700) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8781343815899115896854) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 10200973336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 981886979388424244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 1103492972534120516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7010510430214329516058) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 15033172008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 7379562422871689527354) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 6125039683181291503624) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 13690830859) (lf 7453277329477995986980) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 126457259802696) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 9372063002007264231514) (lf 2023575) (lf 2023575)) (node (lf 140753864720572) (lf 5903624713299868942348) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2080595991) (lf 102258474139659) (lf 882802290967740464) (lf 2080595991)) (node (lf 1144019871287689390) (lf 1117002666804314152) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 12913288357932668928030) (lf 1103490771363348516) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 909804097522712588) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 828753600967917590) (lf 13221601413)) (node (lf 56628540203047) (lf 837753097467265048) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1144024264971190324) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6124949611188743929864) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302667) (lf 3383707) (lf 7453376403172240179226) (lf 1302667)) (node (lf 846773498580074636) (lf 139649520484396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695945) (lf 9371927876426256826426) (lf 1695945) (lf 1695945)) (node (lf 2023603) (lf 7453223270889304653832) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 15301959780) (lf 828759099599880230) (lf 10671562903)) (node (lf 136352328261784) (lf 123159932829786) (lf 136352328261784) (lf 136352328261784)) (node (lf 2039961) (lf 134699302060040) (lf 2039961) (lf 2039961)) (node (lf 1148553160883421374) (lf 7453160222693544607756) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8191210140627843104918) (lf 981886979388424203) (lf 999907981276201030) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 1117019159478976552) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348640) (lf 909818392046288934) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 828750302298767380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3342687) (lf 855785094336987158) (lf 22541666230281)) (node (lf 26940786647049) (lf 1143997876691976216) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 1144039658134208564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761194) (lf 6493920521460625080328) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288604689) (lf 774702707851493400) (lf 7453277327278972731424) (lf 3288604689)) (node (lf 11745452199) (lf 13690830902) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 9371981922920320254016) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 102258474024971) (lf 7453367402570055188518) (lf 10268893321)) (node (lf 105015911211163) (lf 918828887084204072) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 738672810515529750) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 7305649320498383061004) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079192) (lf 981894678989979720) (lf 909834883848290372) (lf 1008911880453079192)) (node (lf 5033746499) (lf 7527109346167288709164) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 134702523875376) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 7453232284685629177876) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 7231916391796985692180) (lf 155653)) (node (lf 2617548835) (lf 1035937874518523976) (lf 8781560015069509140550) (lf 2617548835)) (node (lf 15235326147) (lf 9371783753541599313964) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1103490772168654896) (lf 15369789603) (lf 15369789603))) (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 101165136936982) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9371783742546483036184) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 981886979388424246) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 7453151213295266594824) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715081) (lf 981868290710913048) (lf 909828290536620064) (lf 10805715081)) (node (lf 16040583343) (lf 15435874358) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 8412634141893413404744) (lf 1794259) (lf 1794259)) (node (lf 17114800375) (lf 7305703361494888349704) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715094446217) (lf 119852807553035) (lf 8781541983078813581350) (lf 101715094446217)) (node (lf 846779546229620890) (lf 1144008871808172072) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410684874907) (lf 1103489670912180246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 3211583) (lf 8191264177221939052564) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 105557411676212) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 12349038696) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 3285391) (lf 1071939182069088278) (lf 1663115)) (node (lf 26941055131685) (lf 9150593950447406153752) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 1026932871938015286) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718415) (lf 8781325793804024987656) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 442379) (lf 7305658340891777351716) (lf 14161191059)) (node (lf 11879686289) (lf 119859653066816) (lf 11879686289) (lf 11879686289)) (node (lf 14295802005) (lf 9150539935839179931724) (lf 14295802005) (lf 14295802005)) (node (lf 1007675) (lf 8781532959386884407304) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 9328574516) (lf 909820590197129258) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 864793387331960872) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305045) (lf 1103489671583268896) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 101164465848332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7453205264187376533526) (lf 1409392645)) (node (lf 1026915284114751620) (lf 112160387203096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 900825483422728244) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1103492972668338246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3539321) (lf 7453250302382673575962) (lf 385041)) (node (lf 103915460059301) (lf 11543150636) (lf 103915460059301) (lf 103915460059301)) (node (lf 1827023) (lf 7527172404258653405242) (lf 1827023) (lf 1827023)) (node (lf 1007667) (lf 7231844327605877866504) (lf 1007667) (lf 1007667))) (node (node (lf 116558434312338) (lf 14228217940) (lf 7305766427282834440228) (lf 116558434312338)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 16442679400) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902398014) (lf 828743704692031500) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858207) (lf 116553870131211) (lf 909823888732012592) (lf 6375858207)) (node (lf 1581121) (lf 1035940071326973992) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 90168208719908) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 6272568606372032331796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3473749) (lf 8781397859094644441110) (lf 1105927)) (node (lf 95668720124038) (lf 1026904284635398168) (lf 95668720124038) (lf 95668720124038)) (node (lf 1477237857281671176) (lf 1117004865827602484) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66527500738633) (lf 7231754255613330292744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 83571943604235) (lf 738678306798600224) (lf 1695879)) (node (lf 7449485359) (lf 13690830900) (lf 7449485359) (lf 7449485359)) (node (lf 1843405) (lf 9372062984415078187066) (lf 1843405) (lf 1843405)) (node (lf 2007157) (lf 7010510420318724866056) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768329) (lf 16643981323) (lf 882806693175001126) (lf 18143619768329)) (node (lf 11585104751532957909034) (lf 125359358771296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950537) (lf 1103489670241091596) (lf 16711950537) (lf 16711950537)) (node (lf 2105593) (lf 6272586616372495335436) (lf 2105593) (lf 2105593))) (node (node (lf 53330676293657) (lf 1035930178205564986) (lf 122058139566174) (lf 53330676293657)) (node (lf 141300197695665) (lf 918828887084269612) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843423) (lf 1103478677137915946) (lf 1843423) (lf 1843423)) (node (lf 3522857) (lf 720657311219318804) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 855785094202769428) (lf 155659)) (node (lf 3422871587) (lf 1144024265575612488) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 8412616112101741101100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 909823890007081008) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7305793441184017317910) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 8043681219631762702360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1116994970222805046) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 5903633718300100444168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1319057) (lf 1116976279532273688) (lf 7305793446681575456800) (lf 1319057)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 8043735289215570313288) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 882806691161735176) (lf 2089207) (lf 2089207))) (node (node (lf 10805780617) (lf 126452897726504) (lf 828759099868315690) (lf 10805780617)) (node (lf 12953559213) (lf 123151745187880) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 134700241584150) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 7305676342096147333132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3375425) (lf 1071938082557460500) (lf 1204363)) (node (lf 29140078370853) (lf 1144039658134208523) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 123151745204276) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788124324) (lf 909831586185822270) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 6272631660065350516762) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 442408) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758931085) (lf 1008926169741606966) (lf 13758931085) (lf 13758931085)) (node (lf 17114718383) (lf 6493947543058389352456) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 12886007872) (lf 7010528450110397169700) (lf 12013756563)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 1728711) (lf 9371972922318135263308) (lf 1728711) (lf 1728711)) (node (lf 1711434936395595868) (lf 8191264170624869285896) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 981886983952621706) (lf 116553870114827) (lf 101166881767472) (lf 981886983952621706)) (node (lf 106115691405471) (lf 1144016568389681192) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1103503965234642976) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1144019866924613684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1103512763877933126) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 3391869) (lf 891813891624452122) (lf 647215)) (node (lf 97318390243469) (lf 109962706092076) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9371846811632964010042) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 720650714149552136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 14630871130) (lf 7453376408669798318116) (lf 1237015)) (node (lf 11437512784544503578646) (lf 139651667968076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040021) (lf 1103478674856214536) (lf 2040021) (lf 2040021)) (node (lf 140204310388959) (lf 7453151215494289850380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966595743) (lf 125353654517814) (lf 999903583229689918) (lf 14966595743)) (node (lf 1441187619047604256) (lf 1117009263874179112) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612319) (lf 1103478676869480486) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 8191029990041315360788) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3391835) (lf 8781415873493153955862) (lf 581639)) (node (lf 1035923583015338118) (lf 774702702281457688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 1026937269984591924) (lf 13490512009) (lf 13490512009)) (node (lf 13282128667113555558440) (lf 630578721601978376) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842271574581133446) (lf 123154362793995) (lf 7453232291282698944544) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 15301640244) (lf 4228243495) (lf 4228243495)) (node (lf 1646737) (lf 8412634137495366893632) (lf 1646737) (lf 1646737)) (node (lf 958517) (lf 8191102041038283653128) (lf 958517) (lf 958517))) (node (node (lf 84122774184073) (lf 94560953106443) (lf 101166210678822) (lf 84122774184073)) (node (lf 105016045559979) (lf 126459138850916) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 909804098797781004) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 7453178237092054122508) (lf 2105537) (lf 2105537))) (node (node (lf 10625756967207516225552) (lf 981890281211904064) (lf 882809987549134910) (lf 10625756967207516225552)) (node (lf 9445602264933595545760) (lf 1144008871808237612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843421) (lf 855777395943653418) (lf 1843421) (lf 1843421)) (node (lf 3260715) (lf 828752501322055700) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 7453340371076686266388) (lf 548883)) (node (lf 11476967587) (lf 1008922873824018516) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 9150503889449974857772) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930430971941) (lf 134702926594110) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1138699) (lf 3539301) (lf 7453376400973216923670) (lf 1138699)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 1008911876090232886) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386740299874350) (lf 6493929528659879837704) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812111379) (lf 1138728) (lf 891800694129475616) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308438262509879316) (lf 9150539933640156676168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 101164197412872) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 94561490010123) (lf 891813892698193962) (lf 1269787)) (node (lf 35738356244527) (lf 139646432870440) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 792718205067329562) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 7231916387398939181068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7010456384819777716246) (lf 1597587)) (node (lf 55528894275589) (lf 1144050654123114616) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311429) (lf 139646432886836) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 134702925938750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3162487) (lf 738675008263716890) (lf 112711552835717)) (node (lf 59926403915789) (lf 13690830888) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 1144039658134208566) (lf 5302214727) (lf 5302214727)) (node (lf 2105521) (lf 8191047997842755108872) (lf 2105521) (lf 2105521))) (node (node (lf 46732801122323) (lf 13422362635) (lf 7010555471708161441828) (lf 46732801122323)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 1826967) (lf 9150611997831264501844) (lf 1826967) (lf 1826967)) (node (lf 2007261) (lf 1071931485487693832) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 125353654517812) (lf 7305793455477668479024) (lf 2214846487)) (node (lf 140200551866543) (lf 954873077803057192) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 1103486373316771876) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 891789699013197836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 738672809240461334) (lf 13221568645)) (node (lf 30239724216359) (lf 774702701744554008) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 1008916274136809524) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 5534653800828964536328) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302673) (lf 3506557) (lf 8191210137324945391642) (lf 1302673)) (node (lf 792728653582860428) (lf 125355869110316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214409) (lf 8412670162993851039802) (lf 13893214409) (lf 13893214409)) (node (lf 2007219) (lf 828752500516749320) (lf 2007219) (lf 2007219))) (node (node (lf 10256632915856606773254) (lf 15301640199) (lf 7010528451209908797478) (lf 10256632915856606773254)) (node (lf 16644571321) (lf 126458065109076) (lf 16644571321) (lf 16644571321)) (node (lf 1843353) (lf 1103490769484300296) (lf 1843353) (lf 1843353)) (node (lf 1153061708850118846) (lf 5682272791614206427148) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12819095703) (lf 864793392365174842) (lf 107764488405060) (lf 12819095703)) (node (lf 106115691389089) (lf 1035953265466703912) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 101166210834470) (lf 1843297) (lf 1843297)) (node (lf 3359011) (lf 6051252713483388846100) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1630343) (lf 3162463) (lf 7453277321781414592534) (lf 1630343)) (node (lf 26940786663433) (lf 837753097467379736) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 1035947767908483124) (lf 13490495625) (lf 13490495625)) (node (lf 16040681643) (lf 6051198663690790535176) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 10201686040) (lf 7453250305681208459296) (lf 3288473613)) (node (lf 11879702695) (lf 12482723894) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9371900858127027437632) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7010528434717234380808) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349911) (lf 9060139048) (lf 8191210143922015158310) (lf 101715631349911)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 1103486372243030036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 106113677861009) (lf 1116998270033264704) (lf 7453376426261984362564) (lf 106113677861009)) (node (lf 1597507) (lf 1026915279751790636) (lf 1597507) (lf 1597507)) (node (lf 17248821409) (lf 909820591472197674) (lf 17248821409) (lf 17248821409)) (node (lf 3440941) (lf 6494001592850987663380) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7453376399873705295892) (lf 1138821)) (node (lf 12013854883) (lf 1144030862645379156) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9150611975841031946284) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 134703731900490) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 614411) (lf 3342697) (lf 8191264178321450680342) (lf 614411)) (node (lf 12550791339) (lf 9150503878454858579992) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1144019866924613686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958095) (lf 7305586267904576503816) (lf 1958095) (lf 1958095))) (node (node (lf 5570224147) (lf 1105972) (lf 8781559994178788212768) (lf 5570224147)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 9150611991234194735176) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 7305793433487435923464) (lf 17249018041) (lf 17249018041))) (node (node (lf 10404368998033136959498) (lf 954857684640038923) (lf 7453340383171314171946) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 123151745204264) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1071941381964808218) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 855785093665898508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3342661) (lf 6125039690877872898070) (lf 872488965)) (node (lf 125905692565667) (lf 10200989720) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1008908577555300404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108202919607636519910162470) (lf 1103503967650562116) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 918828891648401546) (lf 3424633) (lf 7305658335394219212826) (lf 918828891648401546)) (node (lf 11068532859376786243596) (lf 15301640232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 8265006138411358617658) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 6272613635771236352008) (lf 974931) (lf 974931))) (node (node (lf 10182981044251920580612) (lf 13691347020) (lf 792723701350400036) (lf 10182981044251920580612)) (node (lf 1387172460461703204) (lf 136352864600136) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967005383) (lf 9150621013826612281444) (lf 14967005383) (lf 14967005383)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 102263909990454) (lf 7453376415266868084784) (lf 4228112411)) (node (lf 1144019871287689374) (lf 1144024264971190312) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12913288357382577569822) (lf 909817292534661156) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 1071933684510949388) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 864774695634141208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 954875276826345524) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 6272523563778688778248) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433739) (lf 3408255) (lf 8781541976481743814682) (lf 1433739)) (node (lf 1433647) (lf 442420) (lf 1433647) (lf 1433647)) (node (lf 1843407) (lf 9371954898024021098554) (lf 1843407) (lf 1843407)) (node (lf 1859795) (lf 738665112659066888) (lf 1859795) (lf 1859795))) (node (node (lf 711652314142883974) (lf 15436144742) (lf 7305703377987562766374) (lf 711652314142883974)) (node (lf 136352328261784) (lf 125358956118106) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101239497) (lf 1103463281961631756) (lf 15101239497) (lf 15101239497)) (node (lf 17249067257) (lf 675616916899020812) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 981886982677020730) (lf 108864000032838) (lf 1318945)) (node (lf 106115557171377) (lf 1144040757645852712) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818464) (lf 1103492970520854566) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227943) (lf 7010483405318030360596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 882806692101259286) (lf 40133852274697)) (node (lf 57727649128485) (lf 7084387477402337886232) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 1144040757645852724) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973564586) (lf 828743704423596040) (lf 15973564586) (lf 15973564586))) (node (node (lf 9731940489) (lf 83571943850008) (lf 792721502327144480) (lf 9731940489)) (node (lf 12819226795) (lf 14227767350) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 9372062987713613070400) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 8191120055436793167880) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 109960223064104) (lf 8191237165519779430438) (lf 12416393367)) (node (lf 102816351084699) (lf 954857684640038952) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 765694408279801878) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 7453223273088327909388) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453079184) (lf 981894679258415176) (lf 999906876395864132) (lf 1008911880453079184)) (node (lf 5570617411) (lf 8043618180232095678508) (lf 5570617411) (lf 5570617411)) (node (lf 13060754226330580041762) (lf 101166881923120) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3244337) (lf 8191102047635353419796) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 7305703368091958116372) (lf 286725)) (node (lf 2885984291) (lf 1035937874786959432) (lf 999907975907491910) (lf 2885984291)) (node (lf 13624729795) (lf 7379562415175108132908) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 891809491497566256) (lf 1892579) (lf 1892579))) (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 1071957876451164182) (lf 79791760605869319544422404)) (node (lf 25841543503907) (lf 9371810764144247308312) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698537163) (lf 1008908577555300406) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 8191020976244990836744) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 1008889888475185176) (lf 999900283084193824) (lf 11879456905)) (node (lf 1450033) (lf 16643981366) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 8486421118188385828936) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7453277314084833198088) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 119856096297000) (lf 8191264187117543702566) (lf 10268876937)) (node (lf 855786745484361882) (lf 3624304680) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 1103490770423824406) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3244351) (lf 909808495569223700) (lf 1204359)) (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 109955995058228) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 130854232744046) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1155085) (lf 3309935) (lf 828750302701420570) (lf 1155085)) (node (lf 26941055131661) (lf 9150611964845915668504) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1117004865827602486) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 5903651732698609958920) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 1138742) (lf 7453232293481722200100) (lf 10403111059)) (node (lf 12953460881) (lf 123158187999296) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 8412724216084984234060) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 7453376393276635529224) (lf 1007725) (lf 1007725))) (node (node (lf 120409073868947) (lf 102258474123275) (lf 855785096081817648) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 918836583665713192) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 1103490771094913056) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7305766414088694906892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8191075027137100775446) (lf 2483134469)) (node (lf 125355399856260) (lf 116558433779736) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 918839882200645684) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 1103503967784779846) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 3187075) (lf 7305703371390492999706) (lf 647185)) (node (lf 95119232770189) (lf 11543167020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 7822320309438543102010) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 7305631303900850290696) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 14630469639) (lf 7453340379872779288612) (lf 954846693886673028)) (node (lf 65425170161687) (lf 125358016593996) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568218308758) (lf 1103464381204840456) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304358953199) (lf 7010429357724455305228) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805829787) (lf 119852807667723) (lf 8781560002974881234992) (lf 10805829787)) (node (lf 35738356162593) (lf 1117004865827602472) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587355) (lf 1103512761596231716) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3490133) (lf 6494019608349008805910) (lf 73735)) (node (lf 1035923583015338118) (lf 1035911484024356888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1144026463994478644) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 7305541231908302716936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433759) (lf 1105931) (lf 6494001599448057430048) (lf 1433759)) (node (lf 3154468903) (lf 14227767348) (lf 3154468903) (lf 3154468903)) (node (lf 15101173905) (lf 8412616123096857378880) (lf 15101173905) (lf 15101173905)) (node (lf 991349) (lf 7231871349203642138632) (lf 991349) (lf 991349))) (node (node (lf 18143619751945) (lf 16644137080) (lf 891813892429758502) (lf 18143619751945)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950489) (lf 1103490769752735756) (lf 16711950489) (lf 16711950489)) (node (lf 17249018081) (lf 6493947545257412608012) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293649) (lf 1116994971498381370) (lf 130854232637544) (lf 53330676293649)) (node (lf 141300197630113) (lf 954857684640104492) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321377) (lf 792727001160351786) (lf 15101321377) (lf 15101321377)) (node (lf 3162411) (lf 6125057704176870785044) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 891813891221798932) (lf 286731)) (node (lf 6644097059) (lf 954875280248963148) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 8486403088396713525292) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 1103503966308384816) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900799099506311300) (lf 3424613) (lf 7453367393773962166294) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 8265042148516679974936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 1144016568389681206) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 6051207670890045292552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1450129) (lf 1143997877296545816) (lf 7453367399271520305184) (lf 1450129)) (node (lf 35737416605713) (lf 112162668904506) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 8265096218100487585864) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 891813890416492552) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 126453166161960) (lf 7305703380186586021930) (lf 12416458905)) (node (lf 105565801365676) (lf 125351036878888) (lf 105565801365676) (lf 105565801365676)) (node (lf 999919527894007962) (lf 1103512760656707606) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3408193) (lf 5903651740395191353366) (lf 1335435)) (node (lf 55528357437477) (lf 1117019160485757030) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377215173) (lf 125351036895284) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1103492972131467326) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483274) (lf 3391859) (lf 6493992588950267789338) (lf 9887797121270329483274)) (node (lf 59926403964941) (lf 12482723880) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738445) (lf 1144034160575987766) (lf 14832738445) (lf 14832738445)) (node (lf 2105583) (lf 828747002958528520) (lf 2105583) (lf 2105583))) (node (node (lf 14161240211) (lf 12885426187) (lf 7453250307880231714852) (lf 14161240211)) (node (lf 3959857203) (lf 139650862661696) (lf 3959857203) (lf 3959857203)) (node (lf 1728663) (lf 9371981929517390020684) (lf 1728663) (lf 1728663)) (node (lf 2105589) (lf 909801898499457032) (lf 2105589) (lf 2105589))) (node (node (lf 981886983751221386) (lf 119852807651339) (lf 1071957878195994672) (lf 981886983751221386)) (node (lf 140200686117051) (lf 1008911876090232872) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 134700912672800) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 7453367388276404027404) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 6272631657866327261206) (lf 9463472261)) (node (lf 25841275035683) (lf 126454038577176) (lf 25841275035683) (lf 25841275035683)) (node (lf 12027736542807803314182) (lf 918844280247222324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846534) (lf 134703731245130) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 909828290133966874) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 7822338323837052616762) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 8781370829800298774536) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 15033491552) (lf 891802893152731172) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 119860995244116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745049) (lf 134702523547656) (lf 1745049) (lf 1745049)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671579287) (lf 126452897726518) (lf 104465953521726) (lf 10671579287)) (node (lf 106115691421881) (lf 1144030862041055272) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587343) (lf 792724802137096230) (lf 17114587343) (lf 17114587343)) (node (lf 3244321) (lf 675621314945531924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122439) (lf 3440987) (lf 828759098526138390) (lf 1122439)) (node (lf 26940786663461) (lf 8412490000317058220056) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512009) (lf 1117009263874179124) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757233557544) (lf 5534689829625983565832) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1187857) (lf 10200743943) (lf 747685506053357600) (lf 1187857)) (node (lf 7449468967) (lf 15435874356) (lf 7449468967) (lf 7449468967)) (node (lf 1843345) (lf 9150503900445091135552) (lf 1843345) (lf 1843345)) (node (lf 2040053) (lf 747672311913824264) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462613) (lf 94567328481320) (lf 1071957877524906022) (lf 101715094462613)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 1103503963892465676) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 6493974566855176880140) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919787536) (lf 1026926277217255488) (lf 7453376422963449479230) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 837764092583657516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101304993) (lf 1103490771766001706) (lf 15101304993) (lf 15101304993)) (node (lf 3309867) (lf 7231862348601457147924) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 8191210134026410508308) (lf 548899)) (node (lf 12013838499) (lf 1026937272333533268) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 106507) (lf 3424615) (lf 8191246163922941165590) (lf 106507)) (node (lf 11745468587) (lf 9371846792941266337816) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 1026926274868150326) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584176538181550126) (lf 828744803935240200) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3422724115) (lf 11543085067) (lf 8781541979780278698016) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 125356808634426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308434414017740820) (lf 8412697192288196706376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716307161204) (lf 7231979435594699227144) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 50031738740763) (lf 94561624227851) (lf 909828291207708714) (lf 50031738740763)) (node (lf 69823350956091) (lf 102258474139688) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 134702523695130) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7305703363693911605260) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7453178242589612261398) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 10200875032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182341) (lf 864793387331960884) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1071961173174108222) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774698310208405636) (lf 3252619) (lf 6272640667264605274138) (lf 774698310208405636)) (node (lf 11068262641749675245580) (lf 14227767336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1144040757645852726) (lf 6375989323) (lf 6375989323)) (node (lf 17181819056) (lf 693629116385280008) (lf 17181819056) (lf 17181819056))) (node (node (lf 46732801155093) (lf 13422911560) (lf 7231916400593078714404) (lf 46732801155093)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 9371972926716181774420) (lf 2023623) (lf 2023623)) (node (lf 2007229) (lf 5534689831825006821388) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 126452897726516) (lf 7453367408067613327408) (lf 4228128799)) (node (lf 140200551866527) (lf 1026930672914726952) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 855774097408770084) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 8781541968785162420236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 8781388851895389683734) (lf 10000375941)) (node (lf 56628540153895) (lf 83566373699608) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843527) (lf 1026930672914726964) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 5682227753418909384712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433745) (lf 3539325) (lf 7305793443383040573466) (lf 1433745)) (node (lf 846773498580123788) (lf 126455380754476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101190349) (lf 9371900854828492554298) (lf 15101190349) (lf 15101190349)) (node (lf 2023651) (lf 7010501413119470108680) (lf 2023651) (lf 2023651))) (node (node (lf 87421443301523) (lf 15301927012) (lf 7453250308979743342630) (lf 87421443301523)) (node (lf 136352328261784) (lf 136353669906516) (lf 136352328261784) (lf 136352328261784)) (node (lf 2040009) (lf 1103492968507588616) (lf 2040009) (lf 2040009)) (node (lf 1153061708849987774) (lf 828744804203675660) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966579351) (lf 918836583665713163) (lf 1071964475802632260) (lf 14966579351)) (node (lf 141300197744825) (lf 1117018059967332392) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690051105) (lf 1103486373450989606) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 6125039689778361270292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3277151) (lf 792716004769005590) (lf 1122313)) (node (lf 57727649128487) (lf 864774695634255896) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646729) (lf 1035953265466703924) (lf 1646729) (lf 1646729)) (node (lf 15235375275) (lf 6124985639985762959368) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731785) (lf 83571943735320) (lf 828759099197227040) (lf 2214731785)) (node (lf 12819243183) (lf 12885426230) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 9371954901322555981888) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 7231889363602151653384) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 3624206347) (lf 855775195645329446) (lf 10805780631)) (node (lf 105015911276715) (lf 139654620758136) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 1103489670777962516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 720652913172807692) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745617040) (lf 918844280247222279) (lf 8191246189211708604484) (lf 864779649745617040)) (node (lf 4765294659) (lf 1144008871808253996) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1071950178057830442) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8191246162823429537812) (lf 1204357)) (node (lf 15235080355) (lf 1026940568519524363) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 9371972904725949218860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 111063023444042) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155211) (lf 3244397) (lf 909809595080851478) (lf 1155211)) (node (lf 12550758563) (lf 9371864807339775852568) (lf 12550758563) (lf 12550758563)) (node (lf 13758980293) (lf 1026930672914726966) (lf 13758980293) (lf 13758980293)) (node (lf 1958063) (lf 7453160220494521352200) (lf 1958063) (lf 1958063))) (node (node (lf 10134659219) (lf 425995) (lf 6272640672762163413028) (lf 10134659219)) (node (lf 12953460911) (lf 109964048269376) (lf 12953460911) (lf 12953460911)) (node (lf 14295916693) (lf 9150620998433449492552) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 7453367386077380771848) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501148682) (lf 981879282806915083) (lf 7453367404769078444074) (lf 10404369013426501148682)) (node (lf 69823216705591) (lf 125351036895272) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 1103478676466827296) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 891813890684928012) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 828750302432985110) (lf 1409359877)) (node (lf 125905692565637) (lf 102264782405656) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1026922976333217844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 107759992111172) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 918828891447050372) (lf 3449251) (lf 7453232287984164061210) (lf 918828891447050372)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 8412580091001303466042) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 6493974564656153624584) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 14227767303) (lf 891813892295540772) (lf 10182981059645284720644)) (node (lf 1387172460461703188) (lf 139651399532616) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577716423) (lf 9371981942711529554020) (lf 16577716423) (lf 16577716423)) (node (lf 69826438225983) (lf 6124985642184786214924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596059) (lf 109960223064118) (lf 891809490222497840) (lf 6375596059)) (node (lf 9371810785588751483038) (lf 954875276826345512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321435) (lf 909817292937314340) (lf 15101321435) (lf 15101321435)) (node (lf 3490073) (lf 5682272796012252938260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 7453232285785140805654) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 900803493189976088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 981896874993221684) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 6493884492663606050824) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 3441023) (lf 909811794104107034) (lf 1695883)) (node (lf 3288719403) (lf 12482723892) (lf 3288719403) (lf 3288719403)) (node (lf 15101173961) (lf 8486529196882861523002) (lf 15101173961) (lf 15101173961)) (node (lf 1859763) (lf 6272640657369000624136) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 15435874315) (lf 7453277330577507614758) (lf 1253401)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 1103472078054785036) (lf 16711950549) (lf 16711950549)) (node (lf 2105599) (lf 8781325796003048243212) (lf 2105599) (lf 2105599))) (node (node (lf 35736342749209) (lf 1008908577555300359) (lf 1071965575314260038) (lf 35736342749209)) (node (lf 106115557171361) (lf 94561624293420) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556802080) (lf 909818392448942118) (lf 193520556802080) (lf 193520556802080)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 891813891356016662) (lf 40134926082057)) (node (lf 57727112224777) (lf 7379535382582227583000) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 864793387331960886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15168258218) (lf 7010429355525432049672) (lf 15168258218) (lf 15168258218))) (node (node (lf 10805715085) (lf 864774700399067160) (lf 855785095008075808) (lf 10805715085)) (node (lf 16040452267) (lf 14630469686) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 7822338331533634011208) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 828759097586614280) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954912905) (lf 112155286634507) (lf 882796793409601574) (lf 88520954912905)) (node (lf 855787295844221098) (lf 1026915279751708712) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 1103478675795738646) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 738667311682322444) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624741008) (lf 1008916276754251848) (lf 1071964470836527172) (lf 8265006124671624741008)) (node (lf 13356277955) (lf 8264979109117012951084) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1103486374122078256) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 747678908983590932) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 7453277320681902964756) (lf 548869)) (node (lf 6644080675) (lf 1117002667811340360) (lf 8781650087062056714310) (lf 6644080675)) (node (lf 14161633475) (lf 9371810775139363586092) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 909823889604427824) (lf 1859779) (lf 1859779))) (node (node (lf 79791760605869320014209030) (lf 3162467) (lf 7453340372176197894166) (lf 79791760605869320014209030)) (node (lf 32438747504683) (lf 7527172385566955733016) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698504387) (lf 1026922976333217846) (lf 14698504387) (lf 14698504387)) (node (lf 1639370194458083372) (lf 666607518621007880) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1187977) (lf 1026904286984699928) (lf 101165808025632) (lf 1187977)) (node (lf 35737416622125) (lf 17046683702) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 9150503904843137646664) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 792708308187611144) (lf 2040055) (lf 2040055))) (node (node (lf 12416393365) (lf 123154362794024) (lf 909818391173873702) (lf 12416393365)) (node (lf 12953559227) (lf 109955995041832) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867162) (lf 1103492969447112726) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 747674510937079820) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3309887) (lf 8781559987581718446100) (lf 1335431)) (node (lf 29140078338083) (lf 1035953267949748324) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 116553870131252) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 1103489673596534846) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 7453205266386399789082) (lf 9887652990688889487364)) (node (lf 59926672416811) (lf 11543085096) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793849485) (lf 1117009263874179126) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 6125012661583527231496) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 12482723851) (lf 747687705076613156) (lf 12013723795)) (node (lf 864788446912544912) (lf 125357211287616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 8486529206778466173004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 8191246156226359771144) (lf 1007709) (lf 1007709))) (node (node (lf 837756402512576650) (lf 109960223064116) (lf 891813893100847152) (lf 837756402512576650)) (node (lf 96114251522628260181950494) (lf 1026922976333217832) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 909815093511405600) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 7453340366678639755276) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 720658410730946582) (lf 4630618117)) (node (lf 1026915284114751620) (lf 119856968712216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 954868679756480564) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 108859503738950) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 3219847) (lf 7453277323980437848090) (lf 385055)) (node (lf 103915460059277) (lf 102266124582956) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 8043681238323460374586) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7453205256490795139080) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 14630838362) (lf 855774096133701668) (lf 116558232961156)) (node (lf 11437260579116744491030) (lf 126457528238156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843413) (lf 1103469878763061256) (lf 1843413) (lf 1843413)) (node (lf 141304358887647) (lf 7231790286609372577804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805829783) (lf 119856096297014) (lf 891817192172601406) (lf 10805829783)) (node (lf 175926223028272) (lf 1008922871206674472) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 1071946879522947108) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 7305586274501646270484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 188423) (lf 3539285) (lf 7305676347593705472022) (lf 188423)) (node (lf 126455045701766) (lf 1116976278524985368) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490512069) (lf 981901273039798324) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 7453115184498247565320) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695903) (lf 112159246352395) (lf 828753601639006240) (lf 1695903)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 1679505) (lf 9150485886046581620800) (lf 1679505) (lf 1679505)) (node (lf 958565) (lf 7305658325498614562824) (lf 958565) (lf 958565))) (node (node (lf 10330320810210796666888) (lf 17046683659) (lf 909828290939273254) (lf 10330320810210796666888)) (node (lf 11585104751532957843482) (lf 136354475212896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711753881) (lf 909804098395127820) (lf 16711753881) (lf 16711753881)) (node (lf 17249018049) (lf 7010456379322219577356) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625612834976808763408) (lf 1144016569262653498) (lf 7305793463174249873470) (lf 10625612834976808763408)) (node (lf 7121298999747529801888) (lf 981879282806980652) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248821471) (lf 134702523826218) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 909828289731313684) (lf 548875)) (node (lf 87650737709102135901454371) (lf 1026932874287022156) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 42336097181763) (lf 8412634126500250615852) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162520101) (lf 134701986414640) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 900803497552822404) (lf 3457381) (lf 882787997316579350) (lf 900803497552822404)) (node (lf 10994520702001000833034) (lf 8412616101106624823320) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 900825483422728246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740300070958) (lf 6124994647185017716744) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1204243) (lf 1105960) (lf 882793494874718240) (lf 1204243)) (node (lf 35737416572945) (lf 116560715481146) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 8412670170690432434248) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 909828288926007304) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 136348502523944) (lf 7453277332776530870314) (lf 12416393353)) (node (lf 1564735) (lf 126450682724392) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 738675009538785306) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 765688909446594572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3440961) (lf 6051225692985136201750) (lf 1597579)) (node (lf 55528894308389) (lf 1117019160754192486) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571875973) (lf 126450682740788) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 909831586588475454) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95117487743109) (lf 3424627) (lf 7010501423015074758682) (lf 95117487743109)) (node (lf 26941055082509) (lf 12885426216) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1144037459110920246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936113) (lf 7010456377123196321800) (lf 17248936113) (lf 17248936113))) (node (node (lf 7748434236364146507923) (lf 12886040640) (lf 765702103586127908) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 112163608428616) (lf 3557187619) (lf 3557187619)) (node (lf 1827015) (lf 9372062994310682837068) (lf 1827015) (lf 1827015)) (node (lf 2105565) (lf 8781559980984648679432) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 123154362794036) (lf 7305766433879904206896) (lf 1302559)) (node (lf 140200686117039) (lf 1144019866924613672) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 1103473179177041956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 882782499758440460) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 30239321546787) (lf 136349643374616) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106405347334) (lf 954873077803057204) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846502) (lf 134705073422430) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 3441021) (lf 101165405372442) (lf 1187979)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8412634134196832010298) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 15033171979) (lf 8781541981979301953572) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 123159530176596) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843401) (lf 1103486371437723656) (lf 1843401) (lf 1843401)) (node (lf 140203773386943) (lf 666609717644263436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 126453166161974) (lf 891820490707484740) (lf 12819095707)) (node (lf 106115691421873) (lf 1035947767908483112) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587295) (lf 101166210785318) (lf 17114587295) (lf 17114587295)) (node (lf 3277089) (lf 8781325800401094754324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3490139) (lf 7231916392896497319958) (lf 1237127)) (node (lf 22542605918217) (lf 918817891967991832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 1144030862041055284) (lf 1646789) (lf 1646789)) (node (lf 16040878283) (lf 5682263782215928414216) (lf 16040878283) (lf 16040878283))) (node (node (lf 1140957193) (lf 10201653272) (lf 828755800662294560) (lf 1140957193)) (node (lf 7449600047) (lf 16643981364) (lf 7449600047) (lf 7449600047)) (node (lf 1008919579920498832) (lf 8043735284817523802176) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007269) (lf 8781397851398063046664) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 3489988619) (lf 7305766428382346068006) (lf 10268893333)) (node (lf 103916399648939) (lf 139653278580836) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909840411) (lf 134699570495500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 828750301761896460) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 1035933476472012864) (lf 891817186803892286) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 864785690750533676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2105569) (lf 909820591069544490) (lf 2105569) (lf 2105569)) (node (lf 3326251) (lf 7453223277486374420500) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1026937269984591883) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 9371900847131911159852) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 134703463465030) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 221195) (lf 3457383) (lf 891795196571336726) (lf 221195)) (node (lf 11611234467) (lf 7822338305145354944536) (lf 11611234467) (lf 11611234467)) (node (lf 12249052438445024641036) (lf 1035933474257109046) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958119) (lf 7010438362724686807048) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 11543863340) (lf 8191264183819008819232) (lf 5570207763)) (node (lf 11215908654132681310224) (lf 126456320278586) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726246480931749908) (lf 9150566955237920948296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307144808) (lf 7453340364479616499720) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 50031738707987) (lf 837764092583575563) (lf 101166479114282) (lf 50031738707987)) (node (lf 35738356211759) (lf 105557411676200) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 1103489671180615706) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7453277316283856453644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8191048005539336503318) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 900822184887795764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108203214782563847118798918) (lf 1103490773510832196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918813498284261508) (lf 3375481) (lf 828753601236353050) (lf 918813498284261508)) (node (lf 11068532859376786292772) (lf 14630469672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 1144050653250650166) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 6051252706886319079432) (lf 1007735) (lf 1007735))) (node (node (lf 46732801122309) (lf 13691314252) (lf 7305703376888051138596) (lf 46732801122309)) (node (lf 102266595197074) (lf 125357748158536) (lf 102266595197074) (lf 102266595197074)) (node (lf 1630359) (lf 9371981933915436531796) (lf 1630359) (lf 1630359)) (node (lf 1810621) (lf 5682263784414951669772) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 136348770959412) (lf 8191237171017337569328) (lf 6375612447)) (node (lf 864796144299262110) (lf 1035937872303685672) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393756454942) (lf 1103489671851704356) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 6494001593950499291158) (lf 11074117765)) (node (lf 30239724199971) (lf 83566507917336) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 1035937872303685684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 5903588682303826657288) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 3359103) (lf 882790196339834906) (lf 1695889)) (node (lf 846771849111306380) (lf 136350985551916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695949) (lf 8265123232001670463546) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 7305649318299359805448) (lf 2023635) (lf 2023635))) (node (node (lf 10268893331) (lf 15301640203) (lf 8191120071929467584550) (lf 10268893331)) (node (lf 16644513944) (lf 139652204838996) (lf 16644513944) (lf 16644513944)) (node (lf 1646745) (lf 1103503963624030216) (lf 1646745) (lf 1646745)) (node (lf 1153061708313116862) (lf 7305586270103599759372) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966841503) (lf 954865381221548043) (lf 909835988728627270) (lf 14966841503)) (node (lf 106115691323553) (lf 1144039658134208552) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818524) (lf 1103489671985922086) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162407) (lf 6493974571253223391252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 8781442895090918227990) (lf 40134925950981)) (node (lf 57727112241161) (lf 900803493190090776) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1117018059967332404) (lf 1663051) (lf 1663051)) (node (lf 15973761226) (lf 6272559592575707807752) (lf 15973761226) (lf 15973761226))) (node (node (lf 3288473609) (lf 83572212170776) (lf 7305703374689027883040) (lf 3288473609)) (node (lf 16040468655) (lf 13422362678) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 9371972915721065496640) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 7305676339897124077576) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 9328574504) (lf 7305793449980110340134) (lf 101715094462601)) (node (lf 105015911276699) (lf 94561624227880) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 134700107366420) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 7010501415318493364236) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821472912) (lf 918844284206678088) (lf 8781541999571487998020) (lf 1008894837821472912)) (node (lf 5033730115) (lf 7084387488397454164012) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 101166881873968) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7305658332095684329492) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 891794097059708948) (lf 1335429)) (node (lf 12013887651) (lf 1026943869403299936) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 9371981911925203976236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 134705074077790) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1269899) (lf 3162479) (lf 8781559988681230073878) (lf 1269899)) (node (lf 6862972516324592599178) (lf 9371900836136794882072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 1035937872303685686) (lf 14832738507) (lf 14832738507)) (node (lf 17114718439) (lf 8191029983444245594120) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 1138740) (lf 6494001601647080685604) (lf 10403094675)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 9372062992111659581512) (lf 14832804037) (lf 14832804037)) (node (lf 1040507) (lf 8191237149027105013768) (lf 1040507) (lf 1040507))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708683) (lf 7453376411968333201450) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 126450682740776) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853205) (lf 101165808132128) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 909828289194442764) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 7010483406417541988374) (lf 2483101701)) (node (lf 94569074278532) (lf 105563317338136) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172895966150788) (lf 1035930175722176564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 134703328591940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 3473785) (lf 8191102050933888303130) (lf 139275)) (node (lf 103915728511147) (lf 16643981352) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 8486367067296275890234) (lf 1695947) (lf 1695947)) (node (lf 1007715) (lf 828750301493461000) (lf 1007715) (lf 1007715))) (node (node (lf 83572884127876) (lf 14228185172) (lf 909828290805055524) (lf 83572884127876)) (node (lf 11363716796102272647188) (lf 116561923440716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14966907031) (lf 9372063007504822370404) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902529118) (lf 6272559594774731063308) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228112407) (lf 112155286749195) (lf 8781541988576371720240) (lf 4228112407)) (node (lf 1144019871287591070) (lf 1008918473160097832) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862875) (lf 1103503965503078436) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 5903633724897170210836) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8191102048734865047574) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 918817891967893528) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259986953) (lf 1008918473160097844) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 828739306377019400) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302663) (lf 3506559) (lf 7305649331493499338784) (lf 1302663)) (node (lf 3288719399) (lf 12885426228) (lf 3288719399) (lf 3288719399)) (node (lf 1679561) (lf 9371972912422530613306) (lf 1679561) (lf 1679561)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 15436177510) (lf 792724800862027814) (lf 18143619768341)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239449) (lf 1103478675124649996) (lf 15101239449) (lf 15101239449)) (node (lf 17249067233) (lf 6051225687487578062860) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293663) (lf 1008908577555300363) (lf 999910180299456586) (lf 53330676293663)) (node (lf 106115557105825) (lf 864785690750517292) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321437) (lf 134701315325990) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 909828289865531414) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 7527109335172172431384) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 918836583665713206) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7231790284410349322248) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456909) (lf 900803497418096664) (lf 882806692772347936) (lf 11879456909)) (node (lf 12819226791) (lf 15033172022) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 8043699260418551283784) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7010555456314998652936) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349909) (lf 116553870016523) (lf 7453376409769309945894) (lf 101715631349909)) (node (lf 855787295844221082) (lf 1035922479140667432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 792716006044074006) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453030032) (lf 1026930675263766600) (lf 8191264204709729747014) (lf 1008911880453030032)) (node (lf 13624713411) (lf 8412553061706957799468) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 855780694478536752) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 6494019607249497178132) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p36620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2029cfc0f7273b0f1418b53138e7a1a52961c065262621dc3ef825b00220014961531380ca1e443dc9312a6074c0c12f539ba60e1f0a9ccc8770fd94e5e10982d4a72b04749a248479052211a9c9c827272321dc3e352f3a5e603329c7c057058a4e36109823ea7171e840665389a666079a9c3c32105a94e1603280ef014e02049c1d3310f314e0608c814c85170d7c14552ab80e24aaa9bfc09905154d8e3729362a6fb0e541e3537b91b620664668818a6f34c1c3e6537791461faa9bac05b027d4dce1469371814e4dbe3f688770f394db61508314a6d7027407f82cb25914da645d882e8ef721dc3bd536785e6098a389c71326cb1cac45c88cd11954c3606980df26191c5637284f30b261c523c1c78310c94aae17992aaa6c71bd43895361851a4b2e96587e8a6bf236c435c8cd10d54d7634486b4917722f445d535b8f4e033242fc8cd10bd4d66375832d067949763f2925d06214c8e104932325714d5e196833aa6ab195c910535386620e741b252f781fa4bda46bc8d911ae4a6a9a8c10302e202229a7c171266d4d3626280eaa697013c99b5349839e0f029a3c211047d4ac606980d925614cde0369336a68b01bc0e9815aa673062499c5219831248629a1c28d25af033496b87e6a68323143f2533f81f6022299ec3c3062d4cee45a87daa6730f4c08181f4a66f041c044533583ce4ad4999c7cd266322d43c652b580d209cc95a532f80ce053a97fc06725fd205e46c8816a65b042c2f881fca657039c1e053298fce4c3c1895251809e494295ac03d00fd1e5e4638796a44b4ad418947878d961cac91288aa8e871e1c3a1532782024b22992c09900d2082498b9323851a4c863ec931f918e1f9a981d3030fb54bee0349316a5e71e7c46287948eff0274979477d908e03343bf87a88ee31f5c3ef87710efa1e2442292faa63b1e8c0664777819a1e7c3d187710eee1e2442092fba5f6020a98dc8b510814c663ff8312a62f082412e531587f21142989c07f00060532988c0a706221e5c987c8c70ff14c360278088a617028c984c4bf01d54c1698280cca6034c040665307916a1ed2982c7b5260722d43d153018f4a49340a652ff819a1e8c97ec7770f6a054a3ffc77d0ffd4bee003844aa5f3015c11f52f7813a4ac297ac8c50f614bce02680b4a59f019c96752f182ba0222977c067007e03d40b192b380fe03349598788a5db0bfc975c07104c54ba645187c4a5cf119421d52bfa57e1f5a972c1b902994b8e3b887b1029d4b8646287d6a5bf01b404452dd918e1f0241ec8c510794b6e06687a30eee210422452d9819a1f0496bc8c70f414b563e288a310a14b4e3e481e8a5a3034c19352cf82324b3606687a325971ddc3da814ea593015c05a52c7823a056a962c18301111ede3db88a30fb94b0e0a6807f25831ec495fc8c50f114af646387aca5771df43ef42498fbe03343be87a68483090400f82488357027c0d552b98412096a95bc311256b03343fb92b3918a1e7a958c05501694abe06980d507814ab603882ff25570844131408f80da023a954c52302894a9e37a8741242e1c42952c021254700d411f523580a648d2950c7410f0f235c3c388c991921caa90cc10301110eee37a921887730eec07283b8902b1d7434f87528f0b1e1440a5283a506205a94fc21b043a1b8238ac51310ca1c543c1c78311814a7637b865d0e214a6e37a9286a4f349e440b52999172200e46688028f0322ec3c0882f078d4a5e18283c6a52b042c0fd529391021e0c41883c8a523491401b528f8dfa1d0a946c1e307914a2e415880d91b22032944c5d710be233443e52878e3e1d0a402c80507921e04417528591ae4a0e46c8800a5030cf4923c72b248e201293fc6e50e2949f62d08738915f22bc3654861917a218293dc7030ea51ef63c187bc90d32364434527991b222da93bc78110220d2a93ac8bd100949ce192831d01d520de17d829e89f313cc27c841d002e20dc462876ea4e3175c45d88bd10fd49be3ad871ca4db1bf41cc8348a4d700740198438a4d308541098382a4cf084c161829ea4cb0eb41bf52638a7e14ec097526180da0414044525f824204fa2f6c4050bd9497646287f6a4b70e241c14821918a208292cc76124af0e2c39c525581ae039c0fb525380e61c3422b525180da040c0be808aa49f210c926c8a30f6d492e06e80e3006d4926395888d248f22f44675245842a085c3705243831a15a2920c103038e05c40fa523f89a203aa91ec103038e05c40fb523b820601b40c48088a45b040c036818b245921ce0c0856883ff231443941f983fe034c0fc45f380da041404645ed8146131c24445e78be617b439c45df8bce177c39c45e1839607d40fb876d0bc21ce2915c0a307fe48aa91cc4c1246f01cc23283fd08ad48d6036810708e20232919c1cb0bd2130c2e8523180da13042358456a45f01b4083922d88e2022a915c49d097e1222914c72b078e232c466882ca44f15c43958869244b2364464522384320a7a910c6e50e26186c45c888b919a222a90fc2b70e561fd445488d0a43b169439c521b8c9209aa90cc7130e82485e45b921591b2235a909c12d0351484637286690e2d483e37286f90e29140627f8501006d483637287150d7a0cea905c72306620e441b1426b84320be4135428184aa0a02388c6e50e21) (ReplayFast.packedGroup 6 0x1a417081bb06be0a443f487e7116a231c3da87db0f96208c97180f925f20d0c95c830f27514be6026806d20fe486482152e3809a03ec03692f103764b2c83f940727ea410a965c1bb00d20d0c9c043a5874a42f21f7c06725950e9602680fb00da4bc482e811900ce06ec8aa835f01f60b8496587c487470fbc1d19171236243448cd8f1701ee082404b827305be0e92964c11903721e2446287b1029d4b0e08c81b9173303dc03492e325690e96990809d05420a8c993914487470fbc1d1915d22aa42f482e809906be06ec08c83a503311f1604c809d05220a3c10282a1259244921d2c35f01320b843e288a30fd60a441478201040a0a8497c912487470fbc03482eb074a507c1a1903520e63a748348097037609cc07b835f04120a443f487e70fda22d446388770f1a1f6c3d087f910461f1c12e80cd0c5a12c45cc856b2586426c1d1939d20850e8e07b81bb01fa072c1d183c303ea05740bf92b51f910e8e0e582eb07461cec9f952c381ee033425c909324724234020808308c242725ccc0f7012e067c0878003022601fc7e4815d0bcb015409f43a585d601a41d28eb1218e430c81a80f704e6026410481bf27464ae496190a70fb6058445a8fd10fd24bdc150828c874b0bac034809703760e941af820905221fa43f388b5118e1ed43ed882325724ea464183c30bca41cc9c0815d06a117960dd806927210e960dd82eb231e41a477c93a304e603dc87992c301fa46540ae81610bc22e641d285f103f117860e585e503ed0fbe99183ef0bc245748aa8ee9217a3e14170809925fb0d7c07b803b054a31f69b8828e8bc30d0ca10903487df4c8c63e932307de025c0dd85e122ba4554774905d1f0a0b841af806502320a9497e828e8bc306ec04b806905d617848c7907306be0824a13c119284b0a4497ed2fd0fd1178617580690376025c2f0835f04120a443f488b50f6a1f6c95c939184e63a7408c81528bc30bac0dd90691df24e8c13980f721e64b0c8ca815d074a50bc8d0942901ee06ec9d190f30be24e421d2c3c307ba0e942f091a0a7274c1c41243a582320bac03481bb074a0bac2da93cea7230bac9e785b50b5a32ba991d171236243448cd8f171f4e0b7c04b820904e603dc1529321a6520a321f7d42707de31f685e8eb1218e3dac861806905d609cc04a82a526450fbea139391012e06eca1281bb012e0bac1f7918f20e60d7c1048119033e1f7e9bb829087df0bac0dd83ef07861f7c13980f719224c849d192c321e605740b083dd0bc22e621d2c3a525fa20922f0cdf1021617825ccd0011732163428584fd02851f7e0dd80971df23a741af93a902324e4c0cf43ef85d606ec1f787df18fa09cc07b8c9126424e8c961943121e531f677c8e6706be0a9463e8bef28470e241c047df85d606ec1e29423264204643ef8ef921e603dc961943182ba50be2f281f8a85b1744a15c5030b151f7e17580690376025c1af87dea6430bac034809720d23d641af92b9054a4c84147542385d606ec04b827306163be474e835f0232508a1f7c3ef28531a643abc75d0ead509ea1390bd068640d2a13c09703765084a12d15d22aa41747c282e106be04641529423833e0a3c9bbd3770f89508604b82eb068641cc74e90691eb209cc07b835f04120a949948290a72343348e4941f2722459a413c877104d3246175806903764ea464892b8a7230bac03481bb012e465483f8c8306be04643efd2b9033e4e443ef4c918fb622d44124c83a35209cc78743ef87de16246488cad072a320c1c286dd0cf90fbe39b867d07021b6c2c68c8319220e5465643e787de1cc41f3541fa2ce0d0c83f485590522152930c05124c1507646287bea837025407982af008a029a3bdc0170ef61f7aa0cc11102be0532a0bc033087d505604f81d127f5504e03881c702b55046108940f86024baaa06c1c701d51e9606687a5114621d42db52d7a5ae0a42a05c053245d502603680510119501e026923aa80b1e94066540382ee4cfaa00c05124754ffe150877ea7fb043426080eaa7f704349fcc4c301d54bce97980aaa7ef2bcc1cc8b08a6a3056c00e9350a7eb0f140f353f38bca174296dc3f925b54fc604c92fea7df20f43c453eda5ba20fa9f5c2a106214aa602e92a8a7d3033442687a0a7cf0fe423e5303a60603329f2c2e525714f8e08693dea7c320fc426c8c710994f7e05082f101d54f7603280cd0f3e23143c48083000a09229edc32301d521063d888c525a51e8e066879f0f46231445a8789108202040038448a7b304349ebc07105e603aa9e7c1bb012e4f3a9eac10d01d54f4e1a192c2a7a313442f185d0a79f04649e6c34325fd4f2e148801103314f2601d80aa8b7307f42e985b8a78f05cc0fa47a7819a1e9c43b88a50d294f1699887e8a77303dc25993b8a78703dc25c863327714f0627380ea8f531ea406653bf8e7a16ea9dec73d074d053e0328163029d4e9606980d927494eee1c881e684c7039406f8262a77309fc22f877780ca1dda3bec77d089d4ede3cf80cc8493092412e48ad919a22b436553b584b61f7c43b87b902a54ece1ca8b94a7630e5458353af89560ff42918438a75b061c09f52b185424ac29d5c06504de00fc03f53a986be0e829d3d3310ff54b8e9718788a74b12ac05b53a382c603d413982df25854e86032804108c2)) (q (ReplayFast.packedGroup 6 0x6ec04b82e10a6e14cc8cf91a12786468a987c2a1047d1e7e25c80cd04921e7c3d088c5118e1e243b98083088a005a963c16905c202649638fd1217a3ac47b5803d041203dc1529372a58f02640b481c705c201bc0dd835f0bca082414887e9116a4b1c0ad815d02e64c3a963c2e1041248f22f2c0991f0a3fe41528113264505a60e3806f02d24b1a0b5c31502d6431c8ae918f012e06ec1af82eb04120a443f688770f8e46a43fa900702da1fd42f290068feb025c089819882d7022418a816b2186455477c8097037601a4139935121e60f1499a90010fea05b48ca53618c0e00da3fac11d00aa01bc0ad80d3078a0b849d287f50082467299ac0f702ca4cd29a8d35102e646529a8c1c71be24ade037815b003a4b8a3fac0f7013a14dc299919f234212e406692b70f3e0a8446280b90f12020c22e84ab23391f163c688b50ff60c5a3e0c80711521fd20b5c089062a05ac3e287c1264e3ac4853936d1fa205b4866532784120264170835f26c20a443f388c70ff24c9c0b691031e1e320c9cf532785c24c9a3e0c2e11dd242f487580f703760d7c1e287c11ff205b48b347c58f8a4d4475890a726da3f442f2c11d0bc94db613980f705c2059495a878d116a1fec9ce5351841201a404c82e100de06ec1af82910fce231c3d087f926c24d4408e815b03aa4db407b8273019a4dc41e29117097214dc888537185c20c5a9b6c1d503760b847638f2b01f2033425c85371e494d86170820902260e8a9a8c2e1013208241af82910fce231c3fc93279d063f7c07b908784e64e723e2c09905c201bc77490bd21d603dc0dd835f078a1f047fc811d02b6034c0ea9185210e231c3f387c4a10f01943d080cd097214dc8bf47c182ca1f040f3416b81320b84044831502d60824843815d02e605a498788b50fd20a441af90cca61f1e34787900f25e303dc95a5087838e01bc0ad801d210d4b8e07e809d016a07d40f5921d87160b42843c0fd013a02dc05a81f703ea1db42d2838b10471ce4147c6cf0cf905ae04483151dd242f40b5817322cd05ae0e380fd00de056c0b581c7104505ae00e8ddb02d609e4147416b803a03dc6ed80fd02d60814147d12503d703f404e80b7016a07dc0fa82cf0eda48720b5c01d06be0264170809d05221f9c46380b50ff24faa044c31500de0224863915d231e025c0dd835f05d6082414887ed10ee1f1c0f583a30226401c0b592e283d7025c087819881130c54170828f0112430c04b908721e603e41e281eb1f1a4c3c9789194a61f00e4028912d04da0abc98852f182ee4cda971d30d02b51dfe13a91a283d71dfc8ca408985c20264104908703d602247b590a7054a0a343f388c70ff2451486ec27521b9022610482e101123e7c920c0f3054a477a91dc2a51f3d02261708209247a01bc0bb923b04da056c069930d011201441d181131fdd48f608783a2a4770b8404c820906be0a443f388c70ff248ec1528f7301f24e7291dc2e101320d7c14887e7118e1fe48a28f7301e6477e04c835f05221fb443b879d0746000c053514585c245120f5c1eb0efe43320f5c209013201a417081bb06be0a443f387ed118e21dc3d087cb0f8e0e8c0ce810f02261dfc170806f201e440c0b580f9078a07ac0ad80cd03aa16b48ef514581f20f14188508780de071c0b8935098fb0a343f388c70ff20c44411c3c303e91f7e15282a31ef50e8e04c81bb06be1f7c0cc428f85c2455485e809903760d7c1d190eb01f231f47c282a510460a3a63ec77f22cd1f0604c87cf0f96228c46387eb0f824f2a3bfc04d00de500a1d2d30f0fcd0e8e04c806f038e05c40ad802b003a04747fc83a31f0a03cc152804318f90e8e0818ddb248248f43bf80b70eda0e2c90e431587460c548b891b121a2466c84382df012e08241d2910901f245147d382a5051a1fb443b879d014e00e4023804323d347a480991c9030648ba8a2d0d1023206e404b9219009a03ec03692f12289486607d93fea28b082416f806926c10e961d28fa724324514028923b2391486616f809704120a9414687e7118e1fe4079826d06250e96036804d2432472218ac315218e45748c79073012e06ec1af811900d20bac104834328490c5617083a5264e0c5486190691f1a06ec08c834301e64db4896805125c643cc1e293712703057499b537183764b2c9bc81e6a5c70144971536d80d2080c13693b4862b0b8404c8209062a40d47ac81bb06be03cc152829110471fb443b879d0f8e029c00181988fb70c443dac3c306a10c56104809905c21f6c3da8f6b214e03cc15283c5051a1f9c46387f906291ed61a181bf04120264170835f05221fa43f388b5118e1ed441192cb275205741e183c525f30d4488147db8686082404c806905c24db47b582a5051a1fa445a87db257209b497c805121614db61a181bf0412026403482e106be509a993c2e122aa42f482e8f85013206ec1af8119054a4c8e14787ed10ee1f1c0cc52c589721ec6235917e874b01b407d804d074a4b14861906925e2013407d82e125961ec446287f725c643cc07c83c526da1dfa971d23b23294b1697192c520694c8602680fb00da4bc2962c343037e082402680fb05c24c848539323116a4b148665323813203ec3f493ff05194b16034806d0f6a50649628fd0a643013497cc06d24324332971c2090132) (q (ReplayFast.packedGroup 6 0x3e1407982a505ba026497e9125262e3fe402180a70f321e549989341051a00249918ee900fe058482e85330a6e46148bf81bd0972220a991d40122cd4c5e9889166a62b042c0fb531381b60eda988c3d3260705fc1a852fd81e60a94979c2dd040a4bbe994828ca5cb1cac41983c8a5c74b8c77452b588061004370526fa4de3ba495a92e384fe461a95ad2b522cd4b1e1818749077d4ad69378ee901ee02240e48ddb256a3fe48f8c17f23e14ad695c8173256a417295cc3d301fa07240fa52b78ebe1c2c2e08750a56b00f408981b902c24ac603f92a78f124bd4997528f901a2002937d40722cd499e081817d009e4b7a92fc8ab1102175a92ec10b09dd490624a923d90b622aa916c7dd249a054a911d33b21a105b608e816d027d486e08080b4a427015c0f551f180aa4b8a8f4c0570169477e98381528747044c1d151c98232054a8d8c4bd26251e8616e87a0a3370254979424980d209223a1c069260513e638f874289ef13dc27c48d981364ee246ac2df27851dc6035877091a706cc97743a385ce0e8a145c09905152346170939c919f026c9f348cd897a4efa465c2eb279d231e25a9314918b02549c243bb8e3e0eea45ec1b3283122d603993fc829f06cc0a748b383664e8a458c095279122be172932491531c8c9a948a78e3e4a9a452c71f251d020e032808280ff019403f408580ca0212040c0650101021e03280868aeb1c842ba45718e4215c230ec6e70c39187e373861e8333025c0cc425b80d2096a055c09501550a3604c828c8337025c0cd419f812e067a226c06b0899112e035844a814f0254053447b813611ea224c06b089111460358450889f01ac227419d812e0672130c06904c10976034825c84bf01a412f415380ce054a0a8c06702a10536033814c88f3026c23c40a9812a02a2056c09501590cfe375833e867b1bac19e43418dd60d0228ac6e90a29146637485188a2f1ba428b45138dd2144a19dc6eb06750a4604c829088fb026c23e473f8e3e1cfa1b1c72306c515de39085768ae71c842b943698e460da21b3c72306cd0d9639183648e2f1b9438b45118dd214423a0c71f0e81188637386208c331b9c30c461b8dce186a451c1732825227e45e88ae912b22f444a4811917a2042446c8bd11192276466889c90af233442b47f1919a1fc23bac8b50ee91ebe45a87ae8e03231438045fb918a17ea441c8c5276d1dbe462876e9097231444f4835918a212a419c8351065207e41a881e901720d440547e3906a1f8a440c883110121be441886e90cb220c432485b9106216a44bc8a9112d21664548858909322a4424488f9152223a3bcc8d90ef1083e46c820e905320a4453489b9052226a43cc82910f120ee414883a90ef21dc452489990ee226243ac8a310e91f3e45187ce8ee7231c3b94839918e20e23eac8c70fa91cae46a872a9157234c395489d91961caa443c8d10e551f4e467872a8e0322cc38046cb91621b2a3bcc8ab0d951a1e44e86868bf7221c2fd420f8fa6083a00bc779002d1dd63ba80168ee71dcc00b476f8ede005a8c4c0f500ca4902896c35f03760b9c1d0510980ca06c407b816504e600f492050d180d24f92809c11900ce4b923fac1b10fe93e9e07d804d25bd38b603893669c571bac9ab4e0983924ce241bc0a1106d1fb6376926e8fcf016c92f47e58142499a244c0a3091102f604e80bc8173027405c46278dde189a3ebc0712435099e038826684cb01c4132426980e209a214fc0a1053d1efe050922288af01cc22b415b80de056a045c06d011502460368090816f027405b40b5813a02d205dc09d0175189637786248c571bbc31546298dde18a2293c6f10a4d0236036808c8e3b1bb438e47b1813e484a0d4c09f0351069e04f81a6835b027c0d647ad82da4e522f9c0510be50c56029922c84d701c4135416b86064d32066c06d096203ac181918909761ec2044c315011245c48d890d123360b7c04b820902d6442407c80cd1f4e0a9414687ed10ee1e7405380390076011c02191e91e2d03368d8816b221243440d8919b012e38bc7158e091e2e1e3480980cd02da47223d0d25d0519033608e80f900de056c0ea91f12562082416f8069051a1f9c46387a1019a12e429b91ec8f1b09cc07c81b10412025c16f80690226059401e92b50f121e2c3c688c5118e22d43b787bf0fae1f943d687cd002e1fd40cd931725720a3409d81e90bf213dc1b086ff054e165c3c34e099c1205dc8e44e09809a01bc99f416ba3360824868809723620b7c0b4901302d63e9c07982a500864dca0b5c16b02e647220b5c1c71c5a4ada044c315011205ac89690c71e0a38248ae918f1f2e025c0dd82eb06be082407782910fda21dc3e391a90fea477c80382a1055205b497e9138a34301bc0e3817302b544b617091a1225a42f47588f6b2186429c1398095054a082414683a5228944b6170809703764b1c034923d1df237c47c690f301ee09cc01d83c5266a4c4480082a1055e44b4920815d25fb016c08e806f02b6036429b852d0a7205149228523048e00dc300840aa4834e2403f523d80d206ec04b82e100de0d7c1049327247a0a440ad87e703aa231c3d087f9248203dc066827301ee4bf41528312a5fb3edc25c85371f61490617092411ccd4b1e04b82e122aa3ba497e8f84a3434b1c86191551df2) (ReplayFast.packedGroup 6 0x5fc6d38f7282ff042c0bf4da7854a461263ec20926820a443cfc35d076d05fe0f5816901ee002410482dd01121e7c63e815d02fe3e7c152803b1bb931f610481c918fa4dca3cfc1eb02d200246d3815d031a1e7a6d3c009041205a404481c918fa07ac9b94c7d81ee0b7404c82a518f91e7e10482dd1f3e403c15292f1278a0a320f5c16901ee002410482dd013207ac6d3879f1fbe4b8c1509328a08703dc10482dd016a0a84977479f80d2044c01e8161208614dc2999111222e06f43cf4da783d605a400480891b4e440c88d90e100ae03dc16e87ad208606e408c9213054204043d69043017204640dc84ab221a0104958521384120fba89fc35d1b5306649bb82908fcf015c99480b70fce052416783830b4e4c9439c4da783d605a488d8da91b4e0024104806905ba026497c8fde8f430d843d041eb82d2002404481eb26da05740e480f71c364d5c909913ea43349141234fefa57e43420f5c1c901ee07ac7f79367031a4dc497b82a126a20f0c07e8e1b24314dc60f5818d1fde015c07e820905ba403c9b892f08f4304e43d0813aa6e31e249a092c3a4a20a327f7d11b227e446c0bf81731fde4b0c828532383724a9a0f5c1c925724c8c02b8e1b03d54c8e95c913f223703dc16e82a3264536f60e4911a9b771bb41aa44dd841201a416e809909ba0a8c7f78dbb1b7a4be608992f1007a1e243c592e126821dbc95e825b25f60a442fc813902761bfc1b087a19c5613d43bc880089bb03dc10482dd26460a347f787e926624bc20b4c00904120264044816902ba4dc426e8f73054a03cc3d083c325f113760ae84dd01e64dce0be8f9e89bb0574104809926e6399c15284dca6e70574081937300a24b7a9b8c16926e24c847635223a4461fa29b8c16901124c84787936d81fa07240ae911b87a607d2875c3030ea11dee18180eb096213449ad81bd1e5513763d083c306a23c3a0b8c63307ea1dec97d4169811205a407981711ee6137473347db8c660fd422544dd81e638247cf417182d2031406080ed00120b74044809d02e23b1c03684dd21c21f6c97d87dd0fc24934414869122360c0c26280eb03a64e4482147dba23218cc9b644dd84120b74151828d0fd2440c9838fa7030605dc7ef87db208505c60768009011205c4875805709ba494615080b489bb0224004817121d60304076820905ba0a343f4930709ba3c3a90cc5e703f513766aa81c907a647c4741811309ba4d9c2f381fca1d735540e4820921d63a0c8f88f0ea1d70b7476c82a3051a1fa498380c102263c3c0be84dd82e64cbc74e417d87a60d420b8c089039203b4026817124a205f405b84dd03ed05c690c8171001141fe385875082e3082416e828d0fd24c1c0608fa702e20624807907f0fb7044c99741698012082416e809901121f6c0b48f731d8e0a9414687a127320f0c3ce90eb26e24be29cfc11d02b543ae7b9936f1fbd05a610482dd21d6399c152828d0fd24e64983879d247605a474e939d83724e4608c932ea477399c9b78e82a1d7499c9b99401247605c47cf82a504120b74875523ba802040c0e48209013207d41e1923b0f414e261819385899e03aa9b9c2090fbe4612875c28d0fd24c1c875536f8086029a3edc00901121f6c9b78ec71f4e4dc60c19102a6df082404c81c901fa4bdc15087a1078607d40be817f1e1d1f6e00482090fb63b1c90c9184a6db44442359408a6af082416e82a325dd1f6e00487db26ad4d9e02b80fd059e02d29abc0fd25c60a8415191e9a3d23b629a9d24d265d4d3e3a78303077d4b8e104918585ba4bba3edd2190fb545fe924861ea24b00c412347db8012082416e828d0fd24c1ca03804d201e044c9a787db20fd43ae807907f02261f6e0dc932e801302248bf90eb0fb60024971505da60e053a004c00922cd033605380050519002607c82dd019a3e1415292c5224a01449c082dd01f203347c282a5258a449402880091ff3060c99b4dd9823206c43ca879b283a1f3c0cc81e70bcb0d741e183b680130b7407c8f85054a4b140d880991ff217940898043014e1e643ca879b0f5e50749a087cf027604e40cd828d03d213cc2c98e2b0012200444188690b5a15c2066c09d01f603347d347dba2fe43ac07c8089230a3ba43ed8f85054a00ec053879922ce4cc46ec807f1ff2058c3d6905c8fb71f6c8b3535185ba026418887a10ff60014998807ea67f06c401e91888fb737647fc87ad20ba061c3ed5179a5ea053a3edc16300aa03e43ed82a1259201fc02091792673040425580b8a66b0ff421e532980aa486a3edc0f902c602643ed807f000a4c9e3da87a08fb70b7407c87910ffe1f6a992c3d506aa1d6c1dc5323840a00fc6eec28d278a01fa6ecc06501f206c46ee8dd905ba02640b28113007a01fc3c4878b0f1e1e44a0e8883257a1f3c3ff819b027607a427985930b5a15c443488c9054e0c4a8c2d17f21d602248c291672646244c08380cca6470b7487580f91f0a0a94962912525fb014499b52c5808a0814937c0a726de0a328c2d0eb013a03ec7d39167019b057407c81b105ba02640bb905d00ce04648c2912528120334966518585ba0a8c10283ef87de0a32066c0cd03ae4b148c2517f85ba02249378f85054a03cc8bf92fd25c54c5e3cc9307265d4bf69338ff90086029c3ca9341051a08149919124a2ff)))) (q (q (ReplayFast.packedGroup 6 0x5a4044800905be13d407c817121863dac10482a5051a1fa499883ef1fa21eb481a81831d6209cc01d816300fd060e16f90c31ed608241f78fd1054a026407c818321ba4c9a1f7c0f9008635520b8c17107de3e343e8816502c640043d690688fa300ec6f78df304e606c407c838f231201fc3c4878b0f1e50743cb92bd0f9e029c05481e905621664395881f0fa240043d69069023222cc90581988fa3044c3fa81390eff0cb41b143ef85be08241f7803b20450fbe6b38d6b0f1a3d2c0c38d6b1ace1e347a587ad01f209cc7ac811907de01047d68d6b1ace1e347a5816322363dec02d8d691f724b24043845908be3ec429184c107fa494c0a2843d0a56048431186e087df058c8bc807e82e305c477c83ef02ba1dfc8349345003a4cda3bfc15d02be4d2c80043ef82e21dfc1f7446d9c564a0c1b143ef82e23be40c78a3482e30fbc0b8803908da4e04821446d82e200e40ae820901f20b7c0af846d1cce3a0c1528047051a3c749cc85230f3a05140568033091611bc21c446d80724e020b8c15d041206c404b80f905be01a48118e6702e23d649a2801d021e14cc29b8fb71f6212e498e877507ea48bc7d6417185be0824811817104ea3ee20b8c2df0412408c0af8f4b009e04640ae809700d2023c7dc847308da3eb40b88fb087df082416f87d104ea31f41f790431f72010c02390250f5a060ca05908c87df0b7c104827518fa000c0d88fb9054a0fba63ed0231f711f4610487d1204e31f4821ce671d3a010c3d68e8298fb31f40c18a3498fb410c0218c7ca04f1f4410482df2046399c63ecf5902ee28d23e8c20901f20b7c0349027007231f408387d1214d42c67d886331f71429e1048da71e96012c91a8fac98fb04640d8809701f2399c152828d1b520d7463e504381f2369c7a55027841203e416f90231cce041c9ab8f7b08ea5022811c0f91aab0a9493744f5801205a404484f521863dac8538209054a03cc7048eb104e6461227ac00902d202240c48f8d21e613d40ae817c89eb382477c827307a603cc27a906902e60d4227ac03b00fe1e2497a939c801342f4004915482d30224870816922ba431c8c78f051aaa43e40bf84f49fbf1eac3e4813903ce22be19d8803105a0f1a27ac1011f9203d40d8809705ca0824034809d071e22bc03f87890f165074970934111064af486892fb052212c419886ff1fbe41cc1a5806f03a61eb440780eb200e21ac1818113027647143b7819b09ea12f42c985709fbf046495848af82020b941048069007201048da84ab01720a8414688af0fd24c7c3169331271648e4043844723753f260b28163200e1eb48394df1a65e493400b4d5587a6072407e818d03e92e6626084ee82ff09dc8e14169a1c202240b491551be2430c77c817f20021eb483481b902322e64879816323461eb483480f704e64a9c02a80872742116422f919d275e467a5ccc1c923e105fe07b90c3012e0b7c034838f022600f40bf90f30362059497887890f161e3ca0e8883257a1f3c3fa819b027204ec0f4832d06c613cc2c985ad103a21bc2b8417fa186044c0bf9069037205845cc44dd8f124bc20bfc3d301fa07249e34169a1c23f7c0bf8168859f0b3c39c416982023f7c870816909ba3ac48588fd10ef701546aa44dd820205a47ef80890ef6137402a904289bb06c407c810104120b7404c809d09ba05940b18fc900de074c29985372046406c25c82490c6a05ac81344dd89ba015c821c101208505a60b49116a3d30f5439c5179a2f21e2289fc0350875446644187a90f12211c88c416982d2063485350b184120b740b292f122361e24858934100ae4b0a88cc083000e112288bc08902d236f4853510da6f24cba875c7e1108e1132870c18f1f4d3f7e00490bc9e5f220c96947e783121f9c0044d55a4a203e497147e78412013492887df81f246123bdc101011200240c4877b03621f7c3f3815d0f5a3a7408c805524a2082416e83ee8fcf022400481890ef61f7c07c8d5526ae1f9c76c47df80aa1f460c192de8ef706c410482dd0ef605743ef80fb1d06044c89f87d08fbf1dec0ae80f90362082403482dd01321f7c74181131b524d5c1ae8ed900ae31f49614c83a65e4e6c0cd4c7d83621fa43f5931f260e4ba43e7938b033607a40f385ad07863cac1dc874f1e5e12ec9978f250a7e3a723efc15d013a082416e804d02ee4b0c07c81b100d20b7404c87e90fd64c7c983933b25d21f3c9c592fb09621f7c08981e9033616b463e81d7265e426a63ec06d01d60c0c997909f0c6242723efd3911f911dee080877a8fa3034c06a80f903620edc1e181e701a6035416e87d10f921ffc99e8c7c8ef7082416e87df0ef6320a7b9d0eb076d1dee04e80f9036201a416e8099263e4e649c58fa71d06057c74e806f03a614cc3bd8f2b097a3cba3efc20905ba1f7c641c28d05460a847d391e88fbf03e40d8806905ba02643f5931f25d21f3c9c58fa71d06044c3fa81e90336079c1ae85ad07860ee4795874f0cf50626004808902d209d40c4911904ea09cc10487df24ce4c4464147df85ba1f7c7cf900f054a03cc021926e8fbf0b743ef828d27321e747b980f31f713dce704923a8fbf0a943ef94011ccd062613a91190312377613a91e083134ae40c4817e83d7009c11f417f84e609d47964169801208240b480f703d6) (ReplayFast.packedGroup 6 0x118413e861517695156179945097672f245de84171765087e10f82210dc1514e04c82dd26b551461088264a89f12cc1fc845127c211f2a26c06904061dbaa25c10907c20c9aa24c4b707f218d422854478c6a113aa22c09b096a220aa21c27f22d5510617581c3263950fe07980f91cad50f60e78379034d50ee37d8740a8730424a1bc1c901d550d691585870a3e17ac2b45433821250c60e580eaa85f0bc415e942784260a7a906c3c9105a20bc40188bb2419235e46b88b6941f017c1b049f7a84e27dc20c8a0ea84f106c20a89fea38b4d949075139a27211221a6d1c5089d0d1e1a386bd069950962b78478a843016c0a2541f8c920992a0cc1b902320662a09c2f5064d503644088aaa80f028417d80eaa807044408c8f36a8031dcc3c553ff8f161e5c05352cd80ce4b329fec75f0ea14fce081818b01154fae18f838b27cf02c416a43a585ba0c441d2937ea7cb0b7410282a305194f6e25d862f0895110626384409f973f2c2978fc6a60b06cc9828150a79f073c1bc93cb85f60eda9e4c379106d21fe2cb85d710fa21fc42f88bb0a32144c22d86bb0e214f1e2a3854f087102e607f80b8a78b49d441753c3873a483c90b9286a77f485439f53b98bee186a9dbc88111bd4ed63b38738a75f168c39c53a98ec61c720a4c11f034d050e0a4801d02854e962068510a7470bec1df539185fa1f92220c40508ad10de21b802108814e063b18738a6f30ffc21c53738656202c19d537190ca22aa9b6c5af0b221762362c85f1116186436285108937166c20d849aa6cf13f42934367872a0d9a9b0c4310a4d4d5e42b887ca6a30cac1cc834a88031b6c313862500be100421c534b886218a29a4c48321b94cf640d927526b14cde14c925aa65316ac2c353278bfe19da992c38f06fd4c662d084830b094c4643e85d68aeb16bc2ba530390ca230493f52f990c2144a97bc6f524fd4bce45c927ea5df1dac39c52e3881a186296bc6030c0200da969c4fd0b094b2e2818586a5930c6c9ed52c587121ce2928c59324a14b0e35280eaa57f4da41e452b9853219e295ac29906f94ac634c8752a54f0cb41b4526fa6ca49fa933c8bb24fd498626184ed01d549462798576a47f0bec1bc9348a47701a4422931b25764c74006825ca45f026c25b8882a447027407e80eaa1a7007411f50898b42162a81bc059016d40ce81981b9211140ce81b90330382434a81bc1bf0376070c81b47e782161f9a844c1bd03764222909c797107d47c61fc845f23a3112c8e2d3ef0105470e0e5810b27f1470603388c7249e054a8d1d2f50f29467683a845f20e1466e3778244a32b010407b827f08c2020a8c7c6050ced4616079848f008e466a8aec04108ba112c89cd3ef0101446e02680b6a22f00940d450f9839a04940d343ef814e0fbc0f450f3878a06d48c450e1837e0d0c0a650dd8a0616742de8584a19b07140d350c7834e06ac0968584819b1e5c98f80cca1874c643dc50a785464bca821c71b0e713e7e172820906be0d0c7cf5007a00e4bdc02a82cd03f2052437885e6a06b00fc0415027807602a2811c60926c1403e31f86450dc1401e0848055016e05242d386f107bd400608481f49ff311d40484fdf81320b9c1af92d69fa3117c31980851f934afc12e4fb986864b2c3db825a87cb06340fe400980121ac433d43df87ca0f7c39c4fb78982115a7d6c47501193e7e91182909f2f071c0fa4f8d84064eac95f825a9ef71dac1f54f6b81a60eda70cc3db0e713826385875f0b821d52703d383015105b602d816c9be707540ad4def8d521d426eec177268a007496f4da98bfe18926b5c3d1076d35a634c867a9acf05dc9304d5580de503263ec6b30e711fae07484ee8fcf17a40fd47d18ec21d4a3d6c1d7076d1e362d3873887570eac075408985ea02220b8c1d702e11dee0f487cf002d17e61fa84488113075c9fd4009811200248d445b980be10e20b5c1d300de05aa27ac1e901520fbe3cb87ca80130224004919486c34ad421e41898b361caa0bfc2df0c621a420b8c303247d05a62ff867c815b1ebc3cc400981124334056815d0012082416f8169054a02240c4902307de011c787940b23a102b604490cd0012082416f8169054a0a349cc879d0fd61f3c079809900d202240c481b1204607a49ad83ef015a011c2e984b109164744787810708e213ba0b4c089219a02247cf8189001202240b48f0f02e204040bf41838a6e475a0bfc2730ef505c670c8e1d0f1a403a0b4c0fb001202246ee87e6811302240b4817122ba431c8c78f9709ea43e40d880f106c23c147e4803b0306401c3d69073023205fc95841839f92060a1b0cf9722ba0b9487c80f10b7244e40288ff91f2e457417290c721f203c42dc913900a2401c021938122ba0b940d88209022636a41b0835d227201441c78fdf25ea17e4997907303a605dc96f808f1476035412a83c1149a1c2c22987a18d4e19522fcca3502ee4cbc83945b985524b1227ad18f218e3e5c1e98e091e0a13d4981900689eb03bc1e981c90412025c17280690226060c0ae816120e614cc29b91c1237606f425c8da9280a0d7443a83b9076e1cec06a85b88307382c703817f03050fbe01d80ef24dd060e089803b01de082404b82e500d201fc3c4878b25c24d043b792bd21a24bec14682910dfe17e415487a082e3)) (q (ReplayFast.packedGroup 6 0x23bc0f1894c8bb709d476843cb81be03440fe870300e601c403685db079627a447e807d1d8a3ae476586330cce27bca5389ec8bb7439448243cb8bb6221441983caa1cb01cc038806d13fa01f47628eb91d9618cc3338a21294e287a1e5c75b00e201b48728ecb21da526c13983caa1cb1d6c038806d21ca3ae413a83cb1d7943963ad827f21ca0f2e1e586b1071e49eaa4dc07100da526c76550e584ee09fc87254b7a8fa23baa5acfe91fe209fc7394fd580e201b47f18fd504ee39c2a59d0091cf209dc7f954b190ce4d62a57c07300de01b483e8f0d02c64402a56c16311dd44c6139826f226152ae12494a9802a1142a53c07300e217f432947ed8ece1ac493d870307a21fb2a52c57d091151c639a9470a94719cc33a864ca9430b7c12447718ee20972111c6db0dbe088aa4fc2ed04b9492e9258456a93b133c22b549ba1f609cc87654998eba37baa4bc4a5292b0ffc24454938226066aa48c2e301e64c72a47d29f25d5214e23d869110ee214aa46c56f033d4ef60e182ef277947260dc91c8a91716042f6548985ca0982a43c1bf02a5320e0dc811902be320aa42c0fb01191fbe14687ef10521a42a41c1e329034afc38b547f95d6292c09a8b50a8fb246c09a893ea8f722e44458618a8f30e1c39c54778d3e1c243a854758dee1c42a39c6850929495e3b69256a8db013c04754178d8e0cfa9c8c6bb0d7a42b29c3c5030b0a11042a253798392501a8e2c4190d8944ce2ff8169272219da895c483095d44a62fe862490b719642fb86810c32125442d8890a23b189c312805f26f142ce2c885af0ae142be211842f006d42a600e941685771a0c116830b0575413602c80bc9f7f1bac7df502f9dc2458c22e91649faf17f422986529f93272c1554fc38e0a3e263b3871c92a349d419d494b9f92020a155c2ab125124ee8cb8fa3054a46aa40ac70910290aae155893b12c9250e116862092771d9c0b389178e0e1c723dec0db056700b497542ab924a245c15589430f7a25444a58f890df21b9439180a30142138c49d8595113a22e438882b3131b199432b898c9287245c155895112863f0c271893a9f873e2437287230b361cac40580a3014205a47e146cb8d963ef643285108557245c4928fbd05553f0e4ac891f046238aa7dec7bd129616443728723238a3e2605180a10d060ace0b489588557059c49286f90dca1c8c04e80a11286165c48f927f1172200c44e8e2b05660aac7c4498d8146028433e860513193d9e34b86b482cf059c7b34fa98de24bba7c8c33d1eef202c461927e9ecf272c48b4f5f813a006c050802d048a0b5a7a9c61b144f223c40349cb87164e1a4c4c32b0679059e0b3892892ef12dc3d34167854e059c489802d0542006c11f897701b600b497580a1223a26248948275225d262605080db005a4bac1e88fbc92ef08ac48f48238dca0e741dd4167854e059c4b2802d0542028c04e801b0142208c1e881690cf6090c34b897706be272c51389890cae2632513c65f0cca289a4e5cfa90552451a4bbc2a1005a006c12180db25d6027404f8f5312ee272c332822d21653d4e7a982a9205e42ba7a9cf531ec20d0c7b3482390461cdc39780db01b23d7c1f6946b07813d7e150809d003600b41e98f5f06be3e4411f8f769ebf0a8400d802d1ebd3e4615482a31f213efe9238e2a90470a9c7df88229f7b3ef449248238ed6208a7b2c8b9100638aa7afcf65047e3d7a7b2c09d013e0aa41518f649f7f0f341ed82a1003600b411f80db25d6027405089251226247c1158f5f1f7a0d7c7bbcf77054a44ca411c0a30142208a7ded12b209a0d0c88e48f389e6144a0b3c54b02cd1ef6051809f0b3e42a20b3c34f0ac6059c492456391e6247c09a894282cf028c4a181670b26165c4a590dd12a1059e015834f003604fc06d802d25d6033c96f82a701b2028404f892911e6247c4898331067a2004404880d10ca059c2b187bd1cea39b41a18e7d0a260f04279946d12951ef619881631f7a0d2c35d85128ac73f547388fbf068609cc7ed83d11fad059e198891f067a20243de8913069e23cc015801b027e033c96f80d903b60f4c0fb816700fa158c49a416782ce39f41a18e749f7b3f0c1af8fbca15b144c855c33d10cf202c4334f5f813a028404f8f5f21560a9485650a989fa162a817d0a9068640baa37c03b00fd0a9e153802b01b251bc0ad5471a3360b5aa37c55912c925a6443888f0c310a9e4948969054d47c625991f0a8d3006c016824492d324941ce946b12d10a9ea348929054e249437c86e50b1e1c8c05180a128de245c0b4867b28d6256434489690d064a82a37c737270f02740509386a8db028c04f85030b8a1632a35c0a3014235a2153c92528d2163c39b86e512521c8c0a5809d01420cc437c892f0696203c4088819113a20bc90583c7060a0a9c16a8916a8d3249449480d90056056ca36946b0a9a51a2a36c5330a7224a40a5876b28da2494a32838f073a1d544b4546d86620cb44d1546ba8c2252aa32c6f928c951a60a586f906621b9439180a30142250c49784f307220d2c40788ad0bea19f293bd27711b9519e37c833128c951664059458a8cb0d2c93f94638f0a230aa30c0a3013e50aaa2fc38b06420fc297cd2f90fa54dc69b88510a8bb1b9438888b928b7222c44e86bf0c3551664618710a8af) (q (ReplayFast.packedGroup 6 0x836223820d00e6407480f85e30796288c43fc65d10fd0836223845901c60344038806f041a117422f901920223ff47e690290bc623ac277848b093a12ac8128f4f09664b3c01d80ef144218d481586b1201209cc16f94da930f241403e8986841b08342a883ca841b01b40388e751d0a111c106855314463a1c319887f8cc62884a5e8a1e841b178ca6e420b841a082c3bc444780da174c22383cb27a63a14a6e806d00e239d474280731d02174c1e58459005200642a685311d0e116c3198e7f087a529c43f54e190864c6c926931d00164cbaa6ec45901c60344277848b00da15a42d3936109f6149c24e8e8300da01c473a80731d023a1c9678633144a28b29e9c5d3088e01cc03693d329af47d478654af8d1201cc038862f0ca228b4334898a9e673ccc22d8f22a7a74574223806d030e3c4c22c806d088e01c477083cb0052006422d86331e16148c21e94bd10ff28b443f8a1891eb23d4908890aa60b17f43134a258cba198c51249fd93fa3bb28fac18722b947ae1c592ee9c8f48bc3c44e3d8bee18624c7c2eb27a5111e4c794af088e0eee8f5807100e619443448459079601bc9f081871c8e1174a6e917d1c7a1ac43d08ec923720eec8874e47879601c403986510d1201bc7239181212e1ac43d08ec9237a444c1ddc0f704e60b7c0b181b327a6242c1dd890ca3d701cc22c83cb00de118422f94e127c2061c8fa908b0a62058ca5394d6888f263ca578459088e47ac230930529c30f2c03993e1030e3b24885530588c211641e5807300de4f840c3908b02c6242c32e8908a40b1daca3c51eb80e601bc84b8071230248141e58063030e3b2488980f502c6242448588e328ea1bdc45b88c1242a22042eb859112061714486929b0e7e1a2c9824447931e52bc22c83cb00e201bc031845d08be5374a70917d1c7a47ec0c38ec9221e03d40b1895b1216238c31a8447260a47f48f583bb0e9e2432a70c98f295e11641e593e0a9bb4f84847498fa95e116407180d100e2263c22e845f1ffa40a480c84ef093a12ac24590251e9e026c25983f9007603bc96794dd2056537e176863510a553760378fcd00e23ff4358900904e60b7c4c594db93da53547f149ed80c627b40d992b2a9b3200c1a052cf87f212cc07180df0c5a1e842e8856b259e11424c7c459079601cc038806f005200647fb8fc7203e118413b9017131e262ca5e843d0a9a3b247ee816329af242c3318906931f19744c7465580e6407c0388ff70d1218c44c586518caa1b5432843e581be03441f254d5831a3b22a69c03b256552be03994af29a34034a66c45f202152bea5781811d9152be22c83cb00de53340ae94af08ba15a483dc52320f6058c87f54cda99a23baa67d4cf08c211748ed54cfa39e117c8e954cd8a9a5322a65c07300e2459413b91daa993009400c8146a98f464c15291a6a98b025401d80a90f321e549989307110601fc129814ca9871bbc39c54c180e601bc82081611fb952fea3d8716a6c313ec2d39360a97b1c34a5354bb8dea1cfaa5cc7290b1e165c2c88901120613ec2938431120e18642fa85f712121a5ca4dc4830ced0b361668326a60b0d0c1759304a7c3061c29185688f431c243d053bf8c6a256a967d3e108f148b61ca929aa3a34b740cd515d804a006409f511783724b3a434c0df222d2176279851110ba21a440b85730fea079c1c98362a247038406f83cd077d439645c905f90060cea81dc22f1c5540561a193009ff708c4341862083fb037c068815d03fa23fa056c0a9015a04ea7f0c015000a47427eac763122d250e341894291ff01bc03688fe9cfb164427c4e778f1220f422448af865622ba736c3f522b93246039807100da3b9c4f7d12304f2456a4e6ca27067525ee9d38312879701bc03690e502ba152c76483cb1dd623fe38d88ff1cf601bc036892b82be3a5247fc06f0e3601b475f471b8e36058c0b28fc48e373f640b0903c879743940ae83cb0aaa273438d8ec90a9614c4039807100de23fc495816502c2410482393bf207524ae1e590e50aaa2734298854b0e3605747648eeb11fe01bc4bd892b126125ee0398fdd1fc63f544bd48ff82ba3bac764807300e201b4014801928fa39c47438e751d0218cc64888ff08b639fc21e94a713de078c5104c9180de01b473680711cea038406f8025004e0f0c1ed838b070e0f3473c829f034e39f413a8e771cde0d0c6484f27a45a0982775c0250032051238dc0e301be174429886ed27521c6c07180d124fa13ba4e6c54b13993b2606f80d103ed273638393a90aaa4394383807300de151436d80710ca627347648eea92f7117c4bd4ec982ba009400c81451d92526c0b081631fc13b26037806d1d3e417c76449cd9dd6057406f80d100e601b4012801903fa0f4c0a290151e4e3cc47fd89cca02b01cca4d8161202a40a480e8343139b18cc4e6549b80e601bc8509095277f117c13b897aa0bf057c7424ffb80de01b474f83431e313bae0ae807100de01b401280191dd6417c0b081451ff543962ac88ee90f74efc43d4fcb8e0e3e227e0c399114a0f1c783c83311c127f61368f0693db01cc038806f02c605947e08fc70c663f3247fc9fd11fe078c4f4492b82c605947e6845f1f951fb608892cc8f4301cc03887a0879715642aa83cb0eb61fb4442c6990d690f2e48783cb1256) (ReplayFast.packedGroup 6 0x59401e8fb3237a45749c192f090ff1164039806f0dde28346c28e371aca0444056841912a9137607180d108b213bc03984ab094212b426e8e3708c2392226ec16501ea00f403980630e7231f4356887f05da1374230827723e6391c03f44dd85da059407a807300c648048de922f09b9324607180d108b213bc7328073041a01c46488f83095645dc2309180992301bc039807120b6044407180d109de122c01e8ec4859b0b3422c80e301a23bdc277848b1cca083401e807300e201bc648905b1f060444762d15d20ba1e62648c2cd08b2038c0688ef709de122c732820d192201cca65827304de09dc76291bd05924532762c7370e6a01cc0f58e9b226d32460b280f5007a01cc037807f0f121e2c97a879722ba3d5c487c111029d0b36732820d02ca03d401e8ec50f1e1f3c16681e690ff47dc2309208859b0f0c166890f0e6e1cd4398887f19210b3607080d10599324683d807319223c9613791369d8b1cdc39a873101c2034403f94cb10fe3b141f182cc9d8b41ec0398ec49e3717ac80c4ef79cca08340b2855311dd3b1664893ab226d07ae00c81ea9d37038406883e3064d3996039806d041a034403780191e1a3a6c08890251d8a057c0d9932f260e1f3477b8f1b01e240147324f1b8ba601b4039806f1d3606cc0af81e89def01b4039806f1d36083478690251d8a06cc088815f265e1ee43ff87b308b201b40398ec501c603442778ef70086012c73284ab1e353bde245879700da01cc0378e9b022201c4773806322ba39942558f1b09424eb47928ef707ee47d29d6c0d1003202d4150807100e601b477393ad05823b5c781826d05be03e418953ad81a2006416280b4a3eb02641048772a39f010c8aec0f1015140ae39d83bea04b06347bbc0df01a23bae2f881f69d07037c0128e8186da069a70cc0290032168c7bb487f8032009c167823e8777010c07880ac84b31b6c293420d80e601b410682591c320eec43f8e8100e201bc03684b9204a39fc7728e991e42061c74181c11d8640ac78086b11dd63ccc2a594aea05718cc13a82df01f248ec228800f002a5282812c06d004a006422d93ad1d0d407e2d384fb0a4d21fe70c825900e601b47858f0c8777386403683bb10fe39ea1ddce1900e601b41dd8e81a3ea3a0280cc5ef0e71405e03980710e1a194a1ddc2591c320eea4fbc45913ed403674c900988b63a821ddc3bb00da116c43f8e7ea00b138c05b43bb80da0eec7434e83830e3b2270cce8308c2386412c8073299e01cc8fa901e9fef0d0c4594fdd8e1a15127e3c2af01553a0e03982591c32473c8fa90169c33096403994cf04b2117422f8e19030e406270cc25908ba117c8ae901893db16dc43c87ba84b309644c3c4590052006407180d1088f4f1c2774259930e009400c844704b11e0e037806d036e0704745425989c6083412c878308be27b21f1c3e31c3127b63c1848b097201c403780631ffa3f3424e84ab038240947a7809b07f200ec0778e6f08a2512481586b1201209cc16f94db13da05747648fe29cdf20fc4b9c84d08f51e0e036848b0972037c0388063004a39d424e8e8307f23a1c31988c7107e213423c856b0ade06a473746558f061c5a28ac07300de1b6c36a854484b3261c22c82590a2a01cc03685f100de00a400c8e811f8e3f740b184e30872157c477425988b201cc4c3820d0b56038c068806f09de12a424e85151f8e406c0e084b504b2146c2c2854d00e601bc7e3806d1d0216ac7648fdd0a8a058c3858903120a16bc486425980da01cc07180d109de145474084ab1e9203bc01d809500de3f1c0148019087a195438c94a704b23b24a568fdc84b301b40398e8100e23fdc80f827700de3f1c0c68fdd131625cc12c89ec8cab01b40398e81012a01bc7e380711fee018c2b4815d29b64014358901f204209dc32a498780e653244c3900ca99b202c1a0498788b25324106898700da00a400c8439093a3c3c2458f1307f201b40388ee10972037c03180250c66231c41f884d08f215ac2b781a91d59261e10684b908b200a400c94c9087212ac24e807100de018c22f94cd23c2420c8b58fa30136070407794d12356536c0ae8986a9a301c48b5806f210600a400c8439093a478403186b123ca3bac176944902ba5382a64c06d00e6148ca688e7aa01b532480654dd8e224a6419e54db81ee09cc16f94d791064b343c4800300fd4f861048248a7a7289c31052fb85ca4bea490c34312413e361378f8ca0f70c141398c90a0530a0c905501d91ae4d8a7bbc5a50871288e1c481a69443034400c80b6942b4cec12e4a1384da5282506c02900321bc4377843c93ef27dc5068417142923ce2c988f28777061c509420d877621fc1064a138a8e3baa4d7cf7726b1261e2918eea8a2b148c28a487f8a8e532228ac1871dd5111e291818702810eee106844708b201bc1e58a23203a0eec510865d0dee1c4445c880310be21fc22e89870a2a15a44828ec920f514562a68a130a2a1b2419e89ae90ff111c1dd8a210796288c32e820d00da47d478943bba03a111c10683bb079601b443f91f51e173c4c22d8f0a90ff288c22c806d27c221fc78943bb88b201cc01480190776533c29194bd0879261e0c38986a03b0834a64901d088e15344c3501d841a01cc03694d69d0b1af419e4a1f88b223ae07180d109dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1b425784ef0abe17bc7728f0105be3b0c223c1b3088d17be39b84af0889143e11f8628888b24fc20a893684170b341fc84b3049a031c473890f031a0574106845901c6034422285ef09de122c2578d490b42169c025845b10d224fc4a3850f08321c844aa87ed0ab206cc49f86e9018e0574106811100e201b40318961297a1c5c997895b116e1ecc37b87970ee645741058e588fdb01b40388eb91d7a3a94a1f82df03721fb22f7c5eb0bde157c4fb87389a9301c403680631dca3b0c0a68e6293ef01b43778d51095e27da222c4b3022201c403684450bc63c6c6ab8d471a92352c799c1c111c9111622c80e301a213bc25684449e1f01b4765444581c2037c03684450e720f543ae83be91cf3c3c04d806d11ce1284474cf1d08b63cb2473ce5b08b2038c068806d09de239c2af8f1b11d210546a84f0f812a01b4731845b1cd5396e04b80950132037c03680251e1e395472d8373034d3c3e04b809b01a201b400c84dd016e12847584f0b8f664cba741c1e903660444886490f818e243c1664e478d2a0f44815490f80e601c403686b10ca23ccc4ad862f0c6a3bb2222cd5908b63542063c24d031a0b3422e845f088a031c762910e818f1114166845f049a063403890ed088a0b3422f845d041a00f4126818d0222243c887845f031a057422c8a0d1d5a12a47ba80c721c631f41648e9a921f1114126818d059a08344878e4701de03dc7b64e4788b23ab4245818d02ba391c7414ead81c60344014801909de157c21c4e8388be43ea723c45f1eea4bc47c1878a921f1114166845f08ba09340c6910e888b0b3422f845d041a0574088845901c6034403180f5036611142f584ef091612a4256849f1d0621fc7858f93236a12cca624445859a117c22e820d02ba093422c80e301a2391c43f8ead09de122c2228ec50942243c35891f923fa12cc1fc94de90a70bb4429490f9d8a46e2222c45901c60344277848b00c621fc22f845d007a04444878f0b1f26111406391349e1706cc07a81110d623ebc8fe84bb2989243e22c80e301a213bc245887f01ea117c01e8a0d121e1ecc92687970f1e45749d58f9918fa3a6c1648f7c9d5b03d40ae80290032174c2f1855f1082138c21c4841836604444208dd923f5391e166845f08ba083422c8553007a038c068807109de122c7238e83093a3e1c8c38e95a2ba12cc1fc8795106a11ea741c07122f9391e07180d109de01c4255917c888b03d401e8019004e243c3d98797261e029a063c20304de025407793ab0f124bd4970944d265e1114063825c930f217c28848e585be111e07c92cc849b0934106815d02623ddc47f4257891610e2126c2cd00da095c1268f0a84af0834036806f049a3a5408880711dc235341668987091612742548f0f09660fe422389730f66438412b8f09038206e47888ead1d0631f478992cf1dfa18cc13a898a84af0934036820d00de3d5474a414d8086025408881b322ba03c43cc8795260e1dd444182570299111e4c3848b041a01b41268ec51cbe010c0378e95022217c475f825383664c5c8ae424d859a116407180d100e6117c12680ef01ea533c7d19107095617c4277424d80e6533c22c82cd08be038c0688029003209348f0849d088d0936166845f11ca0834038916b25e246ac9d5914100de420c088803d00fe018c04d84b307f209343d990e1239a3eac88388bd0366391c129931c9f57037c06885f11f550936037908300e245ac07080d100c61dcc8fa824f049a465c98082bd036606fc193910707ae4732472c2cd08be116407180d100e61e2441a94cf11ca17c4277848b093a478425983f908f540160d98f5582224cba472c06d041a04c4037819108b21e2c3cb82cd08be117401e80e301a240142778905091612ac7aa88e50b560f2c47a88b91182222c44094b90bad3d5681e915d1ea940163c787cf00de174c2f188e5207a4204732c1b703d12396106878925ea044447291051bb3070499748e591ca0832166c0731cca3764a678e65041a01bc0398dd920fa05840389165059a00f422c80e301a2476c13b85f109de122c2558f9d01de381c03f4fab87ae07ea7c1c03d1def1e5c0544ec581a2006425580b69bb340941664d85855e029a648c1c10299288e16481ea944306fc4c7440f88c238da166ce65041a0b342078a2100e6288c889440f80e601bc820811100e243a409894c1007a1164031802900323dc404a80ef19221e6405380a90542122c0f590df2756080c3c58773257a103c09d910b0a1a10e2648c0731ee203bc03890e90262530401e933100fe09dc8894a2388c212ac885487f822221fa472c11122f121fe8bc92f089bb037c06880250032288c05a42cd859a06cc0378073036e4254732820d0bc601bc039807120b6059407a803d08b2038c06884ef0916425c2308277211601fc255878b1eae1e5c8ae42cd9cca08340b280f5007a116407180df01a201cc0128ef709de122c1668c9109ba21fc6c285a70b4212a40d488e5127e376423084111d8a1e648ae8fb29d8b059407a803d00e601bc031933100fe425c723d307022222f412787749bb3038406f807300de3eac84590d522ba04446ec879923ce4c1c8704d858916059407a803d00e6018c39c8c7d0d5a3614230827700fe1e243c5879722ba3e547da8fab05be12749178fb09b0b) (ReplayFast.packedGroup 6 0x1a0430c41eb8dee17dca3d871080c70cac3c340298c6a527a013c0630052009c1668459041a117422f81eb143e0934037807300e21ce43569061214619449df424d80de12a4847420d8052116407180d109de009c037806d00c60b3410684a920190836036806f00e23a3c6a280730e721ab41628ea080c7009c166806f00da018c22e900880c7093401494d500de01b401382cd041a116407180d100c63a2c74c84ef1d8a122c24e8e531d3a010c74a406388be01bc8128063208e11640378ec501c60344277848b08be00f4039807101ea05947ad906122ba1e6499893ab25e2414c511919c80c701bc8474029804e0934166820d08b2018c22e80291e3607ae0378a0d1b0500a622f85e30be201bc01481eb036e42820f5c06f01be009482281bd038640b4740903e8053117c2f8806f208e117c22e806f0052423c0378ec51eb500a60b280f50e6a00f42f585d300de01c427a81e907de122c3e682a1266201fc74d81eb005209cc13c904a80531174037802900324f1c83740638bc617c4037806d004e0b341068d451d3e1e0c78d82531cb6018c7294253897201bc03680d100323b1405b84dd1d32122c2508e8907ea3a74089856f08f24b540cd406380de01b40138d45059a3c6c2f885e31d3e1e0c74585d3041a116406f8025008603c4750845b1d32018c1508389014e0fbca3e81a70f2a057428d855d1d125074a1a94930ade3a72031c06d004e01bc0388e8f059a18cc25c81eb1d1a09c410180ad04923a4c17686b11d45009e1269025004e0834031816111c60b3422f845d04a60444098845901c60344038844509de407c2b483cb221e45f40e084b901ea21fc96691b905da1ac48fe44f18b4e149a222c20d00c60584166845f08ba094c2e985e3221e03d44204063841a0b34126802704a611140af80630262116407180d109e215a427d85270b4e13ba278c54b079616ac28a901709e1118e2c984f30a21094e22c8027049a0b3410680e301a201c40368253088a058423185b70a9617bc39f8eb90c6628b451284310a8e13ba39fc5471d9117be03980710ca21ab40b084590b6e152c28f8a0d00e201b401480190e7217bc21d94a70e12448c1aa83dd1d72248476045ef88b205842db851b00e601bc036848b0e1a151c2a28ec9093a4b3c76345b78052006421e94bd09e301c4036846309e218cc8128eb889e3286409a89b488c701b48128eca888b009c4774253881a009c1068111049a04c422c815f0366094c2e984450ad2242c47a851f117222fc997888b109249343c784f126c2241c3318463007a03d403f894311f20d6c1c58fa889e3094c2e98a1e888b009c2a594b70419094e106815f004e24142a8820d02be009c48284590366103408882cd005200644858547087a240499787bb10f21114129927f097216dc45c859309e6261a222c6f30dee529c484425388b2009c106815f1216151c4808029003210f470c88e30366103408882cd00e601c493f88b9117e22dc42f8849242a094c48692870e7e1a2425d82ef0ca24b3448480f50c5e118a129c07300de1c2c2e094a70a8a4e1c27889030b261442070c73f242e49fa063c04309e902b61018a1280c7151ca5b4027859a083412680c7004e03842228459081a06340ae806d1d5a122c03186b1015a094c7638ecb1d9a12cc1fc863310a5157ea0685dc815b01c4039865100da3bb4777862f12b5018e0218095022201c403680630abe3ae476f8ee9036603c48ae84b307f213d405687990f2a1e6c2cb87af260e1dd4a0e883511061f3c09c8dd9065e11e416e885c8abf010c052811100da094c75e8ec7287e12cc1fc855f037206fc7528ec10bde20fc22886331d9517be0368063004a47d4a1e8eba8abf010c0888ef71e15094e021811104a511160c6815d022201c40368ec51cce395c72c809b096611143f68e5c888b01b40388ec51cb201cc73586b1058b18cc328895a81c311640708026829b16040d440e1893a3ab2013c0c7049a06340ae820d02220b3422c80e301a201b4487802701c206cc0a684ef091612841628e63262e473a162c45901c6034427784a1091606cc088806d0096116c785879722ba39aa105c6d10d9a15120a6c15d031a239c07081110ba6178c2af820b07ea012c22281b300da122c250814d018a12e427a8e68829b01c40368063058a3b7c0a68e5c858b06cc088807100da03e427a8e591e6639a2105c1b300e201b47728f011e3e0b7c07c84b9259903860368ec308b63c3a013c2cd018e239c487824d031a0574106811100e201b4031802701c212cc1fc820b1dca3b0c7808f1505be06cc07c901484170444038806d00c6012c1058eb91d7a3b0416f81bf21c20d0c98087b3287e1dcc8fa82031d764e3c75b420b80960444038806d00c606cc1058eff1dbe43841a182eb0f664c043b991f501e2080c7788e5d271e3b42105c11100e201b41058ee305c2111a105c1110fd9038603688e8804f0b3406388e7121e09340c6815d041a0444070807100da018c013820b1d8e3ba478e8f0503660fd402580f91e164b743cb877323ea080c77c8ed9058a4f2414f8eb106ba5062162c2a1058a029c733420b849a0b34063890f041a038406f84b304160f342f783b701a200641c480b48fdb06cc47245ef8e6e239c0c6815d0222116407180d100e2)) (q (ReplayFast.packedGroup 6 0x40e0818090a9a301540a254cf8602523aa66c32b2155532e09a9122a9931894a62c05f047d530693f92170e8152f607384ee9cb71b9472d4f5b8b223d6c2b85289a512118aa5cc6c92819159e2b38350a15704d485588f2a95f105487154ada15e1892951c05f254610e29d1c38327460dfa186c30d060e5012a53c13511e5527e1959280a923114c162548d8b561d52a44c4150a221254431c85910c54c0e37c9302a90b16ac49b547d882a4c0e9818462a8f749c493f4d0d803e00d421c4cfd99fa1664686547786160f1aa2fd43f06f939663728e5898bb16642c88c5ca88f0dfc1c080a1287d510604f80a1070150fe1998335006d4a063759280a8731d841d68754a83f1bd47c854178dde0ccc30186e0a81b08ac19d53ffa48a08fa9e1c22b20f54efe37c8fe0a2bb1c848ae508f8eb6423a9dad363275b488445c86c720bd4e6e35e89cc9d933b2438b53738d064dca9c8d275282d4e062d78954a6e708c42875371846208bc5c0535596ce16445af534f98be1654638533f95d2164457353258de2169c90253178dca49ba988cb230b222c92389c6e50e254c3e36e837ca6030ffc02e843aa5e71bd437b8b72a5ab078c5274b8b845a2e2a967cb490b322d9a552c54d15494afe07c80aca54f0e649078f75116e175490a88a4a5372d8c2cc8b44a5332da42cc8b4aa52f2ba42cc8ae2a4f7167c27e927980be016c2935267a536064c992450f8dd6143a932c399245147f68fe8b4c8f031e0438851fd8b222d3a8fac399115d47ce341889c9f7b3ef444851e7876a4f028e0c877108946d609a8512a33b1a0420d90e2a32f10642885187a5d6194a8bbc05f0879457627990e2a29b0cac45692f2a28b106c36251398b26165c5ac5137826a397289ac6d90dba1932895c1a9077e0e02891d0ab0a31444e1178b82a21b166c443510b8b2e2bfa87dc5f70dee4d52876c32b0dfe1de2617c6f7185d43a61c79296a1cb08bc5bd455f83c6157a871c6e926e1438609a8a40a1ab137c59d4fb99f72483a850c59715d1425e376920498a7137c629508f8e061d42845c05701794206118907b86560cea830d4cd0e55102601a802108114176179905b821a0c9a287d3730e55102620483ff0a1d414e5a18b3f0b322d3a5a1c59b0b2e2d0a825c057016d411608082d4a0831bdc7f0502586564092815c39925c90cfe448889310162194815833ea07f0c14168502d8cae51d272ed3911cb9250e16882d500ae250a815c6c90a2d4096112833aa02f142c0d28586a02b08bc9dc500d8d0207aa804c71f0dea3f86375926e920f241c3aa4fdfa4b63f461be81cf03513f1e924861a9f730cac8724faf81660b527d5c90d124d3ea638686e097a719a432e8bd29f4f3b2493f4f9381ce0efa7c1c6bb250d3dde40d86f524cd3ae61c58eb89cd31d6c7344a07804e281a4f4c02713d13dd61cc8eb69edb073c1de4f5b90d64c42799c10701193c9627080ea9e2b04d419e47658dda1d9439c4f0f86b636c2785c6fd07321d02782d2830efd3c061ca936324f21dfa77fd35925324d8a77bc40907fe1892778c2210426189a752cea511b93bbe94287409ddb073409281a89cbb49fc45c880310be3972774c8810bb93b9687287169d0b22743e988b924ea3a143884ed98ab2050a612cc4307323092768c80106753b3609a8a509d93536445c4ec7806e0cd4762c5070dc13b0e09a8a3e9d831bb49c04ebd8042091275dd3030a313ae637693b491af235c93f4eb7a57e483a756c433047a18a2752c8bb26c53a6e37286e918d93a560e280ea9d2704d45244e678daa399a747c71f113a22e49b149a7804e269a746c8b90e213a2e01389309d03146443383409cd711a43284e698e061d52733c5fd270d398e0e281fa9cbb144c364833c9cb71c7c37a926e9cb34d9438b4e578dea1be46194e198dfa4f0a1f7c0f107dd361613b8fd09a9306ec7ef41eb8cae07aa6a2c0f91b09031e07880c697630254a48485b882e216a516c069288128960e091c094470bac7dc4045808a3f1a50fc1bd291928662d0912a942712eca234a0d85ea50e22bac5910ae927de0b2933e85170b9c14548d181f223424f7c4b708f926d625988ce919b070c46648c780d6231a462c03b1189263e10d826689eb074427a414d83a205324c3c76b28bd256e180941e92ab0e64452494783ae4d3a4a1c101016d1f9e0e587e6917b019c45e48b181de22c249fc38724c924de3ae9476809b0134a4249218eb649ea3dfc2f90f7d243e31a8770921b025c04c92a69217134417e80ea92131c7c44349078db20df2482c2310571240e10892ea9203196c1168683277123e6179826891eb00c400e82448f471e8c000800f22711f4638587d091d3084413348e78dba194a472c5ff0c4d238e0b1898e90ff03dc3b84869a582020242ec1010175214e15191448ee33f843b8484989a2075c3a785d090830824a4447ed8b8a4b2a3afc75f0ea91ebe02d81468f07106c20c8bb08b6f00ec2db47738f6e054239fc1791f4d03ee07d911a8487084c12145ef89fa161a0a4c1d1029117ae1e083bf070e0e0a2dbc0ef27fe01fa28ac9ef04e63c9227ac4c90b02174226ec1252689111622284dd158608bc56944dd845608b45754445954e2aec1188aa8859b008409f42c58e1a1932129c29905a109369cd819e841b) (q (ReplayFast.packedGroup 6 0x4eb69d68710a68f03dc4bd8082a5470c04a28514d8dd64532607cc0f16f1091e02f8246981f4a8c609865f0cca19a46088c0f1812114c38685fd22524d1c98252a396f2152c2aa92a2a68f10bc9a38652a5473024330866718224a8c607545d8dce517435c86b71f8d55e642f887d0bb955de38587510b8a55d62648488aa5f1894a84849d2a5d55ce302864eaae312fc34d8676aadf121c2c2556d870e0e041f681c52a954e6e1c5832127354c2602f9518a51f1bf4947487f85be21fa93bc6fd24ee22924b6c1c5013e042c98442d381420274169896caad700f408980f5033654f4040556983823d52ab3c10700da075c9fc556581420be4075556389660fe42245561822606c40cd4221853e088433b555f824a0532a5bc1c702e607daa46c1c102a5286e23a81070bc654024ffc5ff0cf127a64ff882c937b1a6433c45ef8b3e17ba4b0c38f291924c607b808290d303d445e803d10d123f630292b883fb0cb4a0f40e392c2038c01280190e1e24c44de88fd13d215241aa814503f926f607189310aae27a2498c94d004e26f40f1893111dd27061c889a6937b253401394b70b2e286c4e085491379286e4a694b70b2e009c7ba870b1416152450d54b78de62534999d27f140f3ba44604a0388ee19da4ffc819134d046e08d81110a25269e196836493330cc41a448fb81ea079c999808091d7064c45440e391f6038c3838549140d038e47d870d004e038c2a48a0281c723ec4d380270de615244de832b01c623ac80f81311f2123ae47d854911d5038e2a486cd01c60344277840d004e10c42d389ff03d61a0c8f58998a493492410649a78a92269a4b0c70712c123ee38389611236253401394b7137a27042ab8597226e23eaa5bc6f324fe22e44018027131252dc498c557126123fe1ab88fe9d9705840af8ecaaabb1c8c1968778a8035004041555b86620e441a455598d324c9aaabc76b06421ad295ac3892569555695c8299261d47f621691289a8b010c6a2500582be40121d9c75d076544e689c91fc84a70e24129404581e601129b7c0f126dd24ae2ce892a99b31c7c66c40638dd6018a8d8c2ef236125de04d8976a86b11bca1a55538fba1e3c03f800504b9445e04b9116aaa3014494851f38dce47ca9dbc5d7276e4a1aa2dc6e728b5553e027808aaa9b538c40a554b82164d32961c6a3258550ce17b9432aa930ec41d780eaaa8f16bc452554580a6023a257c09d014612baaa1c09f0146162a9a7c6d70db204ba62ecc5d269d550630084290c4954fe31586270c0210e28aec59322b954f696e878aaa77191c3704a73872a29caa97c5ff223a54ba680c1d7077933f667e85970b363402777c4bf09dd33ee301823b0c4d32de65b8cfa9cf70e547778e2a925716f4965471b8e363afc4958e7aaa730cb4a9555378aa60d6a66cc7210e463362a9ac6970cf11af635e9286aa670a0c3bf4ec58e1a3b12a98c7bf27a554bea7a88e4a9f3027c0508382a9130e54a7c523d8b2e522424a86c1247954660519518aa5b075c1bf4bed87320e545f6552b872a0d92a94c0cf01b60c9aa93d42d0b115476074951caa4b0bc417b8678aa4717fc9828697285e19e2a90c2f1053d4a8e89492a3260952f606994bcaa0b17fc31395052a3f017c31252d181ca4b42a8ec0d7064d532636e82152991546e0e6812502b51fae06a87eaa1a700c4869551987fe00daa8bc4bf09113a3e3728e8eaa2b0c8416c4407880e1222402c80506753a6e3758e9aaa270bfc1325511899a115aa87c6fd26a132de6718391196d540e1ca83c8a9f351dc9e28e2aa9eb17fc993867d04265422947d07b251e4d429d9d5030d693266a7a8c9897472e845d58391175d157e2cc855e972f2e8c9d98b96a26353e476991312241543618582b4aa1714a42989244aa1319f4a83c69d053d54162ff867d271a189a937c6e525e649ba99cc059267153f629c852d0dc153e6a7e94f8aa0713142775501898613ba5d1c399073a2e8aa7fc30104c9530637a94c081c31bd407054db80d2536a660c6bb0a213266660839d193153f613c826d1dc153ee78991ab04e645aa5c3c65d170d145e2d5851695070e4454154f9a2b244c477e47a380d61e8aa7bc05d028953d61cc8395191553be40888dc8247048409186e08acf159c38e4505a9de456413b8efc881714142054f059c560e5478254f3865a0cac64254f19eca4d8a942d2851e153d6e2d78f5a9a9308246a448af872222baa77c27504fe3b82752c2551841145e75294ba87571d3437043a987520eaa19cc3390a2d4f4e386864e8fe74f4c19d461f8462187c3f982b6a76b08c49da54ed81aa034c1df54eb87320f1a67fc41b19fd53a62e08936a9cf0d4438e50e584624392783cf070e8133fe20c8d0689cb106c27243b387661a943a944e5883233fa26ac4e509aa03aa9cdc76b07d9499e9cd861a91af1094293457389e622e445b886b242a499c2b9488d8dea235a30fc88d24ea0d0419d81310d8e187c29354e582ba0d62a71c75d0d3e24dc04486b4a9c320d43ca54df8eba1d4a8a6c6f922992e2e1188b8a9e2b0cac78a51138462444a892c05b2249444e8898beaa9b3165c09a90608c3f103430f487b90f61762a6ac955250b4a1483d4a55845a2952792c41908c518e612a863889a7134c792538580e64e129abd3570929) (ReplayFast.packedGroup 6 0xb41df82a7284620fe193823f13750a9e4e9827f054e16ac41f89c711ce15544ac86671269271e4e78a311f8227c241fc62d0aaa176a153c0a3013e4d2c4e9802301b2037406780db056609dc4f183bf0146028404f82a7216a45548a9856f13b627ac1c889c6854f274c01180d901ba033c06d82b304ee278c153809f077e40cc03280a3013a024c41f90bd21763d8485c84b508be03bc17392da907f274c06d80d9077e09dc01180dd019e0acc051883f22e245bc2b7845f0aaa27ea4f1c0db01b20efc050809f22ae45cc41f90be93a73f2401180d901ba033c06d82b300360284016809f2c420eb42f586d91f120f44428823f122626ee13b827f04fa447a4c8d31b2ac5257ea638f9c90a30274050885091cf036c4734009ac120022473c5fd0e0a194c48193048bb7244c4af8661126900262ed800890a30e2416a45db8bb625923dec6d911cd176e067801b0aaa02320cecf3b0c2a3d1a066c5db1d9d00260ce8ed728d621443198a2f0f7a28c44e786fd01b600b4132806b01b2028c04e80930142027c34495e300121b7425985eb136e0e144f889e307323c2c7838e611d5e3bcc47081b101e20b94104883327160334a3b824890a3036c016826501b2028404f8edd1d4e578c36e85eb1dc626dc1c2883f86be274c4dd839913cd1ef631980a3005e006c05085550a96281421e845b1dea3c7479182e509660fe48e0419dac3a067406d80d9014200b404f870d0bd61b748c3419dac3a3b5c051809d005e006c050809f132227445198e9713e640cc3de8e891ca63a4474f8e9d0ade12e41fc819d08f2122c2478e9908de10ea0cec56f06be2144974819c8f7b27445198e970c5a028404f87bd1d663bec1af883f01463cac1fc84b308a11ef631680a3005e006c050809f09721ef47588ef906be2794228844f07ea116478e854b0879279604f80a31d6220fe41f92dd28311ef6316809d013e231c41f92dd13ca1ef472a835f0232287a4f2c8c7108621d492684b9037e028404f8ea9023215bc8e4961f073a16ea3dec62d118e4c6c25c81bf00d6024c04f82e713ca4c740798eab0f7a3b5635886509d2f18b4051809f1e2e3abc4f98e9713ca3c62519c0d9005628a60bd815a93e7178c05180dd01b2033c04f942d0ba216842aa84ee93cb06e408c856f118e474441f49d18e0a4ea24c8c99106a626deb108fc89323587451989b71452006c01689d12c4627ccb1089e5132209141ce822f1da9588e1cc8f08ac43028404f9620a847028404f9422ac430e1c1c0561f8142027c7548efb27db231c9f68a1eac3b1a7c06d802d25d61942ae7c7090c0a573a76bc01b005a091476b891f12b208bc489534b8a06163212cc5a7086209649a5561b9626165c587561987120b0417a8383039e03aab0bcb550b2e2d9ab0ac7292b971994ae556138b2e2d42b08cb110b262c3ab07cb110b222c4ab06c5991625582e2ff803305320cd495c816924b6132c0d28488ac1302840518168ac0f0a641c4825305ae03fc05b56058c0608ec9a555ff8b8a41fa783c3951e0e540a4f4c39513d2540a9c1d383116131b6aff8c6cac0716ac98c56018422256aaffc41b18c551c63698735005a028400d809d29f251c415555fd8df2516483d55fb86a63882afcc4a5206d1b1e363833aabef0bdc9fd55f58dde0144122821304821cd402685f305a957ce9f79562a6cb4d948164e8d8d063a32af8c78900fd57be05882d8abdb4fbc04255eb820257a62559036abcf06fc7aa54998bee25a22e6c5cd2931579636795e38142028c33e55e18dde1bc499a55df96aa04d457755dd8da61cd4a7c82a6abb71bb459d52a18dfa1c7c1ce92a0a9e308bca7846398dfe18e2490c6990eb6248435a55d9aaf623e435a55d78722482c1e3903f850640faaeac3910e4648a2236c32d08d9574e84495d182921612746c23124cd1b163628e8cab9f1a9c326513f803e44faae6c69f0e12114c32655cb845e499aa19c4d12865572638585cf0ea9571e1ce86f90cbe2664a319362aa5b0744a96515f8e121a9c32751278a06101a4ccc255133127f689389fd1db5449e893827304de44ea893d12704f2457aae2c2dd2809570e296948e8623566413c8310a76b1bd434193b4ab831bc42cf87389243423c0448920ab7f16bca5d55bd808603c40538685239d56ee39b82d4ab730e741988362ab6f0a641c0837d0dba04ac0a6867caa6b1814a9a55b58942015405e55b38d2e463aad8c0a105fa552a67cd1c70c66458265fc2eb04bd325e67c8cbf073a325a487c4bb121d56be0778082ab5b1bfc12a955aab5700840464b8197aa2e441188b80ab5308ac1168c7697bb2f74616822b17e52f76117822d17b90ace15980eaab3300fcacc55a7807e0202ad2c2732aa5568e018813eab4300ec053559f8bfe54949fd559d843e0a7aacdc56b035120de10f883686234e9c188559984f201faacbc2770c661dc2acac2eb1105564e01d8080ab1b0074ac6559186620d92ac7c1d1034d0e9610282a307495636019843a9f3f3d1479a8f371e7a3e7c79f558b82be3d0aac4c2dd062d3fe60838ff8ab0f086417c92eaab0b48ec225800f801e0054124558384fa39d2ac0cb2d16d2078c52851c18c5e11448e08690aaff120c844557d8b3a16fc2c3557b860209a29d6c59f0fd9499e9d686b924cd)))) (q (q (ReplayFast.packedGroup 6 0x36f4a7685c103f132160d88f37182b05eca8d4c099e9e09c479d8d671e8505de0bb8f42980f18d41fa84bb08a108d610282a3046a4dfc99e89a6980751dc9e2940c97ef17340754bed8d062fb25f7cc791a6a397469f4bed8d0230525e8cc9719c20e4465a4a9f996633dc1c88cde95072a0c64a839d19792a0e1cc8395190d29e664b8399072a322253ac5350a561b8229ec53d17de2fdc1ce8c068a7b2fb45fa8391180514ee29d853d253d29ce3828a8315091c163828a78949b326465b4a3799260e7465d492587122492519c5df153d282e2a186e093f328dc5668135158527c63ae95c885830d7c14841fb81f2429a0a3c32103f6051c16089f91a8e06340fd8d4d05830c8416081471b4205560c58ff8828f07ec0aa86f1064227c40a38a0a945f0fd49ed4a0b86421bb41a98d71054229d46b081fb13e2282c2b38d8094174dbc3cc93072009051e02781468acf05e47fc42c18dda063c1ad42378042115a0fdc1fb06421bb41a941fb949a0c8411b81fb03f213a416041fb846e28bc04e832306360c840fd8d55038e29ca0fdca2f046e0574526832306360c842f885671c4207ec7318bd10392365426f8a33003e02da160c6ef0de2138c710843728ae385211bca2f149a05543788321046e53445054237949a30240ae8da101ea293451782c11bce081401f8323054201fc3c587d5046e32a464284ab1c2932a681b8e15190b18547104c0984fa3882517ca4d0de20c84604815d0286282e5178a0a9813159c376832105420d4c4628d60949b302415e8a4c981329d46ae8567064230240ae82a1118930263768f0e97a31bbcaed8b37155f19945584a758582293636786b10cf128c602e814693fb0bb413b93dc82ab1bb4190835313fa0074012802b06462934964815501de358426b80b682ab055408e8d8113fa0c8419186ef11ea36c4526802500564b245398da102c6043c8bc8a3094e7136c0fd4a4d82aa1bc4526815d0285293607389fd004a00ac18d803102aa047437788f51b62047c6ca8a33141a368407a8d81021e4c8c5184a339b02384c9758dd104de080c511415594661bb4190815506b61bbc47a8db114161bbc378947f147208bc51a4a3393fa0c84376815506b6282c191816102ca36047cb8da0945f0c84376835b0ace388413e8a2f02c205946c08da1038e4cb2517c6ef14c6297430a846f1c2905564fe80750da61bb43688321145e055409781c506a60642517c31b145d28c62b395a6945f009401586cd0da222d49fd81570a89282e376835b1ae128161178bd093fb0c8c4fe801d1f5927f619089f18dda0d4c6a64567864227c42b386ed06a627cc70b8e1508be48d46a6456793e2116436786cd0dda0c6c19086b106a63854af09239003e159a4f8c32113e211844f949fb88c238824f8c32113e61bb4190845b06a6385c4f88d4c93f31bb41ad8d4c93e71bb4afd49f188b20c8c0468735009a57d416b80210d9e1b343588fb72b0e193a4f5c0592bc1279e174869293cb1a5cab949db93a645048b5826f1e25274e4e9827704e23b4a4e9d12104fa3b82492d25b039e0df241fca4d16a604d457645058a0a53ea382ca7314e9177e7668af08af3532412042bf857e26ea294c9c714690afe3b187050dda0afc2ef87070e7214a438e84c3107e15e435a9557021a0f44492831d2a02127c33b867b0dba54b411045798dda177c38387630e72130c34e86b113a6171c2bd85a124ba0fb41e089e30af2276a4f1c6dd0ce217aa4edc6e106ea19f24e9d23310920fb24e7c395073232124b8c59715690afe4b88697057e178c2a585ab0e0a26ec1c38ab915562af455a8ac1155a1bfc2cb839d276d271e55c81e3155d26ee3b18707136f1c744c6c55906a126162e8802301d525c63b187070e3a261435a42bf8ec61c1c38e8971057e1ad434e869704d10afe08683db05e60c9c15f953504d125c63b187070e3a26044b889858ab20f6c1a84981831e3fe24b8c7630d6a1c1c38e854b0dda03342ac83512a160e1c1c582410bfe54ba0a2d4b3028a3a1c1398ffc926b04ac0d34145828a09d473a40cd93fa24d44dd80cc929b32a466a839119e524d64fe827b04fa09c476f492f8d0a0ae2494d5250d3a1ad2492c9b724e524863408c08922704643cc87950f364c1ca0e87cf20264eec0cc48f7820a063c04848e7820a22be029808c9137447421b4247887a00d41234851803e00d421e483f8aa21c1407183cb0b562534039806f004e282c2d785450a0627e2382d46b0d32248484785ab0bc60f2a2b1c4fb1f510026b048009131a256206ec5a7086212ba004c00912c9008e06e80d90146027ca934009801200bc015801b005a008c2aa924a8047156438293a900460d420a2c27704fe3fca011c02f001220fc06d8023019e028c015801b014200b404f85591f860a9c04692eb02ce0e0ca23852b0a5e152c19483d10b1a05144288563047e226c4dd8e7304f639e244dc97111ee26048558984907f114c00447bd85520a947f445db870e53e22b3d2eb0c9d0ace01d866d2b5e226c3c942a787160e1c15540098012259448989d304fe09f4153892f12522494457891e854f0a9c3ad87030046036406e80cf01b60acc4e980a1013e159c41f925b0f7a176a41fc0db019e006c016883e854f008c06c80dd019e036c15989d30036) (q (ReplayFast.packedGroup 6 0x55479c82191e7a06bc13a82df01f2046422c846b08e23d247a3863307ea5614875825e8233086479e82df1e9e09d40028e51035e039c069923501220234a048f47033a05740108f3b040618ac5da845b1e9205e49188f350c5a046412e421d93023d0a03dd24d029d00167a782191e7a09dc12480f51e72071c0e281c91e6a3cdc7a2834300f6087451187b9249a001495d878f04c618b465f407b849203dc7a0807b058109264c782191e7a09dc0d782491e9218cc22f958505d63d1475888a12582021a124c2191e7a09dc4718f4d131e06bc7718f4b013609247588f45145a4cec77c8efb8a6e3cd277cc2eb0686096c00892fe9d6307240e98f3902c63cd2124cee31e96026c10c8f3d04ee238c7a6898f035e037c06c8d5b1d623d4477c93a1275601fc7a38f3b007200141fe92390e1a14ac316863f0dc20924a50943f05ca3d04a178f3e9df3086479e8069035e1e2477c94449dc711a47714ef985be3bca771c40504323cf413b80e70882494c3168ee31e8e010423080830f124b8497d8f3f0c0a19cc3274ee388821274a5e85470c0a226a4c7c2191e7a09dc0628cb71ea2238c7a684b9096a3d247a5898f08b23b7e34b8440931f32dc7a880c511c63d3425c8f49131e1e2425a8f4b080a020c01c804108d23d1c24e93c72979238e10c8f3d035e07540eb81cb1e6a238c7a2425f8196086479e86330972097c7a681d503ae3cd41a18f44931f4b8497a80cb04323cf44c7862d25f6097412f8f3f00223b7c79a83431e8a07240a78f389dbf07547a684b51dbb19cc7a5498fa5ea031410c8f3d035e3b747a2898f1e9a07540e58f3511c7238c79c4edd8392074c0e78f391e6a500c0a7498f896a3d2c4a5c4690881234e07c80f71e72055472848a1835e074c0e7894b1e69191e1718316858b03dcacc4263810a118422f8f4724723d2210ec1c7038a3cd48098f36843308644508e50843308640728d5b043a01ec7a882690c8e570a10ec2630432071c79c80f500ca07547a681d31e8a08740d780e500fe1e4499887ff25d6561c1088f3f1e76214c73c8f41097a0b063588f5084c7039401f8dbc8433228479a826301ca4bac79c81c91e8a071479b821d043608644698f3e84c7394410e80f502c6098c1088f3b007e01fc3c492f5058206bc162494ba8064cba469c38506be2ab2450c0e525d6034c00f8fac82ef05dc96f421d81ca4bac00f80d31142023423580e525d6084479d821d1e9e09ec77942c5a65e073ca01421d81ca4bac10e82c504d122867a78ee31ca120a679d827d1e9d1a5643a884280f73d3c65b868901ca1a5479e807b1e6a4bac134821d0a6e0b1234ac63104ee0bb40d786951e6a071c79c80f51296117c29b8f488d2b0bb40b18f39039607247a68f450686097c3f08829236101ee0b18f3903923d140e58f4d0e7a12f434480670d2a01ec7a7875711a6263c450931b089e01e45dd84691e911a560e48f4505de072c7a6873d097a071479b8097035e03943d488290d2a18b4134498f83923d1417781cb1e9a1cf425e869511a703946ad862d0c5e09944c78f49043a29d2160cf4f1ca2039477c8edd11a63d4472880f51e8a06bc072806525563cec01f957b25d6561c03f864904023cfc3c493311e920b9c73c934109723d340e882c11e6d3b764698f5101ca3d04188ce5104fe3d141e282e101ea240c79d803f06220a8c79f87d704d63d24316867323e23d2a469ce5101ea3d1407288d31e8209fc46887fb12064cc4acc8f3a91a7394407a8edf1e6e074476e80e511a63be613e8dbc91a73d3425e92ab1e76234c77ad58701323cfa779c6b11e813b7e76e81af1ca2025c76f8f490c5e12ec22f87771dc7098c13e82111e753b7e0ed814b032607646ad853b04c53b7607282e91e7e08649754eb180ca0bb4318824911060014af8417f80e60024075940705b60bfc17a8f3f1e7a3d041048eb104ba1f84414817e9daf0b740868f409da7561c79f4ecf88d656ac9184eb388b2118422b83fd1e8d3ac600486330c623d249c48f5084c306fc033834300164c7497f933b00220982005c00b001a3c9a3bec62d08b2114c7a4806b0ef93abe16d82f305ea3cf47a28209068609843db91c89d5732dc7a84ea983da3a9e0ae816302b63cd22f2c2dd05460c442f2937e9d3f113c74ec45f1e9d35ae0858f38846b35ac7a141518c623d3a08cc06d0fb21f7498f87d5249a0544997834300060464a018f45013e50240e794071e7603ac79f82f5046a3d0274cc013002a4cbc3db825c908b210c422924d25764cbc74bc01104b93a46036810501d53a260da82e1110539e604c82e7263939d60b98f429cc70b7c1728f4127c63cfa47bc8f71e8539863198f4e997b12e465e8f4c9cab0f847a14e53803a4fca6f3c08504ee09f479e8dbd92063cea6cac17928151fbe17487ee9acf02649f04d5d9e7e34fe9e78f3699e7041c6798459281133ce17684bb0c6a33dc67988a10d2133de13a8f4e99e718d425d931b2676112c00a802899bf063c7a14cd580123d3a65ec4b31e96028cab34cbb893a3d1a65bc4bb097a3d2465ac52f1e9927f616f806926b621dc348494b8c62252c4fe4ca99e6a14fc7a6494b800200344a54c97990a3d0a64ac17b1e853226181874f13c532166428f39234205cc0928f37037a06ec7a68f4507a6) (ReplayFast.packedGroup 6 0x32d21c2c0291e6a043c0a9417780523cd4087803302ee0bcc17a82f11e7a3d1479f846908ae18b4a43828b8f6e21020bbc02b000a22d20abc1571e8205dc79e82f3114505de0148f35068608240df87db021e477c3f4829082af055c79b812d0256356c0bb8f3d0c9605ca0bbc0291e6a06fc3ed810f04120d0c8ef87e9104a4dfc1d0830b21a21f74926948682af00a41c782830326055c79e8cf71f3d055e3ed80291e6a06fc03382830326055ca2988770062256c7a881730c5a1a420b9c03104cd055e018895b1ea212f47a686790dba498a0a8d1951e9d01e63e3882727321f0c99d820906860a2c12d830b225900a63ed810f1ab6049409381291e6e025c0a8815700523d4417b830305fa0c047a08f451e7e3cf4469835f00d201e47a4853f1e9a23347a58a1f096a4b6203cc15100523d441808f3d00f20bf479f82090fb6007406a82f71e8205cc730825c82e709cc0bb8e5080f305440148f5106023cf40928f3706063d1417e8f3f06be08243ed87fc805305442a08f4105e20bcc79f8f3d0d2a1f64014862d25f630240ce8e5080531a543ec81510a823d041798f3d00d2049479b82f51e8a0bc479f835f0412049c1c28157012e1f6c471938b0e7a3d2431a802918123d0c72880f500f23ce40b98a808e7b05442a08f4105e63cf40928f3705ea3d141788f3f06be049c1c2868924c61d5c7a68f4f0e7a18c46704695824a3cdc0a885411e820bd47a282f11e7e0d7c1798f3d04121f6c34a45418252049c0188d5b0a823cf43a68f490c96099a3a6c5411e7a234c3a68e510f4e049479b812702521f6c018877704cd1e9e13f8f4e8e9b054406a801d02ed150667b88d30a663d3425e85408ceb234c31a80ad19e63cea2a0c15700d2049479b80970fb64c7498d935b257614dc7a48635099b52a40144157824a3cdc0de88f682a300ac0128005099a03ac6b585411ea2238c0928f370362228c79e85411ea205444518f3d0fb600ac0128005099a03ac076874d1e92055c7a589310252049c6ad8d671e7e19d4505474d8a823d44498802b004a001426680eb01da228c79e81251e6e025c3ed86350976042c79c81b1247652aa0abc5411ea200ac0128005099a03ac07688a31e7a01a40928f37012e1f6c25b81570e761d347a4863502163ce40d887a68e9b055c39d85411ea212dc0158025000a133407580ed11463cf403481251e6e025c09387db24c63d340de887482af15047a884b70056009400284cd01d603b40ab8f4511463cf403481251e6e025c09387db021e263c7a4926307823d341ae81bd25b2287a2a0c00502ae3d140928129024e356c3a6854113c61b822a0c74d099a356c0028125024e04a40ab8f4510aa3d2c498802b004a03ac0768f370fb6043c1e083bf06ba0f0c9398f41062e1fe496e8a1f0a823d3242ac66f0ce62154370498f8056009400284cd01d603b40ab8f4511463cf40928f370fb6043c25988f700d2025c0de940525d20f041ae8a1e8e9b00ac0128005099a03ac07681571e8a228c79e8069024a3cdc04b8129024e1f6c6ad873b0e9a1d3c3708f4d037a19bc7a584b510eb15bca0288750b7524c601584cd11463cf4467c5431e9d21563a685ea899b133406b81571e8a228c79e81250252134c26184bf0b1a215479b84bf1e96130c7a6856f09823d443288f3d09823d2431a8bce90ab06747288ddd1e85133664b84b111463cf403481251e6e025c3ed935b0f5221dc42a88cf1ea213342638930899b049479b80970fb612c44518f3d00d21ea442a88cf099923de2998f4c899b3d2c7a884b1012e1f6c03487a910aa4d6c43b88f70ade3d3426689319e9218d434848f7896211f41fc84c11e91233e25884cf09a2132c7a48f4d1e9615bc46747fd8fb21a5698f82908a87001413a82771e823a44728415782ae150c26981251e6e228c79e812702521ff40348d5b0a821b8433888f68a87055c26981251e6e025c3ed81bb11463cf4034812702521ff43d488550d2a4ba40878d5b1e9a24c47a5856f143e0d7c79f86710dc211f41fc85431e9124c679b80690ce623de6a48f3e8ffb356c3fe8f4d097212d47a48f4b119b19bc50547fd9ab614fc7a487fd09663d2a3fec66f0a821b8234ac033024e04a40ab81251e6e06ec04b87db11463cf403484d3280a00ac0128005096203ac34a8f4d0ffa042c9fd81071e723d048438e508d2b356c25c8f49201e11a4a4e44d3804a00ac00280ed2699055e0928f3711463cf4012802b000a3d440ab80ed01d6130426184bf1e923d347a5856f28921a5446641579ea2049479b81bb11463cf403480970fb623dc4719405263a21d498d815709a63d246038a131e8e1164aa28e9d1ca1134e0928f370066009401580050a7e3d34466856b0ade3d2c7db84d30bd923de3868129024e356c30286e091c7049c09284bd09763d349318f488c97190c32586e08eef356c3208f51097618b404b8f4f08be325c3bb47db8fb60b6c451c03125d5228650f8f4a8c831904a9d47db804a3cf43b9c2ed1ea200142628e628d471d4436a8676858309cc4984105860601b4002810507a233541df86a301d5098e17b934c84bf05d4996424991463d0a10cc3430ee632fa101d2bb1081067613b8f4e823311642398f4f0fb63d1a002c1191e820014728847511ed04667a780051ca2))) (q (ReplayFast.packedGroup 6 0x5447a4856b0b0226d47a5410580163d3405f80291e6a009401580052386130c79c80eb0366041c728816300163d3403c8f3702a23d240148f350fb6043c96687a3013611747a58f470b0248aa05fc0250056001407693f88017002c79e802902a216ac03c8f37025a00c47ee8266801700a479a800b068602fc7a2400b82323d040a88f49020a3d4431a819f00523cd40e087db021e0e8400592fe817f02fc79c81191e8205447a481051ea218d40cf85ab00f23cdc0148f350fb6043c00e8025005600147a183d1279e0efc79f908f0132055c07680f501d6394426c808c82af0704a7292cc817f04647a081511e9204147a88635033e00a479a80791e6e1f6c0028157013202fc79f82611e8a3d0c1e88379076d055e08c8f4102a23d240828f510c6a067c0148f35000a06740ab83a1068608d47a2419f80523cd408782f105ea3cfc7a28343051652320cec1051ea204647a080291e6a043c1ae819d05ea3d141a193bd272652320cec1551ca204647a0810902a23d240828f510c6a00a479a81c100f23cdc3ed8025000a055c1d0834312da3d147a18f4b07a2067446381f502ba21120abc1511e9204147a8863502323d040148f3503821f6c087800504c24b347a28f4302ba0f44800410582323d040148f3503821f6c087800505ee134c0dc92cd25fe04140ae83431e723d141eb9000820b04647a082f709a600a479a81c10fb6043c96692ff02c6562c1a18e51020a3d1208cc0291e6a07040a88f4900ce1f6c087801d11a6055c728819f1ea206e496687a902ba211c08c808e8373026404d8edd1e7d067e46980291e6a07040a88f490fb605de31a8cf7001d055e46980291e6a07040a88f490fb609cc097ce61001f48ec007845080f301e40bb8f51004a00ac00282f727aa05dc2628f5080f305dc7a884c51e82234c0148f3503721f6c04b806708a61ea443c938b263e04bc79e81571e860d0c7a2807902ee3d440c9934f00660074012802b000a356c2338f4d099a3cfc0cf812f1e7a08240148f3502ee3d440dc87db006600146ad873b0e9216ec2b5856f1e961224148835d076e0f34283c49f0e7113360148f351ab600140c9934f02ee3d447a0807902ae04bc79e83431e8a119c7a688d303721f6c04b806708a61ea443c938b25ba043c266873b0b7615bc76e44cd800a0f04339835d1141119e015802500660074018874f19123b1c1e0445380523cd40978f3d02ae0d0c7a28f4100f205dc7a8819302a23d24019801d004a00ac00284b909663d347a5874f0ce6067e1e0943f0bd5055e7a08079025e3cf40a88f4900523cd4012802b000a067c7a28157096232f4075810b1ca222cc79c41579e82234c0ab419f80f2234c0978f3d00523cd446580291e6a00940158005096203ac083810b1ca23fdc79c407991a605dc7a8812f1e7a00a479a81b902a23d243ed810f000a0c0c17e8f451e7e0d0c1af807902ae067c25c856b1e9a1aac9e84177825e3cf40148f350372025c0a88f490fb618d425d845308ce3d04469867502ee39441a185071e89119e22981511e9204bc79e863500523cd41788eaf1e7d114e0a88f49025e3cf431a80291e6a043c012802b000a114c07688d3074203ac7a08343098612fc7a28f431e9a3d2c1e8879f27d9114e0a88f49097604bc79e863500523cd40dc809700ce1f6c9ad87a92576211c2298f4119ee1332229c0291e6a04bc79e81771e860d0c7a281511e9212ec0dc87db012e019c9ad88770c6a0014723417782a205dc7a443a182a23d240148f35021e0094015800501da03ac26184bf1e9a28947a5412f825e05ca0bbc4bb02af00a479a80970372043c3ed92fe825f00a40a88193025e0c04451412fa69e44d432686db025d05460148f350742055c79e802b00523cd40a883431e8a1f6c233862d02ee114c7288507000a14fc45a8f408a7f00a479a81511e860d0c7a284531ca2119c31687db021e234c139853f07a63ce40b193532aa514fe233853f0c7e19143ed81770c5a114c72880291e6a05441a18f450a0e00cc00e8025005600c40028d5b0a8114fe3ed88d302ee119c31684531ca209cc6b38f3f00523cd40a883431e8a3d444fe853f012e0f0c69f453f91a627f418b800d142a1fea283c2f505f63d0479f88d304e6359a0abc4531ca205dc0a880291e6a019c0188e2d2b0e4bac7a78f411e7e0bfc469827f1e8a06fc0ab945307221ffcac4445388ce114c00e8cdf011d05de28381771e89141e233815100523cd41a1850682ef05dc72884b1004a00ac002810701d60c0c755417788ce05440148f3500660074012802b006200146ad81770a7e058c65b8f431e723d444ad86450c7e3cf41a18f4506060f4c2a0cec7076d05de258802b006200140bb80d51e9e09fc13b8f4127ae3cf20bbd2eb02ed14fe06280c908ce18b40148f350fb6043c997924d2aa6141e79e86491d550e160148f35004a00ac002838488cf00cc260846908ad0e16044810d1e8a4f5c1a18f3c82ef067479e4151898200740a881771e6639420bbc1771e8200cc0a8850708ae00a479a810f000a14bc7a681c102a649341c2815d02c63ce40858eea870b234c31680291e6a1f6c6ad95a51e7a192c324812b1ea23cdc25e911682a30e14926878f08d639440bb8f4108ce05447a3438580523cd41c283a18382) (q (ReplayFast.packedGroup 6 0x234c4878f511e9e0bf43198f3f25f61f8497088470f12113400382c080e3009c00a8f3d05be0874728827311a63cd47a180710c5a036c7a88f4f0012117c0dc84b91e9a003c2f481191e8a05c41e983e4823309cc1a18cbf0fba4b849268789290e000c16040db804e005479e82df11a6036a038c027002a3cf416f88d300e23d4406dc4bb02ed01c679a8027002a3cf416f821d1ca209cc7a784c50c66117c4ae887f11b223547a58f4d001e17a43398f3f25f64b843c491951e8e11bc24e84ee8057019488c40158232009c10e8e5100561e9c16d83011ea20be479f82ff1e8a116407488d3043a39440028071002a1e243fb808711a20c5c0ae8f3907864cb200ac09911a608747288065000a4d0441a884b11063a2434981c303763ce439d839f1e9a3cdc2f485d1052213d42b5801513de3d2a038c2db06023d4417f8f45043a394446984bb097a3d247a684651e9e3d1c8ca87910ffe234418b8f3907861f9a015c11905f23cfc01388d3043a39447a7827f0056429c79d402b804e04641808f511e9e0874728827f05f201c4005821100564c247a384612a6a11045db862f1e9100ae1088027043a394408c82f906020b6c07480db00e2002c7a5802b232a3d1c02f8037080619fa08cc071000a4c2c7a5812d02323d22096c071000a1304096411980e2001408c8f4d098604b666a80ea823301c47a78027043a3944002800901d613147a8862f05c6236408c8f42804f3d040138f4e823332140e08f34820b3a9c79c40bfabe6020a013c21d1ca20024013862d033a041479e815328aa086c79d803f09823d24317845f1ea2020c2658789017e3d2a082c0270012001431886331ea23d2417b9384804f0874728802700e23cf413b898b004e01cc0388ed4804f0874728802704ee09f479e92ab1e75009e0138f510012087400281f5020a3cf4328812d27be03ac79f811905ea026497d8f45267614bc65b8a2d1e9904160fa80271ea2002410e8e51001600149eb84551e92117c25f8f4b07f201e4423879325563cec01f8219010a067c08241f5801200141018f3d02a60bcca2a8f3b043608640fa421b843a394400580f5020a092479c4219843a394422f803f09620d32101c0271ea2002410e8e51000a0bb409693df01d63cfc08c92fb25c21e241018f49097606e2101c21d1ca23acc10e8e510106010491b8f46825b0bb4004821d1ca2001407484b1025a06e40fac8b51e9106e622f8770825b0874728812d0209067e0ae815a804f00240028026833b0874728827704fa3cf4a2a8f3a82e7041c767415785c64c720a9c00527b1054610d8264825b03d40968f38820b054479a800911a63d040028075023222d47a4845f018a030406181051e9a4fec26180711e7a150c3198e99108a112a082c1511e6a00244698f41000a01d408c88b51e92117c0628153020a113c03886331e79054e22f8843108e49343c98dd90006379a0a8c0f51e72234c7a0800502ba395499641199ca203d479c8119025b39d4005800502b5046607a8f3911a63d040028f351e860f8408c815d265904664698f4105e63cf417a8f4504ee0bdc7a8863101820862082c00501da00244698f4104c63d4445a80eb1e9212fc03c83f91e9502fe41e956280f3117c9ed402b800a01c4ab28f3f0f221ffc3c4884b00ca002407593d706020bfc7a08f511e8a234c13f84b7245e191c1cd89e6805306dca224027821a098a007cf391ca2009c0078ef2804f335400295f70051003e0078163018a0324005800500e201cc79e8f491fee09cc25980271e8a3d2c04389470e9e1e3c1e1814d07821f3ca018f3706ba3aa42e9802a80533ce47288f4100523cf403c8e51001e058c1888f4e80f33ce472880291e7a003c6ad874f00f202fc27a8f4b09663d24324853b04c902fe002874f001e500c79b802b06ba0f0203cc00524c100a600780051fee3d0c7a2874f128e0f041ea835d0052500c79b926100570324424856b049a053a014c0051ab64984424857b28f1003e18083031e7a3fdc7a2400b9ab605447a480791e6e04ac096800b097612e42598f511e9a3d2c33786e10e96178c27a400b80f23cdc0148f350fb6043c012802b000a002c7a68119001e3d440dc84d101d6042ca0a81071e723d047288163088d003e0058f4d023201e479b8025001e50547a0400f82a23d240828f3d0c6a002c7a68119017e00a479a87db004a00ac67b800f0366470c79c4119820a3cf40a88f4900523cd43ed811902a6055c7a8863504c23d1417a82fb1e823cfc67b92fb0fc2211ca248c071e9648ac7a3415381d2041479e800b1e9a05447a480291e6a043c06088d31e820e1417b82f102a63d4479f87b90c6a080a0abc1051e7a00a479a87db021e0c0c17e8f451e7e06fc1a193f08233041479e800b1e9a01e479b80291e6a1f6c08785811e96026c08c81571ea20c0c7a281bf2799055e03c8f3700163d342c08f4b0ad6041479e81511e9218d4a27411981d2002c7a680291e6a043c06088d31e820e140a987b3109a0462082c1571e72055472881730c5a00a479a8067020a0bcc7a088d30fb60be479f809905fe3d140df931d2636054474f8f4882af04140b982f91e7e02643ed82f31e82234c0148f3500ce0bfc7a281bf263a4c1c087801d259a053c0ae8e510efa023a08cc0791e6e) (ReplayFast.packedGroup 6 0x1724354867f0f471cbc351467f8b12161486386d70db650e43ac93cf0cfd1e7e353918e8f071b9c3748d0e8efb049c19b442b885618923bbc09926851dce2f8925c8ee314840a14757a1ce41640b18ee086bf45441af91608e9b1ba497c474ba5160d223a4c6f90e2511561d6845528711d0e117861a8e7b1c8c19888ac8e0b1714363c50326310ce642f86eb067222b22ead01d0baa5202037c77f2a5601bc9f2461b8dd6221c395888f1016186a35fc6830462222c401861b8d8e186a357c0150db655fa350c3951cb64bdc44688c30baa1a82355c3950d2a2232350c8332a051a4693b88db11c2200c40c88330d224d6234ac5ab0baa4b2c0c989e88d271bf41cc832b0dd61c7c44e872b09f24a04407882d103e16bc9a88691aa06320ca95468f8dd6536233acf6525ed19362cb8fe08c8f09049cb82448c3f408c33e45eb931a0d4a239c473086d17a60d981e88bcb1abc39c457b82ca55aa2a1c27d08c218541594541826a2c8229fce2b068204d4587453b865a1fca269c4fd0906574c29344cd8bfe0054315938f1431119eaa489f1258511563b083eb07d250cc3a94451834e06b40e885848897112c2288bc088a7313420d8c4e88a32ecc22584151769113602e836088971e0c5d943a59ef23e547b48fa51ee20e947c5440381fa02ea1f2ccc124fd0f5e3b6947887ab3dcc3aa408381061e2497090d107aa332c1cc8cb887ab0e441ce8ce8874b03e41e2835f07490e8625a9424873f1f4c35f861887370e2414c960b1fbd0e161c595c0869b5744a15434381fa0c4602a80b685f31a64179c70b29bd0b36341861e851716bc43d42638cfa0b5c265949684c316649ab85dc849b120c6b44249830a51b211ac051011d087614c838905ad086e3b493ae8433239402f8da884071bac91441f5ab6654d42f694a283731a5c47e419f8d3a4d320cec6bf244105f637c8cab033a4adc0be819d8dea1be4656417f8d6e39620bec6f70d3e2d720bbc0330599055e5a68153826a2b9a097c0a3099250c2003c0071f323df41518f8e825b53fc33c411986420fa2084c1c503ed041615a87c10675036e92393c280f70a748578da880e303e4912406fa6ee066a013c2990cf90056241867c801f0c0ca1b400d81f2055a005c70514e60e641ce8a7a800f001c8c882a92275001e15782a5225d00161089455048253148944003894202ea000c0031e7a00040038ed71da5000e000800701a21dca000c0070016042c000821d000e00347a58f39001e3d2400a8f351ca2001479e80030f124bd497084eb088218b474b814e801b005479a821d096e12d400640039e72001479e80151e6a0874728816300de001c7a08001001e3d24076807f004e000c7a392390c5a01ecad24005800e03546de80151e6a0874728816300de3d0400380ed01aa0014acc87890f224d043ff80db1e7e214c0388f4481b71e443ff8789109601bc7a08001001e3d2400380ed04d61f5c3168f510c8e23441e18f4529da1cec347400f802a3cd4003821d097612e4085800d9ea2003c7a6400b843a394403787a71e81000600680011e7a002c10e8e51255a20a2005c00d002a3cd410e8e51001605740b18f4302fa3ce2005c12f001501c610285e4801700340008f3d0016001c076821d1ca2019403892b28017002c04c809701b5000600a8f35000e0874728800102c635aa06dcf37287a3cfa000c0db000e03b40828f4102120f0c3e280db000e03b410e8e5100fe04bc00081188213003400a8f35000e04240968118825f001c00a8f35025b06cc6b54119820a3d0400a8f35043a536c728410581b600347a183d1020a042604c80971ab9041600a8f35000e042479c81b301da0874728806529ad036e00380d701aa033c467400d801a3d04037c10d000d003610e8e510f4e001c076821d1ca2019400a8f351e8a06fc006931d26764c1c0378f3d06860414008948680df0874728806f00e300fc79d8211000e0354975406f802a3cd47a281bf043a3944032800701da0034005800500de4aca013c21d1ca20104038400d9e8a005479a800701aa0264000800d1e7e009c79d821301b601c43c492e1020a240c79e41058686096a06dc00701aa0874728827325d63cf2038c00701da0874728800b000a01fc037c10b0209009e00a8f351e8a087472882791dea3cf41a18974802b002c0028c9502b5001e03780071e9201cc01380151e7a0b7c10e8e5104e6234c0328005098201c47a7800901d60bf479f809901b64c746b393310c5a465491c8f4681b701c40038f4900e613040028f4f001203ac18180da80e33d3c0388f4b01363d440038f49098201bc01380151e7a0b7c10e8e5104e6234c03280050c6205fc7a280db12ee48bc3a183990fee191a06dcf45037e070c6544071800e3d244a5862d002a001c7a480271ea201c47a2806f1e7a0b7c46982611df501c60038f49098201bc10e8e51004e005479e8273000a05fc7a7406f800e3d240398005196e3d440378f4d096a3d2c234930b0d421102037c0070a5e3d22003c06f0192001a037c21d1ca2009c46980151e7a0b7c1398e6103723d3a003c07100de036c25984b91e96001c7a640db804e005479e82df043a394413988d3025d001e261821d1ca20014985800708b211742f18cbb09dd001e01380151e7a0b7c10e8e5104e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dd45838e5d28ca483c64187c4911b2334404851307160e240fe8083068a140c2b58737119e078c0f281df11b2269c0c985870b560b2451d8559111a2c1246cc2a107160e240fe8083068a20241968513103622ec1768a3b0ab24bdc58242ed903220b440f88e11036204493a907b2a1e49b4785833d078e3d54176826d2185233e196856b15fe0b242d581b72596064c4e0881b103e49d440888e1067a543c785815f097a1ff2466c38b071207f404183451012144c39485030ad61cdc1e4882d1062206444089a7032624ac2c385ab0bb22da41648afe90132b6c1c5838903fa020c1a288090d222bc2404c809119715645774809901215445774809871607e404181430a260e2c1c481fd068a0ee439b890f072228e41a882ce8d231bf41ce8737111a49fc2d588b925962064475451387160e240fe8083068a140c39b851307162bd4348855110111a4639b80830d220e2c1c481fd068a0ee448781f9165a0e2c1ce814306a20b3c51f46918ab21a44404c38b16551a461c5838903fa020c1a287370a06144e57a86f924fe22e445b8b2d103248541ce88a911c622921a2c737121e2c24394834515ba140c289855916362c345798b190732580c44645138772050c0fc84290a26323466d95811312232c4044513885228f439486911fb60e644e78c811196202419e86c92af2144a465c7291dd11a460f18b12868b0ee42a8855306aa0d146108c81191610ee2148e5c868b2b740a1832b08523f1480583450732232c6714429961e04d451e42c987220cc434889548107152c1c5835307120e2c3988429010607f439b84830a1a140cae9858b21ba13c42a690f903f2502c38d84ab059110a62e293ad07771c2c1a6c755039e0f52167d00b21fa057c83c42c98772002c80590fd20f23e6c08883ba81071524398854b010607f4281838907161cdc46c85470a9a07e4164852702622d24167834d2b0234246328663221e185c764434da5ee22e44018b0d26b2311462f88b314dd0b3e54c8ceb199e34ac4598d2485930e2c041873707120b242a3854d03f207f4398854b121e236429183ff0876014c1ad871b14de2a6454e8a9b14fe21fc52f42c98a060d3422882c3ab1a149a041c54d0105038e17582e722a1020e1c581fd010610c439887370712152c2a488d901c616ac5a58b49111a2c7c1ca839918fd038e39b8389121e15247338737259621341c4890f010610c421484350a92140c39a80e30a8a1b8409588cc81c71cdc2a380830a460e2448785490a9607f428195430e1a038c161803107160d540fc8431131e189c16495450e36141452f42c3885210d467d803681071cdc2a483890a96140c29385470a9a243c0bb838b03f20e2439b87350e6218ac31282cf05920b0c36a85fd06b651b49c395110b8a0ee447485050a5243fc7b790f521de440475f90fd21ce011c22e80f3010507f60fe88cf0a9a36a40fe88cf0e621cdc1c4854b0a9223641c589e30a46151c48781f9136d278e29184350e621cdc1c4854b0a92236448781db07120e2c15083b906aa023c38d800b20f2402c80287b30f2e4dbcaf58f9a936f0ee41aa90fd0016502c38d49b5963a078c59a498f84d6099418089fe93170cb4579497786a61412467c1fd119e235e2ff88d692970e5444648d788de1892467c1fd09160e2446748d3921e4e1a467c5ff0c4e447489941fd8d021ca439888d3119e153c2a8855328fe07f463588d718ee315420a86f51d7507f634088d3119e154ca3f87290aa20e243988b6d1cba334c46a81fd17dd233e46986810ad60e241c5873112622c5446a894b12ee2c9c5b6868116a20cb4340813316de2d8c97b83950cea233c45c88c30b662064419806f26f925de3408aea92971a043948bef15d61a041c48b1503fa2db2498c38b0e0e1cc44db490f8a6643e49654905a45a2dba47bca83153d234e1c4838b0e6e1cc446948e383264ca2469c6810a92234c5b788d98b8a57fc9d6870b21f21a9c9c348d798f2235634c95fe91a7152c2a685470d022db45b188cf0b564b2c0c988d3187a31244598a7091a71a0497b88b91032234ca9c8b1491a71a0459348cf8e5249c497b48cd8dba01cc21d9519042a189a465cf9118811146228858a918f04ac0d647e783621f9a3d3c6810f4d003e085800e9167078c3e3457b836215ea451c597232d158e378856291430e24adb487f8cca53c23d0c7a1102921ee1399442904b11a441243858ed60e1243cc75d2561097e0e3825e90ef169c46b48758c0a457a42dc0ef2b252156190921c90a700ecad7484d8b3e4b4a124c4750491173638585cc90971c7c815406d80da5542424c6e924791b2e37486ca908b1a0c48247a18f42538a420c38b2a2920a62cc885a904f198c5e9482589821dca3fec9ed1ea91fe61208245042656ea3f9c4651731192e220852b0c964f4a3f4c05b25211f9e07881e887b30a94ad043cf879e0f6439c47e188d217b44958b988fbb116c51747db85fe09a23ecc3fd25cd1b162cc841b0d891f1ea81936925ed1f1645c88192b211f0637f89988f730dec7d7943e8f6f16bc9db46478642191ca8a47a78b3645123d1c59b295d003e262800e84371bc410d411987161dac08c424780be091a3acc09500ca03bca6941b5836e06d480e46a98b961e8c2c48585039e1b5c3ac467f81d6) (ReplayFast.packedGroup 6 0x57ca338ada810715442a780730a8e01bc1c4873102a62d5c5878b55148a1c2c2e08755065a0e3c0be808324fe230c41983c902be519457d40838dee020a0bec9af0dee24dc5a941538ba607ac5af8a47162205f40a989ae83d7164c0f5843b163107ae16781eb01890b3ea5888f283d70cb42c985d31cba3b3409b813502661c2c2e0875511e223b4520838f016222e4461880310be20cc19d846307920f1c20880f9103207761b28363032a08143bd40b1a53a020e49b883e80e7151c2a8806f07162c8c5908b2b15be28fc2c9913680df0e241c5806f016201cc2a3808303ba2cb45958b0915be28fc1968541283d07762a98072810701cc2a983890a8e24ac0c985d3071602c42b5808303d6046c0ee8429026a07f45ab41eb810601cc2a983891256064c2e9838b016215ac08d81eb03bb2bc456e891d12324bdc1ca894b0f8e230ca6084bd03ba078441987a505c64df20f5c389071602c4039892b0326020c287941f03fa05261958af28237294451c81fd1479020e037838900e6151c2a9854f12560e2c058808316e90316aef8a4e8107050c1dc83551932293c80590f920f20b3c0b090cd1ca63c22039c38b071201bc04180730e1a03140f5834d0e3e0eec0a4811b0d422bcc58b8399277e175432e8549161505261a6838b0712020c03781eb02922c221ddc34d07160e24041806f03d62c4c3488afe869b0e2c1c480b116d20e2c1c480b1165a0e2c1c4856b010601bc05880730de607ac1a680c716350d365788b2d16362c1c391832d277e26bc1a68eb7190651920f5c0b116ea2d9c39b8aef165615ac0f58b1907762c12062c0730e1a1bcc037838b0712020c28980b1018a1cdc1e5855f2c2e2cac58c86931609157e38f855f0b2e49ba2afcb0f16421aac804451387122c4c0398389071601bc04180b10de61c340628b6716ca2bfcae38ab8818b2da45ba80c505931c8c58d40c595e219345ab407380de0e2c1c480b10106140c39b80730b0e16ac06282c916ea3a6c0588af116d22c6c5968b570e46165c326889d1f7e396482086bb11b608945b990e3260a144a164c0c50e6e01cca15806f07160e240588083059215343728b6916362cb452887230abe120c5a5450f96362c1c27cc32d0df23e42164c0b116e90316039806f071603141648b2a83d707ac58c42c98e6e140c1c4806f0b0e16ac58c856b03d72bbc1648b04818b03141c58389161203141c581498d222bd2062c7370a0601cc2c385ab071203140a4894b18750526062838901061a8456e40c58e6e0e2406281490d564a9c57941498e6e140c03985870b56252c1c48b12818b020c80440738712020c28187372a86064c03985ab0b86171c0a48581034e009427c86e50a1e1c7c0f5889d11b652ec34480c483d70e2c1c480830e6e07ac5748b13164a48b49bd953883d7140c2cc85b3163e0d142939361081a2c9c07081eb0d12463c59445b38b2e16cc56e8ae51166153451c45b38b32140c355961b161a149c9b0840d162a03840f58689231e2c5a287c4f90e6a140c1c480730b8e24d437085f502920e2c05880830e6e143c94c8b690b2e2d5c2a4852726c22cf42068b6f0cc652fa287c389071602c458d8389071602c4596838b071202c42878af08a271854482450f8e46020c1c58389016213e437288c9102e064c06389a689f30e24037838b01622dd41c480730b56064c037838b010613e42a68b1916562bbc4f492d516cd13e638f8e9b2c2e227446488db102e2c6459583950d7a54aa1e5caef02362bc2039c5030e6e0e2487c85450e6a01cc0d08469270e181453a8337043e54d21ddc6950d250d361a686f924fe22e440c83bb1636270459643bb91524a9c584434d95e62c1c0fe8af485db0e44ac8411b95ba1a8456f40738a061cdc2c2838921f2151426380732a861cd449a8469270e403c062c73105d902c639b8731018901be1c4838b0e6e1cc4383855100de17141a687ec80df0e240588083071601bc56e838b0712020c058806f0a961bacb0d8b1b1612249c589871f119248544068af306562554287839924da2ab42d885b304064b9412a92be80df1c8c2a5806f252e2bc4574891d15ca2b7c1ca86e907764b9491488c91156203c46d81e3102e219456d833112aa1bf4785920b069616c4174811b088d01be2a5856b0ab21bac391806f167e2c845a7855f148901be19686eb0e462d0c7df88c90e564a041e58817106604cc41f81351d9a1bec51f839509f24df4a8181b700dd02c62aa80b087970cb43748fbf0e564a041128833026a3b349828a3f28fe540c117852887771ba4850889c858f3f8c7659046816315442a587070a061cdcaa183890e6a4c64abf84830b56171c49a81a707961b8400e85ff06c2286416380b1033e19ea1a2cb210b2e2c92176d2c90d6907f67bb953881070e241c587370e62020c062c5c507761fb2041c08303fa0e241c583450a260314063c39127610316150838b071207f4041834510120cb428983b90e6e243c2b588cd03b61f142e9892b21ba16f42a8855303260d540a189a7059e41e48e5900b103628cc0d987fd018e22ec0628f9b25ee0bb42508ca48f8b020c3e28b4f0106144c46687c516ae0e2c1c481fd068a078c5228afb0ab21a445aa47c5919a20241c5838903fa020c1a287290ad62234ac08559065a)) (q (ReplayFast.packedGroup 6 0x2db455f865b0e850ef61dd89310712022c58c872300e601bc9aa827b077a08947df43bb9262022c13d83891632081c0ab8b710796089455f8e2b100220341dd43cb9262022c1e58b6d077b0ef4432808b126201bc2088b5e87970ef4432806f1262022c5af84f300e62d9c34088a321aa2d221dec81312620e240458b19040e055c5b88abf077756b458243558df616bc94342cf8e960f22103c06f07162c8c1c5808b059e081c59542cf81160e2c595838b071209ec58485591d860b3a172c86711e509ee498808b15dd055e037827b01162d7c0ab8559148d055e037827b156e022c5af855516660e2c591807316b22b9c1c48b11065a05740f1807d03f2055c5ad822f100a0e4457e415782ba1554982854b028608d40ab8e7084f70e2c1c48073011609ec1dd859105ca07e41de8b19160a293c1aa839103c64a3487e883107722204a4285d8877b1cc41c5827b0e1a539a1ddcb1315d22d9c524854b169e04d4167427b80e6022c13d855916cd09ee04588cb07160e2404582e50ab22afc4b283530f422c64582839107722dd48e685af29aa09ec7e042e59656156457a8adf147e5334103c54b1641077637c94dc829351649ac408b83ba022c0a493591016230c10384f924222aaa103c1dd0292022c27c82070a922bda146caf90d022c02103c08b03ba01bc03991391cba052427c8afa83bf1b9474241498712077404581df1172200c0a4833c83bf483c57941dd923601bc573891f00e62ba41c48add07162b7c99f808b0e1e10a4578870b040e07e451c835b03c6077c0ee420780de2b9c0458adb241e22e442f88f30a9a2b920efcfd90a92050a0eec3cb2a9a077462b8669171d022e0ef808b15b5077e045838b03be2bd20f2c6f70cbe1c420efc1df0a92022c0f28afa83fb21f441681e3077a4a320f2c1df011604d42ab8a3a83bf0a34196806f07760f54099820705ca0e543e3894b25ee16c40fe842903be079445c88c3012e066c4a2881910664ba41b195c526f90b9659e8b6109e60b945b7843b0cd22b0221dc7171dca22e4112885f0823118c206862a85cb198c32a88a2840f01bc0458afd07aa04dc099806f00e60b942a69139051a0cb4391808b09e610ec38b8ee51cb222e4112881910be2434231840d0c2e143c2088415040e2c0c58085fd0c51081e38b822511721b9415086f7115a17d4103862912a61dd4343450f8c562cda21dc00908761e8459c865f156110ee32e866900121e8455e44298b5e252a1eac2e50a9a022c57d43cb8e2e2304440873129020ef64b085d887770b942a68073169e01cc172854d166a01bc89c828d065a1c8c5ac83bb0e2e396445c885f08c63b9420682250c2e18ac5b143bb8cd22ae2172c28d0e461b9403782e5077622cc0f183bd079616441ea83c9241a5204972882f1062184c45d8881166e2dbc2ec929d0b5624dc5b543d591660e3c1ea871724fe1bdc2148663167a205459c442996de20545b543d583c6281a1e5cb3316b62d843319483071e0be21dec3bb05ca04c4039806f077a0f2c89c85910b324d845a043cb83c61bdc99943bd83c6022c098870f00e601bc2b48b0315fa1cdc27d8527071601cc0fc806f071217f41ad95450ac61c6c4638533214a44142b7943522050eee0458a3a85cb01cc0458afe851b0e24579808b851a022c037838900e6583c5888add26061c842798fb9277e103430b914d044a2c542fa8628851b0e2c1c4808b161201bc039960f0e622c4c587854d147a483c0f188c11d6e3dd4440838f1636176438595c90b560f52045c07300de0e2c14693110e461be40458b2315be13cc7dc93bf229a49fc112860f0bea22e4593885f274a18a2045c38b051a2c8439b838b02621be4039828d24fe22e43728731071201bc045873d0bea22dc90a84fb0a4e0b945928b230162551c59642e58d3248ac33b408b8262022c172838f073a0eec2a682f92b010eee1c782f91299022e37c927f11822204988808b19e233bc2ec936d165a06b634c85ab20fd022e37c927f1182220445c88190e1e15342a481f906aa0eecac888a9214a0e3c0d681ab1dda007406995c901161c6c54243bba6222c94591856d0bb10b961988b210a9a51940af8a3e851b0cc437c82a10722483c75b9465117222dc8028819101a1ecc9058349263e0b94104828c869b0e44198920f1d6e519445c88c302be06dc0889005103220cc983920b2b220f1c3e6809905ba320c07c84470b5a07a20f5d2f520090786265848883bb197c5c3419786060ef20a9c1530c4906562ef8b5682fb0a5433d4153a5ae08f4315411b99f652b2063c0b127ed01ce2a980728163031c596839d15e9020e077946e80e7174c0378389054215442a7854700e6020c39d80b102fa1bd493f81531172230c5238a45147a23c44768a410236206442f8833059e118c09b832d072a19d43e3937d032e104407c81dc82fb2d7c0628b55059e2c620a9c6f524fe22e4401853f02a6584421d8b0e82a71bd493f88c3106622e440c8803065a0e549ac81fd0f8e252c9be8363298204d40ab819503c216d41718205127a1dda058cae715de2b9457086f524fe22e442f8463082a138c571408380e6151c2a7855100de0e24398808315ce2bc45778ae515ba2b8438585c10eaa02c438a86f7126e2bb2058ca3901620e3c46188330792) (q (ReplayFast.packedGroup 6 0xa0611689010616224c3f1828082830dac3c185cd02821c0c1d9946b10f20ed427380ea86d71aa43c181410e061bb43ae869911aa21e4350908f06d61232350c75d11aa16a439c401980321a822e0c0190b811dde00c87768d2300643484509803214223d2c0190f49115600c84548f7b00643de47e980321fa20a9c01902a5046e00c811a801f006400747b980321ee230fc0190c3d01ee00c807a825f0064097419f8032067a233c01908cd279e00c930a93c7006498449c180322fda4dbc0192c31261600c8984935f006476349a78032567a4ccc0192b61263e00c945e92f70064aa4496d8032552a4b0c01912d9254e00c92c2929b0064ab6494b803254621d4c0190751135600c84d4927b0064a1f4935803242ba498c01926f1248600c93de923f0064a03491b8032283248cc0192591243e00c9222921700648e14171803205c2044c0190111241600c941491ff006493940eb803203aa01bc019006d140600c85008f072cec00c81410e160ecc2e686a90f0651ac8f388788f071e0c67e8b3711fe1a0459748d38d320a6446948ff91561f4c45d920f15ed23f632b87a116711aa62a8814111fa282400c86a891fb2cdc2718b2f0836403447e48d3891a1d42354ce09256e0ed427692c28cff106c543424d80321a64a358483049a22cc354829509ce19fa459c69909060934a4d82210daa0bec43c489f8d062482362c70b11a5050646781408d771a642df88b3119250a436b89bd279e55f2106c597166907ee2cd841b0d8a1ae435d8fbd0419050600c814103f63f242e684e708cd20ae11785f7065643b476841fb96622c2c4158b33163a13cc3c18b3711562b8459c81fb15ed20ae00c954d102a036498941fb8bee0cb41c886ff21da227c400882b103640ec83d83c7079207ec1b148fda9d22ce23cfc01913961a6439e925909ce135c24f95490f3e19da454c6831595184630b86111dc91cf600c946b0d321d7436686cf10f21d444de957103ae0bec9e0460d8d324ada272c73d0c1a118a0a0c14109ca1c0c376875d0d3251ac43c908f07620ebc24684071d7216a441bc01924c1101e17d8221080e20da272c1410e061a6443c908f03ae4f2c246cd69115226f20a0cb2f02820064a3585cd08ce0c9413d43e58cca195c5db41418f0622ac0a08d151a16345c27286810b361f4c45d886107c9050624686810b2a23f43c188ab11fe344c395881f120a344449b95b3102a54d42d58477071e0a0c0a086c906c52416455936491ff123420d86810b2a1e0c45586a308ee4902351c0190d321d7413d946b0d4619dc044879f8daa21e2246c8fd0f06343c6728d1b091a1e7c68c448d8b2a23fc246865f1769123634c84f30b2a1d74a3a88b91032217c4358463091a15c42d587510daa26f48148c9c91ff09ec18295d5193923f66648cc7198a106c340915c91e7049c9a2479fab9e17b43cf44078dae101c2bf8dee91df0e2c1f848eda3f647e42b790d6886700642ff84830cfa0a743e28509086636a23e2c0192afe068c98c84830b42138c27387c5033e0a6c33d48eb803255fc98c848306f219ec273817091c70a649878026915722ac38f8b3c91b302f482680570c5522ae45588cf8eba2352466cd1319fe346a465c0190a1255bc01b48c98b3a16fc36d86d50b0a19bc45948c78032408a353c6a711f922ce2df93fc91571c8459948a98c0e55d2451c70b2596546c9c3488d8b8a39a22eed2930bb90506390922681bf0de40d540198032155474540d187ea1072012c135135d0066745854909d2155c06f80d103ee23bc0128019028223fa442c59d203121f62cf936690cf15ac24441dd86560772418c0c101011b1634086c490271a042fb92489013526c36d9318900b0a741c147fd8dc20decace4455870e0eb4a2084548f8f1f1c3fe8d3b0cce34723fec6610cb6346a3e3cbb917aa19645ec46538dba1b6436f8653299e44d23e2c4d709ce2612140c65b05011ef637794171d8d180e30182110c4d1e9638583b30eba0bcc35a8751076a4fea233c4672a920bca3c6c3911332518c0f2477bac262d8a3bbc09f1d291d2e396873507e11c5626391268d7b4c1421e457f8afe132420346ab87120df2350c5010a4d1a5634a9093096a425234ac4b90966426a349d079078a41b2348c6e10a13142c28480368d0f014412244cb804e132c95c465580ae0912326c5991571183e38f872319c5177eab0953d07a9176630482970cf117561c485c385320b522e0c0a112150dde0e78377126916d66828d210832349a063c0f704fe25ec8ca40b1818e02c458d40738bee08bc03945b38de21e322b6c38706f9157e90792171e1515062a08abf0cae2af22a0c65b0cca2dc229fc1b70382411a289d1130a1f2e4c27cc22d045e2faa21dcb550b362d22214c7bd000110460e981c71ef64b421eac03d01ea059403f43bd88ba0ef21e5c09905ba4c721dec5f9008257b21ddc099012a3e2a13dc75d1109054e0a98cfb215d081e14c89fe835b1b6436e864e82af055c69486851835055e34186811825022e3418681181d01ce32d861c80df0e24398806f00e6022c103893126aa2d9c0ab8b5516be2c642a68a4f03c609ec418888126da17640d68b7484f7078c9469503071e0be45ba415792620e240458b190e4601cc0ab8b7100de4d5413d83bb077a) (ReplayFast.packedGroup 6 0x1d7434c870b119e101a64cc75d0d32101e2038750990b2b342c98ace946f103426949cf990a273c51b4c978d2e1814a484c958506064c35741e39656078c5b34c8d9a561a1460e4c838e3e1c8469c4c818dce5262425cce71a3e212c6504a938b561a244044a8f8b3646721bec37d077e2a261be81cf07050b1e1638a931d0d08862208221006a320a33fca890cfe2a3a2dacc77190219742da4c8baa3614cc2f74c659d7e319487f4c8981d23e4a642ccdb19ea0e446574c838c0e317a640c65d0cc634c263bcc771a66105420c8d2898ef105c20c8d2298cb117488044578dce3f1a110c457293a1104074822098bf542433b4481890219f25e3d2f30e212a5637c8bc6951b54d42204a8b95162a542d78a8c98af12e45dc47f3821a1fca62ac56f1e590b1e163816502c63f32626c661157d3126220949d264d158e3028562988b00cc21e400f87e2003c1f44a939d963a8244fc697113e54d22d1c5a324ad18be31786310c664772317d1650c5e45b2548c6790cf6028c4634a7d80ba10f22f3c5e7262929de52e8a91152629f453b95c7152901fe16f807e9877127c777407f81ee09cc18b93a700fd30be06a80e503ed304e01e803b000107b607a81ec981f041c0484c0d81d24caa45ec3c5117a415a605cae70b262b92604c279179d301e3408e8e97ef3a345624bef86021d4a5edc711073f22e445d888b073d139642f84e497b309642189605047a00621d9c06f07660b5e050809d05ad0ece037870b0b9a27c41d989192bde03aa384c04d1dc11656571859515cd0dde38483770dc10c663ff831897a708bc83d4bd1a7862b62471c5fd0ac521de8708ae08f8f1bacaae43e587ca1f1a3c6c6f70f190f6607783d8833b1adc0ce43778db20dda06fc1cf01bd1dc61c488e2884f180421344ff89fe21da0c0c1810ee1098e1318678873f1b9c1cf4bcf80ca4aca4a6c06528011ee6b10894c86e30dc43dc428b8b220a2a5e3c5970e2526de04e89b6922706ec4894849882a21225dcc45f2b2d01ee050807a833b1c940ce44d38b42134a5dbc0f91d112ed63918fbe934f58244d3498fa882263a525cb271496078c5b143778dbe0ddcabe4a978832105c54b42cb91ee1a0c29e40b9859602e25a9cb530b2e2d9251fca3f16a52ece572859b15c5022604487509753073c9634ba78b9e41fa5d0c6f90dee32c25c3c1a314f2162436f952c94f3068c2c5495394f22f42329c6d30ca50bce3ae95c912a60bca5b9c4eb08cd27c61da89f0968f1be46174b4396862e9c32b8ba89687199432f8cdc9683442c57d464d8c9a2aca594cb510b362d124fec38713f92c8657c859915fd2c7e57d859b15f129fe53f8ab495331c347eb4971953225c45e345b5882a16d207ec0fd05a91d7e82293b286ef16fc1bb875e962f15341ab4b09a97a0f02579cb5b0b2a2d123a0c6f50e812abe400880d24d92a7e5d08fb917252a7636085109533165c55c4a879f722f82537c59716d1068628481a12111157e53782d080e3483c46188330abe12f47ba94eb036e01c2505c6f9065604d47c843eb87d6198c55743eb94162cda0f7c76b07d20fac0f788fe8a371bbc311851a950b428457245c58b8a167c9c34a8388621892540c5090b0929fe2cd8ab2879b0f348f44a7b8cbe3412096c26b025929d634d94948a37146c3704197839e065a539d4bd252929be82582d494bf1b7452f4235846a55143154a458ed62912213c4270c49297ea6486269493139c26b80ea948b0e2c25494c2947f166c5a3422384460062519c59d0e7128be55d8a258cbe2daa511c26b28a20b4250fc76b098a1ac4275877707d9286650c8bd70cbe34f250cc6570cca2f6a469c035053d0f9641383e5104e234c5da4221844219ea50ac4ef24ba04341f345d181a6035c2e846478716191a509c6f109fa1b8226cc4d909d603aa506c2d10caa0b52505c669157528265738a078dea16442d7947a94030e24aaa420d841a2cc24fec3a9131d27be47e8b3a91ab16bc19586f90dca551c46a901d11b6184c82f48fd91fa2cdc5858ae110fe2ac24f6d54726da27061c781db2735139627984e483eb1c340fa48fd82822cf2454c4870ced205e1ce9215102e22942d588a92b2123562d78e7c9153064c2f7489fab0e4f4a350c879075e0ec427389c0880f1d7434c840710f105060a0854b0d41123617d848c8d432cec45486a102824c941c3889f075a205447e89ef166e1e0c45586e50fa622ec81688d513d927be1c3821a91fb22a435083ad27360e1c40a889f2c4223f459b49ed8dca22ac9b28c9e91fb0c8459c90fb044a119c07e82d88d4322a459b86a10d061a04565879f165d1a864548fc90d422cdc0a089ed15c22b2c47e8e8c93db0e1459948d59156315c9b98c0c8d4323543508b3711562bdc5658b3515c216449b948d591523f2459b81410de249642c788ab15ee23f43a448a9967623544f6889f071222a446a8a0113d31a643d2489f8eba05042d995c113d21f8c44f49e98eba0504ae085b31a061a1460587e38e161f8a46ac75d02822cdc4f688d513d2227a46ac75d0d02235459749ed966e2b84ae58ab093d30e342d948d580de16ca469c65f1a311f8e3ae88d2880f101c2464783966a166459746c58b8a1b12354c1d30a891a862a3814088cf1734233436b81fe02ea0a0c1411661)))) (q (q (ReplayFast.packedGroup 6 0x1c4c116841b0e462f7c623875118691a8634081df004a572c61141df9566077c32b86630cff2af464b8ab083bf077c53f85470c99077e55486810c0e077c206841b02622ad4555887d0e921c8455b448d919e1232303c6e517b61ae435b89688a1f3a3c287945c83f72b940fd8ae28b272a5c33f41df83be1adc36194dc8ae73a346424433ac1210ca06cc01d01b1120630384808343164c2b940d981b206822e2c70b0b89172ea3586a087631bac41543718fde232a111c09f06e103fe07f89b680c3149c0308222804b00943b086a304f61a64190831d064a279c1d8875328521b6436689050b9624fc64c44558532228448341f386560cb45ca408b8e1e0eb4b1083870ec21c2c2e6846713e2115447f835703e60fb2012c02510fe1994472808b14321eb432688e51522199432b86e52aae1a2434b889e90ff23940458abb06422154420958718211eb6012808b11ca1c3c27495570d2e0f92012c02510fe1eb45a58ac10d02572a43fc025147d1d4614c9607164232ac00e802110fa0a3436e8751266d0a3601384cb0911009604580250f5a0a3443f8b43070a3a3c5d5864c90ff0a3448793631172200c3408ab30d021eb443f8bd318fd0a36487802526c622e440c88e525363a3c472808b10aa0a0c58a95b90519243e548808a804b1eb404588551082154c4878b0d16fa168c37a8a4316fe04d40128fa7045e2e925bfcccd10fe2ef25becb0d01161eb42d186811687572c53f8e8e961b022c3d688551082154c48788e50b4651fc77f8b14921f1c3c1498357130e07c426d890e94332864579c6972aad2a7620d8c6e8f5b1eb457845a38de2168a548c32104a5227e5a18bc3173e1a0495047ad8f5a022c44f86570cca555c34b8b8e913f022c44f87ac944f0e3c3448a00913f289c94b889e944f0e2c10d8bb3113f301c57148238d12208a3d6c8e515d5022e04587a78c0a227a35fca271ff50bfe56c82ff0d7e2bc217fc8b905fd13e67468c6e85ff1c447468e56849f58545d9408b91ca1c3c0458a1907ca13a412782ff0c9a1c7c55d8657171e4dcc5cf42ff96fa195c5bf424f8e3e239437286650cbe4a6c60c8d270d0a1f4c93a82fe811723943d6808b049e2e0c5eb8e8d1725093e3268cc081174bcc472808b1522093c27c90fb18f63a3460f424f98f232cc5f98c1c81174d8c45c88030f5a022c3d38b0c8117022c472824e8117022c4728a9d15e52eae74795cb18b92c3674795cb252d2bce3789204953b4d8c45c88030e3e1b942c78a9d0f4e227254ed3631172200c7478ad30d0a31849e18ca2947f23945b747ad8a8e022a17fc6650cbe306463a93c31961022e47282ff01151e9e3418af30d021eb2045d0530116414c97987111172200c65d8a3f1d1e1e9a51fccc7168a1a0c57987ad97a62f8a3d3c88b0f5a2dbc3d384f9277234b241fcdc11bbe09bc6ac439f947e32f217fc70f11ca0bfc1cf47ef813e028c2c4439f8aa60d5c2a984e902860f948a0901123a651fc4fc822d08950bfe47284370ed613a454e839f070e1c3c1ab92f311ca414c17f808b11ca42a4a7b840d0e2222e444584732022276ca3f883f161a38f21cfc43709d24bcc829808b20a61c4421b840d073e2eac3f78a908117286438f926f198a331c045865f1a4d2a764728557086d0e7e45c86e5153a3a3c1cf8d34998f1a043428ad29503252c5404a038d12280a53ac5ff0cfa29d44ff4a9d90be2a725d5ca7f161a2eaa1b4c33106d1118e66b846319a1304607d80cc85931be43898e8f05912ffe34c89fe97f30eb417c4bf3a8b24f0a5d5ce8f1cb21c8c5d54bf19cae1c4a131c3890532098a5bcd38301052c86b03805904392c7e0e880ea961b2acc3428aa6953b2a7444e4a338eda28ca579c6810d062fc251fc6810d062de23f7c24f26c622e440c86f50e3e1fbc3898af3147e2c7c2a38b20947f1c7c37a871326c622e440c95b92b8e0a0c2a49535147d2bce2a78b0c8fdf1a043418bf917e256e4ae382832a6a3042127d363116e1bd438f87ef0e262ffc1278bf30d0a328a127c39d049d1fbe5798b151652205c580424fa6c622dc40688b91032229c80e84bd0dea571c19895b906920a0c12795350fde1a146934bff999e1a145ff4cc5811632f2660c6f50e3e4d8c38988b9197a47cc3408b78997f09b4aad4cbd96fa1a145e047ad9a6e34d43d68bcc961b583458647ad9202305a003c0a10012027400342d3923209ea003c007019a0b4a2a2c17b0a891d4649281a88e8f1d1c45440b980ae02e2246c6990eba1c2c17c87ad091a1d4265dcabb15722ad40fd8ab29193035418d82fb0abe12b416a437789fa23241bb4cb5845a115a409c41b1025099e301826685ff23e413482ff196932e608684ee97f71c843918bfa996f120c8994cb5985e0fb2654c303118d31de36a86d71952231a466cc7711993276373917e97df0bfc17947ad8eba1a643d68878858713ec2a482c284cb0994a898bee99331a8c64c8c9d0daa26f23aacdf30ea932be3ae8738995b19e433d860709111d569a287549957581c02a821c8f5b1eb43a84c8d88523f9a2fac5f525c52fb60cf867895232fb464648c79eda34042c348a99522028446388a9006d32a618182fb0cf132862fa8c5e993f29bc5ab4c9585da32549054c9d84f6548401a95168d8b167c2a486c4880f) (q (ReplayFast.packedGroup 6 0x9340a4855b02fe067430581dd07120a640dc8f5f09024bcc38888b711864854419837700e22c1cafe8b2d044a068610e86a3016624f2038c14925e61c4445b921507120a841c68339116e48540388b4d27022bea038c8b7242a22e4435880300e216bc27981a10dba1a82038cafd128a25245ae8f0b17a625543468070867344e4747871f0e2222e489c8aff16b22d945a795fd0bee13cc30b8338871b2c8c59285af2b7e289c80e43778292182c1a6caf110660a641c48adf069a2b6c9c08ae6869b30ac78594eb0d120c142ca42ff81622b6caa38ae683bb093466c855b227205fc0ce84df05fe077458387171cb21be422841dd8c1623f49b188b910be0ddc9b188c1110222e442f91391d1e01bc1c685d7140e2bf431c834d03b90e369b188c3106622e442f880329e60cec30882250ea6118a1bbc14916463c945038cf085ff182c47e8e570e2222e442f82ff14122bc217fcc711e4a31a2126c55b033a05fc126817d89061684011850328564c640e886ad02fa2922126c55b033a05fc2d0802300de0b32106cf0b152625520fdc29906f905fe0ce814903f61d740bf85b3071a51ac4f4417f833a137c126819d03f61c14305814102fe1c5c45c885f041a2b14afe860b088908365f28f2517cd05fe89c868302fe0832126c60d03f50836341871106ee3a3445c91f30c0e1c8420c8c6683f70bfc0ce81fb029208342ad87111172093427c814909e113e62d3802309fa4c642d5901d0f8a14f2126c71f0b4e222c34193b523e64cfc01184fd0f8a09320fdc19d09be07ea278cac515922b445678ac305970e6446a41fb841a156c38888b903f62b6434184f9167a29bc8e241fb841a156c38888b910be07ec1658acd15963c9456742cb829206742ad85a1004607ec2788e8f0c160b2c28187c485970e341658517203a1ab42d5880889e305241a28b41254e2b420fdc71f0d064ed40fd420d8dea1be435d8e56829305243318009033a182c106876b0642555c26f84d709ce1a7447e83a905321ee2106c149041a182c0ce866309a7137c0a0420d8292198c0ce860b0ab60834992854911f908360a486650cc6067410684df177508360a484d30cc6083497b8e5b11721a0c3098803158a41ec5f044e58cc6182c47e84d389be06720fdca8517e105260fd86f1029206742d391ea83f705240ce879f033a272c19081fb0532175424093eb0166135c4fe41fb833a138c1c5876b13960b3466c81fb22722c1c37c874903f61c44228c8b90dce2c6c5ab8b0709ca2d82166c5a1090649f436886cf0b0a4224a4d81d105931a74524424d8b4e13f424184d308a210340188ca10c310526164850f0ab6067499282ab0b4e1b6c12685cb0d321b5c36a86f309ce19dc33c847f050625eca1485ab059a15cc24e84f1026251ec0a48bfc859b0b34182827a8db707ec36d450f833a143c38585ca8a1f07ec57842c983f60b242ad850f03f62fe436dce8d15b1143e5428bf90e2e22e42878beb0e4a47ca164c1fb0ab60b2235dce8d17e90b2636d8bf7059244e437c86e71d1a1c445fd8ac7159a2b3c45c84e50e910b260ce86bb049a2d5c5838a6f05911b6e5618add15b62b9457486830e462a5235dc683049a2b62350d5bf140642ca33fc483004e1dc436d88ea8c732c447928b0e8beb0a6495a84cb27d60ea22b9cacf0b222b420fdc7a7033a1dac0fd838b0a2e0c842ad93631172206440185730bea57f45e9822510aa094c14195b9155917d657e8a0715fd15ce0ce876b0716145c2d9832126c622fc44b85730bea281c63493631172217c7928a0718a517d63058c73171217dcae3863918721a2414c85958bb228322b9cc2b140e30a228bd27d0da21b3c28b41fb8ab64d8c45c871f033a1b9c30581fb113a15cc22292668ae74d8c45c888b267e2a1427e8517264a17d4269455b89c6067228bd49b26321a2428b43778ae6302a0fdc60b0d062b1456181df888a57f20cec1df049e08940ce868121f6572c3d38abc833b06743328681049e089487d87a7171d06762ad8af115b61be434081fb049e08940ce8377252e1c4a1bbc6f1049e089487d945d15da0ddc2ca41fb83f61834574455b8ab619943318681049e089487d867e8ab7093c112868126c622e44458621082e1cec933945b0d422b842ad9296849f23941278407168912364708f0a880f205c41586bb004a101c3a8848d049e239494d87a4880f093c472929b0f4a1bc4472824f12b2101a3d2ce5b16dd101e34c87a5080d20ae2a388178d7623941278b2915d62c049df8e5b0e422dbc4678b5a8ea73c0481f937c8d771aec12788e5198e01bc3a98b01241e22e446188191066575c58a81b9145d1eb632f8aba8ea701bc58087171172230c40c88332bae2c5412982990d460c1436e94eb137a2dba35dc02511ca093c59346a3a56a43a412946a18d022ecc7478a9d0c0d093e12781df83be199457c86f90e2222e44018bd315c5093e0ef80250d02572c351824f252e1aec2ca424f8d461a040ef86a12b961994127859515b62bc49b18399116e230c40b883315ba51dc3a88ac28d471a040ef86650c0e106ca2e95cb004a1c3c1a986a31c461d22351ce8f11ca268c6198bdd184e1d4461087230e261e845a346a183be0094350961515bd1a8634081df2b961a8437c81df0d021994012945d0c0e) (ReplayFast.packedGroup 6 0x459ca45858109aa13842e8887508811aee09187e88d470254770806527161e5c8ac86a1a83644821dbc10b21ce0edc232c1b7036645a42999058876f0edc8b284bb021a456417181071dc204047c0803b012a042c07680d308ca2f3c347c15d0d1d11960838ee1021a21ec8ac43b7821a456417181071dc204047c0803b012a042c87380ed01ae033c6e8846507fa494c29785370a5645a482c8757097a06dc5e784472262043c92283b68d1f439c770875702ca4e7c7fa46038c06503a294c529123d10ce6bb873884a308aca44417f8b1e05fc3bd80712c2e3b041288a8512e205fc3bd8b4117a6201c44789010f4e2d4a0bfc17f20a61bbc89c858f240a1daca618cb711c90d1611288e482ff1a3c64f8b4120a644e41a285ff02fe10ccb0d468fa0a61c1489c425180de0942332c0332b1a21f4244465790ee2cc2326c16116f119060c681f88b870c841c59557098a0ea408085c285270a4c16a45918b221eda31cc71f24c9124ea3f8071018912466128c58861b1604aba42858f36124424984b5013603c49b7940503ce089c142830d243d18d61fb848f07421866a7080a886ef0ddc6464611803e568a306d04902ca3f3a227c5f9089e475431a91628c1736a412145f5970217d4ad4937117d1181e3b586b486630cb41988b848beb2f54ad48c1a8bbb075c48f42638bfe0a643158263002a2c822e3c6fd069253bc452450f8b2e04d40fe880310be143a2bfc39d0f81143e19e86c92369132e1c38299064221542ea8a0d11ea094c02b8217066649a430f84cb0bea5292246c389053244aa214c11119210ac6784916104ee473213ace8116ad038e2ff8da901c613a42a3889a81c736a423780e2842b08543be41a7a85e1ad2071c8e50fd6240c07141498292069c79482751dcd069e13f8273230105268de8f0304ee456a071cda907fe12fc37785ff11ca525444d84fd085217bc26992530de61b64277810d020e0404076925d297a1c1c0a480310402084c11d81a70ada0d4c282848d0a1e038c15891db220e24ec8f191ab097206dc4b592248563038c1588f11220a45a48ec8fa10076271c6c242b181c6070c1588efd234e315c8ac42b1891a15fc25c85c7012a0ac491245c79f022ee472f42b18c9a0a9455f82b11bd24c5a2bfd1931b4e3e72287d1cb1e12471c8d29161239a12e4287414985f21bbc2ff8da911ca12fca4a889b09fa10a42f784d30e0e1c341ff925309de0434083925d13c6153408f8125034a0d5c282871b14ee29a45338a5914ca295c32e839d0292229a269c6e1248a04ac4f14429897e028c2ff85c711ae177427781071b52239402f86ef097e525405183ff0bfe171c17c85dd11ae49743f582bf1136269c2bf85310a9a542c4d785330a46181c214939b06b6141438d84f90c9a134a303c6ef291d17763b48929106d171e25f8da90b8e525207ed39b071603f22ebc30104d2194c32045cb80d6026c259931c811f1554048808f01a600740ad4089811221e22cad3370dba009a2b9c5ff08550eae374910c83f70e24377867f0bfe081c14c8ead0902263c49e8303266e24940fd87b10755156e37590608a7b01bc63e82d88a5303547b54517917222dc43592150d4103ce07983ca8a1f03dc16f8bb889ff34ac651839919d513e65cb8ba289e3561c06644e5803a3112269c52914c2177452d448d80ca01ac786447fa2ca12e48b440fd81fa157a231c5a11d711156241950488a3434c9ba442989fa1bc493d93fe876f017c01b43b58bfe526a1c6c21102590cfe19f8620862708c4347425186262b42107c251041d0dde0008429055e3ffa19cc33914a608bc535417782ee13fa1a6c41918b50b36341834c82fb01bc0be82cc869b08c422b433984622952165c23105950c4e2cb8acc85971b9c16542ff803600bc21e84ae85a7491401b42cb8fa64e4422b4253806a3af2111c241004907763418cb4833b3e1c31a8fb2829347bc31a917480e301c4331819d0c16134c0ee819d04461a5c0dc84e3192e0522126c6e70d0608c490f414982920674302949b00e2198c1268af715c22cf459982cb166909364558c43191e301498893728447067426f80710cae198c59c41dd89ca01c20bfcc952936207c344848c81ff0e2414c8253043a120404e80b3127a263c64480fe80e306740bf807128d61d740ee8389053211546b483b508fe0b4a0eec19d029201c40bf873d01631d7434c806f05f22e9c65788c9076d01c60bf8149033a182c2ad824d00e21bc42d381dd016206e49798711116e4854111838f05fe0c4c3c0830504a60894afe8afd160e0d54581431382fe156c12680710c1606740a481dd01620bfc37885a704460e3c0dc92f30e2222e4401831319362f4c5d74313a03a16bc59142ff833a052437885a704460e3c0dc92f30e2222e440182ff0f020c1412982252bfa2bfa111c29909020e2450092b50702179411142ff99262f4c5d640b18c1605240bf855b049a077403882ff16d22cb40a480b12906153452842ff82920a8417f831301624074a4185af0a9a291a189d363116e48540a480b11646551c57a42ffa6c6230c41988b9100605244e794f3203a229c19d84bd045e2c941e383c901f20b8c0db90a706263c043fb89df13ba220a0eece570e2222dc4619215069a395c38888b7242a2ba417f8af080e3))) (q (ReplayFast.packedGroup 6 0x66c1ec902e83ab45941438ee101ea01147fa803d216e06c425f803b010607a42e984ef08b211bc04091630f124cc441e92f505ea4e742fc905903aa11fa143d0b7097e020c23a8a1b09de45a4143911b1f010d7e0228ff5091612848e78f8085eb020c4f384bf008a3fd43e187f507be456449082f506bd0f7e0d8808313ce0bdc8b6803b077a458417d83df22ca101423486790c0a3eda1efc1b1012e01ac25d800c85ef00ec17b830322b20ef48b043d98ad648aa1dec0f927e90d0e2e983430be2439a1a1c095097201ac0228ff50076020c0db80f11e5e07a416d87cd13ce4c1c0e68f5520b10a1e0228ff50086025425c806b0ba600ec08981bd0be2439c07887e707de3cbc3e582a105b64b740cd87f50ad60d74143951711a64542188d56920b10ace2b7949282ef073c8b04045808a154c0554123a2a20f648ac40d790b603bc703404582ee020c02284a10621011602282491dc101167c08045023e42dc09184590076216c3c492f5023a035a022c075008a0acc3d789da85670d0c8b18123008a1ebc8b584591f02448430a84df049e0aca0bbd1670686458c0918459007609242348ee122ca12cc067817707790ede07d8f8087433b8401d808510b605da1a1c46f02450726af58f80830b134407541779f0214149b589da8247048c0228ed8829f020c245848f297a1fac4f391668247048c8b180450ad221cc0c2816f21ce3b8482c8177029e06060388b3a82ef01142b481851dc2048c322414f808203d401d808301021e243c5883d25ea20e40a78013083e122c5cc950122ca11fc2fc413f86562abc4c4412589162e62091c123008a28c2091c11d20b2047c85b803b273a1ecc3cb804524d6122c272812522ca048c2b48873030a439c77080f50956409c7c041238076020c6e885590e0e553c0918ee10c4645ac4ed845f14b9049602e80451ba24cd45188121024a17f4762412587fa312206bd39d20b1011601d8083008a148c06b8549173213bca809169109a0924817854d0b9a2a2a087d56322c9035e0228083097e152427740d1855e2de2022c48b0a1a00ec0418dd10492148c77091630082153402280d722ca40bc068883b0f26216c0408f8101ee401c8ac40d78a3a11a426081f7185e07e40e49325023205dc9298fb72b3a54d2022d16304923b8402290e6819f0fe42598e7710b5011631f80f5008200ec04087890f164bd441c80d1083a45940098537029e416201dc0cf1f02035c77080ef00ca025401d90e702ba020c2f881f70bc206bc0e49161008a1164234846f22ca11fc8b183f508924c6c98e82ef05c245b43589158808b035c770803b21ce020c0ae85f103ee071c82c81611fea07240fc8c2f019e3e046e894bd091604640c083df240a456408788b1008a0a94890942722a1043e01d90e7010605742f881f71ba207e406b8ee1038e41640b08ff503020f7c8ac81430a46458c3cc9331232a45aa06bc15d1ff1033e01d90e702ba020c77593211dc20194af591630076439c0ae81af038a072c0e481c7216e45a48b09059012e05847fa90070686456424584a101ee0b848b383f7096a4fa41d040ab8a8e050a02ac53722c900ee0ae803b1ff23b8201dc0551f0201d40ed84e122d206dc0b28ff50eae047407a815d272a546c29b916508fe049405590b722c200ec04a916900ca18d42fc9167263639e498e915105de19cc8b6405580ea076c0b28ff500aa1d5c08e815d027d02ae954916281070434080810722b23e0477083b7015621ec04140ab876e02ac8b681071dc2042c87381011f0204348ac80ed019e374406b845908ca043c7fa84d50ba219168b1863f88c245aa2e8c52324720ff402e86450c7e1af429586ba89ab3b848b280f388be45aa06bc10b21ce119407980d722ce135422740d781da04348ac81011f02042c87381071dc202ac8b683b708ca043c7fa80f308d21e2c3cb80d7019e3744202844124a614ac80781210fd21a8226ac10b21ce119407681071dc20edc3c787cf0f12019401481e7021a45641db81071dc204047c08309060e16da087c78f0f9e1e2c3cb878900ca373c6e9936f239e56f40f481e707b2166418391510ce6497c014916681e745943c492f5076e02ac8b681071dc201940808f81021a456407984b308fe459c2999059273a4cbc85b810f029903ce3c4883d266203cc8a895630ce6459a1dbc1070216034c3474125a55240ba055c1071dc204047c0803b021603b41db812522d2135481780ab010213862998756815713548b284bb024a45a4086915905c6041c770806502023e0404a810b21ce03b43c480ab110606c485b44d5824a113e2979168824b0edc086915905c61a240838ee100ca04047c0803b012a042c87380ed097a06dc5d8938b11064c6c99887970f920494817844f179e13547fa936f0616079a26ac10b21ce06dc0808f81012a041c77084bd01da04348ac82e3076e458c0328bb126621a2498d8125205e113c35180cf1ba2016c29b90590a5614d42239245021e00dc2029167230a0a84952444f820e042c29b8756824b3b8442d87570a6e113c8b240ab8f161e5c3c483b722c604348ac82e3020e3b8403281011f0200ec04a810b21ce03b426a8bb7110645840d99059024a02ac247955f22cd02ae05582a5287a454226ac0d301aa033c25d84b722ca) (q (ReplayFast.packedGroup 6 0x4164af48f8101de14bc4129169091612d40e081bd03321ecc85b92dd0565012e29b803a8093005c0aa90e68077005c87385f1002e439c01d81c7010605d40fb403ba2ca01e48b383f90966012c01d89730f6500ee03c916722ca416402580672ac611641fc84b300aa01147fa811100d6005c873809b0076020c7aa8dd9273a579c0d79169216e4584a049121009211ec4278775040a4544498923f06f217240d5406780f2459c1fc84b31cdd015682c916500f2459c0228ff500763b8401e84d500ce558a025c0451fea416403c916722ca12cc01d848b00aa458c2478f8101f63b84817804b0bf2019e4218847249a1e4c4188f5480ab459400b90e72bd63e0402a83151dc1015603c9167007603cc0674017810a06dc03c9167008a3fd401d805522c6012c00b806708b211d42348ee122ca03d404093310b95019e02a9163010a01e48b380451fea019c7c0848f239e1e643cb9307021206f48b24067802e015404281b700f2459c0228ff500ce459406085cb021e4c1c06b902e80cf005c03c9167010a12d40db809b0a6e06f482c924d00ce030ca02410f802e02140db807922ce03044c885ca8213005c03c9167010a12d40db809b00d603049c540d78e7e06c2061c0f50e11005e06180451fea01548b1804b00f2459c01d801720b2035c770853722ca40bc14240d7802e416406b91590212454417486b122d9042600b905901ae456416d805522c601e48b380451fea0284358916d05de45840e988b522ca1cfc7c0848f22d6473c90987dc81af020c17082dd05c645848a8916d014205aa00bc07922ce01548b180451fea021480280d71dc2005c7c0804d008a3fd4088807922ce12d401d845908d606ec8b240d7a49a1e3c061805522c600ec9d0916a80ab02140db81db008a3fd401d80d708b2015482c8111200a1ecc983924d257a1f343c78109018617a40f385d3246a3b840c8803d07aa04ec184850d22b215a435989168213021402a9059008a3fd408880d708b201e48b384b5036e026c01d92cd088e03d48ac88e71dc1015606b92351dc245ac22f805481af035c85b809f021207340878d951dc1043e03c9167010a01147fa803b0106019401e80f501021e2441e802905b603ac260810e821301147fa803b20b20424770803d01ea0204091c1eb0f11042603c916703aa072206bc08500f2459c0228ff50ade15ecab08ee10f86502c9838179036102e64688bb70fed021604291690a5e459405c916308b645aa05cd169098602e42f1808309de021403c91670a5e45942558f8101ae502c0bc81d481af03cc7704085810a45a2060c0f101ea1c247c040858a5e459403c9167008a02147fa40b98a5e459403c9167008a3fd422c80858a66558c05c905880f301e4060844e80f302147c0807921ce01147fa812322c6012c01d81770916066c770902f01ad030603c90e7036e02147c080451fea12fc078803b010611a429b81bd20b21ecc74187970ba60d7c27740858942021205cd24f2009021603c90e70246458c0228ff50076020c0bb84690bda11045cc887d2252154c2c9947e80f301147fa812322c6012c01d808300f23e0425f84a1104a1dcc8b2845908ea01ac770916b0212039416d80b922da39ac31787dd0976257473680c1010902e6051819e810b3b8401d931b108e4c743c980f7010a456405c89d2821312fc03c8f8109421dcc22c882522ca048c8b180a3008a3fd401d8083025e25846aa916908fe42dc82c8113037501e60aa8ee101de01147fa812322c6012c051803b010617c412b902f01ae2314245814f0542155c084807884af01147fa812322c6012c412852f091645a412b80a8837737643dd88470bf1048e0dd81231f0102d600e8335266e02d2142d5f30101095e3cc9307037b01147fa803b0a6e0c420ddc0832bf1048e23783ff008a3fd401d81bb024614bc29b916920b207047aa87b3249a1e5c3c7885b1dc2014c18a940b21ce153412b91ce837712fc24e81770ee6439a091c12308b20ffc26392530882020c6e8849d0e2a181426984ef260a151c21b4199812a01147fa803b010604440e092cd1eaa0b6c3d987770f2e473c87341238246116424e84410c0a17b42f7889a82471164041922b093a1604495950080f301147fa90b71dc200f40328113012e00ec04191630fc2459481783f5118a216c8b587890f1620f4a0e876f0f2e01e4100812322da066433786ad06ba0a24494829f22a1048e04181bd037645a48b084c91262246c09141d5a0b2005e0d980451fea044403380f10086026c01d80831b9e374c8028e830f664c1c92685d30f2e4af43e691cf027604e4245848f0a1a458c0298471087254041f99169050a005a0cdc0451fea12841af8f810f321e5c04a80f1260e075485b819b0a6e06c20eac03b273a159c82c419b808a3fd40cd85330363401482c419ba2ca01ac0228ff50076020c8b4847f036e4e2c7aa82db20b207344f34177a2ca12fc041819b02ee3b8423a8a1b09de45a41a183b682ef066c8b280f503621e243c7883d0f9e00ec04181d522c645ac3ee916d0d62119417b915913ce0ef40bb41d5897e00ec04183ff08de0c3427791690ba639920d8c0f5008a3fd401e9165007603cc040419ba2ca01147fa803b216e044c0d882871dc200f407a81d50f9a1f2c99892dd0102) (ReplayFast.packedGroup 6 0x249c1b3892c85e3011c49642bf8732025c04d857526be551a14bc2f120b502f625080bc84d3075c4c24047808e15444b14047808e258c2ac89490176247404d809724a221b443094a711e1088699e890c808f0a5c4b1804705b106762ac8a38808f011c05d850d02fe425c2d085550136025448e8933127204d420a851910c6125a05dc54b1281011e2aa876707ce0afc36380bb13a23e24023895d04421b54494826906d612144ae8097012a02640ce83bb1ec23dfc91f8a1481770afc36387670dda025c04a80990e321e9caec895d044221741b5819d07763d847bf8583017506764ae836b012a02647c7867303390eee04a86310c663ed433983ba86d7026c04a90b11f0902ee3f5959c808f100c1b5804701750f9e23181d48587166449c429792c6247416183e7052e249a1f3c90d065a206c93a940d12210b0e3b0891507165704491894105860b662ac88f085870a5c4938f152506243214bc3ad11190986387800a81db0a643b88595175219ea029c75d0d32173446782f9174e32b43f18528808f4abc1f340338de215a2005c5490016151c539400b86a6002c2a3854d052d002e00580b10a92367c0198547008e2cdc3c1805300e21a0442540478a924c0487f8547097e13bc0838ebf08c2441a019c3f1001602c42a4806f054200cc880854717320434a76810721ea0b6487e8ebf05c2016c3ec90ff018e441a019d10307e23dbc00580b10a9201bc15080ed0066011c29190fe81db01bc10d4033a97a1fac1df90fd0492110c3788ebf0066149487f8c65091e014e59b80711a0d00ce63e90f5220e0b8422f827f268d002e03785490162151c2a6835903f20a5c1f88f6f0066440c07686f100a643fc28f835903f252f43f5940b18fa056c1df871b05aa43f414c800a80a7014c7b740ed852e0d640fc958d21fe014e24794bd0fd60efc87e84ff00e22d22019c54900a603b4019951681db1524058854700a6153414b81f906b20fc407684fb2456149c61d94bd0fd6041c2468c6513dd014e23b85470a9a0a5c1ac81f90b3e322c43e82c3081a44fc4a589e300a6093c38d8aa515462a6c340826081db151c2a681f90162152427d86f10a6e14d429780ed098e17b422086650ac6181443e85ef227e134c590833681db40f488281c11fb204447b78095220612d45cc80ed021a53b408390f521fa1c6c17092cc87e30fc42a6835887e3151c2a4854d01f607e4af5829707e206060c08b3687e331940808b9881631bc41f9801b01610c7e1ac81f9220e0a5e0f180711495006e378854b00de1d8400d846701a60c7c2a683570bce0fc200dc01b052d0fce03786f107e6169c65743f38d4e15243f1854d1916171216bd39705b1091601a8244852f00b4b0482d6848b182414b4217848a085c14bc29703c103f619080fc87df49e412242d7848a0b5a0f0c67903c219f21efc0c51fb1078e0f18a4e87b3180420541dd8bee196c0ee422d809651fc4fc822d05250ef66b88738830b072c0c24211842219521dbcf1f22f609cc8db427184e2560a1d0c6bf21010e0e21e805905b10de6034959486bf3a9461f434394762bec09a8ada86730e1c1c188f30701059ea20816680a30b6402887f886371a2433c431191ea5082186cdf7245109b619594d507323f0413685c6801b06dc25e800c85ef10c46d442cd8bee0b3217ac0db264e1dac174c3b901c50b9693a82dd868a41ea164c5f717a608bc32d8f52856752e43d1429f8dd6080c5da872b060a089440f953305a10a4e55a813515510a261728988837b58240de416182c221a2079c5db01e5023e0bc808e8377008c45940038202000a090c1210f5d037606e81ba81b300c406c42878a8a15a2142c6e71025095e01f8c08847b11642da423b8fde2a02102c8f50351036e06d88e4804f17fcb04802713c607ecb0541f583ea235c0ea41f5948a36a20ead557098a272c3f594bd24ba4e6c34c85c307810206a9a82950d2e1764ad9860503721e8489480d7223a24d4397808103e907261c4831b052506f606082628377169c5ec41b187160c843af41af86a6005a0d5c5bf126e154c2df859d0a9e228a0cec19d1f75069e724845d1c7d066e2458406833310b46d4417789fa10020aac155096a12f49014155a3fe12dc903414faa3e189a061c4e3018504be34287d28187030c2ff9571025e13b40a78ef70911053e2ff96090dde221449581a306e62fb2097c0c30bfe009ca8240c38bfe18942ff862709d217fc09785bd0a8e140c061412f8ed217fc49486ef14ea1f9478d40db834e27fa06bd5231ecd008e2d080d70ed21d7401187310906036c5c3829b1491043e5ee8b8516ee08c45ce41098a262f5c60e822b18f1035e06b80da80970ce402540f3875215b206dc5a109065184357867b03460b2206bc4830b42035c39c83732855035e36885a10b0a29e426b84e71242170435a40cfa4aa1dca061c59d0b0a189424e911c818317fc013823b047a582c2438036810b13cc28b4083995a3224500408181c6142c4634079aa3a4b4449040678b4a1d9202ac6eb01b5012e5368a710456298a024cfef10a5011667c91cc8077155c97e401780923b8400b91630c7e012c8b480451fea0124770803d007606f4926878f0741012e297803a802f0124770803b002e439c03c9167008a3fd404184c10096))))) (q (q (q (ReplayFast.packedGroup 6 0x4f2027c13b056604e200fc107008e01347d18091011a50240ae804f2282404400f91e30152476c25c80ff0f321f340bc818b210614fc883811101e235149b781e7259a46ac15083c305b60c9a054c08d009e4044048804d1f4605e40c59083220e154c80287b30f2e04948e7401f803e14bc8ed401f811a22bc8e98039003a02440268fa307ea062c88380f1003e433c0e881a9029a15ac8f084b3091e186423c401f808e01347d18091011a007c45791d3009e40440c5910701e20fd4a0491410072057408981791436420c24580a90f2a244ca2691cd25da005a07fc15d260e05e4ab4908281bb0b5c34340c189862c7a02ec45908c242442a68437093a463a02cc4590182424402c83572109016626083fd24a648e42a5805920c6190c02e805f0872127433b405da4720ff42a590a3181e3a8c82a86bd04fa017451a860d104a42142548ec107ba0d4202cc5512146303c7518d8d049609dc32781ad146a17f45078361089a183421b8059021612a44e887631d821ad429e83dd25a207da060c459181e3a8c23090a2817712d425c909f0882426204dc65b2029025e1ad809681331bac391832d0f8e1b2c3c388010c2e38aa04bc14303f2078c1ef40958dd20622041c3d303f1011e04a8975010622e49078046812b020c45c82f08107020c11280990176011c12781ab0786024e1d980fe81070254041809910060dac04989a101ba0afa049c80301060dac0498099008e41ec03889b10bfe06f4aa0828c8127025404c880303560f0c023809303f6088204ac819100606ac04b81a105da24344d04083820a026442b80930106026c04a80c112720b644ab40958136215c40c809503fa0b641dd40958136143404c8095008e06ac1e180930102257437b927e81370d9c04c40838136025c43592510a1a200c041907b13890416286809903560f0c1f88367033603fc082419b8a1a02641d98367020902663f88099033608141b481bb057606e4472419b844a23941128099008e066c0dd42059006264c83d8994834308144d24099808e01c44ab88e5044a200c3f8891d20f60bdc04c4095923a025440c890d10060684102d07b1371068640c890d012a089447281fd045e25e204ac0950342011c12788030fe2089483d8099937e0da44ca409583420ad410280950862090204ac2b5100606ac1028225068204c419d86c903421fc404a809910fa09644ce950d1305096643587f1012e026c04a80990aee1ca415c8914840b081419588e5008e01c44e44205856a200c19e813104b20b0a0d0c1ab056a230c419880301260a64130848103420e24049867f01ba0a64112833b06524cdc544820484c3200c15a81ab008e03741e1826081bb098c1128341067604c419480dd037a0e6a15ac94105ba0ad443580970136494449c836712910eee4ea890d13510d9e049867f01750ad60dd88e5044a0aec48a81b98136025c4359251044a20643f881ab012a026415a830b12de25f44c1890d004606e215dc7f10356025404c899b056a0c2c4bf41bb83761fc40d580950132245442282bb12dd06ee43588190356025c04d8099142e28449288a1d0376008c515836713c10b7642b809b012a0b741dd859b07ce0fdc472899f0d0a12621fbc7f1044a0da448a43e789160fc411283e687e3093c02343e78916200c1f3907b12450f9e43588190356024c04c89b11342020c90580c113490eee4018a1711ca08941b5c9ab20f6270a1b4c095013224ba16ec85705b225020d5c1ab05ba06ac178c04703ca1e9c4ae42dd808e483c4ba41ab925a06ac161c2c312ad0b6604d80950d02126a161c071008d0afe023822180e2272483d89b083fb26c448689e0820b21ac40c80970136020c0fe890d020907f6435881913ae243404141e1818617fc0cc842b0b5106ae0f081aa83eb008c0de41e19172030c0fa876b070e21ac40181e1004616cc04182dd124507862ff86ef0ed651e404b809501322364a82840903fa07842be8f6283fb5414472829d21a6278c6d441ab8356249a0dcc99710d6200c3f880970136025404c822505720cec39486850d9227542bb94f5090627620d5c8b9103206e2082d25113b1020e04b809b010502ee40c8097013202ec4d08369134902ee40c8faa810726ac92889ac808f248c48e8047125a020c48a89110656025404c830b04560412041c9630a96247404180bb12c61d6c0d586ed012e026c4a4894124a221b44389275103e243449392c50b52248c83d8225076502ee4b1855d017506e6486891c817706ac4a48097013624744a0892312224944436927517a602ea041c08312cd02ee0618956810702ec43780828177258c0d58949012e026c92880ba8107248c0dc894f008e24b40d58963103a237c1b58f0b07120a643448067010506e60d58047125a259c4a482bf124506ae48e81fd0372258c4b389270eb60e24ae08047125a06e44b381ab129e258c3ad87031282143c478855912c507f64b1891d044207f44a0813505b107f60dc82f112ce24741108131121a206c93a88190356253c4b1875b0e06158447881fd058603744ab903b122106e6023892d07ce024c33f8939037a255c1dd8963013606e44ae88290aaa24ca1f3c91d124e0dac40c882d1036204493a8923122241ec37e8cbf26f90eee4b18551129d0dae02380970132) (ReplayFast.packedGroup 6 0x14dc338866f054246ec8cf8013054a4d147d8801d243500a60148537078605ec12f84b50972369488890f729fa049c1ac8a290aaa1544a5e8673094243c41528f7080530f0c01484b50972010c29b80131c06194ca7e4013878a004c8f640438a6e0f0c01484b50972010c8dd83c523d9010e1e18029097216ac0098e0329fa30548628e05005246bc0bd812706b228a473485550a961544072817f297a46f40a88673093a12848ad918d23663e54156820908c20e8c024949f0921004e1e28012805305ec9a28dbb024e53f2009c2a100263e9405e80570ce6450c151919880270a94339919880230f0c25a84b905420c2c00686b1002241cc8388469088241d4324827720ad004603a85371c0614b42eb8148801b12e425e800d20ee14dc8df400d897212f4258952925a2003413b93d920c614dc8c1400da14614dc90440058026004422c8091000a00340db80f107aa1e3c3e781e90ba61e2c3cb91cf0b32122cade92bd0b6e010c8c483c305421d6416d8307014e02940548123235a32e426091e508be4772009c00507aa1e2c3cb95bd036e03c43c787cf03d2473c2cc85b7008646240088091001a174c24592bd0f124bd403284b1096a16b480288490bbe04f407f801300ca16dc0db804323120f543c4878b257a1e5c8e795bd01e21e3c3e781e90b32001400884b5109204f407f84b108b2024400685d3091632e48d6401388b232e40894011808e001400681b701e20f543c787cf03d21e2c3cb91cf0b3256f43c888990faa4af43c492e10b6e010c8c49331005204e409e80130022044408b81150dd202541d58a8f0f0a225c11c808d014e0c1c5e784b90b6204141a583470dfe0972082d2e104b60412046c1b723124b849a0806521e6487c73c84b90b6202341c890d1020b041409293170cda18f2092c6b90dee19b431d41058cd617ec72c87010f0d02361738290805306dc07883d50f1e1f3c0f4808d01220014006878b0f2e473c2cc95bd257a20e43c488210b6e010c8c483c326620194375812f110e49d442c80ff014e02940548029020a0aa41738e79176a41ec2d883a6820b1bac126921f044e0412014c599054251cc01482db0247416c089d0c9182a41da082c105002604cc2104105808e041409d40ff808e1bac4438859025e49d40788043055e0c1c07f833b005204cc1978495020b104c3b74091808e00140db80f107aa1e3c3e781e90f161e5c8e785992b7a4af43c485b7008646240328091055e0c1c01480ff012a0eac424880b10b21254209810502722534197833a820b04cc5588557147103fe09d813d022a1bac4a8812e812300140db80f107aa1e3c3e781e90f161e5c8e785992b7a4af40219189014e0e3c0548091011a1ac434991ab08be02fe29b91a68123010c0db918907aa1e2c95e8797239e56f4078878f0f9e07a42cc8005014e1ac404840a982460f52048c0a5036e03c41ea878925ea010c8c49331012202fc25c84b5200a03fc054903081ff3054065d07320e211a454640bfa5ea01943ac8e79072e43042148c1520c9029602381b701e20f543c787cf03d21e24a0e804323121fd4ab083930b5a2f3a048c04707aa06dc078878900ca02441758379144200a425c80a5182a02a629b90c4814b19cc839409187aa1e2497a80a50972401404887d70a6e415a052c1b701e20f543c787cf03d2174c3c58797239e1e2441a92f50b6e010c8c48759072e10a40548091017e0294150848b0f7e19cc1b98c151afa41cc24783f920de11f42b586ad0e72147c2d440bfa06205ec51d40a9815214dc81840a98fae029660a88bc812341c460a90c4800b00340db80f107aa1e240ff9341008646241e193310b6e019438f8721014a43cc00280910d6219cc70584b50b75024635887231bca0b9c73c8291097208041048e0512b60242002c72326820a8470882971bea0aa41738dc7052200141048de0814b1c842ef800d07aa06dc078878925ea16dc15080432312019405282af054a0c1c0149005015203fc05f80cb0426366c9e48e34817f37ac6c880bf1af503fe6da8d8f017e35e2065c2130ce638bc9e48d98815338946f486731c39029600681b701e20f543c787cf03d21e2c3cb91cf0b3256f40219189015202943588e24815306dc07883d50b6e010c8c483c7105e204441687f10e42177c006878b0f2e56f43c481ff25c24bd41e180a903d61b0c35b87210e3e0d2c86882b71f1a032c2dd40a98d861adc1a48429012202a46bf8dff1b2602fe0bd84dc81530a8482e40919b9a1ac46f0400d808e06dc07883d50f1e1f3c0f4878b0f2e473c2cc95bd257a1e240ff804323124cc403284bd001a1d6417780a70e3e1c842dd408d836e03c41ea878f0f9e07a43c58797239e1664ade85b7008646241e182a1011a0b6c183809105de416c05240a7878e20cc1018095027902966fd830c81230f543c587972b7a473c2cc830701e2010c0488dfb1bee46b4914839705ce05848c5906d0ce614dc8d480bf234d024616d83c30542416a046c047036e03c41ea878f0f9e07a43c492f5008616dc03281db02622f3c01484bd097216b480285df00ea024429b808d23ad02460c8907d08d22902046c2a1014a14e429b852d1c2e477486586b10cde257c17e87fc809f1e543d580a7239e56f4395880b009e045c08a87a3281a)) (q (ReplayFast.packedGroup 6 0x2ac43d38a7a82370094013ccfb04c6009c6d44115a69205f2044c70b0d3251ac044411386662012088c07115d5043612790251601003634c80a5040e0032082c3b10e4a0b22078c2931469022e0788025011503c6052808b81e2022c7e48b7281ff45dc1c140f181e20c8413d40f180e22bac07f80711742050493f88b91006209c0ef807117f2043c07840ff81fe1a7caab40ff902a0eb415587a081e338ac7dc8c8681cb57f458040d58aaa035407280f11b5212a428f8219087103c62ac8fd506a2425c07880d501fb36a424e950481e3035405280c30fd62c2406a80e32a09039601092a52a82109ca9f40db98ee038a06ac0251375032e1ca806f053d0326012835280bb070402e40bfa02e08ea044c75d01121ad205ec6fb1cf60a0c18d40bb86760cac4c540b1ac1207ea050cc3104aa2e42012c76b07161bbc39c8025095236a2012c0250186075204ec04d1081009604e876b0716009204ec3210ed60e2c4e586ef24fa02840a984eb2aae142c04e855e81431dac377838b24fa030c0d895570a060276050809d247e1dac377838b0e72232493e80b10ce61632058c1d7037a0f0204ec76b07161bbc93e80c301621fac058876b07161bbc93e939b0186272ca5e809c81631dac1c586ef24fa03f49cd89cb09d6038caab82fd143e06149a540a1919e272c23380d30162030c05086ef24b229242d440b98bfe582c14c816902364472046cf0b12aa12f41cc832b1066202c3c283c7079241ec93680f9036e023200ec17f04620072056c5cf0d525722054d2810d921d32053d41327650296aac84092c121a645ff875d05f22e9cabb82fb149102861d786a50fa102764b69556808f011c05c4095808e37c2048c04704ad00ae023802a811b011c0564079808e111a030c0471459017602392cc80b7011c3d44059808e220a028c0472639012602384f680871c6c0c88a4e803f007c282403595d211b4589402988a6105c1a6402583c2530a00ec6830c35004e0268050802301c45ad400d8eba1a6406d4003802200a400686b1097212c425a80130a6e00940bd86730cde14e400e934502b64684296802f0dc200d4398873706a230540bd85ab259648ac29c8755268a4684017852d0a6e028c03a84b905420ce419b82150006184494f8515074a18ac1bb8061000a124ca3f819521be15442d88b8a806b034c356802f1e360fb439c83590aaa30ea017c72d0e6a0fb46dd401d854200740938129017a1b846b28ded054a380a012c673234e0a848c9895f0546010c89e4013830614dc8dd8013003a049c09485391c860a843708671233e0a9490d8fb0802714dc8dd8025005e14dc8dd8e43054214b429c8013233e0a941518fb12296027402b82d2802714e4296817b0a6e46ec721867105fa004c3fe911121b2480413f814313ee406a017c5371c8605ec150852d0a72151c2a4854b005e467c17e959d145252f49928358805f390c15082a505463ec48a5809d2672422c3f4901e804b01240178021006a140429b85390a8e1524012919f0ce228a420584252979012601a85371c8605ec150852d0a7200948cf86712a0e28a4a7e840b01a60dbc2378f1b09de15a42549042804b008472182a1054a0a8c7d8914b26720f6490c4013838e2662006c029002212e42d5805b001a12e425e853723ba14dc8df80132042181c12f9115182a00944fb90da804b09fc9044013854256d47da82af02da453a006c4bd097200a42d5805b0092004406484b105420c1402c91dd02f6004c006825f222a01e4968815a8027482435991dd02f60f841ed83d107c644542838f1b01c632e422c846f23ee0104012801320410096ada852101223ed48a780250a85016629b8028809314dc7254029897212f40149099096a427c234852b0962101492980bb1b1a421400882a10b5618143259535043e012404695210f7e41dc831827300ba0164558408d85360dec1ba836f13ce1f840ec849f031a481476083588093363415080d5021a042c08084e70ffa567483b90491eba17b481c8335055e17bc82a87af12063f3c8849062805300a415084b10b561a5425a86b120e6427413f808c805312e401480490d6241c2048d125284100a62348ede8027059447d4011802600a40084079897216ac0aa84bd003a047405e9021000a3ed202dc53702a900a625e84b90a6e47740bd87b48023004c00884b5097212f484f909908d200a402d405d897212f484c84b5213e11a484284b1031a061c2a990491f9e00147ae8101094213ba02dd0a308822ac402c88e500b900a625c84bd213212d484f84690a561014258925308820f0c150802920ee043403c953480530a840218f5d01460f0c152906b0052090c2fe87bd2a6100a6842805b1f9e001482485f10c81004e00884b5097216ac3588013005241cc33980ca805312c415080290d2a02360468f5926724234234909d08c22ac2046c4691b0e0a8415782a520a241a410980a10ce2541c048805f011902463058697046d02361fe9253135d00a60148049809219cc833404985420a941518f570086413a014c469080a3edc929864913c9004e35884b5097200a40c180bf0ce6004c29b895e8027028c1e1825f020205ac29b80132201010e02b80bc800b059400240298d6200441e184b50972097c0148537008619bc888404382f6) (q (ReplayFast.packedGroup 6 0x15a429b815d030e360c6ba90050f6649343cb878f239e0b149788d631b6e08446eb400981ce368c01f8e0101ee350400986cd0dda1bc437186d1001205fc14385690a6e2e640ae81871b0604046ba8d6318260016802800525ea013a004c051001212f425a8e411dbe38e2004c0e71b46014429b8d8302c6136c276803f1c02004c03287330dde1bb436880591c8238fc004827f008e389c18180eb039e161c6cb87e11c7215bc2ef8d75030e293c3318aa080b314dc6c181630ba606dc01f8e0101ee019437682e300b21f2407483c32a6d014603a80128057000c00980f900b61bbc36686ed0de21b440158d890a6e0a1c0468e448057393c01f8e0d00261bbc378845f08c209fc7228e3b01ce27ac1fe84371b5635b48bb848b02c60342001c0f900b600fc39684eb08d211bc35a80031c1a38ec72780f7232a09fc3c887ff041600fc70681051c620b8446883171b560f0c12f4003807e1cb435a846f08d213a427584590416052c08280031c02380c6fe83f50972112498d802b01ea52dc6ce402b8386019401f8e7900c2561c6f1400380ca03dc00184b9005638fc71985f903860b84033402b897209fc0158e270bf24fbc8ca402b897203dc0e182e10055000e07b80651c6e3924714919503860b8499880c700060142082d5dd02d503e602d80f91c3e04146d0810909d600fc6fc80650e5a11a435a8e211c2e002413f84b902d6011c7094109820a368470f80f900b61bbc37880130212138c21b8e1508ba14dc70b4109802606dc01f8df901ee019439986ef0e6a1cb437686f1006605bc29b81592bca0ef470b845d1c2a10dc24e848b012a292470d91cf05b651143ca410581f2097c01f874b020a05d4274803f0e96042c39a872d07d2074c0fb4105807e1d2c37681050be200ca082c03f02ea1d2a07cc20b08d2004c02d89fb041611a402d803f0e661bbc39a872d0de236046fc8e1513d60ff421b91771ac229f42458db1077a09e4157864c81a303446df408d88ba138c21b8e3a80b7016c105846900d700fc39686b50d2e356437786ed07c9016e6ab803f1a961cb437686f1020a14dc6a9806b097202342b4845909d611bc35a8d591aa200242fc816b108e353c17081c300b603e46a381c7033d023637786f109d2138c0098437011a3562082c17b1a9903be01f8dd504e637f2030c03f0386018402882e11b9503a60db81ec81cf1bb437885f12485026e01f80f701de357a04cc05f007e1bbc39a86f10482094c8cd843f09560b5a007c03f0e6a1cb400740959c2a12ac6b0407580ea069c046c08d081e354a046c45b08be3542039c6ef0da61cd43768e131c3e54b40254067908e016a01fc7a7007d012e526807111ed00fe36795e3007e1b3c025806700e65494748407381d2130c45a820a80cf159c01f404b807e051c39986ef0e6a1cb437686f125a2012c0338073261a124c1de407381ce1cd40f781d702e6082a033c03f0dda063c1ab404b8e6a1bb40ac8357082100fe0a388f9007e1bb437782410de20d5c6a68db1002e17d4087804b04de01c45e48a0b171900fe47c81470dde1bb40ae806707860c74192947108ce090403983e51ab220fc6e0803f0bea0424710944b1b5a06d48c4407380ce23e4377814704821bb435884df04462dc42fa8daf1b8218c46e240678aae1bbc37683e513e50176341831280271e9c0094039913a1cac46d808c80272ce4091809b023a22ac06a8b370bee004c1128ab10cb6115c08e805d01aa2cdc3408039166604740948463165d00e62b5803880930e2c3768f1a80732b8408e80d5166e1a04009805d04a604a44e58eb909960c841c58ab1044a17dc37386fb1156019c66189f5048a085c1968e2b141a00e440388010506223c3bc8073041e0122033c11d01aa04a402e89cb1d72132c59b85a7166217dc37d809b09e60264585405d8026025458e4013956218b4094805d163a047406a8eb907160c8442a801304d6033202ec11d01aa2cdc094809b11562b84558865b00ba1d0c037868100ce2cba02ecae10786047406a8b37045e152c082815d00ba2bda082ca4103f2050c32b89b51fa50256558811d15ee0f0c31688e904aa263400b405d84aa47d4942810504da4a3c09f8309061e1a2c08b805c80f308bc37d810504aa0cac1cc8095251e47d409f8079059d02561cc832b0df617dc373943b250a236c46e88e1046608a43098803115a204444a88330c6e262408b950f07920fec0af81b30129018e373872b1016227446d880f0df617dc0318f0b13120e64a8792e50c7201e608b868d0d16057c03c4129956204a459b813317c2026c45581dc82672ac408e80d5013622ac59b865b059a2b2a094c0d50239026e04d8123967a047406a814081372b840918b0b023a035459b832d15621ca404d822f1399048e091858f023a1bb43b192c51595048e57b8ab1023a048c06a8b368247163c394811d12020b241408889101a15fc6219097186d04760c0811d15ee048c1a28b3b150e00947dc8c42824704740068af70bfe2b841728b3d11ba3c2c565868902364c9c17a849d0c49047659d800d023a0a8457b80c30bfe048c0928ae9189e316422a920f010a3142092c5ff0c4e08947dc41238bfe189459d811d0542226ca82411d95ee030c2ff86e5115623941128a830f062b8417295fd025e) (ReplayFast.packedGroup 6 0x16e001806c80b3000c902405180063c6a027c00307c5012e0018738808f2c3c09a8adc807f5824a34403d97a22bc200fc5a10021005602580892c12005400f811b022a00f200fc04b01fa005602585ff0e1e005404488e5007e017c21c889b264e05a4ad9868925464a941129609004a02e415e8353003d00fe6d4804a802b1e9c025803f11ca000c05280c30bfe36a4a828a83029e038c9c68a750b3e00543b583cf240a4abc9d94015aa0a038c06194ed002a029a01fc04b0e1e00941a985ff001a23943d3811b1506089413383b905ea038c3448169057a007e01f8047003d012e038800f801e001c580400f809e01c4025808b001e01440118b151c322dba028c5ab001e013c038804b0116008c1f58809162a208c5b7404f811601c40288b6f009e281c008405189c6012e1118111009601c412782251f722c02027c07116c5012e025807116c6022c0388b6f25ee230444088b7242a0e2c580804f13da0042027c0030b424bba025c0030eda0e2c038808b0026168c39c8a330b4a00445b786f516a251f45a240478026011c32e8c4c808f2394112801316e219a45cf8fb9171d00fe27c8abf29822a7a01ecda911ca12a4915932722661ab4a61403991ca11549528da90bfe053c46b8438802b005401c8503007900e600180150e161cbc2ff814f2c1200c4348812b0fd9005600a85ff007e19dc0719609007236a447285ff007e19e4109893508460bec020d6090bfe053c28487310e5e36a43b588c7017e069449e952d274500fe01f87310e5e17fc0a78da911ca140c3b58ca91752251c93480be807f000c6d48039002a1cbc2ff814f11ca582407181690426142449a858b0b0a04ac29886908073005401f8cfb2a0a038c397801502ee01042c3803f1de227fc01c803d039e0c0c3b583be8083000c01f88e519f6541400a8177248a00e401e87310e5e1604934876b01b500fe01c85ff029e1ab4454403d8e5e17fc0a7803d0e8e0dc201ec00311ca3bc4922874513fd00e600a85ff1b521cbc0a7803124d600e405f86c5002a05dc2ff872f007216146d48587029e00c405f876b01c6065c17a403991ca434c3ae801502ee36a4935803903ea0e1417440398e5e17fc2c5812b0a62284a00ac5ff029e2394b04842709060ed400a82fd042600dc06c8a4880571c7c375802a8067000c2659204805f1064009402b80c600e2008c02b16be00440158b5f15ce049457e402d9b52128ca82402b8aa215642a5817f148e2b9c2aa801315fa2d3419594cb083203545ad400f80e22c02004c60900620a741998113002a3f42003c071164e02240388b6f000e01c43d38b6a800f0e64003800f060a1da4004935d114d003e00383990df21e04004c62d0e1e13a41f2400780e21eb403883990df21c4480e88b9116e200c90a8b630b5e2d6c106810d15d5000e001802c800b2d3c7498ae8800700144c08002800b000c23a8e21000a1bb4019801300061ccc37787350e5a1bc40038e1708b63854124831502f211cc1de8da11b02122c04a90052346473a003c0050dda00cc00187330e6a1cb42678249031605e408383bd1b423604277900509161ecc3cb91cf009a3582002c6ef0dda1bc427484e30026388421b8e150d2e08f2001c007000a000c01f87330e5a1ad426184e909d60102003c0070dda00ac01f80071bfa00246ea82df1a9e03dc077800508b21bbc37883c3062e1fec99882c1206a021c01e8db302ba0c446b940078da600bc39a837f000a00fc399872d0dda1b4435a80072a861fb42ab804706ae003a003c03f0e5a1b4c017873506fe000c003923307da011a003c005007e13ac00486ef05e651a4003402f800a153c0178003011213d2017c28f013e0014001803f0e5a1ad427582fd018100b601f872d0d690026017800509d6002436786cd0e5a1b4405695cd04ca00b45f784d8805f001427484eb0006130c2d5803f0e661cd439685570d6a0c04020898503960fb40178072808f1bbc376804a80831d3c181826880570d4c7094005800a01aa004c52f00050016001852f000a004c37786f1086e01d2002c01300ea122c001803f0dde1bb437880051c06178c25585691aca05740048b7905420abc1238db8801300fc7018279013236e2002c4e30dda1bc4377873305fe004c22f856902ba000c299803f0e5a139c24e84ab01361ad47078d8b1c9a05c42598e3305c206fc04880991b81000e00180f90dde1b3437686f10da2001421b849d09c60a1cad99238800b03e4001802b00b6002400286f10dde004c271846108ba00fc39680410d6a3924225827304f2377cb008dc0808300fc70740058006004c02d80f90056002423080e70d9a1bb437886d102fe0a1c2b4853702ba061c6d680471732040407a846100821ccc39a872d0dc610cc6a18d8b000a35ba023c0f900061bb43788569030e004c02d802b0012118439987350e5a10cc01581b700061bb4378856902ba03e436886cd050e14dc009805b0012118402383d50f124bd47aa8d8a808f03e400186d10d9a1bb437882870a6e004c02d802b001211846c5848b000603e4009805b0056002423090050f664c1c3cb91cf1ade00fc2508e0f005606dc02d80f500ca09cc13c8dc10dde4e3c1088dc91bb612d41e5400981ce00fc37786cd0dda1bc43688e011b46002424584e3050e)))) (q (q (ReplayFast.packedGroup 6 0x39c056817f01761ca40268091007215240098667045e28dc29d403f811200f201dc5550ab2303a01bc417002500d6715804c804f1a0c0424017802e039a00cce7304ee3f9200bc65b0121002601f8299006a003c1f98009002e009c0054017801e0fcca9a80dd0046152406880130126089408d80e70bee196405d8456801300fc14c8389001e005c2d985a70902024c01d80ed0236002400c81c906fa1b7c1f740198712002405180b3094a00dc00c811f016900ee19193e6802f0a64a9a872501ba003c1a987db002e01a4050811b01ce1a0404a8071007601e404f403f801e00fc02b826301ce014c03d8065006a003c14c953501ba015c131838905a20c1474d803f02fe0e3c02880e702fe024432d82850019015e01f800f00a600fc14c803500ae582405c405780ca039c03d805680cb1c7c01e405781ce54d406e85f7044a05fc2a0845680a348a404a403f89be00fa021c353008500fe007803f0162039a01fc0130046004414c800f2a6a037432c85f7007e003404982250c3a22444328f24807f1064006403587120142007c38b006a0194008801b001e004c01280e713960c843b5955709c6250c26d84ed01ae10dc17e80eb03e20fb406f85dd0ce61a5c06e865911d900d601a800f03a900d601f803480970e2c3b584ad009500fe00d800f07160c8401280ff004257ac3234035801e122c01f8013004a039c1c58057083200d201fc38b004a00fc04e405787161dac02584ad004a0c841c582d50ed6012c2d0805701ce272c27384d708ce029404d8090814b0464498898681370a0c008818d2b0e0fb41c783a90bba001c1db85af0079015e00d800f0ad1006e1c5821b06421dac00d810b162e23ba00dc321001e0e2c3b580570036026c99293b28137303495785b309dd015e08c939b031a0d5a007c00f10820e2c03384ad01f6015c14a8af30642288c0668090801f003c4e58b72801f152402b82990192137c112802501ce2bcc06e85f70716019c2c7800f013603643408c9c801f00940738af30716019c2c7822509be00f406e85f7001e03a42a080a481d3106c04640a58dce1874447808d0d02242203dc6810119015e275838b00ce272c190802505aa0b442af8057094e23d430f400f804a039c052868100f60094073800f05922bcc06e40a58a92137c052403580ce02342d3800c800f001c01a40e7800e2db2050c0070141025e00380968087001c02140e5800e293a070c00703c503760038b7081b7001c2fa40d9800e31b206bc007119903460038c828193001c30740c7800e10ea062c00702ad030600380c4817f001c52640bb800e4d52056c007259d029e0038964814b001c691409f800e329204dc00718c502560038cec8123001c55f408d800e2d22045c00716cd02160038ad680f7001c6534071800e34ba037c007180101ae0038b2a809b001c58c403d800e2dd201dc007178900e60038aee802b001c582400f800e2f2a006cb55000f005400380390122093c1129609007a01ac0cc80b9001a01340f2400d800e58240cc8091007202e412785ff001a003c1c6806b0e1e00941a983b912a600ec158404d9172200c05d400780e200e4580800701122dbc007806f1ebe01ac5b58033012900fe02685f301b900f6038803d007e30b463c808b000d00fe01e800f00f6093c474803900d6021401f800d186631ec3c680251895021608d8038807f003c035870f18820d7c04581ae807b003c03d824f11d200e4035870f007e021408d803c810b003c0358aed2b8e2b6a01ec35f007900fe03d824f007e00e4007806b00e231d461680072b8e00cc61e407b8072003c0358071011201ec0428c75136630b463c867f2b8e30f2042c573002901ee08880c3002204442ff808d0112003c0358ae915da2bc4572808503c900f60648016807301c401c8aeb11ca17fc007807b001a2f1c45c880300d602440a79505271a038c4ff838f0d12229c01e407b8072003c035865f15d900e6007806b00e200e4512806b00f608ac01c807101c901ee01c807115a500e6048809b018605fc127803929ea0034035809f045617fc00a862501c6103417a838f0d1202ec40092150e82155c0ca8274807317fc0488015049e18940cc90d300f600e453a409f8122003c035809f0cbe2b5204fc0c3013e026c0bf409f849e089400792a5001a2f1c45c880310be0cec364809b013e16e46d4409f801a17fc312840d085e54149c680e313fe0e3c34488a70a22305a04dc199002902560388b012b8e2c52030c5a500c1003e04a8071192e003a01ec03d160d0106302814f2c1244a4ad983ff260a54d410980370d2e0034103829501ae1274915804101c502562fe80152922180c54c408d8a920052035c09f012a026c03581f5012a01ac04d808d002216bc103868901c101ae04d80a500d6281c04640a5811a029497b88bb0b2e1c7c3728aa7025e2aca052c015012a066455a409b80e2026c55d409f81122b0204dcaa901122ab447282250cea2a7a04cc5ab0d8e0042046c08d012b01c455d409189be0052046c0c3157100662d384af0031011e0238a3c810f161400840758bde0042039c3530bfa0094313857911c501b620a8012806b00d45028ae880d7008c00840038006141a033c00325dd01960018a3280c7000c1e6406180060f5a02fc0030bc9) (q (ReplayFast.packedGroup 6 0x1c00a834f146a000c00580f1004201745534011800e002c0bf80d50112000c5e690e500221c7c2ad400180162ad400c8ab3000e0054190803b00a20a841a7800b01e2050c00c83c309be012c254802f0002400c73f88b101ee0c643ce4019800e006c2cd8003002a0d3c51a813509160354005801907163d7c01281f3224615542254019800e006c0018015069e28d409a80210b36122c06a80188037002c55a400d800e00541a7801a800b001c0058015069e00140018b9b0512007c2aa8c0f0019008639386c30d8242b4001401b9ff2003200cc39f015100465bd86831791000e554800701aa02240ce855500fa006400185330a5a154457485590016023ca8d8f31003631ac63c85af0022007c21b8c6100da3c8200dc089000e1c1c7c4819d0aaa01f42a88ae90ab2002c0a180091d0e3c840068195005216bc00f4003800e15440ce85590aaa005400d8c2f01064954081805300322aa400383dd0ece01f4085925d121600343bb8003012a007a00cc0070aaa006200dc007033a00542ac800b028615544c082c70033001c55480a501aa2baa004c0070aaa154400580090952003200acfcb000d003e1388018801b001c1a7800b00c6425c75c800f002a00341a18047002e001c04480d5032a0904116839d228d005e00380a501aa51fa006c007002a013c75c834f0016050c3b3800d0d690056003834f0016425c007817f01e22ab41988ab51552448c01780d51575003e2aa8006801b05143018241088a52d2004c00701aa10da003c00b00720244004800f000e08ac0424007801a0024007801502fe001c5da804c801b02440618075001a00e400380c301ce002404b84e900460294017833e801301ac0048039010a022401e8015004d00260448009019200e40118007009a032c01e4007802e001c3428084800f001c0464017801e0024026800f014e01ac003801b11ca005a00dc00f000e0224112808d007a1a0407380390bfe020478280bd01b9005e03d80e6800f022401e802100720cb4271835d002e039c394801b00560374a9a95b3050611dc04d800706c616bc40e881f10de23847c185708037008400d800f072a01aa015c6fb0072006c00784e300420d7400b80e70d0600ac016928711b623844018819106600d43bf806b078e540c114822f0fbd00b60c985ab00ee16bc045402b8df6008401c832d09c60d9440f88e101160d5404c92868043005c0738683004200540374021801e0024026401b8036005e2b9801719f6109c044811b001e17fc020812d01ba312405f83b906a6011200bc015002e00fc00a80c3001a00840454027809a094404840178bfe005a010c5ff0e5216bc2798f5b251211dc20694f50c51005e019803080130024a11811b07120a643b88a01256a0e0434d86df0db20cd40138021002e07140e68079013a120402d8042802f280434d9423033e246400b85d480431a6c14c838905a2024c10e832300be0084034402780124ad401380931955009e0058120804302dc0108866802f0a64355833507120e043b880d3015e566c038893c802b00e401680c301ce005c0308015004e030c07380890055005e01680c301ce022401c80c5002e0054015c02300d600ac01e4017802e00b601680370016015406280590142015a02ac039011200540328054805b00e401b8015005a0e1c033801f0e420156011808500aa0242016c037070e019c0428683005a039a01bc015011200e4195808500d600f41cc8c030121006e01380e6802f154c055400b8a96005c073854900e6152c00d800b002e138c2a6831e8037002c00d901f0262152c00b802301ce02240079325010a032434182cb0071006e00b854b0046002c073840d093a02240079325019256cc06e80271901002e2a580170016039c2a4808d010a00dc04380388017005c2a5800a802f36a42a4854b002e4d842a3854d01ca02b400d8235019e0b1a056c0ad0a9a14e40ad81270a362392056c01726c2151c2a494bc802f152c056854d018636a41ab8017001e114200bc1f901c2005c88340ad8a4618aa055c09706ae030c12080db01563faa04bc4e90a8e025c2b280910186003c07380db010a1a0c05284e301ae1884449880b002a41ec01c409f805e00dc59f40978a8e025a04ec25310cd025e2a880c0812b3cc462a8eb4810f0e8400a401b8a96005a005c01b0015005e2a4801680eb039c1178038802f005c0738073814a024200bc0910186005c8fe84310fd64c1491a80751206021c3f980730a09021e32886b112ed01d600b9305086a003c9c69534802f152c06e80750a960374216801680eb02b404840318136007c62f809d010e00c4ac7405780ae58242ff814f0c4a108c49e842d0c4e035408d80c32a0a4e3404a807509d603ca03ac557012d015e08d85ff0c4a053c31380892a0a08fc52f938d013634344ff80e300ae1a7402c837d128e0db403a4077803e026c04f401380ee004a03ec07d002502b63308012814b199c00940a388c2004a050c56b0b5100462c38010813f1624008409d8b16004204dc48300210256242801080f3068c0084071890e0042034c57d0021015e2cf80108067140c0084025804a00ca024c049001d014e153816680a33ae4007402380a2151c0114051818e138c011c023017602b40bf84310999008e05680bb0046) (ReplayFast.packedGroup 3 0x1114003800d002a09041a7800b02860004007801701462604739400f800e0054120834f0016050c0018dc31fe2025ca3f801d13f10036003801504820d3c005814300061114008940b10a200347f8834328fe0e844fc400d800e003400a834f0016050c0008017001e09fc7168fe88023001c00a834f0016050c0008fed002e4522006c007002a0d3c0058143000239cc00b8eda800b001c190803b000213c442a4001800e15440038019002a03541a78a350006002c0008bc9173a00345e04001800e002c00a834f01e20004008801b00090036a66801f001900160038015069e002c0788001002200640028bbe8037))) (q (ReplayFast.packedGroup 2 0x5141a1947f032a1bf4004809f003e0a2c4e085908013001c0058001002a0d3c00683210076050c00295572822051400b800907863c848be91b900fa004c03f4003800e003400a834f0016050c000800307860354aab803b064200140049411028a51fc09b8017026a00bc8be91b900fe3c82006c00701aa) (q (ReplayFast.packedGroup 1 0x17aa003c707000d00163b1800680071c740034001800e15540038015069e002c0a18001001a000c04480d50092555c028803b064200145a786892822) (ReplayFast.packedGroup 0 0x1000e001400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36620 : (runProg 6 (evenMask 217) (s36620,get4 s36620 0) p36620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7112,(R u1 Z4 1)⟩,⟨Z811,Z4492,(R Z7821 u116 116),Z811⟩,⟨(R u65 Z1694 65),Z5233,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6502,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z163,Z3762,(R Z7254 u28 28),Z163⟩,⟨(R Z992 u28 28),Z4821,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1903 117),(R Z5421 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 Z2789 62),Z6741,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4010,(R Z7446 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5656,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3043 u43 43),Z6831,(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4152 u84 84),(R Z7616 u116 116),(R u108 Z585 108)⟩,⟨(R Z1497 u125 125),(R Z5071 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,(R Z6194 u28 28),Z2336,Z2336⟩,⟨Z3333,(R Z6961 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3606,Z7157,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4654,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,(R (R Z5313 u90 90) u91 91),Z1736,Z1736⟩,⟨Z2586,(R (R Z6562 u28 28) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,(R Z7290 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z4877,Z1076,Z1076⟩,⟨(R u104 Z1954 104),(R Z5452 u91 91),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2858 120),(R Z6762 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4062 u14 14) u78 78) u91 91),(R Z7491 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1223 120),(R (R Z4981 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2175 108),Z5712,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6861 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z638,(R (R Z4255 u90 90) u91 91),Z7675,Z638⟩,⟨Z1574,(R (R Z5101 u84 84) u91 91),Z1574,Z1574⟩,⟨(R u126 Z2382 126),(R Z6310 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R Z6998 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7195,(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4739 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1764,(R Z5339 u90 90),Z1764,Z1764⟩,⟨Z2652,Z6626,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3863,Z7332,(R u7 Z304 7)⟩,⟨Z1105,(R (R (R Z4920 u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5519,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2943 57),Z6784,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4083 u14 14) u78 78),(R (R Z7529 u28 28) u116 116),(R Z488 u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5004 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),Z5923,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3233 u64 64),Z6890,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4330 u91 91),Z7720,(R u7 Z723 7)⟩,⟨(R Z1605 u91 91),(R Z5142 u84 84),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u107 Z2433 107),(R Z6394 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,Z7040,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3710,(R Z7225 u116 116),Z87⟩,⟨Z943,(R Z4761 u84 84),Z943,Z943⟩,⟨Z1834,(R Z5367 u90 90),Z1834,Z1834⟩,⟨Z2676,Z6722,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z328 71),Z3886,Z7405,(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),Z5580,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6808 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z548,(R (R Z4114 u14 14) u78 78),(R Z7588 u28 28),Z548⟩,⟨Z1464,(R (R Z5035 u14 14) u78 78),Z1464,Z1464⟩,⟨(R u108 Z2284 108),(R Z6062 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3294 126),Z6919,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z775,Z4399,(R (R Z7757 u28 28) u116 116),Z775⟩,⟨Z1649,(R Z5196 u90 90),Z1649,Z1649⟩,⟨Z2484,Z6447,Z2484,Z2484⟩,⟨Z3506,Z7079,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3569,(R Z7126 u116 116),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z4508,(R Z7832 u116 116),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5247,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3775,Z7262,(R Z188 u84 84)⟩,⟨Z1028,Z4839,Z1028,Z1028⟩,⟨Z1919,(R Z5426 u91 91),Z1919,Z1919⟩,⟨Z2825,Z6748,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4030,Z7455,(R u71 Z368 71)⟩,⟨Z1187,(R (R Z4966 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u121 Z2126 121),Z5662,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6839 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z589,(R Z4168 u84 84),Z7622,Z589⟩,⟨(R u126 Z1535 126),(R (R Z5080 u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),Z6222,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7170 u116 116),(R u65 Z27 65)⟩,⟨Z873,Z4688,Z873,Z873⟩,⟨Z1746,(R (R Z5319 u90 90) u91 91),Z1746,Z1746⟩,⟨(R Z2611 u118 118),Z6574,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3830,Z7307,(R Z269 u14 14)⟩,⟨Z1082,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z1082,Z1082⟩,⟨(R u104 Z1961 104),(R Z5472 u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2865 117),Z6767,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4068 u14 14) u78 78),Z7501,(R u65 Z428 65)⟩,⟨Z1235,(R (R Z4986 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5741,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6867 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4271 u90 90),(R Z7691 u28 28),(R Z647 u78 78)⟩,⟨Z1581,(R Z5110 u84 84),Z1581,Z1581⟩,⟨(R Z2396 u78 78),Z6327,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3390,(R Z7007 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7201,(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4744 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R Z5346 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,(R Z6646 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),Z3873,Z7352,(R u7 Z315 7)⟩,⟨Z1113,(R (R Z4924 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z5526,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6790,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4091 u14 14) u78 78),(R Z7544 u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1363 u28 28),(R (R Z5010 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5978,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3246,Z6894,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z739 71),(R Z4347 u91 91),(R Z7735 u28 28),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5151 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6402,Z2441,Z2441⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,Z7232,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4767 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5375 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2686,Z6728,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z332 71),Z3935,Z7416,(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5597,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z573,(R (R Z4120 u14 14) u78 78),(R Z7594 u28 28),Z573⟩,⟨(R Z1472 u30 30),(R (R Z5041 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2294 108),Z6078,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6925,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z780 u14 14),Z4422,Z7770,(R Z780 u14 14)⟩,⟨Z1654,(R Z5206 u90 90),Z1654,Z1654⟩,⟨(R u104 Z2489 104),(R Z6455 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R (R Z7135 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4531,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,Z5263,Z1714,Z1714⟩,⟨Z2572,Z6531,Z2572,Z2572⟩⟩,⟨⟨(R Z192 u84 84),Z3782,Z7271,(R Z192 u84 84)⟩,⟨(R Z1049 u53 53),Z4844,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1933,(R Z5435 u91 91),Z1933,Z1933⟩,⟨(R (R Z2848 u53 53) u56 56),Z6752,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7468,(R u1 Z389 1)⟩,⟨Z1203,(R (R Z4971 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z2157 u44 44),Z5667,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6845 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z593,(R Z4184 u84 84),(R Z7641 u116 116),Z593⟩,⟨Z1554,(R (R Z5086 u84 84) u90 90),Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z6247,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6983,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z7177,(R u65 Z31 65)⟩,⟨Z882,Z4708,Z882,Z882⟩,⟨Z1755,(R (R Z5325 u90 90) u91 91),Z1755,Z1755⟩,⟨Z2620,Z6590,Z2620,Z2620⟩⟩,⟨⟨Z289,Z3840,Z7314,Z289⟩,⟨Z1092,(R (R (R Z4909 u14 14) u78 78) u84 84),Z1092,Z1092⟩,⟨Z1977,(R Z5494 u91 91),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6773,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z440,(R (R Z4074 u14 14) u78 78),(R Z7512 u28 28),Z440⟩,⟨(R u57 Z1248 57),(R (R Z4992 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5774,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3203 126),(R Z6881 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4291 u90 90),Z7699,(R u7 Z707 7)⟩,⟨Z1589,(R Z5127 u84 84),Z1589,Z1589⟩,⟨Z2409,(R Z6362 u28 28),Z2409,Z2409⟩,⟨Z3422,Z7016,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7209,(R u65 Z64 65)⟩,⟨Z921,(R (R Z4750 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1791 u43 43),(R Z5355 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2662 u116 116),Z6713,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3877,Z7364,(R u71 Z319 71)⟩,⟨(R Z1124 u118 118),(R (R Z4930 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),Z5544,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4096 u14 14) u78 78),(R Z7568 u28 28),(R Z518 u43 43)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5015 u14 14) u78 78),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5998,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3258 u125 125),Z6900,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4364 u91 91),(R Z7742 u28 28),(R u71 Z746 71)⟩,⟨Z1637,(R Z5176 u84 84),Z1637,Z1637⟩,⟨Z2451,(R Z6410 u28 28),Z2451,Z2451⟩,⟨Z3473,Z7062,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3741,Z7241,(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R Z4793 u90 90),Z974,Z974⟩,⟨(R u104 Z1857 104),(R Z5390 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u117 Z2758 117),Z6733,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3975 u14 14) u78 78),Z7427,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6818,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z577,(R (R Z4128 u84 84) u90 90),Z7599,Z577⟩,⟨Z1479,(R (R Z5049 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2316,(R Z6130 u28 28),Z2316,Z2316⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩,⟨⟨Z794,Z4452,Z7784,Z794⟩,⟨Z1658,(R Z5211 u91 91),Z1658,Z1658⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6470,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3528,(R Z7093 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7150 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,Z5298,Z1726,Z1726⟩,⟨Z2581,(R Z6545 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,Z7277,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),Z4853,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u40 40),(R Z5441 u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6756,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7477 u116 116),(R u1 Z398 1)⟩,⟨(R Z1208 u56 56),(R (R Z4977 u14 14) u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2162 u44 44),Z5693,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3107 108),Z6853,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z620 u14 14),Z4206,Z7653,(R Z620 u14 14)⟩,⟨Z1560,(R (R Z5094 u84 84) u91 91),Z1560,Z1560⟩,⟨(R u62 Z2362 62),Z6271,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,(R Z6990 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7187,Z35⟩,⟨Z888,(R (R (R Z4735 u14 14) u78 78) u90 90),Z888,Z888⟩,⟨Z1760,(R Z5332 u90 90),Z1760,Z1760⟩,⟨Z2635,Z6606,Z2635,Z2635⟩⟩,⟨⟨Z296,Z3859,Z7323,Z296⟩,⟨(R Z1101 u30 30),(R (R (R Z4914 u14 14) u78 78) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),Z5509,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6780,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4079 u14 14) u78 78),Z7516,(R Z461 u14 14)⟩,⟨Z1296,(R (R Z4997 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5837,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6886,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4315 u91 91),(R Z7710 u116 116),(R u7 Z716 7)⟩,⟨(R Z1601 u91 91),(R Z5136 u84 84),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2426 u43 43),Z6374,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R Z7025 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7217 u28 28),(R u65 Z68 65)⟩,⟨Z935,(R Z4754 u84 84),Z935,Z935⟩,⟨Z1818,(R Z5362 u90 90),Z1818,Z1818⟩,⟨Z2669,Z6718,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z324 71),Z3881,Z7377,(R u71 Z324 71)⟩,⟨(R Z1128 u118 118),(R (R Z4936 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5565,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2957 121),Z6800,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4100 u14 14) u78 78),(R Z7578 u28 28),(R u107 Z526 107)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5029 u14 14) u78 78),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6022 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3263 u125 125),Z6911,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z754,Z4391,(R Z7751 u28 28),Z754⟩,⟨Z1641,(R Z5185 u84 84),Z1641,Z1641⟩,⟨(R (R Z2477 u44 44) u64 64),Z6425,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3500,(R Z7072 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3757,(R Z7248 u28 28),Z158⟩,⟨Z982,(R Z4812 u91 91),Z982,Z982⟩,⟨Z1893,(R Z5407 u90 90),Z1893,Z1893⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6737,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3982,Z7438,(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),Z5646,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4135 u84 84),Z7606,(R u108 Z581 108)⟩,⟨Z1487,(R Z5062 u84 84),Z1487,Z1487⟩,⟨Z2323,Z6179,Z2323,Z2323⟩,⟨Z3323,Z6952,Z3323,Z3323⟩⟩,⟨⟨(R Z807 u78 78),Z4482,(R Z7806 u116 116),(R Z807 u78 78)⟩,⟨(R u1 Z1672 1),Z5224,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z6494 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z7101,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7120,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4494,Z7822,(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5234,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6506,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z164,Z3763,(R (R Z7255 u28 28) u116 116),Z164⟩,⟨Z1023,Z4825,Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5423 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2790 62),Z6742,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4018,(R Z7447 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5657,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3045 121),Z6832,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z586,(R Z4159 u84 84),Z7617,Z586⟩,⟨(R Z1498 u125 125),(R Z5072 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2339,Z6202,Z2339,Z2339⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3608,Z7160,(R u65 Z24 65)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨Z1741,(R (R Z5314 u90 90) u91 91),Z1741,Z1741⟩,⟨Z2596,(R (R Z6563 u28 28) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R Z7292 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4887,Z1077,Z1077⟩,⟨Z1955,(R Z5458 u91 91),Z1955,Z1955⟩,⟨(R u120 Z2859 120),Z6763,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4063 u14 14) u78 78) u91 91),Z7494,(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R (R Z4983 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2177 108),Z5715,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6862,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z641,(R (R Z4256 u90 90) u91 91),(R Z7676 u116 116),Z641⟩,⟨Z1577,(R Z5102 u84 84),Z1577,Z1577⟩,⟨(R u126 Z2386 126),Z6318,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R (R Z6999 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7196,(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R Z4740 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1765,(R Z5340 u90 90),Z1765,Z1765⟩,⟨Z2655,Z6630,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z3864,Z7337,(R u7 Z305 7)⟩,⟨Z1107,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5521,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2944 57),Z6785,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4084 u14 14) u78 78),Z7532,(R (R Z489 u78 78) u90 90)⟩,⟨Z1358,(R (R Z5005 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u107 Z2235 107),(R Z5947 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3234 u64 64),(R Z6891 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4331 u91 91),(R Z7721 u116 116),(R u7 Z725 7)⟩,⟨Z1606,(R Z5143 u84 84),Z1606,Z1606⟩,⟨(R u107 Z2438 107),(R Z6395 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,Z7041,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z7226,Z88⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4762 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5371 u90 90),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2680,Z6723,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),Z3895,(R Z7409 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5586,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨Z551,(R (R Z4115 u14 14) u78 78),(R Z7589 u28 28),Z551⟩,⟨(R Z1469 u30 30),(R (R Z5036 u14 14) u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2285 108),Z6070,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6920,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z777,Z4404,(R (R Z7766 u28 28) u116 116),Z777⟩,⟨Z1650,(R Z5197 u90 90),Z1650,Z1650⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6450,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3515,(R Z7080 u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z7128 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4510,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,Z5252,Z1706,Z1706⟩,⟨Z2560,Z6511,Z2560,Z2560⟩⟩,⟨⟨Z189,Z3776,Z7265,Z189⟩,⟨Z1044,Z4841,Z1044,Z1044⟩,⟨Z1924,(R Z5429 u91 91),Z1924,Z1924⟩,⟨Z2842,Z6749,Z2842,Z2842⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4042,Z7461,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1193,(R (R Z4967 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u121 Z2128 121),Z5664,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4170 u84 84),(R Z7633 u28 28),(R u108 Z590 108)⟩,⟨(R u126 Z1541 126),(R (R Z5081 u84 84) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),(R Z6226 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7172 u116 116),(R u65 Z28 65)⟩,⟨Z875,Z4691,Z875,Z875⟩,⟨Z1750,(R (R Z5320 u90 90) u91 91),Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u118 118),Z6577,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z3833,Z7308,Z270⟩,⟨Z1083,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),Z1083,Z1083⟩,⟨(R u104 Z1963 104),(R Z5481 u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2866 117),Z6768,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4070 u14 14) u78 78),Z7503,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z4989 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5742,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6871,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4275 u90 90),(R (R Z7695 u28 28) u116 116),(R Z649 u78 78)⟩,⟨Z1582,(R Z5114 u84 84),Z1582,Z1582⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3412,Z7009,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7202,(R u1 Z44 1)⟩,⟨Z917,(R (R Z4745 u14 14) u78 78),Z917,Z917⟩,⟨Z1788,(R Z5351 u90 90),Z1788,Z1788⟩,⟨Z2659,Z6650,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3874,(R Z7355 u28 28),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z4925 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5531,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),(R Z6791 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4092 u14 14) u78 78),Z7546,Z493⟩,⟨(R Z1364 u28 28),(R (R Z5011 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5986,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3254,Z6895,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z740 71),(R Z4348 u91 91),(R Z7738 u28 28),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5155 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2443,Z6406,Z2443,Z2443⟩,⟨Z3470,Z7050,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,Z7237,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z4768 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1851 104),(R Z5376 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2689 u56 56),(R Z6729 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z3947,Z7417,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5602,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6815,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z574,(R Z4123 u84 84),(R (R Z7595 u28 28) u116 116),Z574⟩,⟨Z1475,(R (R Z5042 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2295,Z6079,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6926,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z782 u14 14),Z4440,(R Z7774 u116 116),(R Z782 u14 14)⟩,⟨Z1655,(R Z5207 u90 90),Z1655,Z1655⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6459,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3522,(R Z7085 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,Z7139,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,Z5266,Z1717,Z1717⟩,⟨Z2573,(R Z6534 u28 28),Z2573,Z2573⟩⟩,⟨⟨Z194,Z3783,Z7272,Z194⟩,⟨Z1051,Z4847,Z1051,Z1051⟩,⟨Z1934,(R Z5436 u91 91),Z1934,Z1934⟩,⟨(R (R Z2849 u53 53) u56 56),Z6753,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7472 u116 116),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R (R Z4972 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u44 44),Z5670,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4191 u90 90),(R Z7645 u28 28),Z599⟩,⟨Z1555,(R (R Z5087 u84 84) u90 90),Z1555,Z1555⟩,⟨(R u62 Z2354 62),Z6251,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6984,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7179,(R u65 Z32 65)⟩,⟨Z884,Z4732,Z884,Z884⟩,⟨Z1757,(R (R Z5326 u90 90) u91 91),Z1757,Z1757⟩,⟨Z2623,(R Z6594 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z292,Z3850,(R Z7318 u116 116),Z292⟩,⟨Z1095,(R (R (R Z4910 u14 14) u78 78) u84 84),Z1095,Z1095⟩,⟨(R u7 Z1990 7),(R Z5498 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6776,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z450,(R (R Z4075 u14 14) u78 78),Z7513,Z450⟩,⟨(R u121 Z1279 121),(R (R Z4994 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5777,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6883 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4292 u90 90),Z7705,(R u7 Z710 7)⟩,⟨Z1594,(R Z5128 u84 84),Z1594,Z1594⟩,⟨Z2411,Z6366,Z2411,Z2411⟩,⟨Z3424,(R Z7020 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7213 u116 116),(R u65 Z65 65)⟩,⟨Z922,(R Z4751 u84 84),Z922,Z922⟩,⟨(R u107 Z1799 107),(R Z5356 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),Z6714,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3878,Z7367,(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R (R Z4931 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2057 104),Z5545,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2953 121),(R Z6796 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4097 u14 14) u78 78),Z7569,(R Z519 u43 43)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5016 u14 14) u78 78),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6002,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3259 u125 125),Z6901,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4372,(R (R Z7746 u28 28) u116 116),(R u71 Z748 71)⟩,⟨Z1638,(R Z5178 u84 84),Z1638,Z1638⟩,⟨Z2454,(R Z6411 u28 28),Z2454,Z2454⟩,⟨Z3477,Z7068,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,Z7242,(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z4799 u91 91),Z976,Z976⟩,⟨(R u108 Z1859 108),(R Z5392 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2761 117),Z6734,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3976 u14 14) u78 78),Z7428,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5616,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6820,Z3018,Z3018⟩⟩,⟨⟨Z578,(R (R Z4130 u84 84) u91 91),Z7602,Z578⟩,⟨Z1481,(R (R Z5050 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨Z801,Z4464,Z7797,Z801⟩,⟨Z1659,(R Z5216 u91 91),Z1659,Z1659⟩,⟨(R u104 Z2500 104),Z6471,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3530,Z7096,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7152,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4586,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨Z2582,(R Z6546 u28 28),Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,Z7280,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),Z4857,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R Z5442 u91 91),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6757,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7478,(R u1 Z402 1)⟩,⟨(R u120 Z1212 120),(R (R Z4978 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2164 108),Z5696,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3116 108),Z6856,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z621 u14 14),Z4215,Z7654,(R Z621 u14 14)⟩,⟨Z1563,(R (R Z5095 u84 84) u91 91),Z1563,Z1563⟩,⟨(R u62 Z2365 62),Z6291,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R Z6992 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7189,(R u1 Z36 1)⟩,⟨Z897,(R (R (R Z4736 u14 14) u78 78) u91 91),Z897,Z897⟩,⟨Z1761,(R Z5333 u90 90),Z1761,Z1761⟩,⟨Z2636,Z6618,Z2636,Z2636⟩⟩,⟨⟨(R Z297 u78 78),Z3860,Z7325,(R Z297 u78 78)⟩,⟨(R Z1102 u30 30),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),Z5514,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6781,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4080 u14 14) u78 78),(R Z7520 u116 116),(R Z462 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5000 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),(R Z4316 u91 91),Z7712,(R u7 Z719 7)⟩,⟨(R Z1602 u91 91),(R Z5137 u84 84),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2427 u43 43),Z6377,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,(R Z7036 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,Z7220,(R u65 Z69 65)⟩,⟨Z938,(R Z4755 u84 84),Z938,Z938⟩,⟨Z1821,(R Z5363 u90 90),Z1821,Z1821⟩,⟨Z2670,Z6719,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z325 71),Z3882,Z7382,(R u71 Z325 71)⟩,⟨Z1129,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5571,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2961 121),(R Z6804 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4102 u14 14) u78 78),Z7581,(R Z540 u91 91)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5030 u14 14) u78 78),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2279 108),Z6030,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3291 126),(R Z6915 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z758,Z4392,(R (R Z7752 u28 28) u116 116),Z758⟩,⟨Z1643,(R Z5186 u84 84),Z1643,Z1643⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6426,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3501,Z7073,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7249 u28 28),Z159⟩,⟨Z983,Z4813,Z983,Z983⟩,⟨(R Z1894 u53 53),(R Z5411 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6738 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3990 u91 91),(R Z7442 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5652,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),Z6826,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4142 u84 84),Z7609,(R u108 Z582 108)⟩,⟨Z1490,(R Z5063 u84 84),Z1490,Z1490⟩,⟨Z2325,Z6187,Z2325,Z2325⟩,⟨Z3325,Z6953,Z3325,Z3325⟩⟩,⟨⟨(R Z808 u78 78),Z4484,(R Z7815 u116 116),(R Z808 u78 78)⟩,⟨(R u1 Z1674 1),Z5227,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2530 u53 53),(R Z6495 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3547,Z7104,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7121,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4496,(R Z7830 u116 116),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5235,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6507,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z165,Z3764,(R Z7256 u28 28),Z165⟩,⟨Z1024,Z4837,Z1024,Z1024⟩,⟨(R u117 Z1911 117),(R Z5424 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2792 62),Z6745,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4022,(R Z7450 u28 28),(R u71 Z366 71)⟩,⟨Z1182,(R (R (R Z4964 u14 14) u78 78) u91 91),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5658,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3046 121),Z6833,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4160 u84 84),Z7620,(R u108 Z587 108)⟩,⟨(R Z1499 u125 125),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),Z6206,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R Z7161 u116 116),(R u65 Z25 65)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1743,(R (R Z5315 u90 90) u91 91),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6567 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z247,Z3824,(R Z7297 u28 28),Z247⟩,⟨Z1079,Z4892,Z1079,Z1079⟩,⟨Z1957,(R Z5462 u91 91),Z1957,Z1957⟩,⟨(R u120 Z2860 120),Z6764,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4064 u14 14) u78 78) u91 91),Z7495,(R u65 Z424 65)⟩,⟨(R u120 Z1228 120),(R (R Z4984 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z5732,Z2180,Z2180⟩,⟨(R u62 Z3181 62),Z6863,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z644,(R Z4259 u90 90),(R Z7688 u28 28),Z644⟩,⟨Z1578,(R Z5104 u84 84),Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z6322,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7002,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7199,(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4741 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,(R Z5341 u90 90),Z1768,Z1768⟩,⟨Z2656,Z6642,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z3866,Z7346,(R u7 Z306 7)⟩,⟨Z1108,(R (R (R Z4922 u14 14) u78 78) u91 91),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5522,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2945 57),Z6786,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4089 u14 14) u78 78),Z7533,(R Z490 u90 90)⟩,⟨Z1360,(R (R Z5006 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z5962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3242,Z6892,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z733 71),(R Z4339 u91 91),Z7722,(R u71 Z733 71)⟩,⟨Z1614,(R Z5146 u84 84),Z1614,Z1614⟩,⟨(R u107 Z2439 107),Z6398,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,Z7227,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z4763 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5372 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2681,Z6724,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3899 u14 14) u78 78),Z7412,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2071 104),Z5592,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6810,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z557,(R (R Z4116 u14 14) u78 78),(R Z7590 u28 28),Z557⟩,⟨(R Z1470 u30 30),(R (R Z5037 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2287 108),Z6074,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3302 126),Z6921,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z778,Z4416,(R (R Z7768 u28 28) u116 116),Z778⟩,⟨Z1652,(R Z5198 u90 90),Z1652,Z1652⟩,⟨(R u108 Z2487 108),Z6451,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3517,Z7082,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7130 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4514,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨Z2566,Z6522,Z2566,Z2566⟩⟩,⟨⟨(R Z190 u84 84),Z3778,Z7266,(R Z190 u84 84)⟩,⟨(R Z1046 u53 53),Z4842,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,(R Z5430 u91 91),Z1930,Z1930⟩,⟨Z2843,Z6750,Z2843,Z2843⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4046,Z7462,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1196,(R (R Z4968 u14 14) u78 78),Z1196,Z1196⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6841 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4172 u84 84),Z7636,(R u108 Z591 108)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2347 u125 125),Z6230,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7173,(R u65 Z29 65)⟩,⟨Z877,Z4702,Z877,Z877⟩,⟨Z1752,(R (R Z5321 u90 90) u91 91),Z1752,Z1752⟩,⟨Z2613,Z6578,Z2613,Z2613⟩⟩,⟨⟨(R Z271 u14 14),Z3835,Z7309,(R Z271 u14 14)⟩,⟨Z1086,(R (R (R Z4907 u14 14) u78 78) u84 84),Z1086,Z1086⟩,⟨(R u104 Z1965 104),(R Z5487 u91 91),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6769 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4071 u14 14) u78 78),Z7506,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z4990 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5746,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3200 126),(R Z6872 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4283 u90 90),(R Z7696 u28 28),(R Z650 u78 78)⟩,⟨Z1583,(R Z5120 u84 84),Z1583,Z1583⟩,⟨Z2403,(R Z6342 u116 116),Z2403,Z2403⟩,⟨Z3413,Z7010,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,Z7203,(R u65 Z62 65)⟩,⟨Z918,(R (R Z4746 u14 14) u78 78),Z918,Z918⟩,⟨(R Z1789 u43 43),(R Z5352 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u116 116),(R Z6666 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3875,(R Z7356 u28 28),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z4927 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5532,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6792,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z514,(R (R Z4094 u14 14) u78 78),(R Z7550 u116 116),Z514⟩,⟨(R Z1366 u28 28),(R (R Z5013 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z742 71),(R Z4350 u91 91),(R (R Z7739 u28 28) u116 116),(R u71 Z742 71)⟩,⟨Z1633,(R Z5156 u84 84),Z1633,Z1633⟩,⟨(R u107 Z2444 107),Z6407,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3471,(R Z7051 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R Z7238 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z4778,Z971,Z971⟩,⟨(R u108 Z1853 108),(R Z5380 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2692 u56 56),Z6731,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z334,(R (R Z3973 u14 14) u78 78),(R Z7421 u116 116),Z334⟩,⟨(R u7 Z1148 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5606,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z575,(R Z4124 u84 84),(R Z7596 u28 28),Z575⟩,⟨Z1476,(R (R Z5045 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2308,Z6090,Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6935,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z783,Z4446,Z7776,Z783⟩,⟨Z1656,(R Z5208 u91 91),Z1656,Z1656⟩,⟨(R u104 Z2495 104),Z6466,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3524,Z7087,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z7142,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4566,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,Z7275,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z4848,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u40 40),(R Z5437 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2850 u56 56),(R Z6754 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4055 u14 14) u78 78),Z7473,(R u1 Z395 1)⟩,⟨(R Z1206 u56 56),(R (R Z4973 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2160 u44 44),Z5681,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6848,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z615,(R Z4195 u91 91),(R Z7646 u28 28),Z615⟩,⟨Z1557,(R (R Z5088 u84 84) u91 91),Z1557,Z1557⟩,⟨(R u62 Z2356 62),(R Z6254 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z6985,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7182,(R u65 Z33 65)⟩,⟨Z885,(R (R (R Z4733 u14 14) u78 78) u84 84),Z885,Z885⟩,⟨Z1758,(R Z5327 u90 90),Z1758,Z1758⟩,⟨Z2632,Z6599,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u78 78),Z3854,Z7320,(R Z294 u78 78)⟩,⟨(R Z1097 u30 30),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5502 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6777 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z456,(R (R Z4076 u14 14) u78 78),Z7514,Z456⟩,⟨(R u121 Z1280 121),(R (R Z4995 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5778,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3206 126),Z6884,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4294 u90 90),Z7706,(R u7 Z713 7)⟩,⟨Z1595,(R Z5132 u84 84),Z1595,Z1595⟩,⟨Z2415,Z6367,Z2415,Z2415⟩,⟨Z3425,Z7021,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,Z7214,(R u65 Z66 65)⟩,⟨Z926,(R (R Z4752 u84 84) u90 90),Z926,Z926⟩,⟨(R u107 Z1808 107),(R Z5357 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2664 u116 116),Z6715,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3879,Z7370,(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R (R Z4932 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 Z2058 104),Z5550,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2955 121),Z6797,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z520,(R (R Z4098 u14 14) u78 78),Z7572,Z520⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5019 u14 14) u78 78),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6006,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3260 u125 125),(R Z6907 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z749 71),Z4379,(R Z7747 u28 28),(R u71 Z749 71)⟩,⟨Z1639,(R Z5181 u84 84),Z1639,Z1639⟩,⟨Z2458,Z6414,Z2458,Z2458⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3754,(R Z7246 u116 116),Z141⟩,⟨Z977,(R Z4800 u91 91),Z977,Z977⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5403 u90 90),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u117 Z2764 117),Z6735,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3978 u84 84),(R Z7434 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4953 u14 14) u78 78) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5637,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z6821,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4131 u84 84) u91 91),(R Z7603 u116 116),(R u108 Z579 108)⟩,⟨Z1484,(R (R Z5056 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2319,Z6138,Z2319,Z2319⟩,⟨Z3321,(R Z6944 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z805 u78 78),Z4469,Z7800,(R Z805 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5221 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6491,Z2507,Z2507⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7155,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4627,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5302,Z1734,Z1734⟩,⟨Z2584,(R Z6547 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3813,(R Z7281 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),Z4858,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1951 104),(R Z5448 u91 91),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6758,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7489,(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),(R (R Z4979 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2166 108),Z5700,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3119 u116 116),Z6857,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z623 u14 14),Z4223,Z7661,(R Z623 u14 14)⟩,⟨Z1566,(R (R Z5096 u84 84) u91 91),Z1566,Z1566⟩,⟨(R u126 Z2377 126),Z6306,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z6994 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7192 u28 28),(R u1 Z37 1)⟩,⟨Z909,(R (R Z4737 u14 14) u78 78),Z909,Z909⟩,⟨Z1762,(R Z5334 u90 90),Z1762,Z1762⟩,⟨Z2638,(R Z6621 u116 116),Z2638,Z2638⟩⟩,⟨⟨(R Z298 u78 78),Z3861,Z7326,(R Z298 u78 78)⟩,⟨Z1103,(R (R (R Z4916 u14 14) u78 78) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5515,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6782,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4081 u14 14) u78 78),(R Z7524 u28 28),(R Z466 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5001 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),Z5856,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3231,Z6888,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z720 7),(R Z4322 u91 91),(R Z7716 u116 116),(R u7 Z720 7)⟩,⟨Z1603,(R Z5138 u84 84),Z1603,Z1603⟩,⟨(R u107 Z2428 107),Z6379,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3437,Z7037,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7221,(R u65 Z70 65)⟩,⟨Z940,(R Z4756 u84 84),Z940,Z940⟩,⟨Z1822,(R Z5365 u90 90),Z1822,Z1822⟩,⟨Z2674,Z6720,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),Z3883,(R Z7386 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2067 104),Z5572,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2962 121),Z6806,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,(R (R Z4103 u14 14) u78 78),Z7582,Z546⟩,⟨Z1447,(R (R Z5031 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6046,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6916,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z764,Z4393,(R Z7753 u28 28),Z764⟩,⟨Z1644,(R (R Z5193 u90 90) u91 91),Z1644,Z1644⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),Z6427,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R Z7250 u28 28),Z161⟩,⟨Z986,Z4814,Z986,Z986⟩,⟨(R Z1897 u53 53),(R Z5418 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6739,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3998,(R Z7444 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5653,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z6829 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z583,(R Z4147 u84 84),(R Z7610 u116 116),Z583⟩,⟨(R Z1495 u125 125),(R Z5067 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,Z6190,Z2330,Z2330⟩,⟨Z3326,(R Z6957 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z809,Z4486,(R Z7817 u116 116),Z809⟩,⟨(R u65 Z1689 65),Z5228,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6498,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7105 u116 116),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7122,(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z4506,Z7831,(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),Z5246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6509,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z166,Z3765,Z7259,Z166⟩,⟨Z1025,Z4838,Z1025,Z1025⟩,⟨(R u117 Z1914 117),(R Z5425 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6746 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4026,(R (R Z7451 u28 28) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R (R (R Z4965 u14 14) u78 78) u91 91),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5661,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6837 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4162 u84 84),(R Z7621 u116 116),(R u108 Z588 108)⟩,⟨(R u126 Z1530 126),(R (R Z5076 u84 84) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2344 u125 125),Z6210,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R Z6969 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,Z7162,(R u65 Z26 65)⟩,⟨Z869,Z4676,Z869,Z869⟩,⟨Z1744,(R (R Z5317 u90 90) u91 91),Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),Z6570,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3825,Z7301,(R Z268 u14 14)⟩,⟨Z1080,(R (R (R Z4904 u14 14) u78 78) u84 84),Z1080,Z1080⟩,⟨Z1959,(R Z5471 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2862 117),Z6766,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4067 u14 14) u78 78),(R Z7499 u116 116),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R (R Z4985 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z5738,Z2187,Z2187⟩,⟨(R u62 Z3182 62),Z6866,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4266 u90 90),(R Z7690 u28 28),(R Z646 u78 78)⟩,⟨Z1579,(R Z5109 u84 84),Z1579,Z1579⟩,⟨(R u126 Z2391 126),Z6325,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R Z7200 u116 116),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R (R Z4743 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1771,(R Z5342 u90 90),Z1771,Z1771⟩,⟨Z2657,(R Z6645 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z3868,Z7347,(R u7 Z314 7)⟩,⟨Z1110,(R (R Z4923 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5524,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6787,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4090 u14 14) u78 78),(R Z7537 u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1362 u28 28),(R (R Z5007 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5970,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3245,Z6893,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z736 71),(R Z4340 u91 91),(R Z7734 u28 28),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5150 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6399,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3447,Z7046,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,Z7231,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4766 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u108 Z1846 108),(R Z5374 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2682,Z6725,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z331 71),Z3931,(R Z7413 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5596,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6811,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4119 u14 14) u78 78),(R Z7591 u28 28),(R Z567 u28 28)⟩,⟨(R Z1471 u30 30),(R (R Z5040 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2288 108),Z6077,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3303 126),Z6923,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4420,Z7769,(R Z779 u14 14)⟩,⟨Z1653,(R Z5200 u90 90),Z1653,Z1653⟩,⟨(R u104 Z2488 104),(R Z6454 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3519,Z7083,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7131 u28 28),(R u1 Z14 1)⟩,⟨Z833,Z4530,Z833,Z833⟩,⟨Z1713,Z5262,Z1713,Z1713⟩,⟨Z2567,(R Z6526 u116 116),Z2567,Z2567⟩⟩,⟨⟨(R Z191 u84 84),Z3780,(R Z7270 u116 116),(R Z191 u84 84)⟩,⟨(R Z1047 u53 53),Z4843,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,(R Z5431 u91 91),Z1931,Z1931⟩,⟨(R (R Z2847 u53 53) u56 56),Z6751,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z387,(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7466 u116 116),Z387⟩,⟨Z1199,(R (R Z4969 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2145,Z5666,Z2145,Z2145⟩,⟨Z3071,(R Z6842 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z592 108),(R Z4182 u84 84),Z7637,(R u108 Z592 108)⟩,⟨Z1553,(R (R Z5083 u84 84) u90 90),Z1553,Z1553⟩,⟨Z2348,Z6239,Z2348,Z2348⟩,⟨Z3355,(R Z6980 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7174,(R u65 Z30 65)⟩,⟨Z879,Z4704,Z879,Z879⟩,⟨Z1754,(R (R Z5322 u90 90) u91 91),Z1754,Z1754⟩,⟨Z2619,Z6579,Z2619,Z2619⟩⟩,⟨⟨Z285,Z3837,Z7311,Z285⟩,⟨Z1088,(R (R (R Z4908 u14 14) u78 78) u84 84),Z1088,Z1088⟩,⟨(R Z1975 u118 118),(R Z5493 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2913 120),Z6770,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z436,(R (R Z4072 u14 14) u78 78),(R Z7510 u116 116),Z436⟩,⟨(R u57 Z1244 57),(R (R Z4991 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5752,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3202 126),Z6873,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,(R Z4286 u90 90),Z7698,Z705⟩,⟨Z1588,(R Z5126 u84 84),Z1588,Z1588⟩,⟨Z2404,Z6350,Z2404,Z2404⟩,⟨Z3415,(R Z7014 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7208,(R u65 Z63 65)⟩,⟨Z919,(R (R Z4749 u14 14) u78 78),Z919,Z919⟩,⟨(R Z1790 u43 43),(R Z5353 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u116 116),(R Z6702 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3876,(R (R Z7360 u28 28) u116 116),(R u71 Z318 71)⟩,⟨Z1119,(R (R Z4929 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z5536,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4095 u14 14) u78 78),Z7551,(R Z515 u43 43)⟩,⟨Z1439,(R (R Z5014 u14 14) u78 78),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5994,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3257,(R Z6899 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),(R Z4352 u91 91),(R Z7741 u28 28),(R u71 Z745 71)⟩,⟨Z1634,(R Z5167 u84 84),Z1634,Z1634⟩,⟨(R u107 Z2446 107),(R Z6409 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3472,Z7052,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,Z7240,(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z4788 u90 90),Z973,Z973⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5381 u90 90),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u117 Z2757 117),Z6732,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3974 u14 14) u78 78),(R Z7424 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2078 104),Z5609,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6817,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4127 u84 84) u90 90),Z7598,(R u108 Z576 108)⟩,⟨Z1478,(R (R Z5046 u14 14) u78 78),Z1478,Z1478⟩,⟨Z2310,(R Z6094 u116 116),Z2310,Z2310⟩,⟨Z3317,(R Z6936 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z790,Z4450,(R Z7780 u116 116),Z790⟩,⟨Z1657,(R Z5209 u91 91),Z1657,Z1657⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6469,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3525,Z7089,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7145,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4567,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,Z5276,Z1724,Z1724⟩,⟨Z2579,(R Z6542 u28 28),Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R Z7276 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),Z4849,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1946 u40 40),(R Z5438 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6755,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4056 u14 14) u78 78),Z7476,(R u1 Z396 1)⟩,⟨(R Z1207 u56 56),(R (R Z4974 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2161,Z5685,Z2161,Z2161⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6850,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z618,Z4199,(R (R Z7650 u28 28) u116 116),Z618⟩,⟨Z1558,(R (R Z5089 u84 84) u91 91),Z1558,Z1558⟩,⟨(R u62 Z2360 62),Z6262,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6986,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7185,(R u65 Z34 65)⟩,⟨Z887,(R (R Z4734 u14 14) u78 78),Z887,Z887⟩,⟨Z1759,(R Z5328 u90 90),Z1759,Z1759⟩,⟨Z2634,Z6602,Z2634,Z2634⟩⟩,⟨⟨(R Z295 u78 78),Z3858,(R Z7322 u28 28),(R Z295 u78 78)⟩,⟨(R Z1098 u30 30),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5508 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6779,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z460,(R (R Z4078 u14 14) u78 78),Z7515,Z460⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4996 u14 14) u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5782,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3209 126),Z6885,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4308 u90 90),Z7709,(R u7 Z714 7)⟩,⟨(R Z1600 u91 91),(R Z5133 u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2423 u43 43),Z6370,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7216,(R u65 Z67 65)⟩,⟨Z928,(R (R Z4753 u84 84) u91 91),Z928,Z928⟩,⟨Z1814,(R Z5358 u90 90),Z1814,Z1814⟩,⟨Z2668,Z6716,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),Z3880,(R Z7375 u116 116),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),(R (R Z4935 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5559,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2956 121),Z6799,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4099 u14 14) u78 78),Z7575,(R u107 Z523 107)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5020 u14 14) u78 78),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6018,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3261 u125 125),Z6910,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),Z4383,(R Z7748 u28 28),(R u71 Z751 71)⟩,⟨Z1640,(R Z5182 u84 84),Z1640,Z1640⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6418,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z157,Z3756,Z7247,Z157⟩,⟨Z980,(R Z4801 u91 91),Z980,Z980⟩,⟨Z1871,(R Z5406 u90 90),Z1871,Z1871⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6736,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3980 u84 84),Z7437,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z5642,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z6822,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z580,(R (R Z4132 u84 84) u91 91),Z7605,Z580⟩,⟨Z1485,(R (R Z5058 u84 84) u91 91),Z1485,Z1485⟩,⟨Z2320,(R Z6162 u116 116),Z2320,Z2320⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩,⟨⟨(R Z806 u78 78),Z4470,Z7802,(R Z806 u78 78)⟩,⟨(R u1 Z1666 1),Z5222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6493 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7100,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7156 u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4650,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5306,Z1735,Z1735⟩,⟨Z2585,(R Z6558 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,Z7282,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z4867,Z1070,Z1070⟩,⟨(R u104 Z1952 104),(R Z5449 u91 91),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2856 120),Z6761,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7490,(R u65 Z418 65)⟩,⟨Z1222,(R (R Z4980 u14 14) u78 78),Z1222,Z1222⟩,⟨(R u108 Z2173 108),Z5707,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6860,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z625,Z4231,Z7667,Z625⟩,⟨Z1569,(R (R Z5097 u84 84) u91 91),Z1569,Z1569⟩,⟨(R u126 Z2380 126),(R Z6309 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z6995 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7193,(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4738 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1763,(R Z5335 u90 90),Z1763,Z1763⟩,⟨Z2651,(R Z6622 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),Z3862,Z7329,(R u7 Z302 7)⟩,⟨Z1104,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1104,Z1104⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5516,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2942 57),(R Z6783 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4082 u14 14) u78 78),(R Z7525 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1312 u28 28),(R (R Z5002 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2233 107),Z5862,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3232 u64 64),Z6889,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4327 u91 91),Z7717,(R u7 Z722 7)⟩,⟨(R Z1604 u91 91),(R Z5141 u84 84),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2430,Z6390,Z2430,Z2430⟩,⟨Z3441,Z7038,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7224,(R u65 Z71 65)⟩,⟨Z942,(R Z4757 u84 84),Z942,Z942⟩,⟨Z1828,(R Z5366 u90 90),Z1828,Z1828⟩,⟨Z2675,(R Z6721 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z327 71),Z3885,Z7404,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5576,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R (R Z4104 u14 14) u78 78),(R Z7586 u116 116),Z547⟩,⟨Z1461,(R (R Z5034 u14 14) u78 78),Z1461,Z1461⟩,⟨(R u108 Z2281 108),Z6058,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3293 126),Z6918,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z768,Z4395,(R Z7756 u28 28),Z768⟩,⟨Z1646,(R Z5195 u90 90),Z1646,Z1646⟩,⟨(R u104 Z2482 104),(R Z6442 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z162,Z3760,(R Z7251 u28 28),Z162⟩,⟨Z989,Z4815,Z989,Z989⟩,⟨(R u117 Z1900 117),(R Z5420 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6740,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4002,(R Z7445 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5655,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6830,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z584,(R Z4151 u84 84),Z7612,Z584⟩,⟨(R Z1496 u125 125),(R Z5068 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6191,Z2332,Z2332⟩,⟨Z3328,Z6959,Z3328,Z3328⟩⟩,⟨⟨(R Z810 u78 78),Z4490,Z7820,(R Z810 u78 78)⟩,⟨(R u65 Z1692 65),Z5229,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6499,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7107,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36620 ok36620)
