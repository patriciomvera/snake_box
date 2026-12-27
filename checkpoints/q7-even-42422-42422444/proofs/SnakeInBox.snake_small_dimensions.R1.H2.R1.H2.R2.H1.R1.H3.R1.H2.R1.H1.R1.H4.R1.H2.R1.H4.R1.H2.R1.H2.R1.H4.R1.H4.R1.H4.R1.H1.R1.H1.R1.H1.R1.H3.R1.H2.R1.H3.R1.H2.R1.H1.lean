import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s33189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 139646432772124) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082829) (lf 8486457139288823463994) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608643239) (lf 8560226089090658467876) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 79174032212100) (lf 3506547) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 981901273039798300) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 6124949611188743929864) (lf 14430150867) (lf 14430150867)) (lf 69826572574823)) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 1117015860944044072) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930391) (lf 7305577262904345001996) (lf 136904298930391) (lf 136904298930391)) (lf 8523800631)) (node (node (lf 1302559) (lf 16643981366) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1080976068271767604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371950412022486253726) (lf 8560181044298291658772) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260687))) (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 105557411659804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 8191246172719034187814) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475363537040) (lf 1035953265466703900) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1531270608053633044) (lf 6051207670890045292552) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16040911055)) (node (node (lf 46732801187861) (lf 14227767324) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866527) (lf 1035922479140732972) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066955) (lf 7674566187574735667212) (lf 122610245066955) (lf 122610245066955)) (lf 136905775325369)) (node (node (lf 12819095707) (lf 131955086458956) (lf 12819095707) (lf 12819095707)) (node (lf 15637995717) (lf 1080983764853276724) (lf 15637995717) (lf 15637995717)) (node (lf 123709622460577) (lf 8560226081394077073430) (lf 123709622460577) (lf 123709622460577)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 123151745204252) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972619) (lf 9371972927815693402198) (lf 14966972619) (lf 14966972619)) (node (lf 132506789404901) (lf 1044942878038360132) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 102258474123304) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 7453223270889304653832) (lf 52232641372183) (lf 52232641372183)) (lf 16175194321)) (node (node (lf 10256632915856606773254) (lf 15435874344) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 102258474139700) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 8781695091172493295628) (lf 1826911) (lf 1826911)) (lf 140204310388959)) (node (node (lf 105563922088080) (lf 136353804124246) (lf 105563922088080) (lf 105563922088080)) (node (lf 15638077577) (lf 1035930175722176566) (lf 15638077577) (lf 15638077577)) (node (lf 1892579) (lf 828752502127362080) (lf 1892579) (lf 1892579)) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 1144016568389681180) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 9150621011627589025888) (lf 16174948559) (lf 16174948559)) (node (lf 130857723248842) (lf 8560226107782356140102) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731789) (lf 116557292929064) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454618) (lf 1080976068271767592) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076770979996205891734) (lf 8560181037701221892104) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023635)) (node (node (lf 120407194820755) (lf 14362001460) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953940561512599404548) (lf 1026922976333217844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025195679) (lf 8191093040436098662420) (lf 123710025195679) (lf 123710025195679)) (lf 3482023)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1026940568519524406) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229124) (lf 8560145022098342395936) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309887)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 864785690750451740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 8855401027962940342330) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805324288199) (lf 828755801064947750) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1144030862041055260) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 8559919828922833928200) (lf 14698602707) (lf 14698602707)) (lf 13503521126143398363182)) (node (node (lf 10134659219) (lf 1117015860944044043) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705567) (lf 1080990361923141672) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885013) (lf 8191020978444014092300) (lf 16711885013) (lf 16711885013)) (lf 17114800375)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504384708614) (lf 1035944469373550644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332689952801) (lf 8560289130689348747284) (lf 53332689952801) (lf 53332689952801)) (lf 3195157))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 119852807651356) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 9150621005030519259220) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243941) (lf 8191327237512327004198) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046280383705464964) (lf 1105960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1080990361923141660) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 8559964864919107715080) (lf 121510599237781) (lf 121510599237781)) (lf 140203773452495)) (node (node (lf 10182981059645083369476) (lf 15301640220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1144019871287591070) (lf 963864884029079596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 999920078253867210) (lf 7453223273088327909388) (lf 999920078253867210) (lf 999920078253867210)) (lf 1121531563521802424)) (node (node (lf 14966841503) (lf 119860995244116) (lf 14966841503) (lf 14966841503)) (node (lf 14027382921) (lf 1080987063388209204) (lf 14027382921) (lf 14027382921)) (node (lf 1013431976446263456) (lf 6125039693076896153626) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 11611234467) (lf 136347495350300) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 16175145191) (lf 1071965575314260038) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302667) (lf 16107233392) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 126450682724392) (lf 16644571321) (lf 16644571321)) (node (lf 122610110881991) (lf 828753600028393480) (lf 122610110881991) (lf 122610110881991)) (lf 1085498367919587536)) (node (node (lf 86871553228934) (lf 11543150636) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 123151745204276) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 8191029990041315360788) (lf 69825498701911) (lf 69825498701911)) (lf 140204243271870)) (node (node (lf 1008911880453079184) (lf 126458467762266) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044949476048404616) (lf 1026932871938015286) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1876069) (lf 7674584212968361459744) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 981890277923356700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 9150621013826612281444) (lf 132506252353741) (lf 132506252353741)) (node (lf 130857051963562) (lf 8781695125257353756746) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436088337) (lf 131950724382760) (lf 5436088337) (lf 5436088337)) (node (lf 532539) (lf 1080980466318344232) (lf 532539) (lf 532539)) (node (lf 53332287348821) (lf 8191327221019652587528) (lf 53332287348821) (lf 53332287348821)) (lf 1728691)) (node (node (lf 981871590588432522) (lf 15435874356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543875) (lf 1144016568389681204) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862815) (lf 7969741118750436147220) (lf 140202833862815) (lf 140202833862815)) (lf 3227913)) (node (node (lf 15235113123) (lf 94560953106460) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 1035951066443415606) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041038983332) (lf 8781695102167609573408) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195205)))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 981879282806915100) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323533) (lf 9371972912422530613306) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407143526567) (lf 909828290939273254) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 16174817455) (lf 1035945568885194780) (lf 16174817455) (lf 16174817455)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (lf 17114734831)) (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 837764092583641132) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (lf 17114783959)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 14430036163) (lf 981902372551442484) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401054597152) (lf 828752501456273430) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1333122667058085924) (lf 131948911951900) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6375989319) (lf 9150566962934502342742) (lf 6375989319) (lf 6375989319)) (node (lf 62129454243881) (lf 8781695105466144456742) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 385041) (lf 1138740) (lf 385041) (lf 385041)) (node (lf 3691405347) (lf 94561490010152) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406036) (lf 6051252706886319079432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856913489)) (node (node (lf 116558232961156) (lf 17046683676) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389089) (lf 1116987273641377836) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 8560036924712169029644) (lf 999919527894007962) (lf 999919527894007962)) (lf 2007261)) (node (node (lf 53330676293661) (lf 131955623329876) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564335813) (lf 1117018059967332404) (lf 14564335813) (lf 14564335813)) (node (lf 6778806339) (lf 7674584209669826576410) (lf 6778806339) (lf 6778806339)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 954865381221548060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395921) (lf 9150621008329054142554) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712016101) (lf 1071975470918910040) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433735) (lf 94567328481308) (lf 1433735) (lf 1433735)) (node (lf 1531963) (lf 117653515976744) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 936849886690279432) (lf 122609976631495) (lf 122609976631495)) (lf 811091)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 136347495350324) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418591) (lf 828747003763834900) (lf 69825364418591) (lf 69825364418591)) (lf 3162371)) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1117009263874179126) (lf 1663051) (lf 1663051)) (node (lf 13134550210374361710628) (lf 7231871362397781671968) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1080969471201902620) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 1103463281961631756) (lf 15101206673) (lf 15101206673)) (node (lf 1941677) (lf 8560289168072744091736) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 1026915282100977708) (lf 14026940557) (lf 14026940557)) (node (lf 532533) (lf 1117010363385823272) (lf 532533) (lf 532533)) (node (lf 1549291054346977364) (lf 5682263784414951669772) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2007253)) (node (node (lf 18143888236557) (lf 12885426230) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 1008911876090232884) (lf 15369609413) (lf 15369609413)) (node (lf 140202699612319) (lf 891813891221798932) (lf 140202699612319) (lf 140202699612319)) (lf 3178765)) (node (node (lf 55528894275619) (lf 112155286634524) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 1144039658134208566) (lf 44535388921869) (lf 44535388921869)) (node (lf 61029942616103) (lf 7969741127546529169444) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1080958476085461020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 8412679184486756958292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189808295) (lf 1044936279760633894) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 1026943867054456860) (lf 16174817425) (lf 16174817425)) (node (lf 46734814781461) (lf 7305577260705321746440) (lf 46734814781461) (lf 46734814781461)) (lf 132507192058031)) (node (node (lf 14161240211) (lf 442396) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117051) (lf 963864884029063212) (lf 140200686117051) (lf 140200686117051)) (node (lf 1558295504352788506) (lf 6125039685380314759180) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 206716307161192)) (node (node (lf 10805829783) (lf 117661435084876) (lf 10805829783) (lf 10805829783)) (node (lf 15503909063) (lf 1117010363385823284) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179297) (lf 8191102048734865047574) (lf 123710025179297) (lf 123710025179297)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 105557411676188) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 9150593984532266614870) (lf 14027448519) (lf 14027448519)) (node (lf 66527500738601) (lf 1044939579503476798) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 102266595197074) (lf 1026915279751708712) (lf 102266595197074) (lf 102266595197074)) (node (lf 1761367) (lf 8560009900915381501960) (lf 1761367) (lf 1761367)) (lf 202317723664464)) (node (node (lf 14228299908) (lf 12885426216) (lf 14228299908) (lf 14228299908)) (node (lf 1597507) (lf 8486484153190006341676) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 972878683977744396) (lf 15101305045) (lf 15101305045)) (lf 69826438225983)) (node (node (lf 10625756967207516225552) (lf 123159664394326) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564237449) (lf 1144046255204073524) (lf 14564237449) (lf 14564237449)) (node (lf 15504023779) (lf 7969741122048971030554) (lf 15504023779) (lf 15504023779)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 1026922976333217820) (lf 11611234469) (lf 11611234469)) (node (lf 12396716473473078755344) (lf 8855464099248444571744) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040878283) (lf 7969930296323065118788) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 102263909990428) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 963872580610506792) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (lf 2007267)) (node (node (lf 85231410240267290920763402) (lf 12482723892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505150469) (lf 954865381221548084) (lf 55530505150469) (lf 55530505150469)) (node (lf 105785658228184424395685918) (lf 7010501419716539875348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3252619)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 1035945568885194806) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130307766132933) (lf 882806692772347936) (lf 130307766132933) (lf 130307766132933)) (lf 3424567))) (node (node (node (lf 1188959098322862084) (lf 3506545) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433771) (lf 1035940071326973980) (lf 1433771) (lf 1433771)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (lf 15906676941)) (node (node (lf 1319057) (lf 131950724382772) (lf 1319057) (lf 1319057)) (node (lf 434205) (lf 1117012562409111592) (lf 434205) (lf 434205)) (node (lf 123709622509781) (lf 6272559594774731063308) (lf 123709622509781) (lf 123709622509781)) (lf 8121147479)) (node (node (lf 18143888187405) (lf 15033172022) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 1116998268757737524) (lf 15369543813) (lf 15369543813)) (node (lf 8265145767599913156766) (lf 1044936278552674324) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326221)) (node (node (lf 55528894341157) (lf 125351036780572) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 8412580091001303466042) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 108203214782563847118798918) (lf 936849888569327652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 94561490010140) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849541) (lf 8855392020763685584954) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726957799) (lf 8191327236412815376420) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1008922871206674460) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 7231754255613330292744) (lf 14698586323) (lf 14698586323)) (lf 62129856897071)) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 1035953265466703912) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885015) (lf 7453151215494289850380) (lf 16711885015) (lf 16711885015)) (lf 7986798679)) (node (node (lf 2214846491) (lf 17046683702) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1144026463994478644) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 7674755343157132083220) (lf 1843297) (lf 1843297)) (lf 3293455))) (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 112155286732828) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 8855464092651374805076) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266164902) (lf 7969930279830390702118) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 9328361479) (lf 112711552835717) (lf 112711552835717)) (node (lf 131954281660560) (lf 1080989262411497500) (lf 131954281660560) (lf 131954281660560)) (node (lf 1531272257522401300) (lf 7305586267904576503816) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16040911023)) (node (node (lf 46732801122309) (lf 14362001436) (lf 46732801122309) (lf 46732801122309)) (node (lf 864796144299262110) (lf 1080958476085526572) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245066907) (lf 6125057699778824273932) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 13356277897) (lf 1144034160575987764) (lf 13356277897) (lf 13356277897)) (node (lf 1013431976714764496) (lf 8560262110191096102934) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 125351036895260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714443) (lf 8855473100950141190230) (lf 16040714443) (lf 16040714443)) (node (lf 136904835916005) (lf 936857586492899398) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 105557411659816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 7674584199774221926408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16175177961)) (node (node (lf 10256777031044682629126) (lf 16107044904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6644359235) (lf 105557411676212) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034775) (lf 5682272796012252938260) (lf 53332690034775) (lf 53332690034775)) (lf 140204310388927)) (node (node (lf 123156108132496) (lf 139652339056726) (lf 123156108132496) (lf 123156108132496)) (node (lf 15638143113) (lf 1116994970222805046) (lf 15638143113) (lf 15638143113)) (node (lf 15504007331) (lf 7010501426313609642016) (lf 15504007331) (lf 15504007331)) (lf 3522857))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 918839882200645660) (lf 15906218149) (lf 15906218149)) (node (lf 15101206733) (lf 9371981940512506298464) (lf 15101206733) (lf 15101206733)) (node (lf 130857723248810) (lf 8560262136579375169606) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 116557561364520) (lf 5435957261) (lf 5435957261)) (node (lf 104466155389082) (lf 1117004865827602472) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061472918) (lf 7674755336560062316552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023603)) (node (node (lf 120409073901723) (lf 14630469684) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953940565910645915652) (lf 1035930175722176564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025162959) (lf 8560027921910960783380) (lf 123710025162959) (lf 123710025162959)) (lf 3383707)) (node (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 1117012562409111606) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229092) (lf 8560226086891635212320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 918828887084204060) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323589) (lf 8412724206189379584058) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288167) (lf 855785095410728998) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 981902372551442460) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 5534689829625983565832) (lf 14430134467) (lf 14430134467)) (lf 110621361578709332299202606)) (node (node (lf 10403094675) (lf 1080989264223535204) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 1117019159478976552) (lf 69823216672815) (lf 69823216672815)) (node (lf 16711950553) (lf 8559955859918876213260) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511622) (lf 1080980466318344244) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332287299617) (lf 8781695095570539806740) (lf 53332287299617) (lf 53332287299617)) (lf 3227925))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 123151745187868) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 66527500755045) (lf 8560262118987189125158) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401546) (lf 425991) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959857203) (lf 1117019159478976540) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 5903651732698609958920) (lf 119311307415701) (lf 119311307415701)) (lf 140203773452463)) (node (node (lf 83418980840616371454885892) (lf 15435874332) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1144019321196232862) (lf 1008900880973873196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 999920078253867162) (lf 7674584201973245181964) (lf 999920078253867162) (lf 999920078253867162)) (lf 9187586568371679461560)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638143175) (lf 1117015860944044084) (lf 15638143175) (lf 15638143175)) (node (lf 1013430876934635680) (lf 828750302701420570) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 139646432886812) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 8486511200076538052698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712016103) (lf 936859785516154954) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 2031801) (lf 131948911951912) (lf 2031801) (lf 2031801)) (node (lf 122610110881943) (lf 7674593206973476683784) (lf 122610110881943) (lf 122610110881943)) (lf 974947)) (node (node (lf 963857191810515078) (lf 116559775957036) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161600707) (lf 125351036895284) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 8559964871516177481748) (lf 69825498701903) (lf 69825498701903)) (lf 140204243140798)) (node (node (lf 123158188531856) (lf 139652607492186) (lf 123158188531856) (lf 123158188531856)) (node (lf 1044953874094915720) (lf 1117004865827602486) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 57731139018789) (lf 7969732118148251156512) (lf 57731139018789) (lf 57731139018789)) (lf 3309867))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1008911876090232860) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 9150666049822886068324) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974509) (lf 8560262142076933308496) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 136348770959400) (lf 9731940489) (lf 9731940489)) (node (lf 483381) (lf 1117009263874179112) (lf 483381) (lf 483381)) (node (lf 66526426882133) (lf 8560262102494514708488) (lf 66526426882133) (lf 66526426882133)) (lf 1108019663920054450)) (node (node (lf 981886983952621706) (lf 16107044916) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111747289283) (lf 918839882200645684) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612375) (lf 8191102047635353419796) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 3489988636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1080987063388209206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1008900880973791260) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 8855473085556978401338) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805726941383) (lf 936849888703545382) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 1008926169741606940) (lf 12953428113) (lf 12953428113)) (node (lf 8043744303020015894674) (lf 6124985639985762959368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16175194319)) (node (node (lf 12013723795) (lf 327708) (lf 12013723795) (lf 12013723795)) (node (lf 96114251522628260181950494) (lf 864785690750517292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275530) (lf 828747003226963980) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 16577781975)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 1008923970718318644) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212113) (lf 828753600967917590) (lf 123710025212113) (lf 123710025212113)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 10920940888539839889416) (lf 136347495333916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731143) (lf 8412724221582542372950) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 936849888971980842) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 1105974) (lf 647185) (lf 647185)) (node (lf 3691405331) (lf 94561624227880) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 6125039683181291503624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1657386792662138960)) (node (node (lf 14228299922) (lf 11543085096) (lf 14228299922) (lf 14228299922)) (node (lf 12953575585) (lf 9150422824656682041388) (lf 12953575585) (lf 12953575585)) (node (lf 15101305051) (lf 882806691430170636) (lf 15101305051) (lf 15101305051)) (lf 1941725)) (node (node (lf 10625612834976808796176) (lf 136353669906516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638077637) (lf 1144039658134208564) (lf 15638077637) (lf 15638077637)) (node (lf 6778806307) (lf 7969732114849716273178) (lf 6778806307) (lf 6778806307)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 963872580610506780) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 9371981937213971415130) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712081641) (lf 1044957171689521246) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695879) (lf 3489890311) (lf 1695879) (lf 1695879)) (node (lf 4228341787) (lf 123151745204264) (lf 4228341787) (lf 4228341787)) (node (lf 135804653068487) (lf 972878683709308936) (lf 135804653068487) (lf 135804653068487)) (lf 811059)) (node (node (lf 50029859676187) (lf 136350985551916) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 139646432886836) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664186958) (lf 6051252713483388846100) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3187075)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 1144030862041055286) (lf 50033081294923) (lf 50033081294923)) (node (lf 1603338648727093284) (lf 7453232291282698944544) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506485))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1116998268757737500) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 134702523645972) (lf 16174948497) (lf 16174948497)) (node (lf 16175177957) (lf 8781695132953935151192) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 102263909990452) (lf 10805715081) (lf 10805715081)) (node (lf 532525) (lf 1008926169741606952) (lf 532525) (lf 532525)) (node (lf 1549304248486510676) (lf 5903624713299868942348) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2023543)) (node (node (lf 2214830107) (lf 13690830902) (lf 2214830107) (lf 2214830107)) (node (lf 13758931077) (lf 1026926274868150324) (lf 13758931077) (lf 13758931077)) (node (lf 140202699579599) (lf 936849887495585812) (lf 140202699579599) (lf 140202699579599)) (lf 3195149)) (node (node (lf 29140078370853) (lf 116553870016540) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 1080990361923141686) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273252903) (lf 8560036937906308562980) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1144008871808172060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898132620) (lf 8855401042256591503444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394310) (lf 1071957877524906022) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564794618000) (lf 1035951066443415580) (lf 105564794618000) (lf 105564794618000)) (node (lf 48933972254741) (lf 7969660047360073564168) (lf 48933972254741) (lf 48933972254741)) (lf 140203907735759)) (node (node (lf 7748434236364146507923) (lf 12482723868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 981879282806980652) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610379350219) (lf 828750301761896460) (lf 122610379350219) (lf 122610379350219)) (lf 206716307161176)) (node (node (lf 12819112095) (lf 123158993305676) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 1144031961552699444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 972878684648833046) (lf 123710025113761) (lf 123710025113761)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 112155286749212) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966989007) (lf 8486529212276024311894) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642281) (lf 909834889216999492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 29140480991253) (lf 1035922479140667432) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 828752500516749320) (lf 52232775721031) (lf 52232775721031)) (lf 16175194349)) (node (node (lf 1237015) (lf 14227767336) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 8486511174787770613804) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 7969903243938975268876) (lf 15101305037) (lf 15101305037)) (lf 1720444884563640414)) (node (node (lf 10625756967207516209168) (lf 125358687682646) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15637979273) (lf 954865381221548086) (lf 15637979273) (lf 15637979273)) (node (lf 1876195) (lf 8560036932408750424090) (lf 1876195) (lf 1876195)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 11611234445) (lf 1035930175722176540) (lf 11611234445) (lf 11611234445)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (node (lf 16040878251) (lf 8560262135479863541828) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 105562444922908) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 1026922976333217832) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 7674737322161552801800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007251)) (node (node (lf 85232590831888008332066826) (lf 12885426228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021381) (lf 963872580610506804) (lf 55531042021381) (lf 55531042021381)) (node (lf 105785658223678075989245982) (lf 7305649324896429572116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3260675)) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 1117010363385823286) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307766132901) (lf 909828290536620064) (lf 130307766132901) (lf 130307766132901)) (lf 3473719))) (node (node (node (lf 9740061023700435124228) (lf 3359091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433767) (lf 1080976068271767580) (lf 1433767) (lf 1433767)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (lf 15906676909)) (node (node (lf 14027071633) (lf 963886877550231636) (lf 14027071633) (lf 14027071633)) (node (lf 368669) (lf 1026943867054456872) (lf 368669) (lf 368669)) (node (lf 14564384981) (lf 828743704692031500) (lf 14564384981) (lf 14564384981)) (lf 8121147447)) (node (node (lf 2214830101) (lf 15301640246) (lf 2214830101) (lf 2214830101)) (node (lf 125908377247941) (lf 1144019866924613684) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918371161194654) (lf 7453367392674450538516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162383)) (node (node (lf 88255274414891845003001860) (lf 126450682626076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082885) (lf 8412634134196832010298) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798886) (lf 999900283352629284) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 94561624227868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 8265105217603160948794) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 8560262117887677497380) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1035944469373550620) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (lf 69826572574767)) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1080989262411497512) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 7674512144379207122956) (lf 15101272277) (lf 15101272277)) (lf 7986798647)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512300269574) (lf 963886874261880884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332690018385) (lf 8560226080294565445652) (lf 53332690018385) (lf 53332690018385)) (lf 3326223))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 126455515504774) (lf 116553870114844) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 8191291208715307974694) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774698310208405636) (lf 1105948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131954281644176) (lf 1117018059967332380) (lf 131954281644176) (lf 131954281644176)) (node (lf 119311307530389) (lf 7969669054559328321544) (lf 119311307530389) (lf 119311307530389)) (lf 17114718415)) (node (node (lf 10182836931262867980292) (lf 14630469660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1144019871287689390) (lf 1116987273641361452) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 122610245001371) (lf 828752500785184780) (lf 122610245001371) (lf 122610245001371)) (lf 1121531563521933528)) (node (node (lf 12819095703) (lf 139651667968076) (lf 12819095703) (lf 12819095703)) (node (lf 14564335815) (lf 1026943867054456884) (lf 14564335815) (lf 14564335815)) (node (lf 1013431976714764448) (lf 8781695096670051434518) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326235))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 126450682740764) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 9371981935014948159574) (lf 14966972615) (lf 14966972615)) (node (lf 15638257893) (lf 999907981276201030) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 1573049) (lf 117653515960360) (lf 1573049) (lf 1573049)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175177937)) (node (node (lf 10256777044239291965446) (lf 16643981352) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13356277955) (lf 116553870131252) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 6051207677487115059220) (lf 53332690034767) (lf 53332690034767)) (lf 140203773386943)) (node (node (lf 123158188531870) (lf 123159932829786) (lf 123158188531870) (lf 123158188531870)) (node (lf 1044953874766020804) (lf 954875276826345526) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1859779) (lf 7231862355198526914592) (lf 1859779) (lf 1859779)) (lf 3162411))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 15906218125) (lf 954868679756480540) (lf 15906218125) (lf 15906218125)) (node (lf 16174948557) (lf 9372063005305799114848) (lf 16174948557) (lf 16174948557)) (node (lf 130857723052202) (lf 8560289158177139441734) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731785) (lf 126452897726504) (lf 2214731785) (lf 2214731785)) (node (lf 102816283967642) (lf 1026937269984591912) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798001593970114710) (lf 7969930263337716285448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1859795)) (node (node (lf 120409073868947) (lf 15033172020) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940565911115702276) (lf 1080966172666970164) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140202833862871) (lf 828753600833699860) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 15235080355) (lf 136355548954736) (lf 15235080355) (lf 15235080355)) (node (lf 13893198019) (lf 1144034160575987766) (lf 13893198019) (lf 13893198019)) (node (lf 9003056068993060733092) (lf 8560262115688654241824) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 954857684640038940) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8855464078357723643962) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 882806693175001126) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 12953444525) (lf 1008923970718318620) (lf 12953444525) (lf 12953444525)) (node (lf 14430134419) (lf 5682263782215928414216) (lf 14430134419) (lf 14430134419)) (lf 13503584176538181550126)) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 1117024657037197352) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117015867454570708) (lf 8781316788803793485836) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 16712130775)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1117009263874179124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457315920) (lf 8560009908611962896406) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 125351036878876) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 8412697199984778100822) (lf 6375989323) (lf 6375989323)) (node (lf 57731273498665) (lf 8560289140584953397286) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 1105972) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187619) (lf 1144040757645852700) (lf 3557187619) (lf 3557187619)) (node (lf 121510330671253) (lf 6051225685288554807304) (lf 121510330671253) (lf 121510330671253)) (lf 9372026984762097385646)) (node (node (lf 10182981059645553156100) (lf 16107044892) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1581121) (lf 1026915279751790636) (lf 1581121) (lf 1581121)) (node (lf 999920078253801626) (lf 8560027917512914272268) (lf 999920078253801626) (lf 999920078253801626)) (lf 1121530463204868280)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 1144037459110920244) (lf 14564253833) (lf 14564253833)) (node (lf 1859683) (lf 7231862351899992031258) (lf 1859683) (lf 1859683)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 864793387331960860) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 999913478834339920) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695883) (lf 17046683655) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 136347495333928) (lf 16644571321) (lf 16644571321)) (node (lf 135804250415303) (lf 8781397851398063046664) (lf 135804250415303) (lf 135804250415303)) (lf 974931)) (node (node (lf 117657878806662) (lf 123156845821996) (lf 117657878806662) (lf 117657878806662)) (node (lf 15235342531) (lf 126450682740788) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701855) (lf 6051225691885624573972) (lf 69825498701855) (lf 69825498701855)) (lf 140203706269886)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (node (lf 1044953874766020744) (lf 963886874261880886) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1603338648727339076) (lf 8560027928508030550048) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3326251))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1026926274868150300) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 9372026978707803340900) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941733) (lf 8560289163674697580624) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 94567328546860) (lf 10805715085) (lf 10805715085)) (node (lf 483373) (lf 1035945568885194792) (lf 483373) (lf 483373)) (node (lf 66526963769431) (lf 8781695088973470040072) (lf 66526963769431) (lf 66526963769431)) (lf 2040053)) (node (node (lf 8043618172539877081226) (lf 16643981364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 954868679756480564) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 8560036929110215540756) (lf 122610245099679) (lf 122610245099679)) (lf 3293449)) (node (node (lf 1351717) (lf 102258474024988) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1117015860944044086) (lf 1679437) (lf 1679437)) (node (lf 61029942616163) (lf 7305658340891777351716) (lf 61029942616163) (lf 61029942616163)) (lf 3260741)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 1026915279751708700) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 9371981919621785370682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941351) (lf 972878685722574886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817453) (lf 1035947767908483100) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (lf 16175194287)) (node (node (lf 14161207443) (lf 11543085084) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405487) (lf 918828887084269612) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275482) (lf 7453178237092054122508) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 2039929)) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (node (lf 14430101703) (lf 1026938369496236084) (lf 14430101703) (lf 14430101703)) (node (lf 123710025212065) (lf 7305658333195195957270) (lf 123710025212065) (lf 123710025212065)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 1333122667058069512) (lf 139646432870428) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 7449862223) (lf 8486511197877514797142) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642341) (lf 972878685991010346) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 12886007872) (lf 385035) (lf 385035)) (node (lf 12550824099) (lf 963864884028997672) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 828750301493461000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 202317723713640)) (node (node (lf 116558232961156) (lf 426024) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526433) (lf 8486457131592242069548) (lf 12953526433) (lf 12953526433)) (node (lf 14832853205) (lf 909828289194442764) (lf 14832853205) (lf 14832853205)) (lf 16376496348)) (node (node (lf 10625756950164884652048) (lf 139652204838996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027366537) (lf 1080990361923141684) (lf 14027366537) (lf 14027366537)) (node (lf 6913024067) (lf 828753601236353050) (lf 6913024067) (lf 6913024067)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 981886979388424220) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 9372063002007264231514) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117024664621465828) (lf 1071984267011932264) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433759) (lf 3489890315) (lf 1433759) (lf 1433759)) (node (lf 3959775259) (lf 125351036895272) (lf 3959775259) (lf 3959775259)) (node (lf 122609976533143) (lf 1044936277747367944) (lf 122609976533143) (lf 122609976533143)) (lf 1666396739890462770)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 864793387331960884) (lf 55531042021443) (lf 55531042021443)) (node (lf 105784551419033653416149022) (lf 6125039689778361270292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195139)) (node (node (lf 3422871587) (lf 139653010145376) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 1008923970718318646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108474425509) (lf 7674593220167616217120) (lf 128108474425509) (lf 128108474425509)) (lf 3522869))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1144019866924613660) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 134702523793446) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 8781695136252470034526) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187977) (lf 125353654517812) (lf 1187977) (lf 1187977)) (node (lf 532509) (lf 1035947767908483112) (lf 532509) (lf 532509)) (node (lf 1549304248956297302) (lf 6051198665889813790732) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 8523817079)) (node (node (lf 15944730714125) (lf 14227767350) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674949) (lf 1035933474257109044) (lf 15369674949) (lf 15369674949)) (node (lf 140202699579551) (lf 972878684514615316) (lf 140202699579551) (lf 140202699579551)) (lf 3244301)) (node (node (lf 55528357437477) (lf 117653515862044) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 1144040757645852726) (lf 44535388872717) (lf 44535388872717)) (node (lf 65428391780423) (lf 8781397866791225835556) (lf 65428391780423) (lf 65428391780423)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3624304668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 8412724220483030745172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394278) (lf 7969876236634862157862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 131954281660588) (lf 1080987063388209180) (lf 131954281660588) (lf 131954281660588)) (node (lf 1531272257522516036) (lf 8191020976244990836744) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140203907735727)) (node (node (lf 1220629) (lf 12885426204) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 1008900880973856812) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610379350171) (lf 7231844329804901122060) (lf 122610379350171) (lf 122610379350171)) (lf 206716307046488)) (node (node (lf 14966595743) (lf 125358016593996) (lf 14966595743) (lf 14966595743)) (node (lf 14027382981) (lf 1008926169741606964) (lf 14027382981) (lf 14027382981)) (node (lf 123709890961569) (lf 1044936278686892054) (lf 123709890961569) (lf 123709890961569)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 116553870131228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 8855464093750886432854) (lf 16040730831) (lf 16040730831)) (node (lf 13282196226605860044900) (lf 936856486981271620) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81605370723245044590002182) (lf 14362402902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 1116987273641295912) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 7231862342004387381256) (lf 52232775720983) (lf 52232775720983)) (lf 132507192074449)) (node (node (lf 47830836371475) (lf 14362001448) (lf 47830836371475) (lf 47830836371475)) (node (lf 5033730115) (lf 8486529189186280128556) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 8560226075896518934540) (lf 14832804045) (lf 14832804045)) (lf 1720444884563640382)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638143185) (lf 963872580610506806) (lf 15638143185) (lf 15638143185)) (node (lf 15369789635) (lf 936849887898239002) (lf 15369789635) (lf 15369789635)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 15906218155) (lf 1080966172666970140) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573325) (lf 9371972933313251541088) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040681643) (lf 8781695121958818873412) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 125353654517788) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 1035930175722176552) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191327264458147414166) (lf 7969885227341442498568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007219)) (node (node (lf 85232590957989897477251082) (lf 13690830900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940565911115702338) (lf 981886979388424244) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123710025195735) (lf 7674584206371291693076) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1144031961552699446) (lf 13893214411) (lf 13893214411)) (node (lf 128108474179749) (lf 936849888300892192) (lf 128108474179749) (lf 128108474179749)) (lf 3244351))) (node (node (node (lf 1188972292462395396) (lf 3391859) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564847) (lf 1144026463994478620) (lf 1564847) (lf 1564847)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (lf 15906480301)) (node (node (lf 1712273) (lf 1008922871206674443) (lf 1712273) (lf 1712273)) (node (lf 1564735) (lf 1035951066443415592) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 7010429357724455305228) (lf 136903762043093) (lf 136903762043093)) (lf 8523800679)) (node (node (lf 2214830093) (lf 15435874358) (lf 2214830093) (lf 2214830093)) (node (lf 125907840311429) (lf 1026932871938015284) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371954918371161129118) (lf 7674728321559367811092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211535)) (node (node (lf 125905692565667) (lf 131948911853596) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 7896161328929044070458) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777123) (lf 1044936279626416164) (lf 131407277777123) (lf 131407277777123)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 837764092583575580) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 8412679170193105797178) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777063) (lf 8781695104366632828964) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1080980466318344220) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7674476113383164837896) (lf 14295916691) (lf 14295916691)) (lf 69826438291535)) (node (node (lf 5570224147) (lf 1008923970718318603) (lf 5570224147) (lf 5570224147)) (node (lf 69823216705591) (lf 1117018059967332392) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930389) (lf 7969660049559096819724) (lf 136904298930389) (lf 136904298930389)) (lf 7986667575)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106338197510) (lf 1008922871206674484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690018337) (lf 8191327227616722354196) (lf 53332690018337) (lf 53332690018337)) (lf 3178773))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 117653515960348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 1908841) (lf 8560226090190170095654) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 1138716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 1144039658134208540) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 8191029983444245594120) (lf 117112149942421) (lf 117112149942421)) (lf 17114718383)) (node (node (lf 10182981046450943836164) (lf 15033171996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1144019871287689374) (lf 1144008871808237612) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 120410684874907) (lf 7231862344203410636812) (lf 120410684874907) (lf 120410684874907)) (lf 1121531563521933496)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (node (lf 15638077639) (lf 1035951066443415604) (lf 15638077639) (lf 15638077639)) (node (lf 1013431976714698912) (lf 6051252716781923729434) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 131948911968284) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 9372062999808240975958) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803303) (lf 1044943977549987910) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 16644571321) (lf 125351036878888) (lf 16644571321) (lf 16644571321)) (node (lf 119311441748167) (lf 8781388844198808289288) (lf 119311441748167) (lf 119311441748167)) (lf 16175145169)) (node (node (lf 84023517546408279781031942) (lf 17046683688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 117653515976756) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 7969669061156398088212) (lf 69825498701915) (lf 69825498701915)) (lf 140204243271902)) (node (node (lf 1008911880453079184) (lf 125358956118106) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972891882010476680) (lf 963882476215304246) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1859747) (lf 7453223284083444187168) (lf 1859747) (lf 1859747)) (lf 3195179))) (node (node (node (lf 188423) (lf 3260783) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 963875879145439260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 8855473108646722584676) (lf 14027432081) (lf 14027432081)) (node (lf 129757540335786) (lf 8781650087062056714310) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 855786745484361882) (lf 1035944469373550632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 8560226073697495678984) (lf 1777753) (lf 1777753)) (lf 1859763)) (node (node (lf 837756402512576650) (lf 15301640244) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14295802051) (lf 1116994970222805044) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862863) (lf 7010510426915794632724) (lf 140202833862863) (lf 140202833862863)) (lf 3211529)) (node (node (lf 12013887651) (lf 139654083887216) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 1026943867054456886) (lf 14698537163) (lf 14698537163)) (node (lf 9003074083391570215076) (lf 8560289137286418513952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 963864884028997660) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301325) (lf 9150611983537613340730) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 16174669997) (lf 1026938369496236060) (lf 16174669997) (lf 16174669997)) (node (lf 14698569923) (lf 5903624711100845686792) (lf 14698569923) (lf 14698569923)) (lf 16175194343)) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 94561624293420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 6051225687487578062860) (lf 1794139) (lf 1794139)) (lf 17114783975)) (node (node (lf 6375596059) (lf 117660629778496) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 1144030862041055284) (lf 13893165251) (lf 13893165251)) (node (lf 1585320401457315872) (lf 6125057705276382412822) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 126450682724380) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 8486484176279750525014) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642343) (lf 8781650069469870669862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 425995) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 1144046255204073500) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 7231817306008113594376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1974385)) (node (node (lf 10000416900) (lf 16643981340) (lf 10000416900) (lf 10000416900)) (node (lf 12953575609) (lf 1035922479140749356) (lf 12953575609) (lf 12953575609)) (node (lf 990912328639266970) (lf 828753600296828940) (lf 990912328639266970) (lf 990912328639266970)) (lf 2007277)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (node (lf 15637995657) (lf 1080989262411497524) (lf 15637995657) (lf 15637995657)) (node (lf 6913040483) (lf 7453223280784909303834) (lf 6913040483) (lf 6913040483)) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 12550758563) (lf 918836583665713180) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 9371972930014716657754) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145189) (lf 1044953873154637912) (lf 16175145189) (lf 16175145189))) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (node (lf 16644571321) (lf 102258474139688) (lf 16644571321) (lf 16644571321)) (node (lf 119311441649815) (lf 891813890416492552) (lf 119311441649815) (lf 119311441649815)) (lf 974899)) (node (node (lf 117658348609670) (lf 125355869110316) (lf 117658348609670) (lf 117658348609670)) (node (lf 14161633475) (lf 131948911968308) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 6125012668180596998164) (lf 69825364451415) (lf 69825364451415)) (lf 1148553160883421374)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874766004360) (lf 1008922871206674486) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1603338648727339044) (lf 828753601639006240) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1035933474257109020) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 9150666050922397696102) (lf 16175079633) (lf 16175079633)) (node (lf 1941709) (lf 8781650092559614853200) (lf 1941709) (lf 1941709))) (node (node (lf 1187981) (lf 837764098019508268) (lf 1187981) (lf 1187981)) (node (lf 483357) (lf 1080981565829988392) (lf 483357) (lf 483357)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (lf 2007269)) (node (node (lf 18143888236565) (lf 17046683700) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867589) (lf 981890277923356724) (lf 14295867589) (lf 14295867589)) (node (lf 140202699612367) (lf 882806691967041556) (lf 140202699612367) (lf 140202699612367)) (lf 3326217)) (node (node (lf 55528357404707) (lf 105557411561500) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921925) (lf 1080989262411497526) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 7674593222366639472676) (lf 61029942616135) (lf 61029942616135)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1035922479140667420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 9371972922318135263308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174653585) (lf 1080983764853276700) (lf 16174653585) (lf 16174653585)) (node (lf 48933972369429) (lf 7010429355525432049672) (lf 48933972369429) (lf 48933972369429)) (lf 140203907735783)) (node (node (lf 12013756563) (lf 426012) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 954857684640104492) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224209946) (lf 6051252709085342334988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 1693419988264484952)) (node (node (lf 10805829787) (lf 116561923440716) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 1035945568885194804) (lf 15503843527) (lf 15503843527)) (node (lf 123710025179345) (lf 7969741119849947774998) (lf 123710025179345) (lf 123710025179345)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 102258474139676) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8855446079352376918102) (lf 14027448523) (lf 14027448523)) (node (lf 62129454227497) (lf 972881985465417790) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 385055) (lf 13691314252) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 1008900880973791272) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 7674566185375712411656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 202317723713616)) (node (node (lf 116558232961156) (lf 12482723880) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115624272032) (lf 8486466138791496826924) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832853197) (lf 936849886958714892) (lf 14832853197) (lf 14832853197)) (lf 2089087)) (node (node (lf 10625756967207516225564) (lf 119861129461846) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15638143173) (lf 1117024657037197364) (lf 15638143173) (lf 15638143173)) (node (lf 6913024035) (lf 7231871359099246788634) (lf 6913024035) (lf 6913024035)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 1008908577555300380) (lf 3020251149) (lf 3020251149)) (node (lf 12396716473473078771728) (lf 8486529217773582450784) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040960203) (lf 8560226103384309628990) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695903) (lf 9328558108) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 131948911968296) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 7453367386077380771848) (lf 135804653068439) (lf 135804653068439)) (lf 2023669)) (node (node (lf 50031738740763) (lf 442420) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 918836583665713204) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 828750302298767380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227907)) (node (node (lf 6644097059) (lf 126459138850916) (lf 6644097059) (lf 6644097059)) (node (lf 12175202411205714526218) (lf 1026938369496236086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 125909316706469) (lf 8560036935707285307424) (lf 125909316706469) (lf 125909316706469)) (lf 3359031))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 1026932871938015260) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 1103509465208782916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175177901)) (node (node (lf 14026940553) (lf 126453166161972) (lf 14026940553) (lf 14026940553)) (node (lf 434221) (lf 1080983764853276712) (lf 434221) (lf 434221)) (node (lf 1549304248956297300) (lf 6124985642184786214924) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 8121147495)) (node (node (lf 1946378261) (lf 14362001462) (lf 1946378261) (lf 1946378261)) (node (lf 14295801989) (lf 1080969471201902644) (lf 14295801989) (lf 14295801989)) (node (lf 9371954918371161194702) (lf 999900282278887444) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260685)) (node (node (lf 55528894308389) (lf 123151745089564) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 1117024657037197366) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61029808136231) (lf 855785095276511268) (lf 61029808136231) (lf 61029808136231)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 95668720124038) (lf 102258474123292) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898083468) (lf 8855446078252865290324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8781695141208057757862) (lf 7969885243834116915238) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 131953073684624) (lf 1144037459110920220) (lf 131953073684624) (lf 131953073684624)) (node (lf 1531272257522515988) (lf 8559955857719852957704) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114718439)) (node (node (lf 46731190509587) (lf 13690830876) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200551866543) (lf 1026915279751774252) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510733373595) (lf 7453205258689818394636) (lf 121510733373595) (lf 121510733373595)) (lf 136905775456441)) (node (node (lf 10671579287) (lf 126457528238156) (lf 10671579287) (lf 10671579287)) (node (lf 14564253893) (lf 1035947767908483124) (lf 14564253893) (lf 14564253893)) (node (lf 123709890896033) (lf 7969930271034297679894) (lf 123709890896033) (lf 123709890896033)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 117653515976732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 9150611998930776129622) (lf 13893198023) (lf 13893198023)) (node (lf 13282160193960349040680) (lf 972885284000301124) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187979) (lf 15033171975) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 3624304680) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 7305649318299359805448) (lf 48934106488855) (lf 48934106488855)) (lf 16175194345)) (node (node (lf 47832446984211) (lf 15301640232) (lf 47832446984211) (lf 47832446984211)) (node (lf 5033746499) (lf 8855473077860397006892) (lf 5033746499) (lf 5033746499)) (node (lf 1008927827197329612) (lf 8560289126291302236172) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 1720444884563509310)) (node (node (lf 123708011454609) (lf 131955757547606) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335753) (lf 1026922976333217846) (lf 14564335753) (lf 14564335753)) (node (lf 15369789603) (lf 6125057710773940551712) (lf 15369789603) (lf 15369789603)) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1116994970222805020) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 8855473106447699329120) (lf 15101206735) (lf 15101206735)) (node (lf 15235375275) (lf 7969930297422576746566) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 9328558120) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454634) (lf 1080966172666970152) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061571222) (lf 8191246156226359771144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023651)) (node (node (lf 85232590957989897410068490) (lf 14227767348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953868503918561476612) (lf 1008908577555300404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202833862875) (lf 7969732111551181389844) (lf 140202833862875) (lf 140202833862875)) (lf 3350935)) (node (node (lf 15235063971) (lf 131956831289446) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1008926169741606966) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307497435301) (lf 972878685319921696) (lf 130307497435301) (lf 130307497435301)) (lf 3277119))) (node (node (node (lf 1188972292932182022) (lf 3424627) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1958063) (lf 963886874261880860) (lf 1958063) (lf 1958063)) (node (lf 6107619411) (lf 6051162634893771505672) (lf 6107619411) (lf 6107619411)) (lf 1957999)) (node (node (lf 1204243) (lf 1026937272333533268) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1080987063388209192) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272279) (lf 7231790286609372577804) (lf 15101272279) (lf 15101272279)) (lf 8523800663)) (node (node (lf 1946329101) (lf 16107044918) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182341) (lf 1035940071326974004) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371954918370892693662) (lf 8191246162823429537812) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244303)) (node (node (lf 125905692565637) (lf 136347495235612) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 8265096210403906191418) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608643271) (lf 8560172045895129923620) (lf 128108608643271) (lf 128108608643271)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p33189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffe44987fe8ef7023c13c80da80f7019405e877b11221d9403d80051f7d0a5e14b80da8feb1ce42ad477f817a3d340a14079817a1dec3bf889111061d943fa8079000e0e127f0c07104f6036a7efcf7103713f5e0c680851fad3f762c184529fb7160c22b4fd9887616023ddc2c10f753f5e08282c11edd3f5623380da9fa7031c1514fd18846019419f83869f9f01941c34fcd80ca001c03c47858f0a02f27e5c06502853f2617f81b29d3b162474e4fc78ed220323acc0650eb13f163ae838a9f871dec05e4fc18c82080a7dfc20b043121f644a887d0da93ef636382a280ff019403f4fbb80ca08a401f80769f730b5c1874fb79e8601fa7dac06500f13d56032804100f13ca62c484568f7701947aa883f0f76085c00880051e513d56032876d0f323d523efc8690fbd3ece363829e9e6302f479881b89f63094c14d4faf8f2a1e8279ac017017a3cd43aa47cb907e1f2a7d6c06f034e132c0a547eb91061faa7d5c6bf1d411fee3f187fa9f53076c100477d8efa02f27d3c335059d3a7605e84571d3a1dea7d2c03d00ca03940b780790f1204927d1c71505953e8603280df012e01e47cfc7690ee93e760828140847b0b5c11e4f9b88fe150c28a4f998a86317243ac07110e93e5e23e849c9f2b021c11e4f938f2a1eaa7c8c06d009e3c3a765c06d009e3b2a7c7c29504013e3640987e30ef13d9e04580ef04c23d9a10fc27b043d1f0643b87c09e2f02f478b80789f170e64272487584f621d27c4cedb0b1d3e1e37a87189f0b226c419c89510653e0e3ca87c89113222c44447838f0602f2412c8251096228240bc895102d3e0637f85490e7d3dfe3158e8e9efb03b478a48979132225c78247898f12224c3b34f7b887a036a3d9c0eb0f65281e1758a069ef301bc0d281488d0f01a43c087b9017a1a1c10e4f77847e1f1e05e8f350f8d1f1644887c49eeb074c2fb821c9ee7220c3db4f718f561da644187689edf019c05e8f4d028d3db607d85a103911dce44987729ed730dc4264f698b9e3c7e36a8f1f10993d9e02b80a49eb3021c03481d31eb208fc3da8f6591261f1a7b1c0691eb13d260c18171017a02643bd88910ee11ece045804d01491d7e50b8a2f03f22a823aec7fb017a1d7c3c247538f661eec3a9875d0eca1fe47a44f618efe02f23acc0bd0ef61dfc3a987590eca1fd47a4cf4900f53d7e19d80bd070e1dfc7aec8830fe93d6e3dd883f0ff13d660e982189eaf0cfc260838c9eab01dc00181409ea7013c0404f5181223d3e21b80da9e973d2c05e479591061e527a6c79511061dfa7a5c7811d8205027a4c007070d3c560458f148f2322443c84f4780ce00fc0728f4580ee3d0e05e8f179e2e1d927a0c2871e7f01c410f47a390d21e8a79ec32d03653c9679287b29e77062c0a04f3991221eca3cfc8930f3d1fc644887f09e6f02f43cf8f3591261df2799c7a703693cc678b87a682d702340b54f2f81860a6a796c0eb01013cae08481488f2f1e5c43487b89e53050403b8f278f223c9644887649e471ea4790c8930f113c7e44c887a9e3b1d743dd4f1b81d206ca105c7bb017a1d743c142038406007c105416d811a05b278cc1d3042d05b6088816c9e2f22443bd4f1580aa0292789c071050e21d60ec821e8ec31d8443a4e7f9cfe1c5a788c021006a0802787c0f301013a0e046816c864f1bd47414325864e03541924f0d8d2e1d22785c6f106de14f42574f0983c607943754f078dda142432587248ec71d8c44b4f058dea1cfa781c8870f9f22543e747638ec6221438d4eef8dda3bba780c6f50e353bfe75c8036908f163c23d88471032127a77ec7010e7d1f5e44c87d69df7194c3644ef98b1a205c44a88449def11f424f4ef58a6e1cd240cc88b10313bce3848748906322644184ef1906222644424eef8c8e1c92776c0f905353bae37686530e4921fe36a8835111621fa40fc899103d3ba614c829101b53b9e14182509dcb14f433c837b08293b8e337853707c61052770c73b0d66225c44c886e9dbf1c5c76ec58d1db7222444588469db31bbc2f08733095d3b5e380830505853b5623d849c9da707740ed82e49da30c641704ecf89aa134408d4ecd80da3b2e07a808089c70d242714ec9825e00c41034ec7888a069c26a85789d8b031c06b81c29d871fdc760c8690f2d3afe2ff86090dd53af60ce8eaf0e2215f275dc0cd01a600da75cc1dd03be1baa75bc7090e1a15da75ac0730e4a1c2c386839a9d671b2413f8eb18892036a6c3c53b083535fe21d8eae9a93361c6a484bf1afd3abe0ce85788e571c2c3954ead81e63aae0cc81c29d5303cc41bc06d0101107e44888368263042409841cb8a76107a0e2c1cb01860712396c50b0e593a9e33e87349d4b1bb43964ea38dda1c243944ea181f20cd41514e9f88a61fc474ec89110113a6e13f86ac89c7024421f83ea89bb138c37084dc9d33167c39a4e978b261cd274ac19d0386165439a4e93873a13722bdc091068e3a4a2bbc57b01ae15da749c3fb086e0faa748c1e104a13a3e38c85cf1d1b221c427c895109d3a2e33e8e898a761cd2743c45f08e2036a742c6f50c421894313867f1d071c64740c73d1cff221461bc899112d307e08c81689837306c60f84eb186d306e27684ef183539f637d871a9cf712142438036844f078414082269cf3150c73bc47f0a25) (ReplayFast.packedGroup 6 0x4326021806701c2431c44087910ee1431e0bc8096a18b170433050c380820e1c860cfed1f6942fe13e832f1f7942f6299853b02d2007405350bb809a029a801c111200542e62918c1ea16f1c443a450b5812e414c0da50b3833e0522858c19105820502857c4890a661574294504f81c6011c1fa809a8f6319b482741fb82ce05ac08c852882571e2c3d8875703f604aa856c19906660722855c4bd028d407e2e3901e9efb00cc086810f0736183e30786130dd5099607c8f7d00aa09940538139215314f43788734a14f15942d150a5869a0d2c3754781810e09bc16b8780a14714ec20a4f259e4a0862850c2c11f3a1e5c10b441184ca104284fc69b0e8d42762a181b4a13709fc3a44fbb839e3eec7928216a1330bdc0924fbd81fa3ef284bc44507354256213884aa127166c0e450918e2215943a5508f80760fd4846cfb51f3f3e7c04c508b834e0522844c66f0ccd421e3528746a10b3de4841c01d106d42062dd85e0a0ff19ac83ec6910cc941ee13f86bf053d40060379000a0f31b1439a507784c61cd283ac2711ec141ce214884aa0e306a4191506f8cea1cd2836c79f0f5206ca835c31701b541a613e81a91ff1419e0d48eb0a0cb1ab4831c5c10ccd418627d84811e15417e2c58452a0bb0cec1c246938d26036a82dc67104d1416634487e30f79415e084814aa04706940379022a0ab06d404c90538ee61ea2828c015070d411e22490469d630a2c758504f8b76199a0fdc35503f541363c58774a09719ac33350499f8e114a823c745206541163b48fb4a0870fd404c50418a7a12c281fc2f7012d40f62c581b4802f050c7608016a07703c420780a6a073177c39a50378dda1cd27c9c587097a06d47c98142a06b13040a34f3390963cca819c28b0d5940c624d8126a05f0d141cd502d804e0802815c2d1064540a625c85eb0735099e1338734a04f1da403b502580a220da80cc5f320230cec1c3500f88720e6a208c41101513fee38887469fd716bc7474fe5888e036a7ebc66f0e693f3e3a2828b06513cf601e81831f6a1dac3d68f3d05893f2e078840d01513f0e0c7884a9f7f1c442b287469f4b013c41b4fa1909216327adcf5b070d3dd60348fbe8d0f09d43434f4981c23d227acc42b1fd51d4e03587529e8f06147a34f5780d2404211ec08704793d4e07384529e53109c7944ec981123f923fac4350fe93ad61398fd6913301ac7ba4895885a3d5a449c1031f4922460418fa091171bb475a488380b63b22440c185201d21ee0398ffa90ef06147e5486d884a3f3a435c26d1eb11cb6376872c80ef019403b407d80ca01f20acc08502b1085e03482168137020c04d423f810e08fa0adc08502b5057e042815e871301ac1c4438780d60e1a04bc083012d0f5e04483d6870b01ac1c2438d80d60e321c5c06b07150576042815c843b01a410e421980d2086210dc0690435051e03381468287019c0a1414580ce05120a0c06702810f5604483d48133020c04c4243810e090a1ecc08907b10906043824090d31bb480c486580de3d4a42ec88b10b9208e44588228fb3222c3ec485191162142402c89510091d5e44187569057220c41547b191061ec23c5c8830f15212e4488fc28ea322443a847fd912221923f2c8910ff91f563f287d48f871f943e148499096212240dc84b1035201e425880690bf21dc42f485390ee214a3adc8990eb5216644c88588fc71f8c43648638fc6218a420c7e3108120be3f1882e90271f8c40947ef8fc61fba41fc83f10d5218641f8860907b21a441e482d90d220b23d6c8690f591d5644987548fd3224c3f446d591021b523adc87b0da9005e3ad80168eaf1d5c00b47558eaa005a3a8c751002d3f8e0348fe29e7704140338f3aa043060c810421f80e2087a783c70b1e0d3b9e0478ee68e571bb439543eb81220faa056c08b015902a604580a88bc71bbc2f1422380e2088a110c07104410896038822484a3023c1284e91811e3a42392c6ed0e4912c637884b0829301bc0a4414f80de053a053c08b014d029604580a48157022c055414d80de05320a5c06f0295178637785e08bd31bbc2f445e58dde17922f3c6ef0bcd12de37884b689671bc425944af8de212ba25ac6f109691c9e37687268e531bb43944c1f811a307a0b4c08d02d1059e04681669ddf1c2c777422780e2089a811c28b1ef53c3e037804d1e1d3cae0cc806f1e554086042810302de056280fc5c5006d407633c8734a00701bc80150198a06406280dc49b12e9406638687249fe301bc0cc8ff0a02f19f420a4f9d831a01a41608f9c9aff166c6bf501580aa04ba809c19d0b32070a1cdc07307353ee62be857f091214ba78cc6910e991f8641f87e08f6f09cc034818d1f721edc78c501184e6063416b8f1906261ede3db88830fb9200e3f188028f3b22443ce500f82020502806c6490545402e0198380a01302340d18ff8a00f05ec0da500583ee3a3a801c199029140060cc80da8f8f00d41c047818f8e090a05ec78101793cb6026806d1e593ffe0288ea89ffb01447664ffb81fa10e406d4ff981fa3fde21d80da8103009c00f80809feb11bc2d54ff19fe205227f9c06f02963fc600e8f0e8f1b21a43c64fef810e3dba7f6c7f10ec93fae03280890eba3f427f4c79f0fe53f9e7c981b89fcb0cfc1ec4fe384da3c627a6c0fd0ef5)) (q (ReplayFast.packedGroup 6 0x1b1439d88f19f422282362c07300e219fc31188c50d02084c46486c5052a43a447888c30c5a37ca6c2c2c11bc134f603980710d2e188a665c2131189018e03187230a12332a673c2590535332e6658869058a1c2406980cf1dea0cbc2bc874a91e307cc0fb88f099b70bc44564ccb90d201cc03683c91152330c6658cd18032009c7c782c49997330c06880c100e201bc012801919a2177c6658e271b420a8c14f8261066a0cbc1298d3d026a378c72b8d8505824322665c70923de01cc038806d19ce336c66585f31189339e66186ed01a6034406780c100e208b47128579053e096439a851b0f6133468f58cc380e201b46688ce71bde08b46614ce780e201b4115822f19953346038806d19ce389c1148e0080c71c2437680d301a2033c060807300e201b403187270ca6140c1db83bd1c7a39347218e1319a215e44548229008237e414f826104b2098c69b8e330e6a020c136851b0a3a070c7258dbd1bba0fcc2158f48a3df01cc03891ed8b7218828f5c019004e081a77ac6ed01a6034406091eb053e45bc33e8ef4a3d71b043638ef30e120cbc39351e9906e007c79f4fcd8ed61fdc7e68384a3cf1d4c10c41eb8dca1ba40f551e5839e478e13a8218a04f409c40651e1804200a401780351cf612ca8efc42307de0f541af91dd8fd620028edc0d7018e07228ecc6a10b82186a8ebc28104ba19ac14f51d5880a474e1a383eaa3a3040c0ba815aa39f148c74151cd9e123cfa8e5c51102bd47260c58105028d471e03381930f05471629284e2a38709b410e51c18d3e1d228dfc967125204844d651bd914a22e409088ac9ab7356c6af84bf1a8946ee0388221005a036a8dcc887109e17328dbc697201f1c3c3a34f0b8dee1c5a781c3cb201e0f3a429c5091e151f4636982be8d9f18d436788530b9e1b2c36987191e060afa367c7d1111a0afc3678718a36b066c89851b383ee0afc3e887d310a6206c2e786d1093d46c637a8716883b0f8c20e51a98b7246a2403c80710a946be2a38512a35b0da41bc8036a0170074805506380b202b2792c091011e418a428c85110e523ce2d68e8e91df3c9403b48ed91da23cc477481f903e13128d5c0cd0196024404786df0e161c248cc51a98c8a1782786c70f1e19469e281917aa34b09b442551a38e161c9a8d0c02d1e7d23b617688eca31314ec8c4519f88c616aa8cbc091011619bc8cb507d8cd641f28cec81b0939466e3398734a333199c334866b0d5935466ab8d5102e233ea8c3c533230d462633a9188a32f118c20d48ed85d623b28cac67f0e91464e28284aea323214c3e848f385ee23ca8c7c53909f243fa8c6cd5302e233d28c5c307064d4626048808b08d2106a8c3c091011a157c296517f8c761c628bcc6370b9d229e45388b1024222ea46cd17922fe23628bcc2ef22f1461600d802d040117f62fe86eaa1a310ac8685183803600b4103507d8122023c83e48e98c7218d447451818aca16928bfc2eb11ad45f62a38514a2f71c34394517985f223ca8bac27b22e945de02c80a883cf079c0f486eaa2eb076411051738afe030c23b51718b3215fa8b7c0fd08ed45b6217833f0bee0e328b5c5f7071545a6082877ea2cf0224216884aa2cb09cc0ca8f60a2c716142ac516181de096c054515f8dfa1cf28aec0f922b7066c06d51598d8e0cd414e515781f245560ce80daa2a709e414f866b0cc1454613c825903b609428a7c19b04fa0ccc1914897912e22128a6c47d0a29452e31a8e8d8ba63a3438c5149a262036c04682e4a28f0fc41f78cfea27f44fc16651458d6a450e3b0888ca27f1c340cd913ea18343041c24f859f0a14528a0c6690cde0faa89fc1c90a0244f61628728a277111c3a350cd884a43341c5513980760fc404c47cd8fc61f3289bc05b026944d630b8220a267062c0828158a06301248185131811e0a0c06d512f8cde198a896c49b09e11e2624d87891f6944ae080810519e11e263c481268eff019c3bf4faf831605647d78142a253017c2ee8206a24f10cc2f78386976f133c5d8c19f0222052a152c1a105b60a0c191429d854a031414e4ac7976e2b1c566863717612b1e31d8635158d2ede5db8acb0c722eba892c4491d35448e2748e28908f13a44234819903213a42a4911f05fa205c19b8845035a163a890c5af0b9d447e23d84e9093d447642c884c903311ec40c4f698b5e3da288dc849114120662748f81093e206444e41398a7212ba099c139003a04ca88cc4831e15445e24184aea22b19ac39a51138ce21cd2888c7250dbe178a874c64d21d1443e2a3858ea21b14d424184b0a217205c42785cd0da21272884c47b102e1272883c4830969441632785e0a2071204259510186ea12da759c0f90b46067475950ff890212c287ec37b0bcd43ee12582e4a1f316ec33050ef8a6e43ba87bc8450b193b661ba8ed88a2f151c28b50f58a6e1bbc80e50f38b7e16f401b50f1890614a214bc28f052d1a7634e80daa1df0f8c29450ed8a0a168a875c24b0cc543a62dd85e2a1cf092c16f50e58a123baa41acf9b106a438e444871aa1c311f428c474f8e221d3a86fc0690ff23d7478e8f61001a086286ec01d0401436e29b852ea0a706cc8298096a1b3016405350d785ae0c4a86ac05b040d434e3b987f2a1a30cfc867c387219b3fb403b50cb80ce130444a8ec3028d) (ReplayFast.packedGroup 6 0x48e617c82eb14ad2d7e5af82ef145548de17582f914a12d6651282ef16b1293617882f905d629325a9c6f50df62d4a91acb6105de28b25aad23316a92e6627784e9173148ce17a82e9143d2d5651082ef16a948c6277896ca16b038485a4f9383123e4a3c0c18d0f0104a60248128a45f039c8fc475d88621d72829c62b20a538be0708e2e99c71bf46714fcd81ce3f328efc33d23bd45960349164a45b03940da5173887645ca8b1c42722c5433607390cca197064c86550d784de435a850c27321413df62238f7c9eb3039c7ac4eb181163ac2856c0f92159390e0818e429c9b01a472651e984f647a28e5c18f2395107629b841ca157064c855516b886645aa821c0e32085457613e915ca2e306748b84faf820a3eba7d9c0fd1f65431e02190c6a11f038c847423d84de08f2794c0e91e5148ae2158ec88feb06543fa489984e2226244ac06b1129224601d8890a32714e48c9522983c6088a8f9c05f23e547be21191eea37b068c8de522783463d8a861c0ef218539160218e449f5709fc7d551978a76465a912c1990295488e3149120a4430a2489a4fcf83523f3a859c111216543a633990e8882303c420851cf81ea4212440c067110143e633690f8a19f068c8e746018c02433a85cc1a3217140ee02a903a9d230a04748521f8bee479a90ec44924370a1406d5219889e163290bc6e305bd485628285aaa427190c392861d0c360a1c1cf85e52423076479f517983ee45e2907c4fb095d483631681f522411efe13d8224846708cc890884f0f7d04a624d8128a41700c400e820680f301e4000800f218148263738620a40f16ec33685e2a283450433152059e4e3ed289fc331227d0e2619d8388a40703c405551e7819e479a8e1c1d32385480629c84b0a3ff27644d08357136147f607e80f90b5147ee07a82a2a39f04648e74eb180da03ac75851f98b16115a8fbc1cf04e6085a85dc0eb217504c60278130a3eb1ccc1248268a3e709642ee820583b608128f8c4830a5539fe37a8e7f0e7547be19e83ef07a947ae172832aa3c7012c2e58360a37b1104292857ca37346e48de8a0303ee28528dec1f303ea28b28dcc9e913f207e44f5516981f20702869c1a50651433e36f86d90dca43267848222a187096c837c05901494156042810503163cd2095c04902551d76042806b0976063c3ae905ca0a71bdc2d791b90e3123262d7862b11921c62826c5f723c540b633c86ef1d113eee40b88450b211d8e3b1873a9c5f010c7174fa18b2e143c2bc4f8f8d1e187a7b1c52502d13d2607090529deb064c737c4c10285399e39a86c3053d399624a81269caf14dc20d4019803240b2722c1791c89393604381d30ea9391607080989c87010c0ba81269c6714ec8374e2f82f241523eac04301c21f526eec53d090212d269ec5b90bc1338e34085f899bf1be438d4cdb83a63dd2668c26d1ec532ae1148fba912f225c7c34c8d8cee1cd2643c7090e4931ee0c281b88eb7034406082a283af338c1f98c8683ab075c0ea875a91931d6c44248c58b72178a461c0851e9123063ff87b48c4709cc3dd461f8c461b7c30f47d582f21f5245cc6f50e7522de1f18660916b1c3c69e48b3867e0f52454c18b22d1210e29a8734903b20746478c7902e2323240ec81d18fa05d4655481d82f205bc63d47d581324134093447999b622d2067c015000a433a031c7090e4d00a623c84e700c61134039806d005200640678723118222a445688b30552140c28483c9117a22e41a9847b0e0e127440a881d0faa210c45b8381089e23243398cd10bc616b43ad4843915a0dc446181f7237a0afa067c0cf0e4e1c2c6ee88c5108601c466f8e169c4b19cc2f04ded8fd21d9a665c5af0b99033e23c8063089a034c06780711182140c329864b076e232422788b71996385c77185789b1f434c04c4cdf8be6394a23cc063089a01cc03683cd08f219443258ccb1bd911e6031844d00e601b423c870d0e160f346658d8e88f31c9466f84789c431b0c39a4de1855237826f7c33b2185329e3b5882d09e5018e6538ddd00c61c9471084790ca237b645688a900e200640138207118607dc6f844798c4e01cc0378d8f09c211e43258651115222cc45688c3118a0aa40fb8de18b5e44843828f1e9b1f01cc038806f0032009c3288207117a22a445688c303ee363c25f8dec9bbb034c067870d1bb9337e3258cca994f018c0388019004e37bc6538cdf1c5222a411682291ce237847014d998fd20d7a66fc07100de337c6cc8e2180c6332c700c70b1bf3192c3924ccb9152332c4594cdf9bde01cc03884bf1c42230445488b309d2084c45c8f071189329e039806f00da33a465384bf19bd37be031806f00e6137445e4de18ca2081a6eec7090afd36f610e8797028d233e1168d888d8b1b147168e210bde38ba362c6c51cca17c473346c58be617dc73a406380c6034c06880cf0d8a36f42f586530a060ef435688c90afe233c3408e6e9b7b1b1432588c4908701cc72246c580c6139c46088cf0d8a22cc6de8ddd05fa210a6eec0cf0182070c19b4dbd9166230403188cf09ce22d4182884391e23bf2362c8c100c6139c39086c5108622ca661c8f10e7d210e467870100e601c42c68843186e1cec33f8623118a334434088c88d8b018c46788c10e4222a42738cc319b622d445988ad0e02))) (q (q (ReplayFast.packedGroup 6 0x4ec613c829ea75f11141e643278c6a0c1419353ad87fe1cd29d5c4e12116136a9d4c3cd256620da9d3c62b0c6a2ed29d2c6e1095d4e8e06280c306514e8613e8328a73f15948db539d858a1c9a39dc3192121131637f84c50e7537e6385850b1bf13e1637f854f08fe3e1439d519f8a16467a9cdc0c70b014e6628587249e3f3c7c91153218ace1d32235c31f26420b7a22ec46b08ba036a55bc4ed1831209617b8ab6898b2094262527f910e22144198c3724fe1452871cf8121c6227240fc81f110920d62768834a72f13ec87f539587a2144a96fc67525bd4e4e7c68452a7231a5c8db90690d9120c6418914ca71f15cc3a3538d8c6a26c2383c4eb13711b5638382a90da94e2e05e883d0aa94e2691f93790af14e1e1628062a0db40840c180e920d946ce31b91b2a70b13f487f53838c9621a29c0c4e9256d4dfe17b8b3e8a071c342818eea928f45e44a349b78a8e15244db537d83ea24d29bdc2130bf54de67798449247d4dde22085789fab116c7ea4fe580e63f92249c0350925469e16291a6a6eb3ff41e45373a14a0e6a9b8d2930ba54dbe26f84e1088a15f29b6c0550269473614491cca6d71784100c05f04014da6063857ea6cf19446434e819d021c6a41ac6f91069484e2dc9212a6cb19fc2a092daa6c711242bc53618ca221a29afc115029921e643c858ca6bb1c3c3a4448b89164aaa96bc84511364b5a9adcf210fe54b5e37f854925ad4d662a4927890f3212443c535785fa457a9aac85910dd4c4698891431e154d4e446885f0bf54d462dc9348a69f19fc3a351058ce644129a1c71326854ad695a934d85123cfa9a5c7510fce0d829a4c39925694d1e33992c0a68b19cc2f45343873218829a0c54125731c4498b45198a264ae428c4edd9dba1c6a8bec47d22f94cfe15486fb05854cf621d83db08294cee220857e9bcb39ac6f285891ce14ce699382de97eb1bd437d86f717e94cde220844325b54ae60a892b8a66b1bec37c8b4697232e445d1854317352e462a4854717214cce4b284ed12c14cc613c80ef053d4cbe17082e3011e4c9a95cc54125714cb6046808f05c54cae2248eaea653031c2bc5327856a0adc01b532581b2031c14f52b9a5724c5a991c319066d4c861428748a63f11243a4531d85be4c6e32d86eaa633049c79181b4a62f0c643a5519b8dde466a950c543254239e2907c481241d4c568a28f86a627120427e84aea6231a0431786b2a5eb0a2431052898cf24a2273fc54909da39fa94ac4812529491692292f4a61f189c2f0530d85f22a8259cc2f716714c2e17b8b3a985b151c616529589fa4a52977c5c30dd530e62a7854718712c869778b20a6130bec51a53078cea42a2619c54f18654c1637382dea5b31c4c37544b58a6a120c02f805b096949fe93f8f04a3633b748d8519da33a2152504ca0916272c4c96c4a0985e20be45044a1585f22852954d2a90e2d4c0e41f87f8a5af1cec96b858ca6030bdc50852ff86ae442a97ec6531d494bee0108836a5f3130468452f7962e0bec51251e981ea47a297ac319242d4bce17d8a1ca5e3152439d52ef85f628ba976c2fb14594bae0b183210a564ba6370874a9eff16bc37b8f7e969b1bdc5a652e78a4e1baa972c0d503814b8e1788a2ca5c311a42d352df88ca19243644efb88ca3bea96ec48909b54b6e384874694130bdc50452d994060bcc51052d7889a4b5633f86c8a5a7142c7754c5b8dee316a968c4eb09de30ca967c46f0d912c4e17a8b12a59b0bdc5064a1585ee2852965c2f505f22c4e17d8b12a593193c2f152c780ae029a962c2f915094b0e1788a6ea58316e432085e296d7288c17a8b6aa57f46b42f052bd8922059429552bb83ee448295cc6e31da1316e3158718987f316c2748c3ea56f0d5c76a52b58e26186a959c3c500a60f3290bd2170e954ac617292af85be06840b452ad9e561372955c7110dd54aa644388331cf14a9e3898624a54b39e44e34b798a9e144a539ca7316f13b6e2c78edb0e2d3bc67788518985b152461650e38dea438a951c10b025d4a8641990f6a53f0aa415f529d8e020c1439e529b8066008409a5299876e168a94bc53b206d4a5638684daa527206c42a52918e1e1892947c351068e1782946ca2f05ea2dd2945c62f24f24946928889c9e1718bc785528986e246a2943c19f022205a2922c319248929ce17c82f114e54a1631a86b496f328cc17a8b78a4e749cc5bb5283910e1c62940c8870e3949c69389256a4ff0bf40a882e0a4fb190c2dc92749a7b190c69e527b85f22aba93cc6fd0d021cea93bc2f9154d49d6385861aa4e70be41788a70a4e30be41788a74a4df0484498526d88fa46ba935c037056e123437552698a9e30d2933d10b110d499617c8a6ca4c71b8c170526185f228e2802c639200929ae17c8a6aa4bf0084103525d89de128a92dc4630a16168a92cc3710bcd2dde51882f516ed495e51a82f516f50df61be925583fe179a929c4650c9e0dc41e4525191123e1a8afc68122bd493e0cb80daa49b0be41788a6aa49728ac17a8b70a49304844934b55910e1c5a526ca4d16a935ce6b98d570b1235da923d24705f20bc45325247944a0bd45b65243877a490a922c65d0e99490e1d2861ea4830b2c19b4b6596ca0bbc518523f8e121d2a91ec4ed134d48ee175891a838f065c0e34b5f96be) (ReplayFast.packedGroup 6 0x4b6c8348ef29173151c45c4edf8df2150c76f53198202061498c54918a6605a28eec33d07ae47741b053f1809a4fc29f4c05d095d4b9e97382e4a2ff1bec8bf51a18ce2092c17182df0dce045c9138666961717049f44b09a3422c2458554818cf217a2a10c10b021e14aaa06c6290d021bf477050a388d2428a90fc68f218946860bc8b0a9a2305e40b78d109b5710cc90f4d4f897e5052689c18701d21e12637d3fb0e9531ae29e84b698d3141c3924c6799ee353c0b88d54961b33fc67b8d010866073c19d8f5a9617346c0b78d12961305d46d54b07960631a45838b0d0c522c2a582d4210d712c0e6338b09160a18bc5814b2d98d62d2c0f98b2c98d707dc0fa8b0e961318ac31a8b0898cf18cc31c863b18cd31a66378c6b0c6231a2637c62d0c6e31ba6c4d1a101b533ae01f8fb499c300c40974ca9820a050a096c32d0b0605f407081bb0f561da46c481ad0a7204b425585ab29020dd41d9839d291612542c1832d03761eac4158ca9035a14e47fa8929125a18dc4894ca9995233aca468ce0a07f16ec336903ea42b04140ad4d898a7204b42558d88a07f4f847fc4d89835a1694084908a9917110429291d283f7068416d81fa825b03840be8c8b008612542c1832d03761eac3d4878b0ee640fc0964c8b835a14e464592149a8711048e94c8ba90205f40d68c8b0a7200eca06832d193206b42cb8d892922350c8c7c183284d32660c294269917463c0d68c9b0b2e3624645839d1931326e29c940c9917326c64584bf124536268c785390b2e069c2588487029536066c484c11b01524629c9490a8cf1774a3341e783ce3b9aa48c5a5217212c28ebd1d70e69523e139884aa91b12fc278548b80763ed2a44c1a302cd521e0d3814ea90b175ca334fe7830a3f9c0a05481835a14e4a405483839e0862a40c3b5077216aaa3fc7ef0ef151f633d85e0a8f725944b0854912dd40f6074903c850307841408f3ea8f309ec151547798ae30842778c68a1bf10fc1a4839a90c717c48f287bd10c618fa007d0df070e003c00a8f74a6074c0c3445475886a10a42c654358cda50d2a39c4350d1951c61f190daa8df14cc2af852aa8db04240a6546b851208927f5c1a5029d1f1e37b8fea8413017c3e38208a8d3108c22a546780be0822871c4ed21c5519629c846f21d9518e85984e4a8c311041f548398aaa056c3cf8838a8bf19bc81b545d8d024484a2dc84f10e21ad2a2cc6b310a21732605cc0b060e2f9aa2bc85f113d515602f93d4a83f13aca0f54538a2236d2723c5f70be2391aa28c84f102e174c15e84a09e9f065c04680fb1e9d513e0328f44a7df00f4081816f01ca056c9f78fb4a3c70fbc8f1544d873600d4111544b832612f49e8544988624172a23c425097e41727fbc0f700da06a47fb544588560cfc1c254438206060c0ad508d87e642320f4c25103d21982a20c587031248b2a1fc111244d1e2601e8788a87b062c0a15035832640d2a1dc33b2873126c1af543781e210dc20080a700420faaa1ac5bb0cc550ce3488662a3e314d48f854318ed63ed2a17c5c121d550b621981cf1eb550ae1e886609f3705547cd5429a48a14a2083c1070202127a157c2af0585130e23d84c2a84f03940d98f719ee23ed2a12c3752209229645682f91149508e31a92852843450c38c541f9e024424443541d913e1d8435a541ba1d6092c98250eb8ce243aa78bc0411e2d5066339941786ea46a292dc53b24b53f362128fcca1af063486b53e98cd64fa28cfc53b233d0df633e837ca1fb19e487e4eb183523ac2919c2f124651076337841ca18f03848634c398cf630e288bc535222d484e08492249e7b05bc79e4f4b80ce3d2a20cc70b2425105e20c8733082d3d6e2fb8f5b209950560c293d0a1833f3476088770026000c860541380a23bfa835c29320d54fe629993f8a8231c243a3828b247d503e42785d2a81b14142d2540b9eba0e1a355c70f0d561d22a04d1b720d23c32a03d3911e1950162b485a6a80703ec7bd54018e920a1423582e3022e05a234ec69b0d394ffe9fd87490e960cdc9fec27f22ad4fee18e831b01b54fe62af85a6a7ef151c77e53f5a7c20a7a9f9c6e10dc6046a9f8c0eb01514fbe3cf8766989b11f42504c398b7e07f42f14c31987230c462653ed9c0a33ac1148e2aa7d71a5433153e98d1e198a9f3c7391bed4f96046808f05c94b2633992c8a7ab02449ea53e3887615fa7dccfb90a594f6606c93d8a7c309e413f8662a58316ec33992c10d1e4f7e8a88662a7bb09e412853c98b76178c9e493db80be1782797c0d51e5d4f66063829aa087011c821536b8dce07749b553d783423a0a86ec03121b94f561a38036a7a7050c005884aa7a304040a1434f869e0faa9cdc0c327354f3e1438220a6774cec29748a9898222a249bc2d7126d4f3601e8fb4a797045437553c98b76199c7d485e29f9701647e553c785120882740c6f51d011d8e37a87629863152461853c58a8249424e2c9630a9e25824dbc9b7138a153c4dc53c39396150c4e1407980d601e209ac05d02694f06086810f0dd54efe33890369daf06742bf4be984263b5a569cbeb17d218c456953bd822613829ddc7231c7931860e9878096032c041098c60a77309fc15153b784262d029dac6ef2225494692888b8a7671d0c375506b851a036a18ac31520d5)) (q (ReplayFast.packedGroup 6 0x9f443d45fd8c0617f2269c921124e13bc49744cd96123542263c4cd098e1baa268c4d109a63c2273ece7d17e13e0e11e8f8323914b6665889b4a4131364375494b9296245409089489afb451c6be4d83a412360c1f98d04a4130fd41f78d02a3f30b5c121502781ce409c7e351ab8676449a8ccc185097e05128c6c42523f144060728fb49b1b19246c6509d80be0e02832c80b1f931ffc1eb4fc787de51a27dcc275045a01ea792c18b1d821e8c3d68143213a056a71cc0e708ae3f1c7da4dfd9f1a11526c6c22722ea09a26c2c4351e8d33560098384998f32ec6fe8e190452335265dccc7045a08ac65d4cc79bd608bc6644cb385ca068416f4cb1a4de25ba485c22b045a331a47bc8f71b7e08b465848f99b1a36146eb48f7845e08ac65948f5822e059a474c66b27c11dde08287750ee21ddc3ca879d0f5a3cec7e4815891bf100c28d8d42805319ac643907d0d2238e496d86c90a82165c01448d189024b62465c44f0b21008e01188cb11be26344658023011e23d43158b0b11ed232e17c88d11195236e2828ff491a30bc417b88db052a2342465c98d1195237629c85052201232e46580230c6a0be446e48cb9196242a46fc8f90c76237a465c8e90047008c46540cb819a0324048808d1f71008e06580cd005e189c01188690735008e011802f003602343138f2523462364197932e9e4b189c385939c9b1319c479249118dc61b9c30d48eba0ca1992065c0cb11d5243e2848724921b46346a647279a2e369c0ba8d5281971c9c06582c48e4f189c8d587268197236401180c9019a02fc06586271b12023c046932d063247ac3739209233123ae475808f131a24343168637121e2c2c488548982ea3462904c6e3241151de67a85cb19fd50ee2bf85330a5d500e3d2880307b1466606680cb0122023c8cc53eb82e206d2977c7fb1a25232699688c89fd322547f491caa5071224298527f806a00cc15c52558cf21782918c70f25dd429e019848f21b6522429442479fda091c99c4fed806e05949974c778b7600cc12582b721d61ec4172844302ca0faa4c6c08f01221ec21bfc67b06fe49524a6c24b04d224f607780a692771ccc3644903888640ca47fc95712ea23b6090891891930a5447648ad8202064c0a1480785024a9a34cc5251d5d174617b88908a2b2a9c0fb8a00892f101486c43f987f2201c2e942d38fe2209a15dc2bb0dda25b437889b3024224ba15dc9030d32139c37686f10576257c91888ad12c2259424d84970ba225bc63b855d12c6150436e8f87112e221c93f883312b20b4c28a42bb92061a6427386d70de21b6c85382bb127623244d381f705ee1f1c4a582f105d626bc4c689850732138426d81a70a8223fc4da857320d523fe36c925111c719fc87542bba14e240c34c84e70936125c27788ff137222f449e89bf11c60aec4de493da14e23fc49e81f70936452c37d897691c7192447148ff89de125c24d90a70d3223fc7f689d5129a0aec4e74fed892e126c7f648ff89ce23fc09084970936240c34c86dd0ba231dc2a0855d126224941758f8724fe246a8c0d3030715429e37786f1237d31de39886d70db6136c63b85a29fdb1bd4a28928295cf3fb4a2248fb857a1f1a464c6f111fe23ea2e8c73121223efc853918105162b9ca0142bb8b5e1bdc38c88c9110e0aec42785d0a5eb3fb403e52b38fe21f9a759c4251d3e5112206c40d21b131de1ce83a718ed363e071944507e2363a615c19127a130a60738f5498431b6439793ea95d715cc84f4ae78dae1b6c0ce819909bd251631789d8928325b40fc89da920b13bc4e749038de2229a480cc0b18b923fe36b86db00de01cc27048e38e621cbc47148e1a7fa1b2234cc69911c1238e2378eb31fe9238649e86ef0dda270431c89ba8d33189c27386ef11c2238c49f86350c56250c34c894091c72384376894491c3139c31386ed11c218b431c863711c6279434cc6d70db20e6430d86db09b6112427081a70d3252b447f48e38dda2782470c6ef0dda276c27388e109de18cc31d88e30c661bbc1cc89d691c71b6c36b84e709b613840d386270dde1b644718901087623fc97a86ef0dda1bc4a3b846f160d2406239847118b123fe03786f1114e036a471c7310dde0f349598ea90b562732470c6270dde1b6436b86ed0de21b6c47088e31202309447f86330c763084a1d94af1845238e31386d90dae1bb437886db0c5a18e431b8c2912062414a588c2a91c3189c37786d90dae1bb437886db11c22b944718aeb0c6a18ac5748ae729630e64a57c4e10c36136c0d384490d32036ca56c47301ea0f32a1dc6ef0de20e6461050058b5e1bdc80253c3809250ea4dbc9b727862752953c399254d524e33885c10cc5517e29e945ea6f71c149bd4e398cd61a44a4986c89b3b38646ce82c11c714eee2e0869f0cc526460859226929b259434f85c11322198c17b894d049648e272cd3bb1cb152ae8858b54a9531894a53cf091e812646387869f0ce21d244a6899105da261a4c8c31913214bd697a861aa94b00d479f499185e62642a51c67b0bc5528607981c288331064779549f93220bc44b254098a7a0dec25746978d2e190433994090d914ff622493fca93b1a7c96d549b8e2215d43a554998892110486254978e1e1a7c30e549589120d3a157c213055d210e3788842a927) (q (ReplayFast.packedGroup 6 0x30c303907b044e416a09dcc7901aa186409d8d0d18f2039467e818101aa019443a8cf5007e51ac79f828100ee185c0e68cf90eca1da4680826f29961f142188d09034647e467846119e7633c209dcc7901ca04ec67881a31b0a03543088619845e52c2308cd09086a21d467a8f470502021c67c44d184b20a7a09dcd85030231e4042813b1a0217bc2198759035748c411781d919e904ee0d6813b02a206ac0428d8501ae19fc63c8c71246200d40f281d903c2134467a839b045e18647a38f09085e1844681523181aa3cfa6c2c0d504e233e40f08f3e8a9b09d41168421088a10e421f868b1a12341468180e7295a153422b45c38bde4bd41c5413d833606a46798d851a11009e0f08cf9010e076467a8cef29060a1c2608d09035212e40e685eb18e2131c01385c31a0604f43aac0fd1a09170e06381e103c60a1c0d485c3006a1844918939b0a4a47aa308c5212281009e67a8cef098234240e6802d004e007c06d843b08823414681813d106e31e209ec33f00d600fc7e88f590fe604f43aa44c783c233e40ec8cf5005a009c26386170c224be468044c783c233e40ec8cf5097200d4016802728ee34042608d09098e419aa41c1e119f2076467a84b9006a00b401382711a1a4f2c8338d090982340430b9477888e0e6a9e5c2711a1a1844263522f850233e28f4c4411a1147260c894caa36b478c117916990ea33d2855c0f920013fc6211833d07ad052e1d78d0a8097012c19d842500d620347ae944720ba0e1c67784b9097617ac6848227034e33e404381d10eae03fc0a54fdb867e0e1a7c1c00b0281218e8f4863d99ee42ac68580f30c7a34347fe883719ea014c115947710c61ac45868eed8752341231ed0ab1a163bb41df8d05075a18f46804eed99ee341c03690ab1a16008c9fe8d0904fe03cc7f88cef097a52ec1518eed0d82094c682863d1a02111c7ed915d299e33e467e819703a60b047c18cf0a1570ebc68091691a1a3eac67d4fdb888e03cc036808f236a0a1467e80db200209cc0ce819719de3424160912b21561e6478e8fdb039e085c1158cfb1f56342a855d0ab219b0eb46834fdb9ffe33d26dec19100ce0b040068f611ede3dcc008821c801b002c0068dbc98f709ac13d827d19ee33f40e982c10edb08743cb91c88c7f08a4a414611818e030c06280bf0c221856a678c788c23181c68580dd007e08bc03b876501fa341430884250852340430b8d0c8c2303e467980fd1a0a037406380c3007e17ac0438c710c7e340486691e309721dac3d6876d016e09bc1388cfd1a1a184430a886119de130468487451f9e15fc1968583037121860a5811327951db60328f47298a212a31fc0f919e603f4682803f23c617ac0f687650eda1dbc79c8861102631ec67b86170c1a3434685822f0d6218fc9179477073e341a63dc1d104da08a410c44c781ea31e407c8cf301fa341406e80c529c233dc26394e30441131e06e80f518f203f468280f919e6538467b80c518f63404263822098f703e467980f518f20614043806501fa341406e80c7018643042608ceb097234243b2876f0ed2212c40994cb04e233f468690470e8a1abc7ed857e898f037407a8c7901fa341407c8cf329c233dc0f181e5006a061403280c718e20e6c26384b909a2341c6758d090b161d943b58769083e1eb4a65855918f633f439b832d2745538e6388423084a109c6818d011a12134486f54e1810e061413682291e8e188c213842919f633f46848d0d29bf0cbc7e754dd89721304a5f54db8326063c0c48cef19e2400c6794e9d884e3a72a6cc4291a09535e0d487450cba5356a1d8580a7a72034404879527a5534e04880231a06342c1e08d05075e52e468054d18bd617cc35686bf1a15533e03680f501b55336357829ca997021c1378f609e9b09b47a68cf8a99310f43a285970afd52e6a5c8d090776451c67f80f501d2108c1e188371a0e007482f880d1eba5114a2384b919de531e0d3814aa9730eec8a380e908461624229880d1eba52e4a2254c5830633bc5d88cf0a98707840ec905aa9830cbc67d54bf829633baa5ac4291a194be683392f8a2d33fc467783bb19fe10cca5a905d0ff23c740798ffd106e33d400f916904f6088432494bd9d4233ea8b4ccf704ea17dc0e7821d19f60b0419a8cfd033645a2a5dc33519f552d625c94b519de06647f954b5897e52d2a5cc4bb296b0f0c68351e381ce01da31eccfb296a341c1dc8cff1ffa33d4025863d00da008c9fe8d0906761094035833522d2065c0cc8cf119de021408284c1070a1fcc3f4875523c60744a5bcd031f4f197467c463da96a341c1dc8cff067634342f791270d621fe47fe886128ee18f438a8fa719f552d63138383089a139c1e280531d5152ce1e18d0aa963484467a47cd84e208fc3e68688a95f0cfc19e8d01074633fa00ac0690f0a3dd4401801507b1336e0438cdaa8d333e41528cf0a0b351a467c905919a151a622281a900da44c40798cf3030a51a27dcc3a91a0123be2f88fb90002003447754ad8112108c03d546999de4bbe26a8bb08f771eec67751cf98e21cd289fccfb1aa342cc6788181030606340a78cf319fa03e489f4927924e342c584c22b1ffa33d2493c3af1a020eec67f808704ea01a42fb843306763fc467991cf19fa0f041c392ef1a09180e01186b11a0a) (ReplayFast.packedGroup 6 0x2c6788141033e33ba30cc1451a02020467b818107560e7c6858cff045a23bc0208d0d289e06ae0438089296d051609d8d05010233dc034818101ae0354212814519de06940cf81a7033233f46788d0919e609cc042858901d23d8405e884b1eba1f7c404861918f23a7422986af035612ec68386871a1a1f842f585f30d5a342c39b83b719fe01046c1944f0cba084c7a347e1a3ce0e1c116833b1a160edc67f46878276341430c8c79010233dc034814519de066467980e9084a067c67880850302069467e82731ec21da47ae85f70ab33ed400383868357020467b814519de069467e82730302067c6788085027634140cc8cf301d2069c68480691d3a1abc21280bd107a3d847ae858901ae03540d585588c3304ec6828425028a33bc0cf8cf1010a06040408cf700d2066467980e9034a33f413980bd107a3d847ae81a71a12035c06a8e9d0d5e186468384bb22c606ae1c5916b0e6e17ac3568d0c828b04ec6828425010233dc0c081ab19e603a40a284c11a1206a40d1863d99fa33c48958273058202147a5461987860ee4685901919fd051609d8d05035633cc0748425010233dc03481810c7a33f40d08cf1010a18647e28619027634140d58cf30c7a33f40d48d090b12109407490c118f20514683808119ee09d41368d0d19f20ee41c58cff1eba2034229865d1b05186609d8d05035633cc21280e9218231e40a28d070102186467b463d827634140d58cf3084a03a48608c79028a341c0408cf704e636f430cc5f3296506ae09d8d05084a020467b863d032e06740cd8c7919e2342467e80e709823ad20a2c13b1a0a10940408cf7097e0514679863d032e066c63c8cf119fa039c75a4145827634140c080e90b1606ac3ca87ab207a0bd40dc413b810233dc09d8c79028a342c584813b18f2218c6798fe31a0e1a1c3cd87e119de3ee40d5c08119ee46640d586188fc304ec63c8f9d028a342c0408cf7034a3ff467e8cf504e6073c3f082189fc704ec1df8c789f3b1ef4343c7fb028a342c09d8c79010233dc1df83a9076a341c6808cff0be60e2425d84bf0d0e34223f0c5f31f711a1e0d38cee828b04ec1e08c78827704ec685814519fa066c0d281a1035233cc677912b1a1203941d983a719fe340402092051de9051609d8d0b010233dc0c080d504e60514677819f034e06646788d0919e6021407287e11f3a1e9c3434f9d810233dc0348181109610c47a2c3a71a011f861968fbc8d0f06e42c383bd1a0d05160408cf7058206043438f9d028a33c40d18d09097a130486b8d068d0f020467b82c104e604ec685818101ae03543cc8ec10fc23c747a2822919ea33ec7d986c71f7a3a8412c832d19e633e418880e5010e074c8e187370d0e17ac74d8d0c9e8b020467b82c10276342c06a91f71fc633d467c861184b23eca09dc08119ee08b430880e519e606640cb819b19de33c467e82c10276428476080050ed601f2308c611010233dc11681811e8a34042f9800f04e633f40f181aaa463020467b822d23f248c46844f459e8a340c044808119ee08b48fc8d090c220e94683923180fe1d943b4879122ca33f40d281a119de33c425e912b28793d160408cf7045a18440c0839d19fe01044778d0d126e39be1368fa6926f020467b806903023d140428cf1033e068449b48ef845a09d44774611810233dc1168e6f1a1a02cc8fc8d0908623404308876500fd47e60408cf70302069c0d48cef0c4633f2737c0b30176020467b8181086a34240d381a9126f1eec67e4619858233f2308cf390f2202ec0408cf70c2217ac6688219043633e4008861919de0b0467e819b035233cc6848877097a0e946834619834e3424216865d1a0518463c887c50166020467b81810c3233f43088d09034e188c6774619833606940d081a919e633bc8958d0910ee10b425c90df1a05184605980bb010233dc0c0842d1a061eec0cf8cf10cba33e40e991f8898f33cc4318c78835706040d281a1035233bc8958e6f1a1104ee0cc8197027504f60d281a10277184467740818276020463c413b827a04ec0cc8cf301ca01940d38d09033e33c40d28cfd0356060406180d500ee1d943b487c51e7e0a040e68cf9299608f421a842704a60a7c68686c11a0904f606a803f296104ee0408cef027604f20f1cec10ed601fa09ec0d51e7e33cc0cd8cfd032e33c40d581e303c224dc67c413b98f206ac072813d1a1a48c40ec8cf5007e01dc3b28791098e04ec30c44c783020684263912b028504f60d5813c8103035479f80c3010106ae06a8f3f003e030c41b81aa9b0b068c3a541ab81aa08940d58d0b18f201940c080c301aa17ac303860d1a1a34042198d8519de06940cf81a7033233f46788d0919e609dc39c808501ca1df43c18f65107e1a2c3578f3f0502073467c823d25f3094c14f4d858356342c06180d519f636141518647058d361667d8335065e361467941ab835631e249bc2e7126d186630c8d0aa5eb12eca248559107a1fda86bc3a51a01416e260838a9e8f435c67c413d8186035479f828103b233e467a808704e23d1c09e808118f13d1e1408cf904e2021c06a8f3f03b233d400f8225018620dc63c813b1e8e342c219860d1a01361609d8d0b18f2039467e818101aa01949088281044a33d467c860d0c0e340468684330eb3532c3b48cea8c33))))) (q (q (q (ReplayFast.packedGroup 6 0x17c46808d0b21be0e9c68183a11a0a14448f78cfe9cdf1ce43d294729c9b044c0888435086610bc6848d011a063b3c86f4b0980222c24389814e961304540898c71126f170437547a584d600c479f87a4920f00c491048ef80623cfa3d2ccf704da33e41398cfd120e0b6c019802b004a007499388ef04ea3434018801118e2196c3d28d09126e123493584d7023524de3a294d7092216023d2ccf704da33e413a8d0d0cba340c1398cfd120e0b6c67882d1002200ac13588ef299e31e4012915d19e602ec07f851123961e843d2876910060f640039100920f33dc008802b04d623bc1398cfd004a036c1368cf900623b9c149832291df33dc1398cfd04d60044477832b04ea34342218d03088e340419f84491a1209b467c827319fa02ec07f82d105b633c42889403239523be13a86a51a191f8613a8d0d002210f47a647bd8e864c6a343c7470dbe1982166d2db059915360328427042a3c5a0f2c429089a340c6c18687067a41920f0c0350736437ca3b8d031a1a153467b81e103ca19a22a6c089088a34242108215039a01a413a87e11a161ac410c8c7910c633cc0c48e9c843317c413a822d04321ef440987e30a991f861d583af0742341c63c8cff228e161419e90651ea51db613a84c10bee1db23eec429086610bc6828d011a06024443d4781842a3ed23aec42904ee3d82308c06919f2021c3b2884b19f608f667e81911aa233ba110c7650fe21d9c85f83a7076633f46808cff04e60cec0b68cf903a6393407f822104fe343421985f7070d08860b68cf9217e33f43b287c500223ecc1298f95047a0b440b38cf082db09e4308404b8b120624680842502da17ac2f785f71a1633dc1e191751a0e33d497a804b0d023ca20b6c589031206b42a08d010676109410a844d00220e1c3fb8f5d107a203479486b11a160f0c68385a909764bd42aa86850e72143c110875d19fa021c4838cf119f2137416d816c861333fc680833b084a01ac0488215002211043c08d0d0fba33cc184806d01ea533c7f0877b04fa33dc67c8cfd0bee061ca0594ca861302443c08d0d1a0233fc63c87e10bd60c223f0c425042a37ba3eec44d0022218c07c83c70b3252ec0e447818882340467f844d002209fca6783c90d7e1e04a5e8cf28f031afc008844104fe533c63c8425042a1e042f58dee8f03109403582150cba411c67c8cfd010e061c1378f168d0f08542268d031b06108c229414b888e004413f94cf0046052a31ec27f1ef5182e1318e990391097633f83830c3e1b1c67d8ea122b209e4a494241a9b610cc138808704ba0904184c5f7062109060438271086601ac10a87850ff60044120425d80d608543c287fb002217ac120d05b071633bc25c814e844308540358863077633cc67f81891ebd055e13d829f04a619fc3008425070631c422081451a063f443f987f91eca1ffc41f82210c16097467c827124563d64346824105a20c240ab8cfd19e2433ca54425d84f6094c2208d031fa21fcc7b2822104ba5262110c2270442131e67c81cd08b309c411f41458bd60514188c7bf19ed05162f58425042a01ac00885f71a1a112413f8e9b208e1cdc67e81450ef6036c67c808d03a61e04678414584e601bc677819105821d6c19683110fba1f7c3ca8f83017902d621480b48277004413594ce816b061403382150b161ac49e9845681033c748e140118276341410a81451a02020467b8011084e34240d381a9034633bc67e8cf1058202d463c91f91e7608b47608d0b0ed6186209ecf5519fd02d60a28d01219a020467b813b1a0a00442138d09035233f40d38cef0582067467981a32256051468084231a060d242148d0d042a162c8588fe70f361a1c40986af08b20fb4271868f0ada51da008c13b1a0a08542638cf3002233f40d281a1035233bc678912b1a1202d468381731f2502d631e8c79028a0eb468040118276341410a813d0c7a31e405a84c719e6020467b8069030209cc05e87ad002233bc0d38d090b123a7435781b90d0f030c06a832d054500460408cf700d204ec6828215016a06041398f611ee60b0410e80111e9502d609d8d05042a0514680808119ee021405a8cf1033e06840d18cef19fa34246de84bd219918f609d8d05042a020467b863d010a00040058cf1033e06846778cfd240a42c231ec4c719e604ec6828215027a020467b81810c7a342c11691f900f634241398cfd034a06846778cf1225601fc3b581731e4918f62638cf30276341410a81451a02020467b863d1a1a0e8467f868704e609b467e8cf9035219746848f551b0616248244687828a34041d08cff0276341410a808119ee01a40c08f168c7b04ec6828215028a34040408cf700d2060413a8f610ed218667aa83a119fd131e09d8d05042a020467b81810332065c0cd863d19dd085607380e9098d04f62f581451a0204ec682808119ee04f463c886319e60ebc1d183ad1a1633fc68385f10b1634340d581451a0204ec682808119ee01a40c0821521be12e430c80bd109620f4404845307da138c287856d0aaa342230cc0811cde33da10ac13b1a0a340c6c1833d04234194229413d8c32020467b8273042a084467e81e3027918660a28d01010233dc30c8d070d0e33fc1d08d0b045a48c400089368d0f020467b8069030201047aa89370eca084c3c8884b010a) (ReplayFast.packedGroup 6 0x60c00785fd1a1a00ac0128011035e036c06e88ef19ee01a404287a50f0620fc00a868c801f003c68080bd1a0617f468688ef19ee0444678808502261e942f585f121be342c76783a1074e0ebc6848cff1a0a153463c4015822233c40c180850f4a00ac0128011035e036c06e88ef19ee01a43c28813001e340405e8d030bfa343408980150bd617c434090df1a163b3c1d38d091e52341200ac8ef19ee01a40888cf1010a1e940158025002206bc06d80dd0f0620fc0078d01017a340c2fe8d0d05aa005467e8115022600cc6388cdb19f2197c34486eb0c06136468586090735003e2fe8d0d05aa00ac0128011035e036c06e88ef19ee044467887a50bee10cc00740bd8bfa343416a802b004a00440d780db01ba23bc67b811119e21e9421780bd1a0217dc007c55b19e6060c007455b81ba218c6d58c78817b1e8c0d78115022600cc63880bd07361c3c49b40bd8f461cdc2fe8d0d085e00ac0128011035e036c06e88ef19ee01a40888cf1010a044c3d284b91d9e34240c78511017a20f42ad47a38bfa3434217802b004a00440d780db01ba005467e88ef19ee01a40888cf1010a044c3d280ff0f7a34043d18ecf06563424168818f1e6e472a3d1c5fd1a1a10bc1e8802b004a00440d780db01ba005467e88ef19ee044467881150f4a03fc3d194d51a111ef62fe8d0d11de33dc2fb87bc8bfb17f40d788030d5a004400a8cfd005600947748328900731c400881110226045400a8cfd1006340c2f5860f0f7a3402401c6590cba219c37547bd85aa00ac0128011035e036c06e88ef19ee044467887a50856003c0c18cf310c6479c63c47a380d202140c780bd0f460cac16891ca8bfb00ac0128011035e036c06e801519fa23bc67b8069022233c4042811502261e940198c710e6e1d0c3a286eb1a12063c32c8d03085a144405e8785107a200c2ad84b90b820f64a3b833f1a010b560158025002206bc06d80dd002a33f44778cf700d2044467880850f4a185468582d51a020e841d383af19fe341463c804119f60cbc8ae93a319e6060c880854d0eca3424425874529690b560158025002206bc06d80dd002a33f44778cf700d2044467880850f4a0b5468685f708664574679818319f61e0c197883f274611d639b868c85ab00ac4778cf7035e1854685801519fa04540898c710bfa0b5467c84750d7e1ab223ac113022a1ef216ac0330222044c08a81af0056009400880db18e223bc67b86151a1617f423a80dd002a33f40348cf1010a1e9407f823710ce1bac57a87451a12063c05e87a305aa19646814af5802247aa433c74323d506be43381ae85ab0b548e54867818e005467e88ef19ee044408a82150fea341421d84370a62219c57a8c7901ca33cc22f90ac95eb33c410a8d05086e340c21d8d090a2210e46868af50782187a57accf7042a341421c8d010bee2bd2433c755210a31e23aac22d19f642fc68541afa27e1084063801519fa23bc67b8069022233c404287a50f061e1441f8803035e34343aa843f1a0217dc34486af29820a8a3aac11119e202143d2842111de33dc0348785100606bc6818d0d084202143d280690f0a200c7b087691eba1d542888d09088a34042fb8fda8eab10841ec833f067a340467f83a3074231e468584d7845a01fa0d7c421088e11242218d011a12135c681401591de33dc034811119e202143d2818d035e1fd400a8421088e112422187851a023424681880309af14447644015835e1fd40888cf1031a23bc67b8085022a044c3d2802b002231c43aa85eb0c1e17f46808d0b0c2a219c67c84d70cba342468184310a220052433c7a503a60b5c66887b50cb73d941214615802208b430a44d78cb6197434f86eb0e2650ec26b47558056009400880db035e1fd40888cf111de33dc08a8113006611d43aa8c611a051d5601981af0eaa2c2468087f5022233c404287a5031a23bc67b80690226045401580250022036c23a878510060cfc034801118e20f6428784d70dd6196c43344d78e82135c2c04755835e1fd40888cf1010a1e940c688ef19ee01a40198113022a00ac012801101b611d43c288030eaa1e8c07f8c711a1239bc681851123960b5c67c865b0dd60f6419f8d0109b251da737ccf118c301a432e886798c233e223acc7108ea3424218842d1a02340ca3b8659241111d60088c71161234042128d0508ea10ac681447590ce11d432c86910dd6135c2bf4b0989aa51da3aac1af0fea0444678818d11de33dc0348085022a044c3d280250056004463880bd0842036c3aa8d09161210942118d011a06135430790de961306bc0888cf1031a02143d288ef19ee01a43fa80bd00560094008842101b61d546848ff91a09219e35686590e821baa3aac4270ea91fd6012802b0022037410a80db087a34120d7c11119e206344778cf70f4a03fc012802b002234343fa80dd042a036c68284390876340468485f70e7206bc4339472835f0854682843b1a1210dc681851101661e8c41e815b0aae160c0d78ec519e51fd6686811119e206344778cf700d202143d28b091c9a02f47b0883d1eba39bc25c87f522d634023fac4b9022233c40c680250056004426a84cf1a12341c39c87f522c6143c2888d051a063f542714e6f822233c404287a5031a23bc67b80691c9a1e144018783107e521c6848e6f0bee)) (q (ReplayFast.packedGroup 6 0x54680407b841606bc67b80011a02003c67780670f4a17dc03d82d5800234040d78cf70bee19fc0028d09017a33c4012802b0022021c04488c719f2340c220852501b64e6c32f9290841706bc67b80011a02003c67780670f4a09fc13c8d0d19f217dc043820b23850b3605e8cf10002340428785252456340a12ec4410d310036012802b0022037410a80db08763412002c005035e33da002c00f19de001416082cd19f900160008d0104ba34342fb82d5001e33bc0c984c10f4a03fc002800d1edd0b360008d0104ba34342fb82d50a82004467d832f059a0ca216ac0011a02003c67780ff04f209f467c8cfd05820b9c81a425d835609fc3fa800f19de1e940c980011a02130407f877e82bf52cc63c40bd817a34340d78cf7001e33bc0c58085000234043d280ff004a00ac008827f0fea057c06d80fd1a0a109467d88a91e9634241608217a9be33f20afc0bd1a1a003c677818b010a000468080670f4a108422184490f0a340c68487fb067e13041c240bd842e03640008d01035e33dc2fb800f19de062c07f801104f209f467c8cfd03a631ec16b82c10eda12e425f8899017a342468387b5042a1e7c6828fa102bd085e0008d01035e33dc2fb800f19de03fc012802b0022085c06e8215000a036c68282c1087610dc67e8cfb1a12340c197902b1fd1085e0078cef035e33dc05e8cfb058233f40008d010866062c3d2808500ce1e0c41f85f700220cbc23a8328827b3f4468140bd80023404219800f19de062c3d2808500ce1e143fd87831e3a06bc67b85f7002901ee3c187851e3a1fec00ad051043900160008d01001e33bc07f80250056004406e821501b6341421d84371a12432c6814001800a003c6778025005606bc67b82c119fa00040c981851a1233cc222915c8003003c6778005035e33dc67d82c119fa02f463c8015000217ac03387a500660074012802b002231c413e887b065e34141948323042a1cdc387932700f608b468585ff0c0a1bac686811919e202143c1883f0d1901ee015800f19de00141608cfd0f4a00042f58015017a31e413e801119f60cbc43d8d05042a336c67c82a519e2021403d40bd800a003c6778031027a02f467e413d800200940158011072e03d413e80da802b04f400a8cfc827b00140078cef006202f6160821f19ed005600a8c7908420094015801101ea036c1458d0d0752536200ac01508420004002800f19de00ac0188011017a031409e8d0b045a3f8467b413d8c1a181467b8d0d058210a467e87551a0902f60088f3f19ee08b468586050fba343200ac015016601fa00ac005001e33bc00a8d050852109c6868d09042e33dc1608cfd29be33ea00ac42101fe02e40078cef0eca1e440a18005074a341c25e80b51a1100060078cef01fe00cc05e839b0972005468283a918f2000405c80b302863c9c09e4001806602f400a8d05075231e41ce8cff0082003c1d38d0b073612e467780ff004a00ac008825d1a12064c0a180011d8203743b580db00fa09ec1168cf684bb005468280bd000a02d60078cef004a00ac008906901fa33f47f082c119ed005605e800f19de009401580b5030a064400a40b5806602f41cd800f016a31e410a84b919de03fc0a180011d821dac10b8f5500fe33dc67f822d04b902d601980bd07360b5468484c91a0e12e40078cef0f4a218c1d78cf31a1602d426cc14b1a190b5610a844d006602f41cd848d0972003c67780670f4a03fc2a08193084e000463c8863075e0eb46798d0b1a0e137c2d4877f27a63ca42c3870d118e18bc4844001806602f41cd84b9001e33bc3d280ff028600043bf40bd801e33bc3d280ff0842111421f84391a12340c6828193011208543bf84391a0a08540078cef00ce10842228d0903261e9421f8d030112212c3b284bd1a0e0e7c1d68cff1eaa31e2002c00f19de019c3d280ff000a1084222843f0872111c6848d031a0a34340c98089042a1e147b78813097a341c1cf83ab19fe342c3588fc6800b001405e8cf684bb0e84685413d873a04f210bc429120e343205ec031002202f413d825c800b085c63c82d51d821dac3cc8f1d000a02cc05e42178752341405e814b296900163d28005045a1864685400580ee001410b42d585aa02e405e42d5801e33bc07f8140817b003c67780670f4a03fc01982d504fe09ec13e82791a1a33dc67e8cf90322021c05e8f61042a34141d38d0b0be2470c78e879921610b9e3cb91c285ab003c67787a501fe0094015801101b6533c06e80f918f233cc0c281411e9600067608001286109763ee91351a1906be13d88ee817b1e547b981472052470a007c00f017a09fc6864115839233ca05ec0bd001e04446788085022a044c3d28c7104f209ec67c8cf7035e1ed416a85eb19a2249c63c822d1a16097475f8d0084bb33dc03484330efa08540728d0504ba33ca16ac00f04f633dc0888cf104fa33f413c8cf905ae044c17382d51a0217dc4c442d5801e09ec67b8069017a044467880850f4a06bc726877d042a341413e8cfd04f233e416b811305ce19fc06c803307363b3c3a783a71a12342c39c85f1182906be0888cf1001e09f467e827919f20b5c13d8cf703a61e9432d40bd801e03640888cf1004a00ac0c1818d002b33cc8ae8cfc801f00ac0d7800f215633ca007c5fd1a1a00443ee811119e2) (ReplayFast.packedGroup 6 0x6ae0a480808297008c008827f01b60044011800d1a0a012c63c84431a06111c6808fd10ff61dbc10a814b19ee46d40258c79007e45a20a5c04b09ae31e209dc33319e5012e09d85eb01ea012a09dc0f5027634040a58d0b035633dc2f9804b827634040258d0d0296342c011886319e601b4008800d04fe06bc68280db1a0608542128449067e34241c385891eba20342299147038f014c41b41ab809651ac686413b80961362028c0511f51012e07a814b1a16012c2f78d01075234142f88cf70046218c679801107460eb467f8d070b16079421f8fe08097052c68581c7009634141da813b19ee06ac67a822b161906ae0258d05038e3404219814b1a160ed467f833b070e1fe478e813b19ee09d410580f7004601b400881ab19f233444938cfb19de0b0467e827d065e036c23091fa841703dc0a58d0b00da004410d91c3045633e467a81ab8ef609e412c8461053d04ee3df81c7029619fc30f88750cfe052c0e3861f0502052c685804b1a0a0ed467a81c71a0210cc67f833b070e1fcc7b280f70046004467c81d11fc209ec230829f04a61162025c13b1a0e071c680814b1a161ac410a886319e60ee467f814700963d74684880d0612082a09dc20f118e071c680814b1a161ac410a843300d6008c4318cf3231a20344098f5d070e0e2c19f84bb097e340c6848cef0356110409d8784841f071c680814b1a1603d43588215086619fc011886319e6004430f8fe1041e33fc1dc8d07231a20347ae838707160cfc25d8217a3d2340a107c1c71a0219fc0a5861f1a16008c00880f51fc21ac410a886319e6051c0258f5d1a122034220820b9f8e340a0e3c1c7072e071c0a58d0b08723414358886319e6111468485890416317c1d685a8841719fc0e3814b087234144318cf3088a34242c4820b25aa19dc59d82fb1535082e49d85a6838f071c0a58d0b004604ec4318cf300da004407a877b299e3f8467c827d19ee021c0e9892719fa01a4677818707520b04682821d042a3dcc3ae41c78296342c0118011038e33dc07a8fe0838f071c684886319e6062421a814b1a16008c09d806d002203d43bd8cf919b6085477641c78296342c011813b10c633cc00881c70172061c0c18cfd19e2180c82c41c78296342c011813b00da004407a877b299e33e413e8cfd038e0b040128cee838f33443dc87df0f6a1ffc00080110416083c7ab81c70625083e66887b51eca074c18182428417000400887b7061e071e67882d11d06143c2928d03085e52bc1ec414b90c633cca69814b038e34320a5c3c11a0a218c6798011029606bc68094b91a05071e1dd8cff078234144318cf3075e340402594b91a120c2468141af888609fca6741ab99e606240c18d09287e33c20a3c4252021030667781910f7502f62dd85e6817733e40c394ca816b0a2430391ba8167342c059860719ee0f0463c85eb076633fc0208cfb1f5642fc6798cfd220209cc3b282211e7218fc67a40b384fe03f468586bd087a00448dd8cf719f63eac85f8cf319fa0a7c0c382730ce20f041d98c7919fe03940208fb5044233d413482290ef601bc3dd408199de008c10a8d05002201d400a887b1a02039467980dd0102424c0e48f6d1a12137426088bd1d0d0206072807ba97633ca00acc79002a0096000801102910056677827b19ee09f467e82c1045a09fc68685f104f233e46688f390eca1ee476080af0282000c03e400f8312459a006c0fd0c79001663c80050d8233ec10b80731a0210ac68180b3017601c467b80d10182108463882c1195633d414f82630e6a3a5c1fe8476800b0014008827f1ff1001604880231a06342c2158f44800331c401980011a0202f46788117023200142108433086210ac2128d0d1a12340c682852507d61964375874108c646f2002c0811a1a00146848025005600349fe8cf2801b01ec0408d0d03560014684800d002a003c67787a501fe06143bf4081800a342403d800d002a02f467880011a02003c677801d004a4024682808119e643047668c78810301ec0028d09002a003c67781af19ee00343d280011a0217dc6de8cfd066603e4151916b0d5e4c0a03dc015035e33dc0008d01001e33bc3d2808100f634342fb8dbd04fa33f2040c0d9002a06bc67b80051a120004680800f19de03fc05782151a0a02d413f8279028e343467c87990bee020203dc015035e33dc0078cef0f4a03fc145828519fa33e40c882c11fdd00560d78cf7000a34240008d01001e33bc00884b9097e341c00a8215001a341406c8597016a09fc13c85791a1a33e42fb91c311820b3200ac0011a02003c67784bf1a0e12e40028d09017a33c4012802b002a06140c88cf319fa166403d91570666476a03dc599018a03648b8831b038d00561738cfd04fa12e400a81ab05aa343200ac00f19de06bc67b801519f60b9c67e80011a0212fc68380051a1202f467880670f4a00447b087850efa1da43f18f6500f6082c10794df065e34341528323065233e416887371f2a1a2c12994cc841706bc67b80bd19e21e9466d8f7502bf33e40e782db22a233d203dc2130be601fc0af401585ce33f40008d01097206bc67b80051a12082c03d8d0d035611243a294d100290b9e0078cef097206bc67b87a501fe0b0403d8d0d03563d2a00ac00f19de1e940338f611ee63d740d78cf70002))) (q (q (ReplayFast.packedGroup 6 0x33fc6818041204d006600a8d0b074e000604080151a16340400080b31a1a00641d98cff0676012c63c83b319fe010421983870ff61dbc03d4019802a342c00086c7003251e467b40199a02005468580010d8e0ecc67f833b016634342198081009631e4032838700323d743aa806f054633f4679827901ca02ea037c0150002342c363804b18f200446388229053a182c67a401988663d6ca1681d319ea05b467c4001819e340404080151a16012c63c80111a0a085421280011a063f447ae880d003233e4047877b1fc233dc037814b0d5e1afc22a8d0d228e09d40a291f3045233d2037c06f19de012c63c80b51eb209cc0ab40b5830a064406040199a0202040258c791a0a00046818019016a33dc136813d1eb244fc67740b5846e000406780151a16004430080b50cd100660008d031a02341406780151a16004400c8cf704f640348dd40198102012c63c8fd10fe63d9400a8d0b03a609b47ac811519f6343411e845904fa3ec2000cd011a0a10940258c79042a033c04080151a160194000801101223f8467b80190276052c67c82a3022a33ec13e8d0d19fa08f4a658f5d1ee60e2c44c84b9058252fa0a5c0110eb61dea09dc0cf002202447f08cf71a02020409d8d0d04fe036c0378cef1f4e04f6212804b18f208540328cfb065e33f411e82c129963dcc8e1413b884a012c63c82150102019413a8145045233d467d8335065e33cc67e818701a633e430894cb1eba1562069c27909a10066067801101223f8467b8d051a020054685804b18f21afc6868275028a08a467a80d3052a006477440d3802a342c35f8d0d1a0a1b0c6388735009631e413a8145045233d40688cf90482342421282150102237c6f78cfe81a309e467340cf9a02020400a8d0b01b2033c39980d101a604547de82a31a1a3414357813b1b1a33da09dc2530842012c63c8275028a08a467a825919f2074c3e640d381a210840408015009631e409d8cf7297633cc07280d31a0a052c6868449088604f46848d031eba02248b28157a98233f20a5c04b18f209d40a2822919ea33ec12c832f19f208f41208f59042d034e0258c79297633cc072842101b2034c0668065000200440598ff9086e1f846868d091a0606240448f611eba45b444a84b9297d05160258c79042a36aa09ec04b18f202cc221813d1a0904ee0688733050221d413440d1802a020406c8d0b20f60a7c686804b18f21b1c68282150d5e4f642108065027633dc0688cf519f60cd41978cf319fa061c140875919f104ee0258c79084209d467d8335065e33cc67e81871eb2340c2208d091e521ce4408883f0d1503467e09174819f005406c8d0b18e2033c733804b18f2473c1318cf5045233dca61821e819f00540408d011a16012c63c8c7101a23414067907b0886340c7e887fb0ede478c01f907719e9033e2108d01009631e404080d11a0a08543a980cf18e234348268cf70276340c2208d090482475c67c413b88423404040804b18f203446828215019e1d4c686904d19ee00546858c7107a2112c710815681a30054040842101b2034c0668d0b002202cc3638ff9086e343414f8d091a06094c09d8cf701a233d40b6886b19f104ee19f813b071a1fcc7b2821f0502131a09dc00100225372068c33f2859030609d8cfc8103020467b80151a16030408a8d0d0bee34040408cf7002a342c06081151a1a09d41d383ab0742341467f814501a1045635f93b881a30044039877b009631e40208d05042a341c0408cf70852034404880db04fa18447da40d19a0a00440f285830b160452060c08119ee0054685804b18f2004406086bf0d8e0a446868d0504ea17dc680807307560e846838cff008205143bd80db01a202440f283330b1633ca0a2c445087e34246818089029503060408cf7002a342c0258c79018241ec14f8d0d04d609f413c85f71a020e8467f804101a30054685804b18f20e9c68282150852184403dd10100f503060408cf70bd60054685804b18f20194008828d01a2341410a80c11a0201cc1d08cff0082051467c808704da074c0a58d09088a036c046802f012233c41cd8d0309aa108c19e905519dd052e1d08cff009631e4a6d854c828b005468583a100e6012c000801104b21dec030838f072a078475d40c1802a020467b80d11a0a0854129804b18f2000400885f7084a05146868d09029633e432e82591a0633d4114803f00ee03043b2414b9a1208540258c7900ca021c13681d3298233f40ca8f7681a3342c0598d0d0bee3d12040c5eb0f7d005600a85eb01020c42060c7f129ba5112040c015004600442f885f31a1a3404038c27f1fc900560258c79002a01c467b822d11ca33ec00a808100e601c4313861f01a20044a6f832f065246dc1514081809631e40388cf7045a01bc0408cfd04e6030200ac04b18f20054116822f22d233da00ac14b1a1a008c025801102be005467b415f82be008c0258c79000200447f083971a0221d467a81ab0415057e0af83108417012c63c803f0842000400890d100ee340c3b284410fe23424a6e838a82bf052c68680230096004400ac15f0ef6036c67c801519a23ce43b2804b00fe31e20afc2750046012c63c801101b2108410591e71a0221ec222843f1a0a342468186b1295a08640c7819503a633c40af8cfc8417012c63c80010022) (ReplayFast.packedGroup 6 0x1036078840c90cf0c7ca00406d80da504a431c0e51e7920fe45a9390907b14dc99e481f8ae24baa408c6610cce111c90d480381da43620abc52502ad1fe602d8efe8feb03849f547e3825e04cc02e91168fc3062c65440198346042c00c47df8a72141c2d14287850e08923eec35709de52aa3e8d2670e391f362d793810c524a4c10747cb8a92330a3dec8530dc24392291c6e90dc24c5c2918ed08f7716bc2db934a855f1c1415747b99f12337a144c70b24fa47b4462828924211ede1e7902f07991ed632591a28f4b42e427047a38d021e66a0e92788f2f141c2584783903e1c5a3c0d1450e311db629c90ec8ebb16bc9bd475b887a00923acc357256e4a4c2e647558a764b823a9c75301b615c463747538ade421a0fac1f303ea2eba3a7c69f218a19a43388e908e8b044c15c47078b761b1e1b891048d77199c3308285850a1ab209ec68102791aa629e84ae8d3349fc852469389c204249d545fb8d02457ca2b85fa8d1b089414382de8d170c6434f8ef28cbf141c88b42d79c120b5c705465b906621140bd858e8c7f07b47bf44d989b21d2a31ec2f11291188e18c84d9262d02f633680bc8c330bac5994617891243ba30ac87310ba4dea308c42508a9182e023835f28fe0262303c4ed19bd180e80f904a858337ac6fb82c11b21180621290c08bfb06140da425f8d761cd203dc5bb010219e405e841d00ae097c03d45f7a7f6526c34e455b8c0e51aa2acc70f0ace1aa43a3454d86e2520226cc33727fa1d2226bccd907e2335a26ac03b008a011c65e44d1850e41c2263c0c525c911d649589af024225a2028c25900a1112e218858709760e1416984f0871b138c18883c6862708bc2e5807d1bda0d8a188c43707d50c3e81e8f2320610c26081878885cf035c06186c708ed0b561258c7725610b36085819702d10a76076829b80aa029a13dc691216d09d606c827f04f24502136c66704d2110c8ea42639862319212ec66f116d090e36b8ea68483191ca03423d8ce2092c1344237889e1aca110c84f0f9e1f442e7421d843a38c4703822919d908764858ccd045e37d210dc31926f108663488748842f1a3ca1742158d2a1a4a107c3570b99082e08e8ddc83cb0e648f641e18066008409741d3920a26ba0e7c091088245520d5c0f9038505b661785491895057e0cb94a08297052c4e989b309d227020abc1a326ed052e0a2870713550516277923c82834f1c331413d8c5216bca2c413b86de31aa08ac67b0bcd034633f9434819f1e2c09340c189d64ada05dd4930cfe1ad205acb2b05ee2d22059c6710496199a040c3e3211101ee05280f11dc5012e6578db7045236b2013c427032a212a012c28b22b500560858168802309fc36082a0801703a484a40078d5a110c33340038cde4312000c00719ee00946778003000221d467a93cb245d001e67d800304e633f4002c32f0589000e00180051a0202e40128cef0002037406380c5017e012c63c801101fa03e43ee8d0519e634342138423000e34246818cf7069233eca6f8cfd0c460b0430a8d0b0c0a1afc1cd83ab1d36341c848858b12f1001e0028d010852343430b87be800b0094677804b084a10cc2188d051a1a001468440038016000c67b8007004a33bc00080dd018a012c63c8f3f044a3c4c67a822f1a1603f407c860d1a0a33cc68080272181000e0018007801633ec1978081004a33bc00080f919e6061406e804b002a31e2001c00b004a33bc00080dd018e031405f804b18f2019430a8d0b19f603f407c832f1a0a33cc0c2808110963d843b28f5d1eaa01ec67f800700063d2c109886d07423402040c087010a51a203dc00101ba012c7da8c7880170094677800101ba012c63c806519fa064403d8cf70582188c1168cab1a16002c67a407b99fa012c63c887519ea00fc000802519de03f4682819101ba01941408cf929961da43c040738b320972005c00b10963d2c3b280031f69002e000802519de03740258c79010e002c67c814123e63b0467f806f8ed63d5200cc51d02d100560328fb6800300546858001003233dc30687be80330064682800100e60044059806f0852108c6868d0304fe024406d406f816633ec0008073002a342c008806f1a1a09fc08a80db11b20cbc996406f810201bc67c826d0032341410a804b18f2019405a80871ec23dcc8e187830f961e143f181d300f609f43468243060e33f205ac06f19f2074c67d8081002a342c05c823d04fa0cbc08a82a30536343435782530f9902ce0378cf903a609b40258c7919f6006468282150002020403280d9084211142238d091a1a01ec6a8819319dd01ee04387850f061f8c3e5868908b21abc97c406f809631e40378cfb045233d400c8d05042a0004039806500221dec06980d1088a10fc22386af066a0cbc6848d031a1a33cc67e808904ea061c74e406f8032341410a800100e602040088cfb00f61dec0378421088a10fc2238cf51a12340c68681cf0112479413a8f1d016a3dd203dccfb0032341410a800100e6020400a8d0b009631e4032801119f2021c1368cd11ee63c74059807b01b6108422287831a1202d66a891c719dd01ee048807b11cd02ce67c8087042a012c63c806504fe09f46868cfd047a1d7203dc5ff0c0a19a2037c0191a0a000403980151a16012c63c80110ef6034c8f9843f0d5e)) (q (ReplayFast.packedGroup 6 0x444a0dbc6fb160902be0dd80af036d33fe29f8734997314cc88a4c698a6a441a283cc690a0e1b8490048f791ee373465c82291bad33ce21283849827143c0ad4be98982365a5dac4ed0f712e760578fb4972306240da4b798e161ca25bbc5af26a52dae2e0869f25211eee8ee90e08b6b16d43dd4b1f8b5e18a42e648db8a72236a546c24f05c9249e50a92ed163d244650c82f91645188e18c932d0c45188637386e30dd218848e68910921f0f4473c44198d3e1062486c37124a9235e328890e8bcb194439286df0bc9227e36f86e10a123b62444c5bf03b2178a2fbc5f727f642da439cb1d09de2c5a393c727121921be5498a8d0a9e2a7a42ed0bb0f6614ec80b47db811a493a393c72702f205bc68747d9972233cc5ce47c79bce162c736432b8e8e0caa382c08301123452380c52108820d3a28bc433071511e63198478892f1be4493409b88460fc42298f8d01351246282848f8a7212da23ccc1305d62ed21f3c49b08950d8e24d804906c50b66248848f006d0b0e07c833305410a9e2d5819d0b450a3e60a86ba81f71d2c2d280fb0b45046620990d8813b027408c85c105b22ddc34883e6823302745048a212466092c87588990d3e145a04eca09144248cc1259271143a0c14380828f21d619fc39e889d0fb2027465982a70232085c5178be913d5046651092331412092c04e8cb3056a0adc14790eb0e0a02cc338847916ee001c1618a2d092e0464a2a930e813b28849198a09051e43ac3829271143a1c04182867f0e7a22743ec85010166092c46b84790652036c16f82e3054e1b7415b82b502d20fa47f6851f13d6027411e8be903fe097c9468a2d05862dda382c6a30d2a145e16c8b76851f2824510923304961b9c2e082df19660b64194828f16ed1406059844321d50f9e16c8b7714122884919824b0ce2235c23c866521d61b9c36f82df19660a5c1478441213e0ca216cca2f14122884919824b0ce2235c23c86af0a2e0b6437385bb21f60b7c6598a2d0e0a29cc280867f0d021994938831f0f8e07b411e80ef01b60f741f3894d003a05a2382ca2124661abc517851705b21b9c2dd85c50db216b44f587050d6a21cc42e937b14391c16504824b19660b7c87d867108f219fc340866524e24cdc18f92db22921cd428d922707d6482c050823c8a2f18c44f542d9944248cc50480b321d6110c33f8a2f049619c45bb88d708f2046451686b510e221cc4278889244607b411e93e11d3603bc06d8a1d064232cc62d82e314e6058c16c42c3944248cc504942f0d3e49c433f8a1d253a227c3b086b50c6e27aa08cca09144248cc5bb8cd10cfe1ad44378119186e1a7c938929d143904665108b77141248cc24b8cd1088619fc2dd809108f228bc08c83e90586140653986f70f01125e11e80bd01de125a08cccd10b761bbc12581ff03fa4c9c99c803721f640cc08c93b2858728249198b6b0dc60a9c37482f505e22874875867f0166110c125867111ae11e416c82e305fa3f3c1458501293a22641908a2f16ee036c3828517068e2de44f5821305861ad43b087da96f3189c31488751459145e17a82f114520a9c9198a0921d602cc221867111ae11e41f59327014242a41be823d248e28b40f6847d0c523da2280c2f505e228a450e83d124e2434c94e889b10661404515926d1cf2491c51384fd09bd140617a82f114520f4481b853b0a72138c92384e508fa2de451342d985ea0bc45149233056e1b8c37483d102a20b649139287247e49c494e8f851136289c41984df0a2e14045154b6b8dda43ac059824b0ce243ec16f8cb305161cd4194851f0e12307c375498596d60bc44c24a3385de0bac5194cfd8ce2171c124866283c7078c0a14cfb82ca124408d4cf9811e487267bc0851f8533d625e87e091eb068416c88f499e72eb42a78b92986730cc62e4cf186320b7a555caab13fe18ac4fd4aab8c5a18e45554cef99de378c2c28de499df161c6f24a0785f20bdc5034ced80a60e02673ce551c8e38625cdcb9b09d62e3a66dc0f303360ccc0e04cd9925a04844b5498192ea2604275897699af3b0c3f04cd1849650d2666c41b20de1052661c44323a532f61f18002995f502437290fc9957068c0b54ca9889e1ae263dc68f25bd31e61b8887498e3192441f4c6589de3bda630c69f2189231632288c498ab0dc405e4c2f88860faa60ac6a321892f7661c92be96cb2d943d54bbb89c60d3c2704b95968228dc0908bba96cb1e543f042ff85fe29d41838a38935326a4090896284e709cc4ac4a63890204e2181c9b3125e04844b642ff86060bfc525498585f2298a139c91b02422612137c27304de3822599cb6505d60be452e4b2b85f20bbc5ad4b0d8cd621aca3b866096130c1c7c04af5860e3bf2575cb9505d6301a49bc93712772d6c1778a26926f0be41758a52924f1bec37a8bdc8feb30c462a475b83061fd23a7c5c10e9d03ee07d875a9217060c9f7490983525322483c0e92319241637f92f091a31bc446843df87be429a41fc83f1e1922ce21588b291df0fbc7f847978a721e5a121c53b0485239e212905c91cb096c99841af812206ba008c0fd0021231e33a90a291831704a4b48bd83be521245bc0df291522d625d9448915305bca2148998cd650ca44ac6751df521ee29a90f090eb19b4840486d8e222baa435c66b243d) (q (ReplayFast.packedGroup 6 0x120434991029f5745bc9ba4f27a16e15cc7374adf95be18e46064bf99e4e2fe41758b729f3b07949a69350815b09840564bd5829a51b42439200979f053c7f58199066d2ba6611863915d12c465888fab14052f362448f9c96932d245ea8bce969313bc2768bcc90e721cc17d8a2509de28aa5a2cb4909de2d127d5c2ed143d3e9e17c89f29ef30be49664b9389de13ac5c94a0585f23de45024ad797de18e456b4fa185f224b2523c2f9148d3d967b293a69f3b0e643898f9c865710ec21e832a9f3b518c9414f9596963e4e17c8a429f1b1be437d8bd69f134a3417c92c28b730e6461c85b9256a0792725c63524e529b672592e314d93e1627d91029b530dd49a24c338c3e490c30e839d274930b66168c3297ab13ac5ea46218dba1882688c62b1375319e6338d11291236a255bd2d1156d2d3637d8b4c97b31bdc5ec416d82da151c93449e985f20bdc4f44cfb856e33ea558cab113d20bdc4f54ab185f20bec5584f838e260e6427d84810d264e5a2d3c1bd0b4d2c4617d82ef16213dee1cb857883cb1c4c0f24f37a4063cda7bcc2f725e52f6637c86fb17b13d7e33e90a89aa3068c6a8491192223d7c17d8a3085b30b640b090da9eef0be44fc4f758212531a7b9d477212e1d1a1b6c36d24a93dbe077829a9edb50d43d886a507d5106e050841a9ecb0be45544f5f85ee24427adcf910b5611c47d24f598cda505a5eec6271e952b2e33d8bdc93f70354061829e88f311e4565862f13f511e631d847895972b2c17c89fc9eaf031406c84769ea3189c43a45a78ac2169a7a7d0df2751050611381409e9b3d149d44f4b86ea21d27a3ca5b05d628ba5ffc627240d2ff65fe84ed17fd3d16a3b86c89e7b494c02b8f3ba1be105a4fdcac905f227ea41ec6e726d6178a2bfc83d0afd3ce6494899d012a253a79bd06327e20f3a793c2e905e22d82792c4ed13793c8e29987349893152476e4633927e18cc4eb4aab8e2a18ac31c8aab05f22b22619cc3318913c7e01a825083a7074c319862b127d3c7606193689e2f152468a44b786ee0f3c02784b69e2703946f74eff88c211cc06d4efd8d1e17048758a089df719ac34786c89ddb442444d4c1d82c60b8255bcab718393ba60d1852e9dcf294c2a78a549dbf4fa42584ed992be13ac4b04ebf908e3afc06d4ecf88923b2613f80da81f7159407d4dcd8a663732762cbb305d63042725c2f505f22dca71ec54909da1d8a547d0e3151d2bee62c863b15f538ee10f93ec94c70c5474344f989f2298a6d6c67f254d365e35086a301b5086635091d9087e43120f3c6910cd6079c10c4d4b88fe07a213dc6910cd609ec10c8f190dc61b7c6d682e08f7313b43dc4d378d221b220f3c1e71b2d219e18c932d1d9215a4384886701b606fc2d580fd1a961dec762886681f703ec3a34d35a8421f8a699c199029d070606380d7038132162b980da89af34dc26b83f107de34ca26bce3b07ea34d20ebc4d703ae0fbc1fa8c849a6f34dc72583f31c793b363a5932b0e913b2638480fb25b521b607782a28d3b0a6434e45f790da17da34ecb550d3a4c82291c52328513b163718cf09d7f06fc2d54d51a17205a415b931c99f3157c6a848a5914a33e23edc8a50fb53aee45293fe85b3229416c4623914a188a07dc8a501f51fe645287f8902322944084bdd914a2f723a9c8a50ea5136645284d891c3229447041cf914a073a120c8a50481085645282148bef22942fb4eb5914a3d42750c8a528a90036452800c804b22940124247914a091a74ec8a521e53a66452926a98df22946374697914a1a5a748c8a5207d3a1e45293389cf722948354e6f914a4fea733c8a51e9d1a76452869c9caf22949fe4e55914a4f5218ac8a506291176452845c9c9b22947ea4e47914a4c9a710c8a5265d381e45291ac8ef722943bd4e03914a455a6fbc8a5226137d645291489bdb22948ae4297914a0a5a6f0c8a520cd375e45290689b0322948044d4b914a3fe25aac8a51dd1036e45280da908f22947434037914a00da418c8a51cf5122e2e2848a8f73150c3dc42a58d22157c6db8dd71e321b8444c82a528dd20562d787031e3d1f766c08d4a8c0718d430146cd8da2083a365c67d206d196e1ab910b108a21c490c9365046d11b61ab87dd0d961b348ce85cc85074bfc5aa41e983ee18b46f041738a8607a477b8847102a05cc41841e982ee196c8a641e7850607a423681e69b2f41fc6cb88988d0f229433586910d9241f4343866120d21b7c10c4de7914a136418e906a9bc7044c7bc44938062124a301d2ff250111b6370834f0e02421a16dc5c10d3e19a20b2c70f2381027e452947102ca43bc1f1866b05b6180c332906708da027c72b4ddd84964c14059452d8a5a0b6ca38452d8cde0f8c04086650b82411a0fdd0ef0dca14dc1f1808103f614b26ebc5330abe1b9436f85290cb236da6e6c8a50abe461c07d8db69b7b1a7ca174db78abe1d1a6d6c1570cc136ae18f909a9b2f1714a304d91914a0c64996862326461b8c8ab824d19e1363629b8fd69aa34c5c3708533285134562768edc9a1f450c11b4d0d8abe1692685c69f201d320e452808b26da00dc73d836b86d61aa226bc4d719053426314945c9a0f0cec1af4d05a43208dc2a0934e85630ac443e4d0389da3b7a680ce0319d208a47144b058ce2198a0ddc6f10a72) (ReplayFast.packedGroup 6 0xd5c8464b4f83ee503a52cc2eb05f22962141c96f206a245438a8283052a2b1a141d0350506427a15dc29520690a0e14182bb052a2d3c7c3888d0ec21bd45118b8105de2d5c1258b7e969f3e1c4468761169e42b65998ca916bd429e1778a2e969f3e1c4428c37111a1d846b38c1918d22ea46548b4f174242969fb88b91fcb0bf4720c67f28352ea61258f87111a1d8437a8ba90f0202ec3408ba69b5b2ea42368b8a943f2d642368b5e857706ec141c2951c8242843388f87110e205c42786f516b22ccc1ab8283041e03048298fe50b5a24ec15d8735214a024c0bf91f5143a287c517821f1b5a462a852cf87110e20141fb83d10cc2428e33f93149c830a546b38e4096ff02ec3c0868116fd39061258f87111a1d8437a89150e2a0b2c4b580bb0f02195434090931c81428651182ef16ad427e48a8966a12b0be453e4a1b85ee286a843c2210ba60474843509396fe0d5c5c44d599ab20bdc9844a1b85f2286a366c3570d99423636894509ab3356450d4ac98c562b2255ccab90c562aea843c3530921401648a8926962321cc7bc900516212ece55382f9176523264648337037a2d52564c2f7159142169cd91fc8137038c04d4fe99fd216aa840c67f285541de2a092bc8947128c7cb907193522492588c4ef05f22a6a503ca07162125d61db897498133b54604506f87664a62275c2eb09d541ae18393f6a0d30be452250678ad64ae2465c88f1092221c40b84ef1196497282fc2f91479245605e905f122a359c832c2f92475245648a905f817a40d46b3905b92b241661778916a0ab0be41758a368ab3156434f870f18c236dc8e9505193d60bbc560504d96360bec514504b85f229e2824c2f913e1411e348943484f70c6413d50458596331a81fd02714553de67bc92f6a06b40ac48ac2f905ee2452815c94905f6245a814ca1305ee28aa813c2fb05f22c7280fca2305ee282a6acc2f9164d09b6125826c891b12346ac4d67929a016411e4d598e224ef4955452b8a6614aa64bcd67192e08a46ac486b8cd61a3c32492ce8c3f1a3c585886b0502138c30f47838df21e0a784c4931e1140662e0869f254d105e79683c1082d0b6e685870105b5403e4c68f7a9607030c9944aff9ef61d3257bc9ff15c6025455e4aef8c4e23045814a1195ee2bbc41a8afe941f284c5088d03141d3dee35386a501b502b602b80ac855f0abc3ae82fd0cfe42da30dc70f201e4d243a4861b03523dea355d121223a1d7218dc31b0d551d3e2e0869f0e9e4a9a80bc9f913ee27cc23689f08a371c3c338869f0a363182806c70f0ce21a7c6308d0b0e92110418e85788a37146c39a4a7fa01a29fc23f8a80a023465411b476d9f321db261fc28d066a211c2d54c25987e3092806c47d08f62a2a804c44f1a0517c633682230be222227fcca13141e39e450843238d3e524c685935d048a0c8a6c3c45d1b0d3e669d787b69edb3db41a387b083cf1a1c0f38f990dbe2262191c56906451d1ea3087469d074f5c74181a30e99361633186650b8a0faa0d0c16b034236121f2c3e51fb71a943304c19929a015411e4c05879e0e5423b414b8a1a052a28dc51b0e8d2ff67ed84148a27144c73b847d1831134634f870f1a1613443a444eb97fa13ac2778c049f3319ac34886c927ba00d418841e78d22079c3a34e898cde3a222a5d4750a961d8a789c68f0b824d22194c2df19660ca20d8c1b1125d25de29e8fd692eb0ecc2d547cd92ee25d44bf897d12e625ec3e689788feb031406386ac854309fc150416d82da1fd235dc4311e250e3e1a4838f0d75318e23189e58cde072a4cac62913c906c64e981b11329314e1cd83c6989f3e646274c47887e19a21f0c3e12111311699d852a98630c4427183c482db05b4629854318891fd60b68c6284c730c413187f50a86311a7f8c6e30dd2137a7c5c6e30dd23e2a724c4410e8d137e26f83ab09c938a65fa87189b070f843d8481d8be620726bec213125535ee8e986ba98cf360c6be8d7a91a317044684727845a087c71445f38e4e08a463345f18502156ca1a45ef8bde17c42f98e488bdf383c2f78e1a800f001c3314fef8426319a7f6c0df01ca346a798c0e11e6109566f58d2f04aa38227f5c03d007600027f4c43b0b493f9e7f594870e9521e643c86b88c2b185411b4d3b87de0fd469d4d0d8a6634327f2c84f102e173436884a09fc719dc63846cd8d9a51427f0c4eb05053e76047808b04d129a617c8a68972719147ce4b8597262e142768b869fb7437c1e348cb82f6232a7eac64f0a9925c64af84ef12c924764b882f112ad18f67e2891c85e70bcc31e4fd1939e113c4cf45b98c8a16e27e7c2f525c53f161788cd8923b247417c895a9f83084c5ba4cd985ea245a642ccd9136115d62ba8c8496e749945b94fb981be3f022d3c5330b4d03ee38880fa88db13bc2364da981d23ee2300c0e50c01227e3278da883cb19140f245bd8ca2227a161c27d05850f7e29b83de86db16f41b64705810a1c12136c26d0cc50c4e01f83128b8710cc2e14777831a1dda7e1c63728393f06023908c9073063c41c4643807a4112144c64305111e8e31b87a2801706240054fbd88624bd24a6c67112993ee6212905e9f6f19b49e44247a65a091a748c98d1d213a1e9968e868297052c7274df580ba0e0218fc321063e37d27d8c3990e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc5b981ed018229d47bf8a6f141236f452640c196e607b4228813f018212442a58f7f0df60bdc38c8887111a0884a078761023a0d4c6348f850aca0c2c507900d15522a6c54890091529159654f8aad06b22aba2a5cb7303da292c7bf8a45140a36f482a449196e607b424886fb0e32405c443449183762812060cb7303da12440608a3914ea1bec5328f7f0aca3e22248cb7303da124437d8f7f0e32221c3668a85246e3de46de8a88892328f42368a408183030437d8f7f09221c6444386cd150a235c91b449195120d5c74640c1949628f41ab82eb0ba628dc42a873b1036030451f4451827e288451a84510c6a2df45184451827e28d45108a1d0df62dcc0f684510de23dfc38c8a2f110e1c3c34f884f0e92174c18c835318e2281c468851b201911465b981ed144a2c641ab8fe11456452c5138a19146104fe5b981ed1efe04fc31a863913fa0c2c5378a09042e2932185c295040504fe5b981ed1efe1bd439b8f871d1e221c44685ad0da21b4c42787cf10661d842e9835306ae04fc17582f7057e04741858c6909223e14186845106b21cdc7c3888710660c344478849141e152c05990eb07a219fc8d78e3d1515152e5998a531dce421a228ca5b142e2a5405983d1235d0d66324861e861b295c5098a9310de4e54059430b85ee16b45068a85246e43ac10b867f250a2a1a09fc1ed1f0e221c42785d306ae0d641a9888f10921bd474785b30b621b447bf8a1d11aa234c5178a2518e228ac4688a2709da438c2a48edd0f06152c186830b08a204fc79a48d191a23e140ee90d498e30d5c5128ba58376080a56dc63b15b52dce5d289151f9e02ec48a8ba516e528663488fbe813b0bd404e44a186ae1282507ca13141e113c50c4a6594ca3f845334ba581762e944c24baf8d021d725d2c0bb14122934338824b2162491c1ab90531f124eeca49821724e219fc93986f528450c8e6de832297070a04a494b818cd631c25bfc76119512df631381b69697419482d4b19944a11b45114aefa11a259a560ca9905f22e92557cca9155d29665d68b8f08da2e0a505d0bb21b20f1a4f5d2790976338a4bbd20d1291158e2b18ebe92772c6417d8a2691f7296491a48d78632059204ac0951a591d76316875c8193007406443e58b8a0f92433c6491e2516f6378897687c317141f0436b890a0daa296c5bd11ad086e10d886685b318ac47d41fb80aa320a064c0c905b1027e04f852d03f51f2e37f87ca900f1504677474f8a6a34d488645158596379a141c711271d02ee48a828303ce02ea16dc5c10e9e4a9ca52946083cf1c5431381b7160e2bbc387869f0b820a043a482db0cc61cbca5341b78d0e1a44335829505220a643648eb5063a1d2478c86e30dae36042b88ed103cd02ee28a828313d62b04802905505061454505893b036e2b040fb90050df61c647bf8e8f110e22342d687cf16fe503c3b082eb253e0d4c17c8b33023a296c634869f0176201c8064ac1a00a0a0c28a8a0b12762d2c7208cfd1e822b0499a901916992d2e56086f323822d32560c719111a1d8485690a0945b36b45c041b7922a36445d78ba5169606dc5be49eb93d62d844f645658aca342a4f5c9eb05de2d84560493b8a2a28b4802893b208a1c6444381bb16fd411637d9054a0232d041778a1c92770a0c5169011200a14540dd8e41212224ea808c2830a2a40145168fbf037624ee99a8719110e205c5ac893b01824282802c51516c20a0a720c31d0d4a236473d4a2d922a0a0c28a8a0b145a364652c8b6186322c8e12591a1242d28b65d78b4b145a1bec1778b61063239043c04b0f93da4142505c2950a2927b617c82eb13d9145680282830a2a364458789e914160c645034a0b83ee0bdc7bf8a0505f224448bf8a131416285c446870f0ec2404258ac67f046d2c3e587891105f6288c50e81b714552c3e5878b23163a06dc58a4d918a2a0a0c13d8a06929b2c7458c88351635232658e8b1508da2c5a28aca0715621c541418319122a23240b287bf0caa4c944fd932d0a2a09fca679044836f113c0db48c986324cb434e80d70596232228ac3190e9a159c1658d90850714541418635122a40d438a894d052a2cca141c91505061c5481a851514b22536011824b129a0a541498021160e1704a1785012092365c0b1c31502c60b8a5abc2f9140114565ab828319622d5c84f8515050640d4858909505f22a242368a9e99630be41758a608a2b40d40dd909f16ae0a0c48a90bf05f214545448cb10d9d42fe81a829516ae49ec141509f96ae0a0c48a9276a10f13b490c5017909e421a5abc28320ca0aec5ab8283206a427c80b90b1849625346b38c19003a008463490490dce4abc87d509f85763e1c4468761050640d448a871505f227e48588aa2a09302cc28083eaa02f3e1c4468761110e213c48a82f9202e07dc7bf85d3213e0d5c53d904914f1427e5438a852093092c05d4b7f96fe1b3491b4b57850640d448a82bb209206ec5ab5049a06a06ec15d8f87111a1d844438283206a245438a909f217e41240fb82212162321285fd03505060aec84f8f87111a1d8444389150e2a0be43668a8713e642c6125894d047a0b2c00f804d043e02ec32a8cc68d9b213c366509f922a423617c892896af29645ab8b7f85d60be45274b579f0e221c42782f905d62ccc91b89ed22f2) (ReplayFast.packedGroup 6 0xbd450e40cb818204ac065907d0416092c591907f06420f7414b40cb825603c40f380cb04f60bc409581e7019608dc06080f104f6082c15986f10a7a0a9c17e9271112e151c53442b381e24932153c25f283509ee5a98719110a30dc5269271249633645b790a5168508de06580f103ce04ac105821717ea1c64443888f109208dc93880f117ea1c644428c3705e229a4535854711723f9444b42379066205c078925719b22dc45b68b6f09222882105c0f11499032e07881e7018204ac0658a4c83cf0304078812b0a7629341258c8d18421b74194413f84960ca2095ca0901e303c431a862701821c5409582950416079c11b869f0b82097409f41e78e2a030407886350c7204ac0118295041608dc2e080c903ce092c2b2850105260c548d082e302a24a1c7c58a1083cf18d459940c98b8219bc29b80cb03ce0f8c1ef8c150006020412480370192365c726841a846f18ac31a8f64841719bc29d81bb08da1cd209fc69f0b82186a095c0f10c6a244407880c108ca18e431385c91df62b2455c40f181e204ac09f8b6120c904fe09f82f91261032e29b80cb013d07be33e853b232e1cd436e86d90ac905de17c8a4a825703c40958b6120b504ae09f896e81e303c42de80c081e304fc06082370256356450382f70cde0be47bc8a1309de1c743e8888706a6205c41980f10afe11f4632851905b20f446308a16825708dc09f80c10256280c5938b17163a13bc38e87d1110e281c1a98817106603c458d8c6502ee45349a0894c825708dc439813f041608dc5038d59018219bc38e8887111a213c40b88330ec20bec81f89111ef2235450e88d322161bec1a980f1145211f4632851907a2318459085af1efe483443e81ef05661ae4095880111dd03c618c932d0a6e207c2918ee3083a36342b780f10dba1b5c23580da846f281c060813f232e356429d8fd70dae1b7433783191da233c423593170e92068c32e845d1b0e430c20a420b827e281c105827b1ab1082e10580c1231204fc1868a1a8417030471986d9231211a429d813f046e0c34474820b17460c6c2738b9b0b460a9c2b1431b971e1c5c443881725b23bda186c30d037a0ccc34e430d8eaa11a429d94050ace2d52105c4690b4e462429d8675053233341ed8b5483cf028c1b9841c827f03043378f87110a30dc44388330dea180c18d84510b6204fc17c82ef03ce082c45c85470cfe1cfc17e941b16661a045b185c1093e11fc23e8b5b20c22d62105cba916bd079e7c38885186e2e845ae830d0dce17048739357173d04fe2d884510636180c060866f1f0e221461b888710661bd410585ad1172151c33f873f05fa506c599854b0d020c1c09f85c1093e11fc23e8a5320c2079a2d6cf87110a30dc54b8a2905d6295418686e70b82439c9ab8a94861b428c875420b8b621144129831b0c06030451589f7153a082c0fb8a8324921b3a105cf87110e20cc4278737145627dc54e82eb22f207dc2d686d10ba61b3c1868353041516c614a84518636180c0608451122216c417c85cf85f625222d8c5b11f0e221461b8887109e172481488b90d02187c2d685c10ebe173a30fcf87110a30dc2d89029117219fc33788871066127c23f847d0cc23de41e890611ff20bdc49d449f917242048d74451863616c43018f87111e212444388170dea03042e493071ef231ec23e8ab11622127c30f91b911e6114230fd02702f6443a228ca0705a23e1c4428c370b9246e47bf8a1705ee114218dc31b0181027e1f180b31bba1b9404f4603818214ec7eb86dd0db2465c81a8565169516c682682f90aff4c048264565a1ce140414983148a974154808451b87c619bc241906106de21eca3881a30afd12462778c65092245f218dcd8d0db61b6418d449182de443a236c2cb02663214639431b84ba43bc33f93c481831724060430b849650bc351832885b7152454541e795062a048358a50827f2a6c5228a9520d6296a060c0c1130a04fc31c863501822dcc1858ae0827f03044c282db027e03040f385c105f20bac80f8a7b149e43ac6de867f262a29f216dc30b16e5079e09f80c116e607b47bf904a827f2574060c0c105e23364060c0c105f204fc31c8ac3027e2dcc38a830b158d04fe06082f903ce04fc0608b7303da2dec7bf92cb149a36f45ba41e781820be409f80c116e607b417782fb08da079c3788203052a12442a5831b1a161a7c28d8dbd05b640322a5cf7f16c22d8a248cb53175a2ee45938b691d1e1c642d6888d0ec2152a0f3cb7303da3dfc52c88c903ce0a545168565168a1bec8a58357092115963018dbd16b111b65b981ed1efe11b438c8887109e174c1ab8ba509232d648498b8f1b7a3de2236c6fb266a2d4c39d8b40846f2d3499a939f16a5079e5d3846d171104fe37a80c116e607b417c8f8705de3dfc7478887111a22142d6884f0ec230dc2e9835306ae04fc0f3849112d6159446882030b62113c11b867f285e3c5c59545b19f0e07b4443884f0ba60d4c2d6873716be43ac33f92510fb2220c6344565974e2d8c590854b91c608da248c66b10860d64228cba7173e2d8c59088e31171079e7c3888d0ec2287c7bc8b89170e085c8758b15171504fe5b98ba50b5a3de45ac8b89042e43ac5c5867f2509030609f80c1004618d4315863903ce29d45388b8114dd079e0f38a008183)) (q (ReplayFast.packedGroup 6 0x3324368851d1c3602dc86f93731c221d047e386af1d351476214851c816f383407e8e1307ea024c00580dd18ea183c05b8e110846114c2c1869f1e3902de290870113ca2c0a005c0fd1c26385c005858904ad002e70b80b71c1e03bc697800b04af03e46e7421187763862005c527001603f4709842701ba00ec4788775101a114c1f88e110cba382412b817d012d002e07e8e13084e03740058e11067e0fc4108400b9c3603d466480f91b9e01ac07e8e1300161a1479486d191e22032342c0f91b9e062407a8cc901fa384c21380dd018e1a0c34286d11c1a23c4406883b08a6155c1f6850f23a523c63b488b68017373c04180fd1c26002c3b288f093d71b3440587ff11dd261632e8e1a8f0b12e45d840b79012385c3c280b70a4f03d466440b781f2261470880b701fa384c21380dd18ea373c45b87650ed61dbc20f87ad1026114c22b83ed07ea138c706850f0aaa155c25c868521be0e7c70d860f1c2a149ca2081711b69261607e8e13084e22fc406876901de03d44788d2e92e70e8c66448bf81fa384c06e845307e220223c2c785101303bc697478581fa384c70b842701ba020c45f8d9300ce064c42587851012210422983ed07ea0fc47068e1109c6143c2aa84bd12a70e7c70a48bf818e031405f88bf2156373a4a6d0b31b6924ce1d08e18917f020c07e8e131c2e109c45f84b91266002c032861f199124ce07e8e1301ba1d94404845307ea38341d1948b199122fe70b8189010603f4709842701ba22fc425938b1012143c22983ed07e224ca45fc1ad01fa019466483ad0b5222fa4a0cd651277244c708493389c63842489c1711b6a042c7b14903a44e36d2479c189030e061470b8e0b1b26132c48448f1916e3322263cdb51b26044484541c18996364a08dc1c1098e1f6c800811a91c7358c64f82291ad9235e56682f913fd1ab680786ac91ab506c6ee91a1248a110c74d48d381ca3cca468ca4902422f42464d1510f6121f62a488f1120921ce4bc8973089e25fa437c9a513ce113c4ea4855809a104474b48318a4a518240fc96712de04f44b547d989d2259235bc6f716ee316a2b2c01f19c1021e04390748a3b1ac422a420184024b221bec51d0aed034622780d10d6d0c2e2dd837d049643ac0598d831d0e391c4818565061509b633d85bb049602f413680811acd0a2669e839f05111f4631d87808f0712ec2608da28d93193c0b0c0910ce6058494786c907d6031c06b841a8eab07fc0fe80368d9f3fac7da46c98f0619cc2dd85e30b761b24339928f1c4a017c14a8e21140d1b26339928f1c4a017c7108a4c82c321d41d8839d086e474c364816125ba024443a834702c21b3c43a920700be16ec3aa8e470e891d56377935f0dd51d160ee87448d9f21d40b09207086e474c2dd94250d9e1f447508cfb22a21d523e8d20703b61d5636094348d9f16ec37786ce82c319cc2dd8875240e10dc8e9816103fa1d543c1c51f23351d569318a0682c310dc8e980911d42058493186c127bd05860b087548edb337425e8ca28ebf387c25e8d948eab23a477f46c990ea237c8cd45718ce63c6434884410c9e21d436491d30ae23a4239fc5bb22091cee035808908563d8237dcc5117c6084c57c46258c4a30b462043c99e8a0f2236ec4610835080610181db0c9e080443a44ed89da4aa236dc2f914910ca619492788db343ec37380b287c319e492c413f8dde027c2dd8cd104960df41f08e871c8e0a2c87d8cb3027e307c9d946d396620bdc5a846d187ea3a7c0a3449f910e22144198c37093d1b3e9e091368d9b108c1f78f528d87021c8d246b98f221fc4260843119aa3bd231fc0411f6a30a40728dd48927124c75c4625985a313a30fc14d029e007406188368c3b0ff49d6461b997e12fc65042a381aa0a8a30cc4c119d10a8e06182a28c07161c4dc45fb81b23f4a2f3cd7d12310a1e143946b1de516fe032806b199d16c621e86ac8b5b14143b6457f9282254a16dc2f905b5159e70784311c2d158e64292d90d0211d228dc4e908b90dfe28d837f2325152ea3b90f88a474f3c9e38ef2835706ac19b42db8a8e0b6a28dc67b0b7e07f42f3437f8dca0dfc418451983c24782248c5370d9511b637e85fa88d7437c43d406d8c9e1bbc232928906e23f54363836d21ba1b9436f8e9d00da3cf2003c5bb000d11a61a9887488cf16ec12e445d8a9211462c6911b24f105060ec8140883b1b0c32a43dd88de0f7220dc66b042a1b221eec3dd11b5105648982f912690f7e2e08d9701b6311c312431b863624cc0fb894887bb2384a3243db94662d9c17c8a5e87270e4c59282ed16cd0e4e17b8618871f3bb448243299ed62c7a190cbab17322e3218fc535063d07ae0f584ae863f120c622431b83f24df2186d47b12ca48644ae42f5818e119c62942d99b2e44ba159d2b31a0d0a9e42d889b13d50a5e31283ab0c3909ee1c9838e847b1114223874c846f13ac5c2420b806a497a0f3cb7f111903c65c192a681974eec14088c08147028c06580f11c9504ae88c85050a35032e10580f11dfa2aac051c0f10182032c5048a4d1b7a028431f8f88814319bc125823d014602841f0808b1c8e3a1c659831f1ef60f7433240cb81e2032c105812b24e21bec38c888d0ec249cc35a8a090cfe1a04a178f88825704ac17c80f105e228e2095c0f11686) (ReplayFast.packedGroup 6 0x125400583ad0756332470c80e7008230a43b3876f0fd2204c16983ff87ea0a6c69742d393460d9428e862b0c6a386c4cf868f1341098e61483ef067a078e6cc8766820b04140f18e11094e0ffc88b8263092a0b4a253ce0d067a125425c920f207634bc02383f306be1f9c3f787f10ede511445b8e0f07523322169ce151c220d7475184a707820e9c6648e0f05a6385c21d82e70af1129e0058e1910ea1a1c4608477108210ec21c8e170976383a1ffc10503c6129425484fb077a14241ff88751c321a1c4608b0687ff0d741ff887a83c7098c0058c75086e11dc0f18e15095244521aec577136e385a0f1c263001610dc23b8105092a139c88b83eb069e138c01a803306720d442578e0f03c612e425f84bb1b260bfea638e1683c740ec6978e0f1c1a078c1e086bd1992386c45b84330eca1fc482e41e39c1a40ec69780471c1e139c21b80911c320f2c47486a91f22373c070844b1c2e489c7fb81a71b6a382c19b8d9302e23ebc3bb809705a20bfc129825111310416131800b0956129c1ce8e151c1e0ed41d9837506ce38641ae857b086e11dc752863f0d5203540828e1723e21f6c0cf8dcf1d26180a082c181199220c46da819d034e15b46e78d9301ca04144dd89c10c72078a354c6af0046383c00580db042a09ac70d85ef0866460231fc4b9081712fc25d8d931eea385a1aec3b51992098c005839d1c1e12ac70a84ad092a38441698e1708760d7423b43ff9dd24f8a1aecc7520f10b4e19f84bb089621dc6e7829d1a5d099616984f284c709941ae8e0f081610e41b5853d0016383435491170dc21b94240872907520e6c1d38cc925123864619802307fe3b1c811826287ff0104370872909021ba437283ed092a364c31f8dcf22021ebc3b383ff0fd23844489c33d06bd18fe0058d7f004a098e70b874b04c6028c312435d84ca38541f684950c7e373c1b78e0d0d52445c19d84810896385c22d85790302068c0d38db51b26041425f81430f261e6c3f4882f06ba028c27948f58fc236d231fc2650c7e102e20590a891e312fc43bcae7116d18fe70a8e0d0d52445c2408d7f059a484c70b8db51b2612f466b88b484cb0fb424a83bf0956332470680410c7e0e947078d070fde1dbc45b82651a5d18fe70683bf199218fc6e74841937a202668889c08f5f116c70a853d07da125463a804122021d943b387910fd2341c1af8e0f00260cf41d3937310ee384461984bd0cba385c9dd85768c7f039402083a51f6a383c3b387e91a0d0b76099812f021e12ba12bc5050265059e85d8ea70f65052691f874b0e221432089c27f0886400204dc253013503be0718dfd013103b69128d9281d710a42138e1b1cae385a05fc3f50c1501560059083077238346da8d6502de3eb470b83bf075a384c2b380e90b1203bc00acf2d1a5d002e40480551c2e03e46e780fd1c26162421380dd017e114c405877300160264022803b1bd63ff4664400b81d6359407c8dcf0016030c0b88014817f03f470983f5017e3832075c0fd1c26015470b80f91b9e162421380dd008605e40778e0d017e4e4c04c40bf801603f470980c707da0fc48e98e108017143c05f80eb1b6a002c697817104ad002e02a800b0a1e03ac8f88db5017e03b46e7816f1aca04349b640eb9012002c47a8e0b022e030c0b382dd1c12015470b819501fa384c21380dd01ea332403288f1299502fe12b80bf1a5e03f470980551c2e109c00580dd018616240c480eb1b2603bc70681130aaa21043d781b48227015470b84c1097a254c70740ef87ea4e4c82140bf8016030c05f80eb8226052205fc0fd1c26015470b80ed1b9e162407580dd1b2617f43d587691281015607e8e13017e03bc70680f5199218fc3b3877300aa410c4044055922634bc05f8dcf127636d40b78d6500aa002c086812e927703bc70680fd017e03d4664863f0eca1f940058e130186045c0b4922713c9244e0778e0d01fa02fc07a8cc90c7e1d943f28dcf0016384c0618171122636d4708811702d2143c8f74527875a383a077c0ef0a4d22fe1f883471c2103be05f8dcf01fa384c06180751276364c0c280ef1c2a162c4a0876b0ede1eb4409922d117e3844404891382f2244a45fc0fd1c26108c45f415d921636d2077c0bf1b9e01d41cf8e0f01de057205fc0bf018e031470149e58a1e47bc7084941999222dc404493b8016044c845460f8b163f7c880400b8016202205bc4231c21002e05f80c70016031405b860e8d0b31d439a40b781ea332401d80b71c2a002c07e8e130b1644043b3876b0ede1dcc3d688130eb636d44a08e0d12760fb41f88684927703f470980dd0186391404c84531aca108c49d494181ea332405b8e15007644043b788130ece1dcc07e8e130b16002c06183f520861b3472289409227244c6b2483b8746383a400c1710a1e005600a8db4816f03d407780b71c1e002c06380c5017e0574307ce031b9d05f625c88e682bb34bc664803b01fa384c21280dd11e2183c3ba87a10f562004406817d1c1a0574229875b07da0fc4368cdb50d0b322c708415d81fa384c06e85831606143c34283f11c2214946da8171030606cc174815c8d0b03740618e45013222cc4a0417d82fa423a307c4b9099618046c945218972511205bc80918ea031c00583ab1c320e7c70684c901fa384c06e83f501ea))) (q (q (ReplayFast.packedGroup 6 0x3ee445b88770eca12e425d87e52426385c4598dcf034e200209bc1051c22002c14d8d2f0f5e385425f88770ad90416005829b1a5e041470983830f5e385406085830392364c25f81370ace166c6e7835d132236d21aecb650eb507263d78e15007638340988cc9116e1d943f888b51c2e50fc34741378f5e385401d8e0d0182160c25f905d0fee3b0441687e109ea36d45b9810b226d04163d78e150076383406085830016109414e80e305a6114c664880d10ca3d74a238d9280771ebc70a803b1c1e0414709840d1a5e04dc70881c9199218fc43b41c9820a1af209bc7af020a384c1da8cc9081a34bc01d8e0f00ba385445b87650ed61e443d6882d0392125409b81090216364c6da84bf0fc107263d78e150182160ca4684f11b2612e425d81092426385c913836e820b00ec707800b020a20343b4835d1c22072469788b70ad90726202829a820b00ec70781c925361ebc70a8425089a0174060858309523324073810506d6114c6978e1107da22dc1c0876b079a1eb441685dd16e613d425c84bb097e385c6c9883124260dbe6da875b1b9d0dae060858301ce0414252845286bb1ebc70a8f5d0c7e51120e4ce0f0f5e1094060858300160724019834706d6384486c8d2f01c60fc43fc8453199220342058f5d0a41072624a8e0f00160d742058cc9039220343b488b71a5e0dbc14d41c981ce1ebc70a84250182160c08284531a5e0fb40e4440b892a383c3d78e15084a03042c1840b09e20eec3968375104e38643f8880907150d7624a8e0f0f5e3854212844d0182160c25c84f1104e20ac3f8880d288a38442b0855d06b9158695685a886bb1104a3091d507da34bc0718452807725cc01d839d1c2500ee1ae8d2f00761b941a280c10b061fe41f683f11c22024421f84e30ac238e435785a71c361ac449945a7889a002c13f80db0547169c15145618016109c2148e171c3615742b08d9707351fe645b876f10261dac3d680df0182160c22984270846385c7089227012236d43ad80eb1b9d0d762068e13074633240738105101a1da4675835c8dcb03042c1800b0dca34bc14d840d00fe384a082c40d1c26002c14d80c10b06039c05b407f87460e8466480e7016e20343b4810500fd1b960848d93021636d40c5808500ce00ac3d78e150182160c0058c7507460e841ce8cc91c32384c06f88b70dca1d940b887911b9e33d43f08e17097206742228f7d01b6386c13590728f5f095c06042d38182160c1694777876a3322395c0ad1bd502de1f68405016e114a235c0df116e11ac3b58e170f5a2e42372c18b0076037c30988b707da0fc43b2876f1c221e7440992150a1e474c66184211c361ac422b4143830a17f425f81430f4d1b461da8e0c8d7b0ed4709468f9b6a03042c188b70ed61eb43ad8f2b1b9d136e27184da8c2722dc06f8f9e8c071b0470d4321970a0c82180c43b0082383c0118067001603940c28c991eaa37bc3b285ef0f3a212c484826b1c16036c18081a3226636d20e1ccc900fa22dc0e144ab881a34ba252c3f11a5d050e3f88791070a004c0a1446b81d200ec45b87670ed61dcc3d6809922721d6c1f686d087ff03a44068769072f22dc6758d2f06bb3d9c6f542d398521dbc409829d1ea50ace0058eaa83c733243b481e2853b002c1f683fe83c722dc03f81c39a5e04167b38cc6818304cc0f18e15020a384c06081c3053a383488b82d31c1e102c15942d3875e3324614876f10260b4c3668e1121be138c30283ed1c3610a47a942b383c60a7488b8e0d0386030470a81051c2612541598e0f075e3324614876b105a13c4169c58b0b0a373c70b84451d5d0ace14e8e0d03c638540828e13092a0e0c47383c70fee20b425284f0853b070c06081e31c2a0414709849506de0d9c1dd83a11992383c0e48d2f053a373c2c5840b1371072645b876b0ede1eb440981c9097612fc70b8d932426373c2c5875b1b5236d41f888311c21072645b876b105a1d943c8887709e238442c585851b9e385c909883111ea364a0e1c10503c603040e48e0f20c212e470a8e13092a002c14d8d2f056638341dd8cc91f9a20b4278858b0b0a373c70b819d03850ace473804707ea0aca0e4d0611c26125400583af074233247069117008230a4271829b0ece384426b87e91225030670c802303c638540828e1300160b4c25583750c06184c1d1835d08d60e5c060858b0b0a373c70b819d03923b5c3878eba8183273406089d288d7386470a87b71f32210406b8e1720ae12f46c9435d9d461cac1ae8f9908d5184e70c81e31c2a04147098e0f081626644dc844f137e3a947c788408c0704140f182d309560dd470a8e13092a002c9d4800b21b234bc25c8c750746332445b876b105a13cc27880a30b16161479c8dcf1c2e19c474a44b7933a268c315899e895738547098e0d079e445c1e284e31c220fbc4cd84a58b1616146e78e17033a5282169c1e3020a14f41b784b705b9078e0828e13092a002c25584a51c1a13ec0f183ed05a615b67d28cc8894f0d944a289da86cb18ac4ca42d398ea039c0208c290ece1dbc3f488131a0e0d7c1b28e0f06720cf41d58e111c32024486f851d0b96386c6f58f7d0c261fe20f1c4ab1c1a0414709849505a6383c19d84a70952332402081e3185112a60058fa4894f12ac706800b07fd0b4e28484ab1c1a) (ReplayFast.packedGroup 6 0xb4e21282d6853b0a7429386af1c2600ec6b28043084a0b4c70682d787ea03ba169c3b9053b1abc70980e3007635940218cc9211e383445b86130eca1dbc1f683f10f3a204c7088091004e0e7c707842508ae160c14e8e1702ae350c6da850f1152063c6e7429d9e521ae46e78d93244a044414e42cd8076359425c84cf115a364a128c40500164362013c4b90122002c041839f07720ec41db8e0f199216fc7098e1901ce22dc21287650fe20e141c580130bde09442218d930996385c1518dcf004e4002151c03b1aca05e42c4846a804f009413580271c1509467e68ec100763594005860118563bd46e78e0b1c2e09f40e7423b810600ec6b2800b0202064c3bf93d104d61e4c3ed87731c8a373a0c7c03b1aca05d408187650f3a063c0ad41cd807635946da81751992037c01e8065020602140058e0d211e0c247098e15086e0e942d084771c1e0ef419d8891116e38643b287f10f3a1d4489381cd031e386c0ac865905a208ec47482511c11063e0c7818d1c2e382c2208dec853b0fd470680e3007635946da81750206010c00581c7199222447da82678ece3c8484c423984720efc66442398472383c01d8d6501ca099c3b2876b0fe21eb414e81791a5e50dc20685251c1a385c2b3833b0d720e143c28d92853b10dc00583b11c1a0a7423b83bd1c3246ac301429d8b06165c0da81891c2d099e0728396847300ec6b283bf199200f40728f711c1e0efc66480e50076359401e8db5030605bc273844d07a206d41d88fb5121638343b2876925421fc43c881fb0fc241746c981a70acd07ae01d8d6502de040c70a81eb20621b4466441fb80163ad421b803b1aca1e84810877b04fa0b5a0f5c03b1aca060c81e8e1301ca0c24706857b0a1e242a09bc1830076359408181371992039432183090f4238340ad817b8a1e15ea09bc03b1b26359408183b51c1a40c43c387911a9e04c61d48e0e825310dc2c1800b0252373c2d081970fb609ac09881932006364a098ce15010610dc048803b001604c406f8cc9001a1dec6f68e1b1c161ce47de8e0d068e15ec1fd910d286a33b2098c4bb086201ac7b0938b1eba143c45a857b1c1904a6041843100d600ec6b2800b031203840bc8f33036a09ac3d58eb50f2a067c6c984c127a1042601d8d650086020c218806b0b06040c0c78175021238542d08dcf01c21d6c85a8f330f52094c135879f02b6408428782d104720c4478f8e08821300ec6b28103086212ec41c850f0af6383445a935b2061041625c84c11762364a027c04f0746013c7098cc901ce00ec6b2803d0b06002c1d0839f1f6a38643b2876b0ede008c3c887ad1026042403884210852041481740718046002c22b86b100e2386a084ce150b0600ec6b280c11c2e16a4a2581991b25030601d8d65034e06740d18d931b9e36d40b785fc809f160c709803b1aca383402780c103020eb46648c2901ce1dac3d68109084e385c2cc81a31b9e36d40b781b48213384c6648c290ede204c2c189eb1c22039c7a9845707da1abc15184e28183013c70685831c2603042cc8e17084e04241d68cc88213002c61480e713d61dbc70888130122437c22b83ab02123862060c04f1c1a160c709803b1aca373c07483ad199230a43b587ad029e364c0bd85fc809f00ec6b28e0d1c26002c70a804f1b2604040608dcf0b520614187817902de34bc6da81a3217a16aa060c04f1b2600ec6b28e0d1c2a126c060819d1c2e12f44d340c1807635940278d93020238347098e150182332461480e70ece1e2479082f90251042635881059b2e386a060ce0d1c2a00ec6b2849b001622ec1d78e191d4a26cc43a841b271a26b2027c04f03323fcc0cc8e0d1c26160c63a8cc918521dbc1e788130d9a384486f86090bfe2182027cdcf1c1a385401d8d65093600ec6b28bb1124205bc6da403b81821ebc01d8e0d009e364c08481051c260a7409b813119921fe416641378a7213e490985aa820b0414707803b1c1a04dc1d483a7199201040e14137820a383c00580c108c60a6c697876b0f5a013c6c985831e56373c3ad8db525de013c6c980c10212067ca4887af1e561692027c1051c1e00ec70687af1c2a03042c1800b009e042c6da84a91992010409b8e13074e070c3b2876b0f221eb467a8e1708c6166c14d8dcf0eb634ba09bc4a91992013c0858db5020a383c01d8e0d18ea0b4c61484290eca386c3c88f7d09721f82027c1371b6a07ac0fd8cc9009e04ba0fdcdcf007638340608583021e1dac3d6875b202a34ba0f5c03b1c1a1ebc060800b18ea0bfc70b819d0b361654709829d1f2233243fc82d31a5e10a478a829b1c36099c452936d03d607ea17fc1371b6a1ebc70a80c10b06002c25e8cf50f363b04417876b09e212542b688b7059b4db4697413780761ebc09b82cd0393445c0994137826e385c3d78e15097a0414707803b1c1a03042c18dcf0b520ea4664810f0ed620b42788495026504de01d87af018242e409c8132821f0104880410580761ebc70a80c10b06041424a8539095e043c09b8d93097e523441387f10f221ae4a2287e11c2e240c70841378182041429c803b0f5e12bc08784f9092a383419d8e152426373c22582fe820b041400580c10f5e00ec1c184631f4a0f1a082c7af1c2a00ec706800b053634bc0828e1107e604dc6c981311992)) (q (ReplayFast.packedGroup 6 0x1fcc7908e43129903be2cd8eac802f383c19d803b1aca126c03580430106002c08084bf01de385c0ce810920ba0e2405c85ef27a2005c45287930f3638243f4882f03a20d8c7bf84f282131fcc790817f206103bea258ec31169033e01d8d6502fe014a05fc197287e3ab408894910b4502be1e880990076359470a80e1031205e42c38053036a0ed43d58e0d1eba22d409840999992037c03840779c2a00ec6b2840109c644341ce83a70752383470c8875093602b46f58cbb0b962b92038ce151c22024401d8d65199200f4032800b00ee384c2c284271f6a38e43b2876b0ede1fc43c887fd105a204ca2584531b260fb404c80711c1a126c45a84f11c1e12e427190df0a1e44341e785eb0c0a01e470d80db04d651cc2a8804f11fa212a04cc41f0fe2109c2c28e11087e110c7078e1b09761ac428b85f50d0233cc27a86830e32154c1a08cf71de101c670a80771c26161466484270076359401e8fb50ede204c22983ed23a6143c6648e151c2600ec6b2803d1f6a1d943c8944b1b2601e43b78813083e1fc42c284271c7201c470783cd0976189c679838b0aaa154c1a1819508d901c6038893280f300ec6b28199033e05746e740778a82385401d8d65199200f4005843700ee026423b8fb50eca1dac3f887910ffa20b4a258d93015e0e741d98e0f0ace386425d86a9071606040d285ef00f2382c32e826e815f10dc00584771c2a00ec6b28e0d0e7e126c45a8e0f09c60e9c88680af1b9e161c4d540af9c321abc048800b200209ac34a8e1b086a1a242f590df0972074c279409998ea187203bc03b1aca332401e807707da1004697817f0c2501de2c185411c2a00ec6b28cc9007a026403b87650ed61fc43c8841f105a512c6c980af1c1a126c45a84f11c1e12e42718bb126be14aa057c5831c2a33242bd850f0a82024401d8d65007a002c1d98e19073a383c2b384bb0b86155470d81952046382a04cccc901320ecc663839d015a383c6978129021236d204cc5831c2a00ec6b2803d1c1a123c24d8fb50eca1dac3f8882d116a13dc70783a708de386443a863b15d1017e5738fb48027014c3bb802300a600ec6b280430016037c30988b711220fb43b287670ed6094c3f8879d1e421eb40098db51c86125445e820900be10f400686c1054245bc0c0832d037a06cc6e7405f8bbe00ec6b28103001650d48a8827905a2198475a818102b1004e12980230076359402f80991c3650d41ce8e0f224e0ce40098e652139026e1ce8e0e8133002c21e86c104fe0a848b787db065a160c0578dce80bf094c02f803b1aca08140ed85df0bae426401d8d6501fe040472a8d930cc2067c0064053813607c41298cc9017e014c02f803b1aca02640818db5011a04046c9800901fe033c70980e30086002c30988b707da0fc43b48e11068e395441881db1c2e382421382a31b9e044c1618e1b1c160654043409b817e014c02f803b1aca02640808d93020636d40cf80cf1c26010c00583bb1c323aa41dc8dcf1c2a162c07786b11c3606bc13f8e1101360a7a077ce13017e014c02f803b1aca0e8c7078425077238547548dcf00860b5c45f80ee80a7033c049800b00a6094c0be40539c26038c01d8d650086025c3ba8f5d053a386405f818d00a602640818db5011a004c0058ea907720e8c6e78e151c1e162c85a8425070e061c0c485ef1c16378470b429d831a0eec05f418d819e06340f8c8911991026601d8d65008602fc04c8cc9116e1d9c7908127092a2244129861307da033c0c682090bae19b400593f4831b094c049800b02fb4ec412a4099817e0e8c70980bf02fa38540f8803b1aca010c707809907da0a7409387870f1e1e74417818d1c2e12ec2c284f0831b0d1c01d8d651062350c6da850f115247446e7818d19b6382a14ec1f1017e0d1c04c83ed092a0eec67682679ffa481a04cce131c1e109405f817d1c2a07c4071803b1aca010c00580990eea1de47ae878b1026049c2298da90b0a13a46e78e170716073c1dd8e1904fe17ba0f8c17d1c26038c01d8d65008638441f880990eea1e2c09380bf007635940218e131c2a38441f886131992038c04c87791026108c22984e91b1e20ea0bec17d1992384c071803b1aca010c04986cf04ce22420bec3b9017f384c70690430eea1e2c7ae908f199200ec6b28043053a385405f849902fa049429390430eea1fac7ae877107ea020c03582d30676239c0a383610ea21c0c0f88629055a3da20bec03b1aca04040818d931b6a2edc5d8817d1c1d02fe82187750f16038c02180bf0026049a14ed0430eea1e2c071849b2062004c05f40cf9c26038c01d8d6500860a7470a82ff1c1a126c82180bf0eea004c06742ff8d5e384c01d8d6500860bfc70883f1084603ba17fc2ff053a38543578e1300763594021836b1c2e16142138e3912e50dae17f829d1c2a384c1b58dcf0b1611ac4b9436b85fe0d144b9835d812200ec6b28043116e184c1f684e31062143c0c78db485ff0a7470a86af1c26038c01d8d650086024c707842501de0fb41f88e1101220d1c16b8dcf05fe237c41887011a8636d4258850f06ba33240c786ce86bb0d1c66d86c919d90bfe7098e0f084a3854357800b1c2e161471c81c719910b5e212803b1aca010c07783f11c220fb4071858b120e203c3d681b50eb606246da88311c2d) (q (ReplayFast.packedGroup 6 0x384470983ef01d200ec6b28049085605bc0298d2f00de013c6f585cb23b901be0b7818302060124406880f0f161eb409282f11e35013e00a8e1107de002c308851d0d5e386c13f8261053d009e00a8e11073e383419e83a51c26108c1f783ad002f332461487650fca0f5a00ac03b1aca005c00a8dcf009e34bc0bc8053074a013c69780151b9e00ec6b2817900a6009c7068049002e08e41f683bf0c263322027c0bf002a373c0138e0d00763594005804f1c2603a403880d7084210fc22084431c1e385c0378e1b031216240da816f2176029c6da8cc9003a30a46f783ff02d21d94794850f083e1a042ab4071809e384c00a8dcf004e383400b803b1aca01c403984b90992132c7078d93084a417403ecec3282901ce03880151b9e005c01d8d6500e6383c27191c50a1e0eb46da890b199101ce03990bb199101ce0278e13084a009c706833b00d601c42a080151b9e03a401d8d6500920f446148def0eca1fc43ce88e70e0601cc2c181571b6a0214081818302de224c0ad90210ea239dc23f82ab0b6e21fa039c04f1c26009c7068c290ed61eb4212806b00e200546e780e9012200ec6b2800b0182036c13580731b6a14944188581006600841a88f7b1d0643ac0544073810a060c0b788d280e300546e7804f1c2603a401d8d651c2e06242c4900700df009c70680170f561da46148cc90a4e1e9c0138e0d0f561da46148cc91eba385c00a8dcf002e00ec47381050d72015602a8d92809f00546e78017074a08e200ac03b1aca009c7068049002e002c0378d2f002a10dc20085a1074a11dc70783bf077a386402780d500e6386c03891aa80e7024410a407199921fec3b7807d015a32ea027c017002a10dc1d28e0f004e3834048803b1aca002c0e78e672002385c2b38db51b261304081804f1de900560138e0d0122002c7098015199201940738c290eca01cc707843f00e2036c0e787db0336385c6da8e0b084e33dc13b898504dd01c60488e1300e200540398e0f087e34cc6c980271c1a3324614876901ce019406a800b01d609f43bd8e0b23923822039c07100e634cc6c94073884a005c0388073004e383400a8cc918521d943c8876901ce01940058ef51c2e16640ab81cf1b6a09ac042818b1ec101ce01d8d6501fe04040764071804e383403887651852005466440718972009c70680170fe21e444738e0f09920b3470b4015802a01be0138e0d002e00ec6b28071097201bc0398e0f077e384c02980e307ea239c21281751eba36d44068fdd02bd01ce03783ad002d01be0388093004e383400b8cc901be01cc2648e17059a3b040374073999212e40138e0d002e00ec6b28e0f0d9e1d943f8879120ba02e42b393d1038101c601d8017004e35940388db502ea014c1df8cc91c1a0124048861311220fb412981cc80e3009c7068017007635940388d93020201cc70b8099014a383c2b38076814b0e9400b4099802e01c46c980731c2e064c01d8d650202019c04180271c1a01240058e1301c602642138e0f087e1f6c1d683ab04d63d0c0e14099884a01de77a84c1009f1e6c3fd905c804f005c01d8d6504a234bc013839f1c1e013c709805301c605e40ba8dcf1b6a0ee466486cf0eca01c46c986b900e6385a038c1112449013e1d8801780ee005c6978071009a029470b80991b6a385401d8d650016029c200840518d6384c70685850936033c27884f7097212f438a804f1b26134c756816f1b9d033e01d8d65020620a44138f210f2240c4a25816f019d01de00b8d2f00e201340528e171c2a00ec6b2800b1c1e12ec05383ed080210147098e0d11ce4acc9e14071814a385c00b8d2f1c2a0f440388e13080201dc0568e0f097600ec6b2840d16e6383424d82651169033e6c98f0f1b9d029605280171a5e02fe20484070d09029600b8d2f001602ac01d8d65014a38340248441013236d40818085002e34bc0058253017e0084026805707d633246f5850f00ca242c6e781cf04d6091470481d1047e1f243b4875718520cec70980771c1d02fe00b8d2f0016029a052c0171a5e002c63a917711be444a04cc0171a5e024400580991c2e110429281a301b6489c0b5801d022e029413e90e6815f1fac4068da88133026470980171a5e0f4403890bb080e1ecc33e868480e3332407380708133005c6978c750802026428f91132405026600b94371a5d005e70a803b1aca010c00b8dcf01c205e405780531c2e10dc04c8db50a4a15ec706849b287e364c08093190faa160c1f691bd02ae1c445dd4099802e373c0578e17007635940bc80531c2a040c0c18137034e07ec3c5903103d638343d4857b0f3e304a00bce15012200ec6b280171992037c45b80991b6a05d4184818f00a605ec7064099802e332470a80bf1c1e22dc3b5882d0ece1fa43b287f107a2026470b803b1aca1494067857b1afe383425c849b067641741c484f306c610cc31586b6817f0f4400b80991c2e067400581cf08823324048803b069202fc6da8525183e05a40b5801d022e0934531811a817f0d2401d8d6502ea0d7200bc0170752005c1d18e0d087e024c70a803b1aca002c709805307ea05d46da8197017e1f6c6c980ef1c2e47142928c631d7a15f46d58caa81df038c21384bd0475005e7078e150076359406783b50782383470c849b002e364c0778e17116a) (ReplayFast.packedGroup 6 0x240c480151c2200ec6b2800f1c1a01240068011077e0e946648e0f01ca3ed43b4873a80270fcc71740119c2a00547088089001e3834004842d031200340278cc90076359424d833d0752112c707400d8012004c00680111991005e004803b0976041426080551c2900461d483bf1c1e12ec70a400d802602c4135803b1aca003c7068049002a3844004842d00223ed43b2804d1c1e37bc25d86b91c2a364c1de80171c32008c00685ee809b00ec6b2800b074a10e41d38e151c32512c0118d9301b6005e00a8e11033e514c03c40138162004c664803b1aca003c7068049002a3844004842d1f6a1d943b587f1105a417470783a51c2a161c8964013802a38440078e0d067a002401d8d6507520efc70783e71c290046760876b016200ec6b2800f1c1a01247da400f8022004c6da808d002e067c3bb80151c2200242168189007635940058065007a03947da87650ed61fc43f2800f0f5a09ac0da80db0872383c19f94450a860f6200bc009007635946c983b5199200f40728fb50eca1ae404d401380120054708803b1aca14444858776802300ec6b281790955002600a8e11001210ac2118e0f1c2600441ce8e0c8023385c00b80151c2200242118e13085e386c70a803b1aca0044664803d22021d9c3f4849b067a0d7c1f983d31a5e242c0458db503460032008c0151c2200242158e0f084601f2004c0531c36004c7058187002e385470b80151c22022401d8d6500160024664803d01ca440404b87670ed609bc3b987ad114a004406081a31a5e162c6da825b1c2605bc1848fcb1c1900260298e1b0026382c00b8e151c2e0054708803b1aca002c026800900e209bc4528051034637ac6da810302de01ac1e083b51c3238342e5833d20620d8c3f7878e80d700ec6b28e1700a6386c00580131c160134004807104de22940d18db502de040c0d38d93030e005c70a8e130b160c3c0a1883b1c19002600b8e15002a384401d8d6500ce00240358d931c1e024c70983a31c1a126c1f78072812701ac098404d9c2e112400b8e150076359463a80e901c2384c697804d0d820f042088e191ece0ed442a8deb0bd238348b785cb0276126c4d640719c2e014c70d84490026382c0c380171c2a0054708808900763594005877d10961dcc3d380111a5e022c038816f1b6a068c7644071830e005470880890efa1dcc42587a7002234bc7b087eb207a384c1e083b51c3201c47064011830e00ec6b28179004e431c0d98253065a0042029c0131c16061c00a8e11011200ec6b2827700a638340498d2f008603840138777012f019404b40938026382c13b8187002a3844044803b1aca024c6648065007a039404bcf432201024e0298e0d0026382c13b80171c2a0e8c707806b0d7a00547088089001603a42c58d131026021605b90d880a7004c7058277030e005c70a80151c22022401d8d650936013c664805300ce00240358d931c1e01cc1f7807d8752384a039c0151c220cf401d8d6500920d7c3f387ed0fca1e341ea81270a1e05bc9438db480a700547088089002e38540098e0b030e09dc0278cc900a603a40708e131a5e0f0470c80710fce1fc48d5813080e30054708833d0076359424d804906c60d7c2e583ed0e55014e00a8e110112061c13b804f19920cf401d8d65093601247b087eb06be0fb41f990bb1a5d013e03280e51e86043a009c0171c2a385c00a8e110076359400581a9009e10ec6fb8e0900263834024849b067a014c664806501ca043c3b387690fd20d7c1f98d2f0116378470d80870306061426340538076359400b8e150026383424d8e17002a384400580531c363ac46f08d2f011a0fcc3ea81031b69014e01d8d65002638340248e170352002c027843b1bee38240d680151c2209c46eb808d011636d42668d2f11460fcc4614013809e1ddc072803b1aca00f470b81a90016013c21d8df722021d9c3b9840d1a5e05e404b825304aa004c13e8fb31c31013e00b8e151c2e0054708803b1aca002c709802701d2162c697808b1bc2386c0278cc9007a27ac8808e0d0eca1dbc02c87c5102602dc0549161015a094c7048deb03a21162027c0271a5e005c70a8e131c2e0054708803b1aca013c70780531c1a0fbc057807080a7005c70a8e130016385c0138d2f0116378470d804f1c1e0054708833f00a60842038c3ef2785014e35891271eba2034483404f8016022c0d4844504fa036a00bc0171c2d009e01d8d6502f2014a00bc0271c1e0054708803b1aca013c03880170972132ca22807d1b2501c601d8d65009e383402480151c22009c707833f0856160c2cb850b1c2603a41f789eb08a6332440683c31eba1fac70c814706c217ac2e48365118e12da027c0151c22009c707833f085601ac01d8d6500160ec41dc83b71c26332470c80e9007a3ed401181e30eca1e843f883870bde378470581872996382445281a3034e36d46c9816f20420ba464c4017802a38440138e0f085601ac044803b1aca002c706801708760efc1de8cc91c3203946f78f55004617bc3b288f3109609ac06d81a3034e36d46c9816f0601005e70680151c22009c707833f0856384c1f7804f0786005a027ce0d002a384470983ef01d2383c70c804f1b6a068c0378611101a202c7ae87ff028e47bc2f7850f26c501be011800b0d623b3c70d404f802a))))) (q (q (q (ReplayFast.packedGroup 6 0x37e49c1895f12ca2584a3d844f0fb23be49c0410592ce044c82d8319126a259c77989570cfe041402781111e0e1aac4b4411186323bcc33f895712be0d5c084868b12d10416088895f0e1222c408289691fc637e49c1896b12ca25843ec865a823704244ab4113814625b2088c31912ae028c4b687091de624d433f811302220d4c87285091e0e25ac88b89690b5e18544b285390435044e3138509190d044618c8ef30cfe0424087cf0712d104263ae911d199504162d7820f109a216482c895906321d2433f89570eba24d2081c9570bd625b40518967122a45d404d8934820325740808f51206a24d44b2905b19a2255c33f8d0f22fd040648b81010c5e25a42dc85ce82030d4c4b2895d122e0dd44af897111961c7207fc0ed122a1bbc29c903909f103ee4b086f912ba259499980ef83ce1c5a076c9610df2257448a891706ea3d4407689652666113c681871712c6223c29a84b518d20bbc424812f12b241dc2c640ed86ea14e446e850500b60b72046c95d06e202349448969013207b42dd89350b9222c448b807b12c60bec4a480ed20c20dfc4b0808912c903b64b1895d01da1bdc38b891705f62524446885f0f82221c4198817110a22bc455895f094611f477b8049023e16d4077934b06760cf42fc90e10cfe0554875827281df0754118408d811a139c1b892890cf24ccc29d846303963cb45fe408da51225a427388b120c225c429d846301f625bc046928a81db18bc31a89692512259a075c91702fe40d444382ef04e620141fb83d10165039649782f912d9036e9ed85e2819f08ac64040c19a5a34c41148c88817f23445a840b9a7ce37ea058c6ef1d1216ec33986ef0162193c96791051972330a05bc75f04521db2058d0f90d7e481c33985bb0cce09647db40af8bde339a056cb2d157e2acc0fc8ad4809f0c6c02740a9862a0b7a052c56b247d026e16580788133315448a40978b7602cc0fe81ff18ee0fa401b40938a6e4072046c5410b45022e23e849e81131be41bd8f511a0613b422683d11dc90216336855910e90016002896a80db3f144ad40058cea22c403686bf12ae02141208ef312d224d41438213000a0022042c957116225b405189670d2e24d43df82cb12d201e6109800880db01e4036896c80f319d405189670d22119c69b86870af621d2036d38712ae19d4458883f12d20a5414c85f7126a1efc1098009059601e4036896680fb243c4b1407992ae25a42e48291044a24d418d82030c5a084c3298df280ef257403c807712d21bf403e873d00ff3f0c49a407d860a255a03cc96d064e255a03bcf070e16192c6fc938312be1c944b2896106ae139c1c7407384a63bcc176895906322c4a038cffd0ce644149ba834d079101be785888700d7205c2348ed480cb0194458809f206901964ac830712ad017e6b08d6b04523272013d325004d0156a4a84da80a71efc6f940518ce23f6a027c94f12ce07cc49f404d8a762dca01dc55f1b6e0a2c3a54027853e39bc84d4015a8ee49fc9b94013957a0bdc5664011900e1f1c6f2400f9e4e3fea006c447087a0f12005cd8b1cd2369472e8e751bd2350473981930b0e004a004c0091b9e003c1f6800b1c1a00341ce8e13002a009c708400f801e332401d8d65007a00340058e0d073a384c0738fb50ede204c00a8e1108460e8470c80111c2a00246e7845308aa161470b819d00dd002e0088e15007635940078cc9007a003400a8e110936098c70983a700161d9c0e1400b807635940088e150936003c66480151c220cf4006803d04c6384c1d38e19062637ac00587e906be0fb41f992c71a5d00460078cc9001a005470883a5073e384c0088e0c801f00341d1804f1c2a013470980151c2200ec6b28e0d00920cf41f7849b06be003c3f3404f875a0032026c3a9001b005c0068e0f0012373c00a8e11007635940278e13009a3ab4664803d01ce017a026c04f1c26005c70780151c2231d42c1804d00a234bc07183f11d65014685d816708262172026c04f1c2600547088e0f08560134664404f801a00246e7804f0b42166c2cf8e170012373c0cc80151c2200ec6b2814f216643fc8578db50a2241c2027c0091b9e0acc006404d8012373c00a8e110076359401e80e713d63ed4706876f1026114c1f6802787e2200c6974017897200246e78d33001b383c0048dcf0016364c00684c1097e385c8098e14801b003400a8e111c1e511400a8e11067e10ac7e487f2802330a43b2800f8fca23ba006c03b1aca364c08080151c22383c21580091b9e002c1f6800d1c26003c70683f31a5e42ec66480771c2e067421d859b08ee004425c84bf27c638541de86868023012482e87f70ff63b043b78b9d27a1003e6c9800d1c26383c0078d2f0eee005470883b111e23852007c00d081a384a006c3ed002a38440048dcf07e20fbc69788031c190026004800d1c26162407480151c2210b401d8d65001e383c0088e0d00920cf41f789eb08a6332440683ad0fd650e470a4011801e383c00680271a5e00247098589001601fc86c400f801a009c69780091c26162407480151c22002c19f80171c1a004470a84bb19e63d740074017802a384419f8009001a384c2c480e9085a0fbc4f584531992203400b8f5d19e5004600680271a5e0024709858901d2002c1dc83b703c6003e4068084801b) (ReplayFast.packedGroup 6 0x3d448d88549027626f2031c44522750016035896700ca00a400283ed00c6139c046936712d9018e014928900de00a448b806305f612444a4406380ca245c037806d12b2258c0aa8709034201cc328806280e724d44b4807300ca255c14382131b721c8c6dd406d80ca01b45b0903480e70194014807f000901be032802902ae0012014c02912ce01ae0948064805301ac4b5864f00d625ac45880650d2e25a40148073162630e4111806e80e7019403581b712d500a6032806b005225aa035c07d00d625b40328073190e2574042896900ee24d44b28631089e026c71383b110e9026e291866d11110216035896d0832019203ec06b12da019420c810312d101de0328709273101ce035865112d901ae38a891500d617542ed864512d20504037c9350136255a035c06b00e6257407f895f00ca02142dd887512d20d4c37b8719110e205c037871109fe37344b180eb189901be4af89611db201ba039c06b00ca189c317808512d101ae080896100d6257c23d897112ca181c4438817093a0d4c7a880fa80cb01cc4b5806501d225b4051896700ee03fc03e80ec80ef01dc074c93500ca01cc4b5896f01d204144b2810712ce04dc2268112820b03a4032807312d625bc087895d089e04dc082410f80ca4184074c93500ca01cc4b5896f020e259c074947b0f46043a074c07312d624d4083896701d211344b7806502271f7c2a087a30225041e296806481d3019407481058a5a259a074c93500ca01cc4b5896f01d225a43d1813d138a51ec1a9865e81d33c1c0324095a6aa1aca03ec0a312ce01cc080896a80d70404076406580fa259c051896d12be01944ae835700e625ac4b789350c6e01ac6fc89690d02046a035c07d12ce028c4b6895f00ca25741ab807312d625bc4b2806b089e04f49c1896880fb40ac03e809509ce019445886510e4a1b7c5658c7720b5025604a807d00e625ac4b78651126a4d840358df90a1625a434089571ce6084ca358e2a812b01f4039896b12de24d49b08631022601aa03fc631126901f681a8065122a07f433d88b120b631dc70391a900f9019603b896f00ca01ac29d8df9233e118c92d850b12d2150403f89670cf219442a683711ffe2ff203fc07312d625bc93c868100fd019604a896700ee24d4337929712ca01cc4b5863712de4e0c4ab896904261e8c2d7846d0a8e01944b14095a6c201de1f6807312d625b4051808d12cd01ce4b7810700e60494051896d0cea22c407484650ca601ac8cf88e124b501ce083896f12ba04c40a18967020a25a403b806b00e6194c2858295126a013c10189491e6e245c3168094828702c4326886900d504c6083896f12da028c092c967016203a4035410792de041c092896d0146259c093c64f1e950496074895d0a5a194c2848f0712ce049423788db0b5a3e44283412581d204c409341078f7a25b40518967016203a44b280a312ce25bc4b08e3d011219fc23389628207255c109893481d3140c4b680a312ce1c1c433807d820625a2035c95f12ca1cdc4b0947b0fb211ec03e81430ca601ac4b380e9024a1272074c6530d5e11ec37f88af11560d541ad835712ba19d444a92d70cfe205c482887d098a447c44e88a1020e208c42484c30b1e10940748455101a1e543ab88810b660ac2035c9610ce601ac96b414392c225b405189670c9e11a4a0f407d828e259c4b5807d028619440abc3ed011a25b20a3c96b0e6e51ec051896d00fa24d432587a312d101f64b5814312be25843ec86ff0e6e51ec4b28147014625b449a87a312d201f4410889b098624141c1867f0b8249d203ec7a312d218dc41981570cfe32f403e800282af5074482414798f2259a0a1c95f12c21f6439b947b12ca2574186844f108a114440b896927023b544b383530277191443a412792c225941f685c91f02226c42788172702257c093896b020a25a4036829512ee24d2098c0a312da3bac4ab86e30e6e140ca3d89690ca61bb417e830712b20b7c1708935222a089c316821306fa38b2093c0a312da259439b844f026e51ec098410592ce028c4b6870b020a43944af410592ce028c4b6870b12ba4b4c4b38965014625b477784e70c8e140c093407792ce028c281896c80e7256c4b3807312de25744b0810512d201dc4af811112d6194c162872c82230d5c2d78629163e1d6442782a680ef259c4b4807312de04444b5868100ed0446458865307ba19dc179410592ce01cc4b7811112b901ce0398104826f1cdc35785c9026e259427c83531bf2207c4b44137826e258c2a38130826f172427e87370d5e14d488b8353103e3e0c4b44131a81a043a094c0a312da01cc0364105820a044e6fc8968820b16bc082896d0dee18ac0898e8e820b1c24285913c80e7172449a807312d218b4082895d025219fc4ab875d10b6213c9069121129207b4050905a82533bcc18c905a80e724d42e487b500e62574082863712d60cbc7864073a7062584783895f0c96321c2738df912ca01cc4a48491122e05cc4b140738d3e01ca089c1ed16e5044649a8967022225ac08986270c7225b43858eef21ca37e428184e712be2594093c9612702049640b866b25ad044649a89670c6e0444036411fa7c221b2089c9670c923bec226873702261c2c77790e51bf24e0c273895f12ca51ec97f90f68223259c08281131e0e)) (q (ReplayFast.packedGroup 6 0x153c5f38be10a6641ba0a0c05d015a3a94042868106a6189c05cd45b163d02b602e8b7902be3a8c0bb40859d4602140bb8ea50ca202147c9808500ba1ca436f86e316f23a8c0a08d09015a0bac05c8ace82772b440a08bd68273096416f40859d4a1ca4370808500ba04ec31386f316f23a8c8bd807d0272214c88b82f91402059c4f8413985f228044fa881913e5021602e8ea50e522de4751917b0ca201f404282f913ed0216370813916ae3ddc1548fa705f227d423d8111102a27c412191b880bb3a94328800505ee0014175805d0e522de47518abb0dbe1b8c05c8adc80bb001439486df0dc62de4751805d165e0bac05c8bc080bb017400287290dbe1b8c5bc8ea3010a2cec91c80b9852a1404875903321cd02165bc8ea313c600140bd81f71d4a189c09d822111364a7c3e9881b02ca447c042805d16f21ca47c0890516120bf40b68203166a05a405c416d8e521b8c873811a82cb00145bc917b02c905a688b8eb6810b3a943298169000a04ec7528b790ca24dfc1a982f7167a2cbc55d82a9010905a602e816902762de4751917b135e278c4e78819137905a63948f5f0dbe2de47518169277e19c429a82951af505a65bc805d02763a8c8bd80d706ee05a488692a3063d05a62bb816d277e12b46bb405d82d206ec00287290dc205a409c8ea50f2e0174097803128ce4bf40b7853902762de4376822313d225d41a9853905861cd42ec817517e62cfc0fa82c082eb05d452282fb165d05d615482c1010a07cc59e41699d4a19440028b7902ea4b14002813b1d4a189c3948b7922f605ec17c8a9108f60bdc50b824314f20d5c0b481ed1832359c6b7417b800a2de49864175800a2de40b9c2f905d6296a0b7d17b17a905a61ab9371094104ee0b4813b16f211d20b4cea50ca6047439486e1096604ec5bc8ea3221a12c439990410dbe24ac177898905f635ec280895082cb0be4548413b82762de40afc07d082904ee4ab88ed0276417c4ab413b92ae2de483487290dc2047488690410f2e12cc24a895725fa05943798ea522f604ec1a98ea3023a291c3138167178e057c19486511791059e340844f05b63b820b2cea31305057e2a4854317a644345f2415d85f225aa083c487090a1d54083415b8b3a4ed20acc6ed1d11055e2408692828f275c4948fef12f5037e06f80e701c631f206fccb701be34820a1cd1d1a420fbc68f414183ee342209dc0651481001e2dd93e1000d04de4298a2282630db4105412b818e0334352800e825321c4654412790a232a2092c6271219046e00282f91235044e17c8920821f0c2c5b0813e820f32bc48a4089931a0222054d3e50151041603486c282070dd41bf41018776105a076c0d701d901c6328807081ff18b415740fb9aa232aa041c0831e6103be2e2827a81db036419540eb89f63ec2074cb0117d9028610b92c080e3140c038854c81370da48d4408da4fe122a044c09704d9021631b81f70ba6464415f40718c9a0dc4944846500e101fe29e93b480fb084c3df800880771a043179314804b00ec012850b1a1900ee01293f91a1a0ef401d82c9004a4fe403e8d0d0abe326c23783b1077e0e9443a806b1af235dc64a8d6f1ae2355c25386ba80fb009412b8d0c804b00ec152802480d70c0c05191be804b00ec8c380250bf637b2012c0f90abe14cc3a5874d0dc209fc2948443230e157c3ed802525d251ba01dccf9140e14cc8c391130dae00ec1498752802f005c28480e4802f005c03580779f420012035c66b00d64c1c421835880d701ac5ee80a30c6501ae27d806b00e70194491406b814601ac27d8aef0ce6193c44f941906ea01c42268d03000a0be4421892480db0bdc002406b8a0a005c4e8812700d5019617c8004802f005c282806500d7028c4e6406589ce1414284801709f626e466f888d0ec22f747ac89cf00ca275434086b480cb01dca4f40178a0a13ec284806b00ca0014036806f06ea19b42dd85e102820eac0398077059e005c178898e802f001400b891d04260bc449c4077800a1abc832831905962c8c4fd81aa80e70014175898905e20bdc4c98b6112a101b6039850900ca001403584fb09ce026403b8887111a1d8403e863500d901f604c8aee80db0bac427922305ee01b44c440778e3a337c420407383da0264037c0a315dd01b64a880a11952267a032c06b00ca139c4f18f0b110e213c03689dd0b5e251c002406d89ce019403589e31e1618bc27d89c300da079c4d2406d825602244e5406b89ce01ac37c806d0e2e22343b085c100ca1abc282800500de0bdc4aa82eb131643ac33f86b30b7a21ba037cf5900da01ac2e084e70d3e1c3c0518297041a001437c8717110a1f5c0b282fd267e25ea036c63b0c6a2f7449f406b80ca13ec27389c30e1e01ac4cc806d0c6a2f744dd406d8e3a2234447876110923412035d289014626ea032c06d06ea139c37a806b0e2e221461b806510ea191403785bb1cfe4d6433f899f04ba02244e4406f8e6e141427d8999137a04ac4db928a80db028c27386f500d61c5c4428c37110e20cc39b806509f626744dd8e7f26b219fc4eb800302560f44952406b8e6e019437a84fb09ce18bc31a8bdd133a275c337812b0b82271c38d849f08fe26ea032c6f509f6139c227806500d618d462489ba80d71bd4077406589ce113c98884fb06ea) (q (ReplayFast.packedGroup 6 0x3642d285ab1fea01746fc86ed002a1c7c4ba832f0276015c0399113003212e44fd81c91fb1005605c80f501be00cc06c85ab08e2006425c8ff51bf2003420a87251e061b8400a84b10f7e0a6c47b812d007b030401e8c7f045a348a01ec22f019d005664385a50a8216ac2268019097200540068df5007902e607a803301b216ac2388019097200546fc84150dda01d47ad90250782141c05c4119809e0102080d0250bc903d69da903481c31efc10e40df806603642d58471004220dc06f865106d20f2a06fc0d90b5637e401985a50a82113400c84b91fea005410580df12ea0d9c643929b0079037e01080d90b5611c402e8837006637e4105802f1fea0f2c38f805703c201ce2d285410b56113400c84b9002a123c01e405781b216ac23885a51fea01742b48c3f004d00f600c86ed00e600f46ad403381b216ac00c84b91fd23fd402e8df90b061054376832d00ae012c1d383a9073a00cc010834b190e464c09780df041623dc19787351d36104410e85630002325c47180e1030e06e43d587690d9e324c1158c9081bf03642d5839d00ae4ed478885e481b30cd402e40b9808201ce889804e80c34efc10140579bf2006425c80450736117c2d1404b844a0364a2640419ab623fc23a91bf042600fa006c00502b2003200acd33290e1692006d035001a3ff4248945f003212e402e86ed002a1c7c328864b0926082c8c182072252015c17a8061078e116c0208c6f1cde15e40d1825905c62d2a020c01909720054325800d09221bb4a2f805d0e3e124c328920b2252081c02b8061029a0a540208ffd009501861d38f3a8097006425c8577078e11344db80479a9200f68df92d9190a503423a4015801a3ff400c84b900ba1c9409886df0e162434781918324160dcc01b81db065e3a1c5a5400da77e124433e804128be105400c84b900ba0054796861f04d20a5419780f5038e179401e800d00960ebc3258047237e23fc03081e908e9011e00c84b90aee10540238d4903ee1892025c4b90e4a1b7c385866107fa3d3a006c65d02021c94385800c807b321c779865d0201005600c84b90922517c020867d277e012c2bb8c870c960a549b386ed00ba3adc5818e9500d2105419793891de64de40d191a102360054155803d028e20740fb8a7f125a2054495403d823200f2034cf09043d012e02580538ca24442025c05d00960cbc91f404b882a006425c805d00a6011c02581f70e4a189402f855b0c9633f41114053a37e23fc0fb80530e4a01840f4864b08e9018625c847f135229fa029c8ff0e3e1c2c23a82130c5a014a025c70b0e12105400c84b9008e07dc3df862500bd011e00c84b9136e3582022c445212e192c4454041a8be04ca00cc4151c02006201fc62d0465006600c8072807b103c1e3401d829a007449e4019807a018483080451ede0174386886900c2120401e804502ae0e849898019066a00fa00cd0b30032137a01fc06120c221a4386803d008a055c1d0911703c20e541f5856504460e9c1d79361110612543138503007e011c0208dc91b8a0fd40a140418082012c002892b125a246405c8928808f01749b0806120c21c3401e804502ae21a41d783a1074e1594111911703c20e541f5803f1106120424a86270a06011c020804b026e28ec53b8a79017229ea020cd2718fe34a4695804104c5012e26a8171195a36c402582631b5d011e3828dbf01be37246d38dc51b8e345c2118047065e0cf48ef8dc306be182c0a980690fcd00fe24a8715007e03fe00281f7133900fe0eb8229007e03fc0a08ca7220105066e88d1907e6374a07fce1d1a76388a022d06109024d84434870d00ba1bb4196910307420eec1bb90c901fe4eac9058335065e24f440e8c970002045c02291b904a604740c38f48823b35541148c8e80d301a4a4741179922354c6a68feb231d03769db8b62814b0bac0024061969604cc06e936110d2140c38686ed06324c5c5b0932d014a3bcc10180fb05c6018476840dd826600f428180dd0282235206ec05d065e037207fd0b3022d03769b0820310d2140c38686ed265a03fc03082e1216627ec06e41178f4a137206ec05d04060cb419a88e5264a09e43bd94cf01ba03f40278d5f1a8a32446ae8d53030a3fac30740618dd21b9c15b82b527560ebc1d083911d32239403040ff90d2140c17182df2166045c3738ff1244e449433440e7844e48a4346403d90d2189c9b08503023a00f4881816c810b0c74423403d90d2189c9b0850306a600f423a88ff237e16bc2e68109109a19fc2b187d710b242dc07f831904e500f6386886907420ecc1dd850326c2021408e849509024e1494a84e10e66237c859803d057a001201ec05d007a33146d9833510c6372a01ec6ed0e2a00f465f8cc104ca511201ec03d09e620b43b593cd220203740738e951b91021608e8627241605b42408085220505b623a88ff190a46fc05c800482d30b946f182e282cf0be42f341658b821814271866082bf0bdc4a8400d801a0a120a0c32f00b904ee99688d88173084c2d781f722f2215c3e18230815b082c84e8f02810b0e849d5407d8cfe2c1202ec00525fa021402e8b79128601f44bf408580ba3a94313808506a602b434080b91d4a194409d805d16f201f449f413b815a017434080851d4a189c8bd8651027605043cc85410a92) (ReplayFast.packedGroup 6 0x402017c027190e005400280190972007430f8001082a00bc01e80411cd6368425e84bf1cda39840228f1d25f501061da80f7020100f601e89cf12fa26bc4f184e90f9621f4183867f02360bdc6688950807b18c44e8897f1362279c23d84e90a9221f42c685ed10921b52017c415005e00e601c862d0c62276201cc9d70c6e277a017c027190e001400a8001001a105400c8033005e275c4d7899f03ee0d5c2748e051cb6082c84e402f805e27644d6851b13b9009e00a8005003212e400e861f0002003420a86270776194c1e083af0ca200cc00f802709d226b401789ae804f189c6cf8e591cbe47fc2608878803f007c01789d9089e267200fcfd113bd007600e8651000a00640008015082a003400f801d0c4e00cc01c8027005f00bc95d8997024e26c2013c039003210540068001002a007c00e86270066009c25c87cd13b226744d68213089e13a422e8e23050e277201cc9d7003210540068001002a007c00e86270066277c01381f7135e267c7e884e906ae0be467285d107f100ce00289ab139e2734017c70308f612e40fb87cd05523da2013c05d001a000400f832f22de4de4000801f001a3d5c2d8805d000a0cbc07e829f05d6506c08d401d803e0054000800d082a006425c8c87006600740568027005e0a3401c844d22e645bc2d8843901c20f2c1a9900b026a010401e8d010ac602da020c9cd13a2275409e89ce8073017400c84b9001a000400f802705260cbc09d87250dbe0f343db90df01ae19c4408401d803a08947ab83cc8067006425c800d0002007c0198027a64a009a019c7250dbe321c00f80150002003420a8019097219eca518c390bc245d40178033073a3d5c8b985b1007200f44bc89d113aa273c109868100e500f627489af136a152436240398072010401e87831ce1010630c8ca4807b08b45f487268073398c70f822d19b900ce33d87250dbe17841b4801909720f3486f854a805f007c000800d003212e40a780d7004f45bc3db401f803e193439286df1c4a19cc06d91110dc6006425c836905323d342308005052a3ea40549064803f00540068415003212e402e832d004e402c329814d026a02b400f8035005e0d1411183cd066a0a4414a804f11ee3f2c0198d5b007a010c020401f80ba003400a8027003212e432980ad1dd61b7c8058135029a10541968381003e006c01c805904460a5401e83350522013c47b80330082437c5864041879a356c77f81790302509c30d402780ba006425c80271dd6194c23986e30dbe3c0c1e58349065e0a543609153000a0b7c83240339c7633141168df0804f194c1e7402183ba076c9578ed2802b105400c80150e9e3804296800505f224a4492892b1a96246200ec04b0e1618343924015802a14d40008eb70e4a017400c84b9160615dc1978ef320f646845a54015803212e402e80010dda005437084830e4a15dc581832f1de6444c83d401580ba002c00c84b9000200549df852f0dda0cbc39a91150cae27ec7798c44802b3b7c258812f0056006425c80011d6e15dc5818eeb277e009a005d0b91dbe4a8c2584001801a105400c84b900ba37e400a87330a7204cc00080751e5a187c00e80530016321c1d783c10776008401991bf009e03fc1348c67065e1974779403383ee0012010c1330081002e00a8733003a014c00c84b90002187c79680750a7204cc2998df9001a105400585932736071c41b8021212e51840208133000a03fc0fb91bf18cd002e02e800100160f0419a85a880170054399801d00a6006425c80010c3e3cb403a8539026614cc6fc800d082a00cc06a80c3037a08940e388370b520084226846f075216c418880470082015c8df84750ac618b400540578fba08ac6b484bb0ebd00ce39286df002a1ccc0008533001a00cc237845f08e220dc00d8021108e0c4414740338e4a1b7c00a873300ba0004299800d0b520cc40df8ea90276071c9d480211862204200ecffd0003005429c8df9001a006425c80010e124d9c00e80610416460c84e923f28223dcc04283c6803b000400c84b90e1237e4376801d1ee6018c0178699262e15a473d9034803b01740009367190e003420a801909721c247f380150a7204cc6fc82870c4e14cc3768335065e04ec91f8ef326f2164c2b4867f078e39ec1a99063023203ec2f9814712320424495400180ba005429c81330a661ccc6fc800d082a006425c86ed00ae0364000859327363e6438f86530ca201a400e8a0b078e402c01981a3292100ce40e8147123e24c4496892b0222248200ec4b901de425a000c0d900ae005429c87331bf2160c02e85a908de117c238832f0266003420a801909720cb43df8e9b003a0e9c1cd88f701c200842b180a7192e017c000873904ee061c21a88cd0105007674d87bf0266003420a801909720074070803322220f2c2b180b72016053200ec7bf089a04cc20a86270ca20ecc00e91bf11fe11d496c8563190a02545d7401d801a105400c84b9065a325c02f8195016e2ec40a7801d103a27ec000811704a613547a4811c816f356c05b84c10976351a02bc05d066a015a039c6311c61015e00c84b9001a005402b80618a7237e42c98f990ca2082c84e8045078d015e29984b9210a1ccc6fc85a908de117c0698e9b1b0900ce09986c508ea32744678d6a802b03d403080f50066)))) (q (q (ReplayFast.packedGroup 6 0x28c47d402786324cb483387150596009c26c403fa06a43d40448b4a806719cc3778735008e19cc326883d00660a6401f90e9230a2d540228a07062a307201fc64d00660a6406680d70db900ce3268673007e011c797864d00664e847db864d06e20582023c5bb00961bbc0498047052a193c33d85e3270e0c940b088c8809719ec0229036808f1bbc64685bb0c9e51f44c68041080602ca014c2eb00510116058852d00e214fa01cc0391585010e17c8a60808316ec63b8aca807f178436f939c80733f045a14033a08e16ec1004011863a444c3388293002239bc7bd8b050cca1b7c72440258e121c44012402b87c21952013c709004b0b2c009c13b0dae1b8419b80f90026009c0128291006614dc2b8802b0e9a14c434d87da804b009c00980250e1e1efc004833701f21c2436b86e300724ed439a829f264a19e413c82df072602ec78885df0bb60e6c7d54039804a03e40d687090e1e1bcc37185370a6a00e401f804101762d2406981390e36221c44688170ec22ccc02180a51729010e5af80d1178e447c5e2404181d22f6c5e58bf7017e2f44227911f09d23eea01fc0f90dc600fa01cc0f90dc600e401fc29f04f20b7c50340398a6e1c2438786e30072084c4f080bb027205cc38790a701b900e6371803902722c3a01cc7090a6e1b7c08a80bb06f20da4566824713d9009e00980250e1e1efc004833701f21c2436b802700721cd4421853700820a54583803e808302ac10180bb13c215fc1098af71a4900fe384870f0caa052a01cc02700261c3c3df833702761c2436b8733083a00cc5838d331b3900ce148825f0e9a00ae2b78e02804f1c2401540138e1e1efc19b813b0e12004c0de8d330d3a009c58386551b3a00ae01580a31f2900ae36d8b50804f004c387813b066e06f434e87bf01f21c24371802b13c200cc5248027053e0bbc13c82df178500ce03c88d68057004c816813b066e06f434e80f9017600ac9da859515fd00ae07c86df053e3c4413a402782b64ed429c8981026623fc6ba40138e1e1efc00487090de6004c2a0874d0cfe009c0158295006600e4569878117d500e601c8afd0fa2317a01cc079128618bc3c0403380561c3c3df8013066e0a5438787090012009c05181ad1a6600cc01c8bff1ea2096401ec3711ed900e62a087090de61b7c38c888f109200e4016825904c2177401e8017029100f66998253035a00f40a28d9b0b2238fc69c8e371c6a0644213904f01c604143b8403d8cf61b7c03f8519003900e633d85e106ea052a019cb070caa36745f087b917ad00ae00985410e9a09fc19b80f90d220a7a013c9e10df603a42a1802a80271c3c3df83370e12009c01e80130e1e1c243df8009007a0cdc0d68027006600e410986d2807b0cdc0d6870f0f7e009c0198bb5066e06b438787bf004e00cc01c803d0012084c05a403d800a0cdc38787bf004e06b40198bb5104900e6002870f0e12278498587b9167100ce3df8033166e0bdc5cb4033801200cc55a82f7158900ce1098b2905ee2d1a015cbdb00f22bc2013c70f052a00ac05180330072009c61d4039852a06b438786f300722bb461a8c430c763c9476d403980121b7c371802d027200e45a38213158900e61758bbd00f22b62019c02b035a1c3c0198bb517be2bcc03c8c4a806700ac0518295035a1c3c3dc8033004e315a019c1ad00561ee400286df0dc600b409c9238805b0f8448a402b8e120392013c7090e1e2c1c32a80271ca608f475740278e121c3c58386551ca61d04057402181120b52003c24b000d007e2858000803720d473c815107a21b6200ad0b302d1004600d801e801700441bb80150016028c0109397025e043408590fb07b5008601380150016028c008837706ce14d4016802b006e00841ed402d802a002c051906121620f6a015c03100220dd41bb8206804f00441bb8375005a00ac013400b80220dd427d80330a6a44343a787e30016043487d88fa806700fc01c81bb00220ddc1b384fb20c21204019824b20923a1c37386df062e0b94859936e806700441ba801506ee0d9c830803d00662dca01fc03900220dd45b088fa807b2a941778c0e807300540088375006b29cc00cc0a314d9005627d8015234d00467c284fb222e004412c8ffd00b641840f0838d0f6200ca008c019234e03ac907873320c23e147b78269044e13e400c84fb222e078400884e328c20fac1c6803509b900467b78b730072004407e8fa4803341840758f8509f213ec25c8019052a0a4c05e86551f4a30141e54039858e278426b8ae300f22f2a01ac0c710c900be01a802e803f00b44c6801e805f19c42e3802e806719c410381df005f092400e4027825e4e5c00fc733040e3e7200ec663185e199a008cb73038a0b3c0d880091bb2370465a8ddb1a3608a41f98ae2801f04ac3888c6f001e1a9c2ba400d98e61cd2000ce01003a01d400a8415000a009c00082991f4a071c812803d052a013c50a815f0c5a00fc7028dff1ac6084c80d4001804e321c00e80150002003420a8019097200bc439886f002200e401e80c51e3a089400f85490066277c4d88213224500ce3188fd0803f274431889ce8023009c643800d000200bc4378873089a001400e8015082a006425c8011007a007c0194011818a03cc78e87f5044a00444e889cf04261a04718403d838e) (ReplayFast.packedGroup 6 0xfb405185410c2e00f42a28f9718ca2a9c02481550f7500be00e80a30006011433f8415005218ec006803f00a63e1c4428c37005e240492888b90a8200f41f18bcc808b1704078402f882a00a431d8f87110a30dc37a800307321c4c00680210b821cf4742867f19fa3cfa014c01d0146000c1cc87130052003401f85bd052a014c2e08c6d18b201646118e8509de0a0403e8e80800700a4006803f003a028c2de8053052a1c540168045110a30dc017800318da01647824003803a028c029800d0b7a00fc38a802d008a00bc4428c37009a221c41984150c7600e401e851307a2000c33f9251182231047cd8aa680733624064402f803a028c029800d007e36240648624801b00740298029052a19c4017800d0072013c0518ec50ce2003402f854916bd013e051801d1f1a1054027805100aa015c38c888f1092016403083071792421c5eb406181462fec8438c0680b330341838bee80af105431d8ad7060e015a02ac0a321c6225c31d8c3c80a300740518afb1816225a027c0a318da305c6208c5d089e345201cc029005e02ec00e805301461704389848907320144027805d0c424a9c313867f0072150492889dc807317043898489009e0e643a284e4805f00a405d801d014619c42e0803d005e017401c871307324d0c95386270cfe1a8402c8e8524a215042a38c0b09fe015412c866680b3007405180531d8900e600e805301463b14051801d1f1a00f401482950ce21704030805f0a9e00e402b871924a2221c33f883300b100e600e85eb060e0bbc01c889680c3028c00e8bbf05de290a02ec5c105023cfc3518b0480a719c42e0800f00261c3c34f80cb1b7a16f42688b6b052e0e8488b81648053007402e4023809e1404059834f0166092c02940218b82008c06280d5048a0b6200ec66d118a1704944864501360184014866d01b6263472380211f52003400e40618cda505c46280610c8a4a244c685c100ca2b2c63b823700ca19b446280630cfe0964a1a406380c619b4462941700c246a41a9898d0c8a17040328acb251231dc00984970e36221c40b806712d60bac6048c0280cf19b4a0b8013118a018424b871b111a1d8420a863b0d69019633694170026018c38a88c500c2125c2e0864501b610547d494350cfe0194286871505961054727863b122101963e88c1a80c719b42e093470c822c2c06d80a11f5101865c981d903c900a6014811a80bf028c575405d81462fe202dc671023e09a202cd42b1ced015e56f863515b500360068f2280a700349734051801a3ae2027c00d0dd501364c38be715ea3172025c537007901060208a4c808b3c0473e403f801a3a2a01ec065124900ce33d8289000100c6019800116c219ec1448006802f171c018824f056a005c04092ae8073028c55089f90c762a8c4358867151e2a6201bc00d0cfa1cd429d8ac0806b26ac9248004805b2adc612400d8de204cc39886ed0e5e00b4165800c805b1bc437786ed00d500ae06b80c70db9009e0898004804b003c5264013801e1c5401a800f149a003c50485bb005a19b44c686ef0026003c09f809719fd008e04780912111005e15a8a8c8027003c50480130146003c5364013801e0c8c2f88013001e0c8c2f88715058e002404e803880270bc438a82c724c20be47c4807913dd0046504800f804a01149da8017009a07fc29c902d0cf6009c38a898d16c200440de81bf004605ac00782cb02662f3c00993f3006e39ba008c7150596011401293b5002e013414a86ef066e0a4c0084023808a263400b80250b7640b433d8027009600fa00bc045004a1bbc029802b002e099c46c83c3075e16ec027808d091a1d5200bc01703da013a00bc045002e2ffc01e8004802f005c02280250cf6009c38a8005007a008c7a885d7024a012c28a403d807a00ac03a8053004e0cb438e8887111a1f3c3e082eb130e014494f82f900b2015c52a405980a624da02bc7b9106a41b46814051846a2b3a01ec01700a6011401284e70b76263402781fd00a208dc377810700790146022898d004a0a4c007404f81320112015c045004a0a54377802b0526013c008c0d30021013e02280250056005c029831d0cf63e7473d80ed00c624540278715078e01fc286802b002e014c012831d008a19ec7ce8e7b01da018c48a804f052a0f1c273807f17fe0ccc1978573050619fc099871d111a1d8402886b5190901466b98b5e809f01141b8891480971a941f2874700a100f637582b927820dd4259402b80560094149828d002e1d240258045052a526c2dc86ac8057005c01387151d9a490200bc053008a009414a86ef0dc21b7c388870f00560a4c069803d28fa005c2738b050f62403c02c804f078e1874173404f89ce1c5476584b309d60c8200bc02500a6013c02282950e1e1b7c0158f670526034c46c801700ad016686f87b080af011401282950dbe1c3c01587110e2a0b2c7fe8bcf1c6a366c0098cd31bbe34e403381850e8639bc45b8fed1ca210843b48086802f1c5438880170a19013e8a7804e807b011401282950dbe1c3c015829301a6009c01e402b8e2a245401594a280a72d84012ca07004a3e8c3114025940e0c64012404f8e220cd4009404ba63e1d2a01bc02f07ca00da022c04516c2028c493404782ba2a8a01fce7b052615a46374027807e028c01388fa808b)) (q (ReplayFast.packedGroup 4 0x1bc4c6800b0206004c0038b4a801700440378005001a19c4001801917ba002c0118887106600740448007007a003c17882f9249a006c533401d803a2cca011cbd90e310076012800505d6261c6588005000638a41758885186e0be40018f4726b2294a00cc01100de001400686710006004c00380191c520bac4c382f9149e079c52e4019801a19c4001806f0026001c23c401180de16ec4c68005001a19c4001890d0d8e16f41b88627021e004c03d803d002238a417589870086022c2a38c012516300a008d02d00dd00360518927001a24440088a09131a193c14c802b1f6e058418a8a0680231c1c488800d802200346ac800305ee0be401d8a16801b10546ac80030c762c8434093148007000c051801d124d000e00e80a30e2a36240298003285e19fc00680230b7a027c00c81ef005a18943b18bb28033007400c40238006170410b824b0052028c00e8a6d1b12170410590490496140414981631cf50036001942f0cfe170410b8053003a028c3898399001a008c3108627008e4c545d940298176016a006c0031b12027c01e85c1003a028ca17867f00a6005c02e93430c4e2ecc9288547006d000e029801d0146105400685bd007e000c014802f18222fc462e8c2722fe221c4198045007200f48a68155154d0116419881709de) (q (ReplayFast.packedGroup 3 0xd448f91bf06ae18dc5a78128801300340074001a06a000c0078009000a1054003800b0246048435780010e461c8419682530cfa1b2c01a88a711fe012c23e8013237e18dc0f4906508ea005c1258b610042017410c829311d6005493783df062a0cd420385470302468447c8f491a7d004e0018011800a0bac018811a801f40d40018009000a0bac08d841505f2000439184e7000e04cc48c82a923662bbc01980e70bce24ac3188d6c8013105400780050f7e059c004400f8f6a000a006c00700da252a003c0070005002e00f8002800f1424000400381ca01bc0068011131a000c14a864f0081000e00686710006) (ReplayFast.packedGroup 1 0xc7a0aec03b8001000e009a000c003001200440008005001e1054003800b0242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33189 : (runProg 6 (evenMask 217) (s33189,get4 s33189 0) p33189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s33189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4920 u78 78) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1954,Z5546,Z1954,Z1954⟩,⟨Z2643,Z7559,Z2643,Z2643⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3840,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5013 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z6718,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2830⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,(R Z5176 u84 84),Z1555,Z1555⟩,⟨Z2274,Z6894,Z2274,Z2274⟩,(R u57 Z3031 57)⟩,⟨⟨Z705,(R (R (R Z4811 u12 12) u76 76) u91 91),Z705,Z705⟩,⟨Z1763,(R Z5370 u90 90),Z1763,Z1763⟩,⟨Z2453,Z7156,Z2453,Z2453⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z4939 u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z2663,Z7615,Z2663,Z2663⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨(R u88 Z1232 88),(R Z5042 u78 78),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6750,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u117 Z2863 117)⟩,⟨⟨Z459,(R (R (R Z4741 u12 12) u76 76) u78 78),Z459,Z459⟩,⟨Z1595,(R Z5203 u90 90),Z1595,Z1595⟩,⟨Z2332,Z6941,Z2332,Z2332⟩,Z3107⟩,⟨⟨(R u71 Z745 71),(R (R Z4856 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1847 100),(R Z5394 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2498,Z7285,Z2498,Z2498⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1047 u53 53),(R (R Z4959 u78 78) u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2018 71),Z5806,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2693,(R Z7746 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4022 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5074 u84 84) u90 90),Z1358,Z1358⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,(R u88 Z2914 88)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1674 1),(R (R Z5313 u90 90) u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,Z3254⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4874 u12 12) u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u100 Z1863 100),(R Z5426 u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7401 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3512⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R u88 Z1114 88),(R Z4978 u78 78),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u100 Z2062 100),Z5845,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7825,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4150 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5145 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2239,Z6867,Z2239,Z2239⟩,(R u121 Z2956 121)⟩,⟨⟨Z638,(R (R (R Z4790 u12 12) u76 76) u90 90),Z638,Z638⟩,⟨(R Z1735 u36 36),(R Z5334 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2431,Z7092,Z2431,Z2431⟩,Z3335⟩,⟨⟨(R u65 Z849 65),(R (R Z4896 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R Z5482 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2607,Z7459,Z2607,Z2607⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),(R Z4924 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,Z5556,Z1960,Z1960⟩,⟨Z2647,(R Z7568 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5020 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6729,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u65 Z415 65),Z4667,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1569,(R Z5184 u84 84),Z1569,Z1569⟩,⟨(R u100 Z2282 100),Z6898,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z4821 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u36 36),(R Z5377 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2463,Z7170,Z2463,Z2463⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z4944 u78 78) u90 90),Z973,Z973⟩,⟨(R u7 Z1987 7),Z5781,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2667,Z7627,Z2667,Z2667⟩⟩,⟨⟨Z296,(R (R (R Z3978 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5048 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2175,Z6762,Z2175,Z2175⟩,Z2868⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4745 u12 12) u76 76) u78 78),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1604 u91 91),(R Z5213 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2342 u125 125),Z6953,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z751 71),(R (R Z4860 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1851 100),(R Z5400 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2505 u128 128),Z7294,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R (R Z4964 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u100 Z2698 100),(R Z7753 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4038 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5083 u84 84) u90 90),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2220,(R Z6808 u28 28),Z2220,Z2220⟩,(R Z2925 u128 128)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1698 65),(R (R Z5320 u90 90) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,Z7050,Z2407,Z2407⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z809 u76 76),(R (R Z4878 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1867 100),(R Z5458 u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2560,Z7406,Z2560,Z2560⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4983 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z5855,Z2070,Z2070⟩,⟨(R (R u117 Z2771 117) u125 125),Z7842,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4180 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5154 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2243,Z6878,Z2243,Z2243⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1741 100),(R Z5339 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2437,Z7103,Z2437,Z2437⟩,Z3353⟩,⟨⟨(R u65 Z856 65),(R (R Z4904 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),(R Z5489 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2612,Z7488,Z2612,Z2612⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z4929 u78 78),Z924,Z924⟩,⟨Z1966,Z5576,Z1966,Z1966⟩,⟨Z2652,(R Z7591 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1217 88),(R Z5024 u78 78),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u65 Z424 65),Z4724,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1578,(R Z5194 u90 90),Z1578,Z1578⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z722 7),(R (R Z4831 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1793 100),(R Z5382 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7205 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R Z4949 u78 78) u90 90),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1995 7),Z5794,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2673,Z7632,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1250 57),(R (R Z5057 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2185,Z6779,Z2185,Z2185⟩,Z2884⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4750 u12 12) u76 76) u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1638,(R Z5220 u91 91),Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z6969,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3205 126)⟩,⟨⟨Z774,(R (R Z4865 u12 12) u76 76),Z774,Z774⟩,⟨(R u100 Z1855 100),(R Z5406 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2515 57),Z7315,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z4969 u78 78),Z1070,Z1070⟩,⟨Z2045,Z5830,Z2045,Z2045⟩,⟨(R u100 Z2706 100),(R Z7765 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4056 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1447,(R (R Z5093 u84 84) u91 91),Z1447,Z1447⟩,⟨Z2226,(R Z6843 u28 28),Z2226,Z2226⟩,(R u57 Z2945 57)⟩,⟨⟨Z599,(R (R Z4779 u12 12) u76 76),Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5325 u90 90) u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2420,(R Z7058 u28 28),Z2420,Z2420⟩,Z3317⟩,⟨⟨(R u1 Z817 1),(R (R Z4886 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5471 u91 91),Z1871,Z1871⟩,⟨(R Z2584 u58 58),Z7415,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4988 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2074 100),Z6030,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7849,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4230,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5163 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6885,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z654,(R (R (R Z4800 u12 12) u76 76) u91 91),Z654,Z654⟩,⟨(R u100 Z1750 100),(R Z5345 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2443,(R Z7130 u28 28),Z2443,Z2443⟩,Z3372⟩,⟨⟨Z873,(R (R Z4910 u78 78) u84 84),Z873,Z873⟩,⟨Z1928,(R Z5498 u91 91),Z1928,Z1928⟩,⟨Z2620,Z7497,Z2620,Z2620⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z4934 u78 78),Z940,Z940⟩,⟨Z1973,Z5755,Z1973,Z1973⟩,⟨Z2659,(R Z7595 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨(R u88 Z1228 88),(R Z5036 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,Z2858⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4736 u12 12) u76 76) u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1583,(R Z5199 u90 90),Z1583,Z1583⟩,⟨(R (R Z2320 u46 46) u61 61),Z6933,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z736 71),(R (R Z4850 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1799 100),(R Z5388 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2487,Z7224,Z2487,Z2487⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z1025,(R (R Z4953 u78 78) u91 91),Z1025,Z1025⟩,⟨(R u71 Z2010 71),Z5800,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2681,(R Z7739 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4010 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5067 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2189,Z6791,Z2189,Z2189⟩,(R (R (R Z2904 u24 24) u54 54) u64 64)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R Z6997 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3231⟩,⟨⟨(R Z783 u12 12),(R (R Z4869 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1859 100),(R Z5416 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2535 121),Z7328,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1103 88),(R Z4973 u78 78),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2056 u36 36),Z5840,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u117 Z2757 117),Z7808,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4068 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,(R Z5106 u84 84),Z1485,Z1485⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,(R u121 Z2951 121)⟩,⟨⟨Z620,(R (R (R Z4785 u12 12) u76 76) u90 90),Z620,Z620⟩,⟨Z1731,(R Z5330 u90 90),Z1731,Z1731⟩,⟨Z2426,Z7086,Z2426,Z2426⟩,Z3322⟩,⟨⟨(R u65 Z840 65),(R (R Z4891 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u53 53),(R Z5476 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2598,(R Z7445 u28 28),Z2598,Z2598⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3831,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5007 u78 78),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,(R u126 Z2815 126)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4304 u90 90),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5170 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2269,Z6889,Z2269,Z2269⟩,(R u57 Z3021 57)⟩,⟨⟨Z663,(R (R (R Z4806 u12 12) u76 76) u91 91),Z663,Z663⟩,⟨(R u100 Z1754 100),(R Z5350 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2449,(R Z7135 u28 28),Z2449,Z2449⟩,Z3380⟩,⟨⟨Z882,(R (R Z4915 u78 78) u84 84),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z5515,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2634,(R Z7526 u28 28),Z2634,Z2634⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4921 u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1955,Z5548,Z1955,Z1955⟩,⟨Z2644,Z7561,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5014 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2832⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R Z5178 u84 84),Z1557,Z1557⟩,⟨(R u100 Z2276 100),Z6895,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5372 u90 90),Z1765,Z1765⟩,⟨Z2454,Z7158,Z2454,Z2454⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4941 u78 78) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z5776,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2664,Z7623,Z2664,Z2664⟩⟩,⟨⟨Z292,(R Z3898 u78 78),Z292,Z292⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5044 u78 78),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6757,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u117 Z2864 117)⟩,⟨⟨Z460,(R (R (R Z4742 u12 12) u76 76) u78 78),Z460,Z460⟩,⟨(R Z1600 u91 91),(R Z5205 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2334,Z6946,Z2334,Z2334⟩,Z3117⟩,⟨⟨(R u71 Z746 71),(R (R Z4857 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1848 100),(R Z5396 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2501 u128 128),Z7288,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),(R (R Z4960 u78 78) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2019 71),Z5808,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2694,(R Z7749 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4026 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5075 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z6801,Z2210,Z2210⟩,(R u88 Z2917 88)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1675 1),(R (R Z5314 u90 90) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2402,Z7037,Z2402,Z2402⟩,Z3255⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4875 u12 12) u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u100 Z1864 100),(R Z5429 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2548 121),Z7402,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3515⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u88 Z1115 88),(R Z4980 u78 78),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u100 Z2067 100),Z5846,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7828,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4152 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5146 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2240,Z6869,Z2240,Z2240⟩,(R u121 Z2957 121)⟩,⟨⟨Z641,(R (R (R Z4791 u12 12) u76 76) u90 90),Z641,Z641⟩,⟨(R Z1736 u36 36),(R Z5335 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2432,Z7093,Z2432,Z2432⟩,Z3341⟩,⟨⟨(R u65 Z851 65),(R (R Z4897 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),(R Z5486 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2608,Z7481,Z2608,Z2608⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4926 u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1962,Z5566,Z1962,Z1962⟩,⟨Z2648,(R Z7588 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5021 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6731,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2850⟩,⟨⟨(R u65 Z418 65),Z4684,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,(R Z5185 u84 84),Z1571,Z1571⟩,⟨(R u100 Z2285 100),Z6899,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z716 7),(R (R Z4825 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u36 36),(R Z5379 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2472,Z7172,Z2472,Z2472⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R (R Z4945 u78 78) u90 90),Z974,Z974⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2668,Z7628,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z3985 u12 12) u76 76) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5049 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z6764,Z2177,Z2177⟩,Z2869⟩,⟨⟨Z465,(R (R (R Z4746 u12 12) u76 76) u78 78),Z465,Z465⟩,⟨(R Z1605 u91 91),(R Z5215 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2344 u125 125),Z6954,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3121⟩,⟨⟨Z754,(R (R Z4861 u12 12) u76 76),Z754,Z754⟩,⟨(R u100 Z1852 100),(R Z5401 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2506 u128 128),(R Z7297 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1058 117),(R (R Z4965 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2024,Z5818,Z2024,Z2024⟩,⟨(R u100 Z2700 100),(R Z7754 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4044 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5085 u84 84) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2222,Z6813,Z2222,Z2222⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z541 u76 76),(R (R Z4774 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5321 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,Z7051,Z2409,Z2409⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4882 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u100 Z1868 100),(R Z5462 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2576,Z7407,Z2576,Z2576⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R Z4984 u78 78),Z1129,Z1129⟩,⟨Z2071,Z5860,Z2071,Z2071⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7844,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5155 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2245,Z6879,Z2245,Z2245⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1743,(R Z5341 u90 90),Z1743,Z1743⟩,⟨Z2439,Z7104,Z2439,Z2439⟩,Z3355⟩,⟨⟨Z859,(R (R (R Z4905 u78 78) u84 84) u90 90),Z859,Z859⟩,⟨Z1919,(R Z5491 u91 91),Z1919,Z1919⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z4930 u78 78),Z926,Z926⟩,⟨Z1968,Z5578,Z1968,Z1968⟩,⟨Z2656,(R Z7592 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u88 Z1222 88),(R Z5029 u78 78),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2131,Z6735,Z2131,Z2131⟩,(R u117 Z2854 117)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1579,(R Z5195 u90 90),Z1579,Z1579⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6922 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z723 7),(R (R Z4833 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1794 100),(R Z5383 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2482,(R Z7217 u28 28),Z2482,Z2482⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z994 u28 28),(R (R Z4950 u78 78) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1996 7),Z5796,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2675,(R Z7647 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1251 57),(R (R Z5058 u84 84) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,Z6780,Z2186,Z2186⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u88 Z1640 88),Z5233,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u126 Z2377 126),(R Z6993 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z779 u12 12),(R (R Z4866 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1856 100),(R Z5407 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2516 57),Z7316,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z4970 u78 78),Z1076,Z1076⟩,⟨(R Z2052 u36 36),Z5831,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u100 Z2709 100),(R Z7766 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4057 u78 78) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1450 30),(R (R Z5095 u84 84) u91 91),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2232,(R Z6844 u28 28),Z2232,Z2232⟩,(R u57 Z2946 57)⟩,⟨⟨Z603,(R (R Z4782 u12 12) u76 76),Z603,Z603⟩,⟨Z1712,(R (R Z5326 u90 90) u91 91),Z1712,Z1712⟩,⟨Z2422,Z7068,Z2422,Z2422⟩,Z3318⟩,⟨⟨(R u1 Z823 1),(R (R Z4887 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,(R Z5472 u91 91),Z1873,Z1873⟩,⟨(R (R Z2586 u54 54) u58 58),Z7417,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4989 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2075 100),(R Z6130 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z2809 126),Z7851,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4260 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5165 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6886,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3018⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1751 100),(R Z5346 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2444,(R Z7132 u28 28),Z2444,Z2444⟩,Z3373⟩,⟨⟨Z875,(R (R Z4911 u78 78) u84 84),Z875,Z875⟩,⟨Z1931,(R Z5500 u91 91),Z1931,Z1931⟩,⟨Z2623,Z7499,Z2623,Z2623⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R Z4936 u78 78),Z942,Z942⟩,⟨Z1974,Z5758,Z1974,Z1974⟩,⟨Z2660,(R Z7596 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5037 u78 78),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2151,Z6744,Z2151,Z2151⟩,Z2859⟩,⟨⟨Z436,(R (R (R Z4737 u12 12) u76 76) u78 78),Z436,Z436⟩,⟨Z1588,(R Z5200 u90 90),Z1588,Z1588⟩,⟨Z2323,(R Z6936 u28 28),Z2323,Z2323⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),(R (R Z4852 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,(R Z5389 u90 90),Z1817,Z1817⟩,⟨Z2489,(R Z7253 u28 28),Z2489,Z2489⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R (R Z4955 u78 78) u91 91),Z1028,Z1028⟩,⟨(R u71 Z2012 71),Z5802,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2684,(R Z7742 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4012 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1296,(R Z5068 u84 84),Z1296,Z1296⟩,⟨Z2194,(R Z6796 u28 28),Z2194,Z2194⟩,(R u88 Z2908 88)⟩,⟨⟨Z493,(R (R (R Z4758 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨(R u1 Z1663 1),Z5293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),Z7023,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z784 u12 12),(R (R Z4870 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1860 100),(R Z5421 u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7330,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1105 88),(R Z4974 u78 78),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u100 Z2057 100),Z5841,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2758 117),Z7813,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4072 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,(R Z5109 u84 84),Z1487,Z1487⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,(R u121 Z2952 121)⟩,⟨⟨Z621,(R (R (R Z4786 u12 12) u76 76) u90 90),Z621,Z621⟩,⟨Z1732,(R Z5331 u90 90),Z1732,Z1732⟩,⟨Z2427,Z7088,Z2427,Z2427⟩,Z3323⟩,⟨⟨(R u65 Z843 65),(R (R Z4892 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z5479 u91 91),Z1899,Z1899⟩,⟨Z2599,(R Z7447 u28 28),Z2599,Z2599⟩,Z3577⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3833,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5009 u78 78),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u57 Z2086 57),Z6715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z369 71),Z4554,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5172 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2270 100),(R Z6891 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1755,(R Z5351 u90 90),Z1755,Z1755⟩,⟨Z2450,Z7146,Z2450,Z2450⟩,Z3382⟩,⟨⟨Z888,(R (R Z4916 u78 78) u84 84),Z888,Z888⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨Z2635,(R Z7528 u28 28),Z2635,Z2635⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z4922 u78 78) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨Z2645,Z7562,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5016 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2834⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R Z5180 u84 84),Z1560,Z1560⟩,⟨(R u100 Z2279 100),Z6896,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z4816 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u36 36),(R Z5373 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2459,Z7165,Z2459,Z2459⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4942 u78 78) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2665,Z7624,Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z3974 u12 12) u76 76) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5045 u78 78),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2166,Z6760,Z2166,Z2166⟩,(R u117 Z2865 117)⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4743 u12 12) u76 76) u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1601 u91 91),(R Z5206 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2336,(R Z6949 u28 28),Z2336,Z2336⟩,(R Z3118 u128 128)⟩,⟨⟨(R u71 Z748 71),(R (R Z4858 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1849 100),(R Z5397 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2503 u128 128),Z7292,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),(R (R Z4961 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2021 71),Z5810,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u100 Z2695 100),(R Z7751 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4030 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5079 u84 84) u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2212,Z6802,Z2212,Z2212⟩,(R u88 Z2920 88)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z5317 u90 90) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,Z7039,Z2403,Z2403⟩,Z3257⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4876 u12 12) u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u100 Z1865 100),(R Z5454 u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7403,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1118 88),(R Z4981 u78 78),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u100 Z2068 100),Z5852,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7830,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4170 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2241,Z6874,Z2241,Z2241⟩,(R u121 Z2961 121)⟩,⟨⟨Z644,(R (R (R Z4792 u12 12) u76 76) u90 90),Z644,Z644⟩,⟨(R Z1738 u36 36),(R Z5337 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2433,(R Z7097 u28 28),Z2433,Z2433⟩,Z3351⟩,⟨⟨(R u65 Z853 65),(R (R Z4901 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1909 117),(R Z5487 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2610,Z7484,Z2610,Z2610⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z4927 u78 78),Z917,Z917⟩,⟨Z1963,Z5574,Z1963,Z1963⟩,⟨Z2649,(R Z7589 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1210 88),(R Z5022 u78 78),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,(R Z5190 u84 84),Z1572,Z1572⟩,⟨(R Z2291 u76 76),Z6900,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z4828 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z5380 u90 90),Z1791,Z1791⟩,⟨(R (R Z2475 u46 46) u64 64),Z7200,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R (R Z4946 u78 78) u90 90),Z980,Z980⟩,⟨(R u7 Z1992 7),Z5790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2670,Z7630,Z2670,Z2670⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5050 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2180,Z6765,Z2180,Z2180⟩,Z2876⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4748 u12 12) u76 76) u78 78),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1606,(R Z5216 u91 91),Z1606,Z1606⟩,⟨(R Z2345 u125 125),Z6957,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R Z3123 u128 128)⟩,⟨⟨Z758,(R (R Z4862 u12 12) u76 76),Z758,Z758⟩,⟨(R u100 Z1853 100),(R Z5402 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2507,Z7312,Z2507,Z2507⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1064 117),(R Z4966 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨Z2703,(R Z7760 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4045 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5086 u84 84) u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4777 u12 12) u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1701 65),(R (R Z5322 u90 90) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2411,Z7054,Z2411,Z2411⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z811,(R (R Z4883 u12 12) u76 76),Z811,Z811⟩,⟨(R u100 Z1869 100),(R Z5464 u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7409,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4985 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z5861,Z2072,Z2072⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7846,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4192 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5160 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2248,Z6883,Z2248,Z2248⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z651,(R (R (R Z4797 u12 12) u76 76) u90 90),Z651,Z651⟩,⟨Z1744,(R Z5342 u90 90),Z1744,Z1744⟩,⟨Z2440,Z7105,Z2440,Z2440⟩,Z3357⟩,⟨⟨Z864,(R (R Z4907 u78 78) u84 84),Z864,Z864⟩,⟨Z1924,(R Z5492 u91 91),Z1924,Z1924⟩,⟨Z2614,Z7494,Z2614,Z2614⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R Z4931 u78 78),Z935,Z935⟩,⟨Z1971,Z5580,Z1971,Z1971⟩,⟨Z2657,(R Z7593 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨(R u88 Z1223 88),(R Z5031 u78 78),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,(R u117 Z2855 117)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1581,(R Z5197 u90 90),Z1581,Z1581⟩,⟨(R (R Z2318 u46 46) u61 61),Z6926,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3071⟩,⟨⟨(R u7 Z725 7),(R (R Z4836 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1796 100),(R Z5384 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2484,Z7220,Z2484,Z2484⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4951 u78 78) u90 90),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1997 7),Z5797,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2677,(R Z7648 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3998 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1279 121),(R Z5064 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,(R Z6783 u28 28),Z2187,Z2187⟩,(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u88 Z1649 88),Z5272,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u126 Z2380 126),(R Z6995 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z780 u12 12),(R (R Z4867 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1857 100),(R Z5409 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2521 57),(R Z7322 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z4971 u78 78),Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z5837,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2714 u84 84),(R Z7768 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4059 u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1455 30),(R (R Z5096 u84 84) u91 91),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2233,(R Z6846 u28 28),Z2233,Z2233⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z609,(R (R Z4783 u12 12) u76 76),Z609,Z609⟩,⟨Z1720,(R Z5327 u90 90),Z1720,Z1720⟩,⟨Z2423,Z7069,Z2423,Z2423⟩,Z3319⟩,⟨⟨(R u1 Z825 1),(R (R Z4888 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5474 u91 91),Z1893,Z1893⟩,⟨Z2590,Z7418,Z2590,Z2590⟩,Z3570⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z4990 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z6410 u28 28),Z2076,Z2076⟩,⟨(R u126 Z2812 126),Z7852,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4292 u90 90),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5167 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6887,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u57 Z3019 57)⟩,⟨⟨Z657,(R (R (R Z4803 u12 12) u76 76) u91 91),Z657,Z657⟩,⟨(R u100 Z1752 100),(R Z5347 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2446,(R Z7133 u28 28),Z2446,Z2446⟩,Z3375⟩,⟨⟨Z877,(R (R Z4912 u78 78) u84 84),Z877,Z877⟩,⟨Z1937,(R Z5502 u91 91),Z1937,Z1937⟩,⟨Z2630,Z7500,Z2630,Z2630⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z4937 u78 78) u90 90) u91 91),Z943,Z943⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨Z2661,Z7608,Z2661,Z2661⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5039 u78 78),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6745,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2860⟩,⟨⟨Z440,(R (R (R Z4738 u12 12) u76 76) u78 78),Z440,Z440⟩,⟨Z1589,(R Z5201 u90 90),Z1589,Z1589⟩,⟨Z2325,Z6938,Z2325,Z2325⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z4853 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1845 100),(R Z5390 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2493,(R Z7255 u28 28),Z2493,Z2493⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4956 u78 78) u91 91),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z5804,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2687 u36 36),(R Z7743 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4014 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1305 30),(R Z5071 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,Z2910⟩,⟨⟨Z506,(R (R (R Z4759 u12 12) u76 76) u84 84),Z506,Z506⟩,⟨(R u1 Z1666 1),Z5298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z7029,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z794,(R (R Z4871 u12 12) u76 76),Z794,Z794⟩,⟨(R u100 Z1861 100),(R Z5422 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2541 121),(R Z7357 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1106 88),(R Z4976 u78 78),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2058,Z5842,Z2058,Z2058⟩,⟨(R u117 Z2761 117),Z7817,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,(R Z4100 u78 78),Z334,Z334⟩,⟨Z1490,(R Z5110 u84 84),Z1490,Z1490⟩,⟨Z2237,Z6865,Z2237,Z2237⟩,(R u121 Z2953 121)⟩,⟨⟨Z623,(R (R (R Z4788 u12 12) u76 76) u90 90),Z623,Z623⟩,⟨(R Z1733 u36 36),(R Z5332 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2428,Z7090,Z2428,Z2428⟩,Z3326⟩,⟨⟨(R u65 Z845 65),(R (R Z4893 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R Z5480 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2602,(R Z7448 u28 28),Z2602,Z2602⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3835,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5011 u78 78),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4563,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1553,(R Z5173 u84 84),Z1553,Z1553⟩,⟨Z2271,Z6892,Z2271,Z2271⟩,(R u57 Z3029 57)⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1757,(R Z5367 u90 90),Z1757,Z1757⟩,⟨Z2451,Z7147,Z2451,Z2451⟩,Z3384⟩,⟨⟨Z897,(R (R Z4918 u78 78) u84 84),Z897,Z897⟩,⟨Z1952,Z5542,Z1952,Z1952⟩,⟨Z2640,(R Z7529 u28 28),Z2640,Z2640⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4923 u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,Z5553,Z1959,Z1959⟩,⟨Z2646,Z7566,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5018 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6726,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2842⟩,⟨⟨(R u1 Z402 1),Z4595,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1566,(R Z5181 u84 84),Z1566,Z1566⟩,⟨Z2280,Z6897,Z2280,Z2280⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z4819 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u36 36),(R Z5375 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2461,Z7167,Z2461,Z2461⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R (R Z4943 u78 78) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2666,Z7625,Z2666,Z2666⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z3976 u12 12) u76 76) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1235,(R Z5046 u78 78),Z1235,Z1235⟩,⟨Z2171,Z6761,Z2171,Z2171⟩,(R u117 Z2866 117)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4744 u12 12) u76 76) u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1602 u91 91),(R Z5207 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2339,Z6951,Z2339,Z2339⟩,(R Z3119 u128 128)⟩,⟨⟨(R u71 Z749 71),(R (R Z4859 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1850 100),(R Z5398 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2504 u128 128),Z7293,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z4963 u78 78) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z5816,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2697,(R Z7752 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4031 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5082 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2217,Z6805,Z2217,Z2217⟩,(R u88 Z2923 88)⟩,⟨⟨Z519,(R (R (R Z4767 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨(R u65 Z1692 65),(R (R Z5318 u90 90) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,Z7049,Z2404,Z2404⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z808 u78 78),(R (R Z4877 u12 12) u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u100 Z1866 100),(R Z5455 u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7405,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3822,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z4982 u78 78),Z1121,Z1121⟩,⟨(R u100 Z2069 100),Z5854,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7831,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1499 u125 125),(R Z5152 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u100 Z1740 100),(R Z5338 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2435,Z7098,Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u65 Z854 65),(R (R Z4902 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),(R Z5488 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2611,Z7486,Z2611,Z2611⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R Z4928 u78 78),Z919,Z919⟩,⟨Z1965,Z5575,Z1965,Z1965⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1212 88),(R Z5023 u78 78),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,(R (R Z5193 u90 90) u91 91),Z1574,Z1574⟩,⟨Z2295,Z6918,Z2295,Z2295⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z720 7),(R (R Z4829 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1792 100),(R Z5381 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7202,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R Z4947 u78 78) u90 90),Z986,Z986⟩,⟨(R u7 Z1993 7),Z5791,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2671,Z7631,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5055 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z6771,Z2183,Z2183⟩,Z2878⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4749 u12 12) u76 76) u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u88 Z1637 88),(R Z5217 u91 91),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2346 u125 125),(R Z6961 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3204 126)⟩,⟨⟨Z773,(R (R Z4863 u12 12) u76 76),Z773,Z773⟩,⟨(R u100 Z1854 100),(R Z5405 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2509 57),Z7314,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1067 117),(R Z4968 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,Z5827,Z2044,Z2044⟩,⟨(R u100 Z2704 100),(R Z7764 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4046 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5088 u84 84) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2224,(R Z6841 u28 28),Z2224,Z2224⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4778 u12 12) u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1703 65),(R (R Z5324 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,Z7055,Z2413,Z2413⟩,(R Z3263 u125 125)⟩,⟨⟨(R u1 Z814 1),(R (R Z4884 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1870 100),(R Z5466 u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7413 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4986 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2073 100),Z5866,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7847,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4200,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5162 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z653,(R (R (R Z4798 u12 12) u76 76) u90 90),Z653,Z653⟩,⟨(R u100 Z1749 100),(R Z5344 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2441,(R Z7129 u28 28),Z2441,Z2441⟩,Z3359⟩,⟨⟨Z871,(R (R Z4908 u78 78) u84 84),Z871,Z871⟩,⟨Z1925,(R Z5496 u91 91),Z1925,Z1925⟩,⟨Z2619,Z7496,Z2619,Z2619⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z4932 u78 78),Z938,Z938⟩,⟨Z1972,Z5742,Z1972,Z1972⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨(R u88 Z1224 88),(R Z5033 u78 78),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2140,Z6739,Z2140,Z2140⟩,Z2856⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1582,(R Z5198 u90 90),Z1582,Z1582⟩,⟨(R (R Z2319 u46 46) u61 61),Z6932,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),(R (R Z4849 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1797 100),(R Z5385 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2485,Z7223,Z2485,Z2485⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4952 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2679,(R Z7737 u28 28),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4006 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R Z5066 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6788,Z2188,Z2188⟩,(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5280,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2382 126),(R Z6996 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3211⟩,⟨⟨(R Z781 u12 12),(R (R Z4868 u12 12) u76 76),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u100 Z1858 100),(R Z5415 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2522 57),Z7324,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1084 30),(R Z4972 u78 78),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2055 u36 36),Z5838,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2748 117),Z7789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4060 u78 78) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,(R (R Z5099 u84 84) u91 91),Z1461,Z1461⟩,⟨Z2234,Z6857,Z2234,Z2234⟩,(R u121 Z2949 121)⟩,⟨⟨Z615,(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),Z615,Z615⟩,⟨Z1729,(R Z5329 u90 90),Z1729,Z1729⟩,⟨Z2425,(R Z7072 u28 28),Z2425,Z2425⟩,Z3321⟩,⟨⟨(R u1 Z827 1),(R (R Z4889 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u53 53),(R Z5475 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2596,Z7421,Z2596,Z2596⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5006 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z6622,Z2080,Z2080⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z367 71),(R Z4296 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5169 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6888,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1753 100),(R Z5349 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2448,(R Z7134 u28 28),Z2448,Z2448⟩,Z3376⟩,⟨⟨Z879,(R (R Z4914 u78 78) u84 84),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5506 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2632,(R Z7522 u28 28),Z2632,Z2632⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4938 u78 78) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1976,Z5771,Z1976,Z1976⟩,⟨Z2662,Z7614,Z2662,Z2662⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5041 u78 78),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6746,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u117 Z2862 117)⟩,⟨⟨Z447,(R (R (R Z4740 u12 12) u76 76) u78 78),Z447,Z447⟩,⟨Z1594,(R Z5202 u90 90),Z1594,Z1594⟩,⟨Z2330,Z6940,Z2330,Z2330⟩,Z3106⟩,⟨⟨(R u71 Z742 71),(R (R Z4854 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1846 100),(R Z5392 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2495,Z7283,Z2495,Z2495⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),(R (R Z4957 u78 78) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2016 71),Z5805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2689 u36 36),(R Z7744 u28 28),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4021 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,Z6799,Z2198,Z2198⟩,(R u88 Z2911 88)⟩,⟨⟨Z509,(R (R (R Z4762 u12 12) u76 76) u84 84),Z509,Z509⟩,⟨(R u1 Z1672 1),Z5304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u78 78),Z7034,(R Z2396 u78 78),(R Z2396 u78 78)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z804,(R (R Z4873 u12 12) u76 76),Z804,Z804⟩,⟨(R u100 Z1862 100),(R Z5425 u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2542 121),Z7398,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z4977 u78 78),Z1108,Z1108⟩,⟨(R u100 Z2061 100),Z5844,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u117 Z2764 117),Z7823,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4128 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5112 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2238,Z6866,Z2238,Z2238⟩,(R u121 Z2955 121)⟩,⟨⟨Z625,(R (R (R Z4789 u12 12) u76 76) u90 90),Z625,Z625⟩,⟨(R Z1734 u36 36),(R Z5333 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2430,Z7091,Z2430,Z2430⟩,Z3328⟩,⟨⟨(R u65 Z847 65),(R (R Z4895 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z5481 u91 91),Z1902,Z1902⟩,⟨Z2605,(R Z7449 u28 28),Z2605,Z2605⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3837,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5012 u78 78),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u57 Z2095 57),Z6717,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2825⟩,⟨⟨Z387,Z4566,Z387,Z387⟩,⟨Z1554,(R Z5175 u84 84),Z1554,Z1554⟩,⟨(R u100 Z2273 100),Z6893,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1758,(R Z5368 u90 90),Z1758,Z1758⟩,⟨Z2452,Z7155,Z2452,Z2452⟩,Z3385⟩,⟨⟨Z909,(R (R Z4919 u78 78) u84 84),Z909,Z909⟩,⟨Z1953,Z5544,Z1953,Z1953⟩,⟨Z2642,Z7544,Z2642,Z2642⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33189 ok33189)
