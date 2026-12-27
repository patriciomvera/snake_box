import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s21670 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043735265026314502172) (lf 155653) (lf 155653)) (node (lf 11611234467) (lf 116556688949306) (lf 11611234467) (lf 11611234467)) (node (lf 14832853205) (lf 828755801064947750) (lf 14832853205) (lf 14832853205)) (lf 3342681)) (node (node (lf 7526974222789667537028) (lf 1026937269984591912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 9150666041026793046100) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15504007335) (lf 1116978478555529244)) (node (node (lf 47832446984211) (lf 963870381587218484) (lf 47832446984211) (lf 47832446984211)) (node (lf 5033730115) (lf 1103473178908606496) (lf 5033730115) (lf 5033730115)) (lf 2007253) (lf 100064886734902)) (node (node (lf 14966579351) (lf 1080989262411497524) (lf 14966579351) (lf 14966579351)) (node (lf 6107603027) (lf 90165859352584) (lf 6107603027) (lf 6107603027)) (lf 3227927) (lf 1080987064931844192))) (node (node (node (lf 1335443) (lf 1026906485403975708) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 123153758814266) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 69825364451415) (lf 8781650069469870669862) (lf 69825364451415) (lf 69825364451415)) (lf 3457381)) (node (node (lf 1695883) (lf 954857684640104492) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 1117012562812010586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1974509) (lf 94561490010123)) (node (node (lf 12349259924) (lf 136347495383092) (lf 12349259924) (lf 12349259924)) (node (lf 1663051) (lf 1103503965503078436) (lf 1663051) (lf 1663051)) (lf 1117028512710705334) (lf 116557292929082)) (node (node (lf 123708011454621) (lf 1080963973643714614) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734814781461) (lf 8191029990041315360788) (lf 46734814781461) (lf 46734814781461)) (lf 3260711) (lf 1026906483658653724))) (node (node (node (lf 1105927) (lf 105557411659816) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 8855355995265201438784) (lf 11879702695) (lf 11879702695)) (node (lf 53332690018337) (lf 999903577189843006) (lf 53332690018337) (lf 53332690018337)) (lf 3391859)) (node (node (lf 11879456909) (lf 981879282807029804) (lf 11879456909) (lf 11879456909)) (node (lf 532533) (lf 134702925594632) (lf 532533) (lf 532533)) (lf 16175194287) (lf 105562176487476)) (node (node (lf 15944730714125) (lf 1026932871938015284) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832738507) (lf 1103503965905731626) (lf 14832738507) (lf 14832738507)) (lf 1720444884026638398) (lf 136348502523962)) (node (node (lf 1351717) (lf 8265123229802647207990) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 8191147084731138834454) (lf 52232641372183) (lf 52232641372183)) (lf 3359031) (lf 954848888547082268))) (node (node (node (lf 614411) (lf 112155286781992) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 9150539935839179931724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15504007363) (lf 3441023)) (node (node (lf 1220629) (lf 8412679162496524402732) (lf 1220629) (lf 1220629)) (node (lf 105565935550638) (lf 134700107071508) (lf 105565935550638) (lf 105565935550638)) (lf 811091) (lf 125351036878855)) (node (node (lf 2214846487) (lf 1035945568885194804) (lf 2214846487) (lf 2214846487)) (node (lf 16040845519) (lf 134702925643838) (lf 16040845519) (lf 16040845519)) (lf 3260681) (lf 963886877550231636)) (node (node (lf 88859811120682653817520134) (lf 105561572507706) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1549304248956297302) (lf 855768597501820954) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3162443) (lf 954848888547131420)))) (node (node (node (node (lf 548883) (lf 9150539909450900865052) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1117010363385823290) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101305037) (lf 792724799788285990) (lf 15101305037) (lf 15101305037)) (lf 3473755)) (node (node (lf 385041) (lf 1026938369496236072) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 8855446079352376918102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1974503) (lf 9060122664)) (node (node (lf 10256777044239291965446) (lf 1080963973643681844) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 124258908455107) (lf 134700912377888) (lf 124258908455107) (lf 124258908455107)) (lf 8121147479) (lf 963870384875814966)) (node (node (lf 53328528777233) (lf 1117019159478976564) (lf 53328528777233) (lf 53328528777233)) (node (lf 14430150867) (lf 96762929217544) (lf 14430150867) (lf 14430150867)) (lf 3162395) (lf 1117018060974129252))) (node (node (node (lf 872488965) (lf 94561490010152) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 125352782102586) (lf 1433647) (lf 1433647)) (node (lf 123710025195679) (lf 7453340386469849055280) (lf 123710025195679) (lf 123710025195679)) (lf 3457383)) (node (node (lf 1433759) (lf 1026915279751774252) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 1035951068054077536) (lf 16711622839) (lf 16711622839)) (lf 16175177957) (lf 1026915279751708679)) (node (node (lf 50031738724379) (lf 963875879145439284) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758980291) (lf 134702523793446) (lf 13758980291) (lf 13758980291)) (lf 206716307161176) (lf 117653516009483)) (node (node (lf 8265006124671624773776) (lf 7896071254737473241142) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1531270608053633044) (lf 999880487445659668) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457321) (lf 774704901707366428))) (node (node (node (lf 581639) (lf 119852807651368) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8265105220901695832128) (lf 12819226795) (lf 12819226795)) (lf 193520556769312) (lf 3408249)) (node (node (lf 1450129) (lf 1080958476085575724) (lf 1450129) (lf 1450129)) (node (lf 434205) (lf 16442392584) (lf 434205) (lf 434205)) (lf 1974385) (lf 116553870114823)) (node (node (lf 88521223397517) (lf 112158642372660) (lf 88521223397517) (lf 88521223397517)) (node (lf 14832738445) (lf 134701986119728) (lf 14832738445) (lf 14832738445)) (lf 3227907) (lf 9060728890)) (node (node (lf 55528894308389) (lf 1026920779055136822) (lf 55528894308389) (lf 55528894308389)) (node (lf 122060220809366) (lf 8191210135125922136086) (lf 122060220809366) (lf 122060220809366)) (lf 3391803) (lf 1026906483658752028))) (node (node (node (lf 1663115) (lf 125351036928040) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 9150593979034708475980) (lf 132504104607917) (lf 132504104607917)) (lf 1876069) (lf 117656804573195)) (node (node (lf 46732801122309) (lf 1008900882987483180) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581121) (lf 1103472078725873686) (lf 1581121) (lf 1581121)) (lf 2023669) (lf 126452897726516)) (node (node (lf 4228112411) (lf 1008926169741606964) (lf 4228112411) (lf 4228112411)) (node (lf 1974479) (lf 16442392644) (lf 1974479) (lf 1974479)) (lf 3195149) (lf 1117009264881107028)) (node (node (lf 1035923583015338118) (lf 1026932871938015290) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1558297154224275482) (lf 8191210140623480274976) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457357) (lf 1026906483658801180)))) (node (node (node (node (lf 1138821) (lf 963856090620674076) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 1035947767908483130) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738461) (lf 909828290939273254) (lf 14832738461) (lf 14832738461)) (lf 3375457)) (node (node (lf 81605370723245044590002182) (lf 1117015860944044072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 9150611998930776129622) (lf 105015777091751) (lf 105015777091751)) (lf 2040037) (lf 9060171816)) (node (node (lf 7896026205551422750854) (lf 112155286782004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940565911115702338) (lf 1103475378200330276) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 8523800631) (lf 1116992772206690358)) (node (node (lf 10805829789) (lf 136347898544180) (lf 10805829789) (lf 10805829789)) (node (lf 14698602707) (lf 999903577189629960) (lf 14698602707) (lf 14698602707)) (lf 3178785) (lf 126452897923174))) (node (node (node (lf 1409392645) (lf 918828887084204072) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1117024657037197370) (lf 7449485359) (lf 7449485359)) (node (lf 122610245099679) (lf 999895880608301104) (lf 122610245099679) (lf 122610245099679)) (lf 3375473)) (node (node (lf 1187857) (lf 94566456131628) (lf 1187857) (lf 1187857)) (node (lf 3959840795) (lf 134700106678280) (lf 3959840795) (lf 3959840795)) (lf 15906480301) (lf 1080958477629521964)) (node (node (lf 120407060603027) (lf 1035933474257109044) (lf 120407060603027) (lf 120407060603027)) (node (lf 14698504387) (lf 1103492970520854566) (lf 14698504387) (lf 14698504387)) (lf 2007277) (lf 123154631229498)) (node (node (lf 3422871587) (lf 9150449851752004452406) (lf 3422871587) (lf 3422871587)) (node (lf 1098999269653364884) (lf 8191093041535610290198) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178801) (lf 8412490002516081475612))) (node (node (node (lf 1188959098322862084) (lf 131948911951912) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040583343) (lf 8855446067257749012544) (lf 16040583343) (lf 16040583343)) (lf 6913040483) (lf 3506553)) (node (node (lf 1812127763) (lf 8412580083304722071596) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1103469879031496716) (lf 69823350956091) (lf 69823350956091)) (lf 24696987696) (lf 117656804573236)) (node (node (lf 121506572181645) (lf 1026937269984591924) (lf 121506572181645) (lf 121506572181645)) (node (lf 6375989319) (lf 1103512762401538096) (lf 6375989319) (lf 6375989319)) (lf 3449251) (lf 963875882433953856)) (node (node (lf 94569074278532) (lf 954868679756480570) (lf 94569074278532) (lf 94569074278532)) (node (lf 1108007568553951382) (lf 999881586957287446) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227973) (lf 85770363109404))) (node (node (node (lf 81000834017446539126980612) (lf 8456192040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880016) (lf 9150548947436481200212) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1603336999258325028) (lf 85771235524636)) (node (node (lf 10537312403) (lf 8855473077860397006892) (lf 10537312403) (lf 10537312403)) (node (lf 106115288670369) (lf 1103486372377247766) (lf 106115288670369) (lf 106115288670369)) (lf 2023651) (lf 131950724382772)) (node (node (lf 10805829787) (lf 1117012562409111604) (lf 10805829787) (lf 10805829787)) (node (lf 16174915729) (lf 134705073340486) (lf 16174915729) (lf 16174915729)) (lf 3260687) (lf 1008923973335646294)) (node (node (lf 22542605918217) (lf 112158642372666) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510733373595) (lf 747687702794911780) (lf 121510733373595) (lf 121510733373595)) (lf 3424597) (lf 85770363158556)))) (node (node (node (node (lf 1204359) (lf 9150593952646429409308) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1026943867054456890) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825498701915) (lf 855775194571587622) (lf 69825498701915) (lf 69825498701915)) (lf 3514795)) (node (node (lf 1433745) (lf 819749693805723692) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1117010363788755030) (lf 105015642742935) (lf 105015642742935)) (lf 130857723248842) (lf 125353386082344)) (node (node (lf 12416458901) (lf 123151745237044) (lf 12416458901) (lf 12416458901)) (node (lf 12027664488512300269574) (lf 134701180813348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712130743) (lf 105562444922938)) (node (node (lf 12953329821) (lf 963870381587251254) (lf 12953329821) (lf 12953329821)) (node (lf 14698569875) (lf 828759097855049740) (lf 14698569875) (lf 14698569875)) (lf 3359011) (lf 85765396955164))) (node (node (node (lf 4630814725) (lf 1116987273641295912) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 7896125303430559924288) (lf 4228243495) (lf 4228243495)) (node (lf 1008928926708908190) (lf 122058139484248) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 2214731785) (lf 819749698637578284) (lf 2214731785) (lf 2214731785)) (node (lf 532539) (lf 134701180551176) (lf 532539) (lf 532539)) (lf 69826572574767) (lf 100064886702132)) (node (node (lf 981871590588432522) (lf 954875276826345524) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 182524098199620) (lf 134702523826218) (lf 182524098199620) (lf 182524098199620)) (lf 69826438225983) (lf 126450682773515)) (node (node (lf 11476967587) (lf 954863185017077814) (lf 11476967587) (lf 11476967587)) (node (lf 52232775720983) (lf 747680007421476886) (lf 52232775720983) (lf 52232775720983)) (lf 3375413) (lf 819740897712701468))) (node (node (node (lf 1138699) (lf 864791188308672552) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 1080969472141819968) (lf 62126769446953) (lf 62126769446953)) (lf 6913024035) (lf 3416479)) (node (node (lf 10403111059) (lf 8412670155297269645356) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672799) (lf 1103472078591655956) (lf 69823216672799) (lf 69823216672799)) (lf 1974449) (lf 119852807651339)) (node (node (lf 990878240020267148) (lf 116556688949300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1827023) (lf 134703731900490) (lf 1827023) (lf 1827023)) (lf 3383707) (lf 1035933476472012864)) (node (node (lf 1368103) (lf 1026926274868150330) (lf 1368103) (lf 1368103)) (node (lf 66526963769429) (lf 7010555466210603302938) (lf 66526963769429) (lf 66526963769429)) (lf 3227975) (lf 8486322014807327686684))) (node (node (node (lf 112710479093893) (lf 1026926274868150312) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 1008922873220038740) (lf 12282388627) (lf 12282388627)) (lf 61029808365639) (lf 85765799510027)) (node (node (lf 14295408773) (lf 100059450884148) (lf 14295408773) (lf 14295408773)) (node (lf 106115624206496) (lf 1103469879971020826) (lf 106115624206496) (lf 106115624206496)) (lf 1728691) (lf 8456142855)) (node (node (lf 10671579287) (lf 1080987063388209204) (lf 10671579287) (lf 10671579287)) (node (lf 16175079569) (lf 134706147213400) (lf 16175079569) (lf 16175079569)) (lf 3195157) (lf 1117010364392734806)) (node (node (lf 1333088032240467976) (lf 1026937269984591930) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 999920078253867162) (lf 828759099465662500) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424599) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 286725) (lf 8265096193911231774748) (lf 286725) (lf 286725)) (node (lf 11745452195) (lf 1008923970718318650) (lf 11745452195) (lf 11745452195)) (node (lf 14832853197) (lf 828759099599880230) (lf 14832853197) (lf 14832853197)) (lf 3359067)) (node (node (lf 7527046280383705464964) (lf 1117009263874179112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 8412697199984778100822) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 85770362912775)) (node (node (lf 47832447049751) (lf 1008906378532012084) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 1103478676466827296) (lf 5033746499) (lf 5033746499)) (lf 2023543) (lf 864791193073483830)) (node (node (lf 14966841503) (lf 1117018059967332404) (lf 14966841503) (lf 14966841503)) (node (lf 5704933443) (lf 101166210138120) (lf 5704933443) (lf 5704933443)) (lf 3277079) (lf 1117015861950873696))) (node (node (node (lf 1597587) (lf 1035913684658733084) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 1035953265466703930) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 105785658228184424395685918) (lf 855785095679164458) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506533)) (node (node (lf 1302663) (lf 963864884029063212) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 8855464099248444571744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1941733) (lf 94567328546860)) (node (node (lf 12349341846) (lf 8456192052) (lf 12349341846) (lf 12349341846)) (node (lf 99739700883462732043010058) (lf 1103512761596231716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 116553870163979)) (node (node (lf 12953329809) (lf 1116992771199549494) (lf 12953329809) (lf 12953329809)) (node (lf 48933972254741) (lf 6494001592850987663380) (lf 48933972254741) (lf 48933972254741)) (lf 3309863) (lf 1116978477548240924))) (node (node (node (lf 73735) (lf 112155286732840) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 918839885556187200) (lf 12819243183) (lf 12819243183)) (node (lf 193520556818520) (lf 122052099637318) (lf 193520556818520) (lf 193520556818520)) (lf 3424627)) (node (node (lf 1187981) (lf 1008900880973905964) (lf 1187981) (lf 1187981)) (node (lf 532525) (lf 16442228744) (lf 532525) (lf 532525)) (lf 16040911055) (lf 105557411659787)) (node (node (lf 18143888187405) (lf 1035940071326974004) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906480331) (lf 1103512761998884906) (lf 15906480331) (lf 15906480331)) (lf 3162371) (lf 136347495383051)) (node (node (lf 29139809902627) (lf 8412724203990356328502) (lf 29139809902627) (lf 29139809902627)) (node (lf 103367511432038939215151174) (lf 999900282413105174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408183) (lf 963856087936040988))) (node (node (node (lf 1155211) (lf 116553870164008) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 8265105227498765598796) (lf 106114751783085) (lf 106114751783085)) (lf 15504007331) (lf 3473791)) (node (node (lf 46731190509587) (lf 8855419034664868462636) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565935550622) (lf 134700107087892) (lf 105565935550622) (lf 105565935550622)) (lf 811059) (lf 125353386082356)) (node (node (lf 4228128799) (lf 1080981565829988404) (lf 4228128799) (lf 4228128799)) (node (lf 1695949) (lf 134702925660222) (lf 1695949) (lf 1695949)) (lf 3293449) (lf 1008922873824018516)) (node (node (lf 88859811120685952419553286) (lf 954875276826345530) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794139) (lf 999883785980543002) (lf 1794139) (lf 1794139)) (lf 3195211) (lf 963856087936090140)))) (node (node (node (node (lf 548899) (lf 8265105201110486532124) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 117656200593466) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101304989) (lf 855785095410728998) (lf 15101304989) (lf 15101304989)) (lf 3490139)) (node (node (lf 647185) (lf 1117010363385823272) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 9150593984532266614870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2040039) (lf 3489988619)) (node (node (lf 84023517546408279781031942) (lf 1116992771199516724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042021443) (lf 134700912394272) (lf 55531042021443) (lf 55531042021443)) (lf 8121147447) (lf 1008906381418037302)) (node (node (lf 10625612834976808796176) (lf 126452293746740) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14698586323) (lf 104465953177608) (lf 14698586323) (lf 14698586323)) (lf 3195163) (lf 125353386295396))) (node (node (node (lf 1409359877) (lf 819749693805658152) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1080990361923141690) (lf 3288719403) (lf 3288719403)) (node (lf 123710025162959) (lf 855780692129726512) (lf 123710025162959) (lf 123710025162959)) (lf 3539303)) (node (node (lf 1695903) (lf 1035922479140732972) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 9150666047623862812768) (lf 16711688377) (lf 16711688377)) (lf 16175177901) (lf 1026915282100977708)) (node (node (lf 85231410240267290920763402) (lf 981890277923356724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14698520779) (lf 1103486373450989606) (lf 14698520779) (lf 14698520779)) (lf 25233924184) (lf 119852807700491)) (node (node (lf 2617548835) (lf 8265006136212335362102) (lf 2617548835) (lf 2617548835)) (node (lf 134155184283858) (lf 7010456384819777716246) (lf 134155184283858) (lf 134155184283858)) (lf 3162411) (lf 7527046286976412385308))) (node (node (node (lf 1237127) (lf 123151745187880) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 8412679173491640680512) (lf 16040452267) (lf 16040452267)) (lf 15101321377) (lf 3424633)) (node (node (lf 1204243) (lf 1116987273641410604) (lf 1204243) (lf 1204243)) (node (lf 368669) (lf 134705073340424) (lf 368669) (lf 368669)) (lf 24696987758) (lf 116557292929076)) (node (node (lf 86322065875085) (lf 963886874261880884) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906480269) (lf 134701986136112) (lf 15906480269) (lf 15906480269)) (lf 3260675) (lf 8456192011)) (node (node (lf 55528894341157) (lf 1035927978309894198) (lf 55528894341157) (lf 55528894341157)) (node (lf 1108007568553951382) (lf 8781505945485701529622) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935) (lf 1035913683047710748))) (node (node (node (lf 1155085) (lf 126450682773544) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 8265105231896812109908) (lf 132504104607889) (lf 132504104607889)) (lf 195719848542276) (lf 136348502523915)) (node (node (lf 10182836931262867980292) (lf 8855464070661142249516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356162593) (lf 1103473178237517846) (lf 35738356162593) (lf 35738356162593)) (lf 2007267) (lf 126450682724363)) (node (node (lf 4228112407) (lf 1026940568519524404) (lf 4228112407) (lf 4228112407)) (node (lf 1843405) (lf 134705073340484) (lf 1843405) (lf 1843405)) (lf 3244301) (lf 116556688949255)) (node (node (lf 1035927981061849222) (lf 1035940071326974010) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1558297154224209946) (lf 999887084515426336) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490125) (lf 1035913683047759900)))) (node (node (node (node (lf 1204357) (lf 8486484144393913319452) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 1080983764853276730) (lf 97318390292621) (lf 97318390292621)) (node (lf 1826911) (lf 101166210547750) (lf 1826911) (lf 1826911)) (lf 3408225)) (node (node (lf 1187979) (lf 1117018059967332392) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 1026938371241181270) (lf 105015777091735) (lf 105015777091735)) (lf 2040049) (lf 105562176487464)) (node (node (lf 10805764245) (lf 116553870164020) (lf 10805764245) (lf 10805764245)) (node (lf 11953868503918561476612) (lf 1103478676735262756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7986798647) (lf 100064618856502)) (node (node (lf 106113677910173) (lf 864791188308705334) (lf 106113677910173) (lf 106113677910173)) (node (lf 14430134467) (lf 122052099489800) (lf 14430134467) (lf 14430134467)) (lf 3211553) (lf 131950456062064))) (node (node (node (lf 2483134469) (lf 954857684640038952) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 131949851967546) (lf 3154468903) (lf 3154468903)) (node (lf 1008928926708973774) (lf 999895880608448560) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408241)) (node (node (lf 1140957193) (lf 8264961094718503436332) (lf 1140957193) (lf 1140957193)) (node (lf 3959775259) (lf 134700240912392) (lf 3959775259) (lf 3959775259)) (lf 1957999) (lf 1116987274648551468)) (node (node (lf 711654513434574986) (lf 1080969471201902644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8043708269824413548682) (lf 134701315194918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007261) (lf 125351036928007)) (node (node (lf 6644097059) (lf 8265060179407863906358) (lf 6644097059) (lf 6644097059)) (node (lf 134155184283796) (lf 6494001593950499291158) (lf 134155184283796) (lf 134155184283796)) (lf 3211569) (lf 8486276978811053899804))) (node (node (node (lf 9740061023700435124228) (lf 136347495333928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 1008911878103760960) (lf 1450033) (lf 1450033)) (lf 6778806339) (lf 3539321)) (node (node (lf 10134659219) (lf 8486421102795223040044) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 134702523580428) (lf 69823350956087) (lf 69823350956087)) (lf 1974511) (lf 117653515960331)) (node (node (lf 720662262378037388) (lf 1035944469373550644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7449731143) (lf 134702926594110) (lf 7449731143) (lf 7449731143)) (lf 3482023) (lf 1008911878707740736)) (node (node (lf 125355869642914) (lf 963875879145439290) (lf 125355869642914) (lf 125355869642914)) (node (lf 53332287348821) (lf 8781650060673777647638) (lf 53332287348821) (lf 53332287348821)) (lf 3342661) (lf 819740897981153308))) (node (node (node (lf 95118293082253) (lf 918839882200645672) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 963886876946251860) (lf 3691421747) (lf 3691421747)) (lf 195719848296484) (lf 819740903148535836)) (node (node (lf 14295408787) (lf 1035922480751755308) (lf 14295408787) (lf 14295408787)) (node (lf 869299194036617376) (lf 134700241305622) (lf 869299194036617376) (lf 869299194036617376)) (lf 2023635) (lf 136348502523956)) (node (node (lf 10805829783) (lf 119855223881780) (lf 10805829783) (lf 10805829783)) (node (lf 1974497) (lf 134706147213382) (lf 1974497) (lf 1974497)) (lf 3293455) (lf 1026938371845161046)) (node (node (lf 26940786663433) (lf 963886874261880890) (lf 26940786663433) (lf 26940786663433)) (node (lf 122610245066907) (lf 747687704002871332) (lf 122610245066907) (lf 122610245066907)) (lf 3473749) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335431) (lf 1008892086894460956) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1035951066443415610) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825498701911) (lf 91265371258918) (lf 69825498701911) (lf 69825498701911)) (lf 3375461)) (node (node (lf 1695889) (lf 94561892728876) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 8412724223781565628506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 130857723248810) (lf 136348502523944)) (node (node (lf 101165808402580) (lf 125351036928052) (lf 101165808402580) (lf 101165808402580)) (node (lf 12027736546106338197510) (lf 134701180829732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577781975) (lf 112155286781959)) (node (node (lf 15100813469) (lf 1008906378532044854) (lf 15100813469) (lf 15100813469)) (node (lf 8043744303020015894674) (lf 101164465717260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407) (lf 85765799608348))) (node (node (node (lf 10000375941) (lf 94566456066088) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8043699256020504772672) (lf 7449468967) (lf 7449468967)) (node (lf 1008928926440472734) (lf 999903577189679166) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506545)) (node (node (lf 3288473609) (lf 864785690750566444) (lf 3288473609) (lf 3288473609)) (node (lf 483381) (lf 134701314785288) (lf 483381) (lf 483381)) (lf 69826438291535) (lf 9060171828)) (node (node (lf 1286173) (lf 963882476215304244) (lf 1286173) (lf 1286173)) (node (lf 182524098199564) (lf 134701583466538) (lf 182524098199564) (lf 182524098199564)) (lf 1720444884563640414) (lf 126453166161978)) (node (node (lf 12013838499) (lf 8265105215404137693238) (lf 12013838499) (lf 12013838499)) (node (lf 65426915254343) (lf 8191102048734865047574) (lf 65426915254343) (lf 65426915254343)) (lf 3391797) (lf 85765799706652))) (node (node (node (lf 106507) (lf 1026920777309929512) (lf 106507) (lf 106507)) (node (lf 62125695639569) (lf 1116998269160849472) (lf 62125695639569) (lf 62125695639569)) (lf 15504023779) (lf 3359103)) (node (node (lf 12013723795) (lf 8486457131592242069548) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 1103473178103300116) (lf 106115691372719) (lf 106115691372719)) (lf 974947) (lf 119856096297012)) (node (node (lf 990879889489035404) (lf 981902372551442484) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1958095) (lf 16443179096) (lf 1958095) (lf 1958095)) (lf 3178761) (lf 1080969472745799744)) (node (node (lf 56628540153895) (lf 1035933474257109050) (lf 56628540153895) (lf 56628540153895)) (node (lf 12691900407449987498068) (lf 855785094605422618) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3260743) (lf 819740902544556060))) (node (node (node (lf 112711552835717) (lf 105561572507688) (lf 112711552835717) (lf 112711552835717)) (node (lf 100067571941522) (lf 9150611997831264501844) (lf 100067571941522) (lf 100067571941522)) (lf 61029808136231) (lf 85771235573788)) (node (node (lf 117108525670533) (lf 864791188308672564) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115221553312) (lf 1103472078994309146) (lf 106115221553312) (lf 106115221553312)) (lf 1108019663920054450) (lf 9060728884)) (node (node (lf 12819095707) (lf 1117015860944044084) (lf 12819095707) (lf 12819095707)) (node (lf 1080987069697327248) (lf 999881586956746760) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3227925) (lf 117656804900950)) (node (node (lf 1333091880732491784) (lf 1035944469373550650) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 999920078253801626) (lf 7010555471708161441828) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178841) (lf 864776898818342940))))) (node (node (node (node (node (lf 548869) (lf 8412670146501176623132) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 1026938369496236090) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832853149) (lf 792724798446108710) (lf 14832853149) (lf 14832853149)) (lf 3391835)) (node (node (lf 7527046286980976582794) (lf 116556688949288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 9150566962934502342742) (lf 34638307581975) (lf 34638307581975)) (lf 1108016365720846502) (lf 85770967695388)) (node (node (lf 10256632915856606773254) (lf 1026920777309929524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 134702523744288) (lf 14161633475) (lf 14161633475)) (lf 8523817079) (lf 954863182198259719)) (node (node (lf 1318945) (lf 125352782102580) (lf 1318945) (lf 1318945)) (node (lf 5704933395) (lf 91265370996744) (lf 5704933395) (lf 5704933395)) (lf 3293463) (lf 123154363039840))) (node (node (node (lf 1597603) (lf 1080949680932519964) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 1080989262411497530) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123710025195735) (lf 101166478983210) (lf 123710025195735) (lf 123710025195735)) (lf 3408231)) (node (node (lf 1433735) (lf 981879282806980652) (lf 1433735) (lf 1433735)) (node (lf 12953526455) (lf 9150612004428334268512) (lf 12953526455) (lf 12953526455)) (lf 1941709) (lf 94561892663307)) (node (node (lf 12349341844) (lf 918839882200645684) (lf 12349341844) (lf 12349341844)) (node (lf 12175202411205714526218) (lf 1103475378334548006) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 206716307161176) (lf 116557561364538)) (node (node (lf 15101075617) (lf 100064014319670) (lf 15101075617) (lf 15101075617)) (node (lf 1531272257522516036) (lf 828753600833699860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326247) (lf 774704901304713244))) (node (node (node (lf 188423) (lf 116553870114856) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 7896161332227578953792) (lf 16040468655) (lf 16040468655)) (lf 1585320401457315872) (lf 3252619)) (node (node (lf 11879587985) (lf 1026915279751823404) (lf 11879587985) (lf 11879587985)) (node (lf 532509) (lf 16442245128) (lf 532509) (lf 532509)) (lf 16040911023) (lf 112155286732811)) (node (node (lf 1946329101) (lf 1080976068271767604) (lf 1946329101) (lf 1946329101)) (node (lf 13758980237) (lf 134702523875376) (lf 13758980237) (lf 13758980237)) (lf 3187075) (lf 136348770959418)) (node (node (lf 29140078370853) (lf 9150593966940080570422) (lf 29140078370853) (lf 29140078370853)) (node (lf 103367511432038939215151126) (lf 855766397270605846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424567) (lf 981870486713958428))) (node (node (node (lf 1269899) (lf 119852807700520) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 8412679180088710447180) (lf 132504104607919) (lf 132504104607919)) (lf 1859779) (lf 3506559)) (node (node (lf 46732801122323) (lf 8412724198492798189612) (lf 46732801122323) (lf 46732801122323)) (node (lf 864796144030826654) (lf 1103503964429336596) (lf 864796144030826654) (lf 864796144030826654)) (lf 679987) (lf 125351036878859)) (node (node (lf 6375612447) (lf 1117010363385823284) (lf 6375612447) (lf 6375612447)) (node (lf 16174932173) (lf 134702925807678) (lf 16174932173) (lf 16174932173)) (lf 3326217) (lf 1026937272333533268)) (node (node (lf 88859811120685952352403462) (lf 981896874993221690) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232909840411) (lf 828753601639006240) (lf 52232909840411) (lf 52232909840411)) (lf 3244363) (lf 981870486714007580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679153700431380508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1008926169741606970) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804045) (lf 101166210383910) (lf 14832804045) (lf 14832804045)) (lf 3277151)) (node (node (lf 647199) (lf 117656200593448) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 1008923972731666518) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16712081637) (lf 100064618266664)) (node (node (lf 14429708439) (lf 100064014286900) (lf 14429708439) (lf 14429708439)) (node (lf 55531042086981) (lf 134700912541728) (lf 55531042086981) (lf 55531042086981)) (lf 8523800679) (lf 1026920779659116598)) (node (node (lf 10625756950164884652048) (lf 1117024657037197364) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295916739) (lf 12348751880) (lf 14295916739) (lf 14295916739)) (lf 3244315) (lf 1080990363466727526))) (node (node (node (lf 2483101701) (lf 94561892663336) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1117019159478976570) (lf 3288719399) (lf 3288719399)) (node (lf 123710025162911) (lf 8191210149419573297200) (lf 123710025162911) (lf 123710025162911)) (lf 3285391)) (node (node (lf 1695919) (lf 1080958476085526572) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 1117015861346893920) (lf 136352328261814) (lf 136352328261814)) (lf 15906676941) (lf 1026915279751708683)) (node (node (lf 85232590831888008332066826) (lf 1008911876090232884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13893198019) (lf 134701315031078) (lf 13893198019) (lf 13893198019)) (lf 16712130745) (lf 119856096297018)) (node (node (lf 2885984291) (lf 8412580088802280210486) (lf 2885984291) (lf 2885984291)) (node (lf 1098999269653364884) (lf 7010483406417541988374) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244331) (lf 7822194192156302082076))) (node (node (node (lf 1368199) (lf 125351036878888) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 9150548936441364922432) (lf 12819226791) (lf 12819226791)) (lf 123709958095008) (lf 3449251)) (node (node (lf 1543675923) (lf 94566456180780) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 134706147213320) (lf 1564735) (lf 1564735)) (lf 202317723713584) (lf 116553870114827)) (node (node (lf 88521223348365) (lf 981901273039798324) (lf 88521223348365) (lf 88521223348365)) (node (lf 1062970472097464460) (lf 134701986283568) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3285391) (lf 954868683179196480)) (node (node (lf 125905692565667) (lf 1116992771602710582) (lf 125905692565667) (lf 125905692565667)) (node (lf 135254360342678) (lf 999881586957123606) (lf 135254360342678) (lf 135254360342678)) (lf 3547567) (lf 1080949679992504348))) (node (node (node (lf 80999653353768227677749252) (lf 131948912001064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026328720) (lf 8412679184486756958292) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 195719848542244) (lf 85770967089180)) (node (node (lf 10182981046450943836164) (lf 9150611975841031946284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 1103478675795738646) (lf 106115691389105) (lf 106115691389105)) (lf 2007251) (lf 131950455947316)) (node (node (lf 6375596055) (lf 1035947767908483124) (lf 6375596055) (lf 6375596055)) (node (lf 1974477) (lf 134706147213380) (lf 1974477) (lf 1974477)) (lf 3162383) (lf 116557293273172)) (node (node (lf 1035927981531652230) (lf 1080976068271767610) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1558295504352788506) (lf 6494001601647080685604) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445) (lf 1080949679992553500)))) (node (node (node (node (lf 1335429) (lf 8412724189696705167388) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1117012562409111610) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332690034775) (lf 999900283486847014) (lf 53332690034775) (lf 53332690034775)) (lf 3440993)) (node (node (lf 1187975) (lf 125352782102568) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 9150666042126304673878) (lf 101717107859607) (lf 101717107859607)) (lf 136355549855972) (lf 117656804573224)) (node (node (lf 12416376981) (lf 117653516009524) (lf 12416376981) (lf 12416376981)) (node (lf 11953940561512599404548) (lf 134702523777060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16712130791) (lf 105562176487482)) (node (node (lf 12953329823) (lf 918834384642457654) (lf 12953329823) (lf 12953329823)) (node (lf 14430134419) (lf 122052099637256) (lf 14430134419) (lf 14430134419)) (lf 3244321) (lf 136348502573176))) (node (node (node (lf 4630618117) (lf 1008900880973791272) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 136347898544186) (lf 4228243499) (lf 4228243499)) (node (lf 8265145767599913156766) (lf 104465953390654) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3441009)) (node (node (lf 2214731789) (lf 8412535047308448284716) (lf 2214731789) (lf 2214731789)) (node (lf 34638576050203) (lf 134700509380616) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574823) (lf 94566456066055)) (node (node (lf 8043492070650799079562) (lf 1116998268757737524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1679437) (lf 1103503965637296166) (lf 1679437) (lf 1679437)) (lf 1941725) (lf 125351036928011)) (node (node (lf 87650737709102135901454371) (lf 9150503894947532996662) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1761367) (lf 828753600967917590) (lf 1761367) (lf 1761367)) (lf 3244337) (lf 8855211860285916020764))) (node (node (node (lf 1188972292462395396) (lf 8456142888) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695688745) (lf 1026926276613275712) (lf 62125695688745) (lf 62125695688745)) (lf 6778806307) (lf 3187075)) (node (node (lf 10403094675) (lf 8855355984270085161004) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 134699570364428) (lf 69823216705591) (lf 69823216705591)) (lf 16175194289) (lf 117657073008692)) (node (node (lf 990879889489084564) (lf 1080980466318344244) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7449862223) (lf 16443179076) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 1008911878976176192)) (node (node (lf 125355399856260) (lf 981890277923356730) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526426882133) (lf 7010483408616565243930) (lf 66526426882133) (lf 66526426882133)) (lf 3162439) (lf 7896026204447548293148))) (node (node (node (lf 112710479126669) (lf 954868679756480552) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 8412724220483030745172) (lf 3959873587) (lf 3959873587)) (lf 1099008066820260004) (lf 85765799510023)) (node (node (lf 117108525670547) (lf 1080958477025542188) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272048) (lf 134700241453078) (lf 106115624272048) (lf 106115624272048)) (lf 2023603) (lf 136347495333899)) (node (node (lf 12819112095) (lf 1026943867054456884) (lf 12819112095) (lf 12819112095)) (node (lf 1843345) (lf 134703731114058) (lf 1843345) (lf 1843345)) (lf 3326223) (lf 1035945571099918422)) (node (node (lf 26940786647049) (lf 981901273039798330) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610245001371) (lf 6494019616045590200356) (lf 122610245001371) (lf 122610245001371)) (lf 3490133) (lf 7896071240443822080028)))) (node (node (node (node (lf 1204363) (lf 8486529180390187106332) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1080987063388209210) (lf 130303739076749) (lf 130303739076749)) (node (lf 69825498701903) (lf 999890383050162214) (lf 69825498701903) (lf 69825498701903)) (lf 3391845)) (node (node (lf 1302667) (lf 864785690750517292) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 9150593986731289870426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 130857723052202) (lf 9060728872)) (node (node (lf 10738647188) (lf 126450682773556) (lf 10738647188) (lf 10738647188)) (node (lf 12027736550504384708614) (lf 1103492970386636836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781943) (lf 112155286781963)) (node (node (lf 106113677893777) (lf 1026920777309962294) (lf 106113677893777) (lf 106113677893777)) (node (lf 1744981) (lf 855760900920426508) (lf 1744981) (lf 1744981)) (lf 3211559) (lf 963856087935942684))) (node (node (node (lf 11074117765) (lf 100059182432296) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 8265060184905422045248) (lf 7449600047) (lf 7449600047)) (node (lf 1004422578034032798) (lf 104459510792254) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539313)) (node (node (lf 3288604689) (lf 918828887084318764) (lf 3288604689) (lf 3288604689)) (node (lf 483373) (lf 134701985955848) (lf 483373) (lf 483373)) (lf 110621361578709332299202606) (lf 3892740107)) (node (node (lf 18143888236565) (lf 981896874993221684) (lf 18143888236565) (lf 18143888236565)) (node (lf 1495237412451287052) (lf 134701583482922) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1720444884563640382) (lf 131948912001031)) (node (node (lf 15235063971) (lf 8412679167994082541622) (lf 15235063971) (lf 15235063971)) (node (lf 48934106488855) (lf 7010555464011580047382) (lf 48934106488855) (lf 48934106488855)) (lf 3473717) (lf 864776894657495068))) (node (node (node (lf 221195) (lf 100064014286888) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 7896161338824648720460) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1876195) (lf 3383707)) (node (node (lf 14161207443) (lf 8855392013067104190508) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 1103478675661520916) (lf 106115691372703) (lf 106115691372703)) (lf 974931) (lf 123154362794036)) (node (node (lf 1302559) (lf 1008923970718318644) (lf 1302559) (lf 1302559)) (node (lf 14966972619) (lf 134705074077790) (lf 14966972619) (lf 14966972619)) (lf 3211529) (lf 1116998270033264704)) (node (node (lf 88858040197222780681601030) (lf 1080969471201902650) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1549291054346977364) (lf 101165405241370) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3293511) (lf 864776894657544220))) (node (node (node (lf 112711552966797) (lf 963886874261880872) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187605) (lf 1026937271729553492) (lf 3557187605) (lf 3557187605)) (lf 13208400242012121219110) (lf 954848891969896476)) (node (node (lf 954848892909928580) (lf 918834384642424884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 134702523695130) (lf 1597507) (lf 1597507)) (lf 2040053) (lf 8456142859)) (node (node (lf 14966579355) (lf 123153758814260) (lf 14966579355) (lf 14966579355)) (node (lf 1728595) (lf 855768595756695560) (lf 1728595) (lf 1728595)) (lf 3162391) (lf 1117012563415990362)) (node (node (lf 10994466657705893576714) (lf 1080980466318344250) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990912328639266970) (lf 792723700276658212) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227993) (lf 8486421093999130017820))))) (node (node (node (node (node (lf 286739) (lf 8855392004271011168284) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1035945568885194810) (lf 1417261) (lf 1417261)) (node (lf 15101305045) (lf 792724798580326438) (lf 15101305045) (lf 15101305045)) (lf 3440987)) (node (node (lf 253969) (lf 1008923970718318632) (lf 253969) (lf 253969)) (node (lf 11437260579116744491030) (lf 8412724221582542372950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892581) (lf 85770362912779)) (node (node (lf 10256777031044682629126) (lf 1035927976698888244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 1103486373048336416) (lf 15235375299) (lf 15235375299)) (lf 8121147495) (lf 954863185889493046)) (node (node (lf 35736342749213) (lf 1080990361923141684) (lf 35736342749213) (lf 35736342749213)) (node (lf 6107619411) (lf 101166881308680) (lf 6107619411) (lf 6107619411)) (lf 3326231) (lf 1080989263955099748))) (node (node (node (lf 7158066364012550996100) (lf 1116978477951549468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 1117018059967332410) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123710025195727) (lf 855785096081817648) (lf 123710025195727) (lf 123710025195727)) (lf 3424615)) (node (node (lf 1695879) (lf 1008900880973856812) (lf 1695879) (lf 1695879)) (node (lf 136902151184567) (lf 1026943868799320160) (lf 136902151184567) (lf 136902151184567)) (lf 1941677) (lf 94567328596012)) (node (node (lf 1269787) (lf 954868679756480564) (lf 1269787) (lf 1269787)) (node (lf 13893214411) (lf 1103478676869480486) (lf 13893214411) (lf 13893214411)) (lf 25233924214) (lf 117656804573242)) (node (node (lf 123708011454609) (lf 7527136373262611120182) (lf 123708011454609) (lf 123708011454609)) (node (lf 1531272257522515988) (lf 999880487445512212) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408169) (lf 6715389547731715719196))) (node (node (node (lf 319495) (lf 117653515960360) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 954868682575216704) (lf 11745452199) (lf 11745452199)) (lf 193520556818464) (lf 3375481)) (node (node (lf 1319057) (lf 1035922479140782124) (lf 1319057) (lf 1319057)) (node (lf 434221) (lf 134703730999304) (lf 434221) (lf 434221)) (lf 1080995317645164718) (lf 112159514787892)) (node (node (lf 88521223397525) (lf 1117004865827602484) (lf 88521223397525) (lf 88521223397525)) (node (lf 121509793849485) (lf 1103486374122078256) (lf 121509793849485) (lf 121509793849485)) (lf 3195139) (lf 8456192007)) (node (node (lf 55528357437477) (lf 1008906380545622070) (lf 55528357437477) (lf 55528357437477)) (node (lf 135254830145746) (lf 855766398478565398) (lf 135254830145746) (lf 135254830145746)) (lf 3522871) (lf 1008892084880834588))) (node (node (node (lf 1400971) (lf 123151745237032) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 9150548943038434689100) (lf 106114751766673) (lf 106114751766673)) (lf 1859747) (lf 3539327)) (node (node (lf 46732801187861) (lf 8486511174787770613804) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015575691422) (lf 1103469879702585366) (lf 105015575691422) (lf 105015575691422)) (lf 1666396739890462770) (lf 125353654517812)) (node (node (lf 2080595991) (lf 117656200593460) (lf 2080595991) (lf 2080595991)) (node (lf 1843407) (lf 16442245188) (lf 1843407) (lf 1843407)) (lf 3178765) (lf 1080980467862077524)) (node (node (lf 819750800901554310) (lf 1008918473160097850) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1558297154224275530) (lf 855771896036704288) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391821) (lf 1008892084880883740)))) (node (node (node (node (lf 1106053) (lf 9150548916650155622428) (lf 1106053) (lf 1106053)) (node (lf 11068262641749675245580) (lf 1026940568519524410) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832803997) (lf 101166210400294) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 647215) (lf 1026943867054456872) (lf 647215) (lf 647215)) (node (lf 11437512784544503480342) (lf 8855464093750886432854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1974501) (lf 3892641799)) (node (node (lf 14429905047) (lf 105557411708980) (lf 14429905047) (lf 14429905047)) (node (lf 55531042021381) (lf 1103473179177041956) (lf 55531042021381) (lf 55531042021381)) (lf 8523800663) (lf 1080963975187660854)) (node (node (lf 10625756967207516225552) (lf 131949851967540) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295916691) (lf 104459510726664) (lf 14295916691) (lf 14295916691)) (lf 3277083) (lf 1117019160485757030))) (node (node (node (lf 4630585349) (lf 864785690750451752) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 126452293746746) (lf 4228259887) (lf 4228259887)) (node (lf 122610245099727) (lf 96762929397808) (lf 122610245099727) (lf 122610245099727)) (lf 3309935)) (node (node (lf 7600842271574581133446) (lf 1116987273641361452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228341787) (lf 1080989263351119972) (lf 4228341787) (lf 4228341787)) (lf 15906676909) (lf 1035922479140667399)) (node (node (lf 120407194837147) (lf 1026926274868150324) (lf 120407194837147) (lf 120407194837147)) (node (lf 14698537163) (lf 134701315047462) (lf 14698537163) (lf 14698537163)) (lf 136905708437688) (lf 123154362794042)) (node (node (lf 2886000675) (lf 8486367065097252634678) (lf 2886000675) (lf 2886000675)) (node (lf 134154714497172) (lf 6125057705276382412822) (lf 134154714497172) (lf 134154714497172)) (lf 3522861) (lf 8264916049926136627228))) (node (node (node (lf 9740061023700435124228) (lf 126450682724392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 963875881829974080) (lf 16040452263) (lf 16040452263)) (lf 1859683) (lf 3473785)) (node (node (lf 1812111379) (lf 7527136367765052981292) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1103466580496564236) (lf 35738356244535) (lf 35738356244535)) (lf 202317723713584) (lf 116557561364532)) (node (node (lf 121506840682637) (lf 1008922871206674484) (lf 121506840682637) (lf 121506840682637)) (node (lf 5302214727) (lf 1103503966308384816) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 954868683447631936)) (node (node (lf 125905692565637) (lf 918839882200645690) (lf 125905692565637) (lf 125905692565637)) (node (lf 135254830145686) (lf 999881586957139990) (lf 135254830145686) (lf 135254830145686)) (lf 3195205) (lf 1116978477548339228))) (node (node (node (lf 81000833945388945089052676) (lf 136347495383080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855301943827497320592) (lf 8855401042256591503444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1603336999258325028) (lf 85765396856843)) (node (node (lf 10182981059645553156100) (lf 1026915281496997932) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115691323553) (lf 134702523662358) (lf 106115691323553) (lf 106115691323553)) (lf 2007219) (lf 131948911951883)) (node (node (lf 6375858207) (lf 1080983764853276724) (lf 6375858207) (lf 6375858207)) (node (lf 1679505) (lf 16442392646) (lf 1679505) (lf 1679505)) (lf 3244303) (lf 981902375571374166)) (node (node (lf 26940786663461) (lf 1117004865827602490) (lf 26940786663461) (lf 26940786663461)) (node (lf 12765570287405265141786) (lf 828753601907441700) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391829) (lf 1116978477548388380)))) (node (node (node (node (lf 1597573) (lf 8486511165991677591580) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 119855223881786) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332690034767) (lf 1071957877524906022) (lf 53332690034767) (lf 53332690034767)) (lf 3490145)) (node (node (lf 1302673) (lf 136347898544168) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 1080981566769725526) (lf 105015642841255) (lf 105015642841255)) (lf 16040681643) (lf 123154362794024)) (node (node (lf 12416458903) (lf 119852807700532) (lf 12416458903) (lf 12416458903)) (node (lf 11953940565910645915652) (lf 1103486373316771876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712130775) (lf 105557411708939)) (node (node (lf 15100813471) (lf 954863182198292534) (lf 15100813471) (lf 15100813471)) (node (lf 14698569923) (lf 828753600296828940) (lf 14698569923) (lf 14698569923)) (lf 3277089) (lf 774704900767809564))) (node (node (node (lf 4630683653) (lf 1026915279751708712) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 7822338327135587500096) (lf 7449468971) (lf 7449468971)) (node (lf 1008928926708973726) (lf 122058139484230) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3457393)) (node (node (lf 3288473613) (lf 8855256905078282829868) (lf 3288473613) (lf 3288473613)) (node (lf 11584834533905444192282) (lf 134700912082952) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 69826572574799) (lf 100064618266676)) (node (node (lf 981870491076804746) (lf 105561572507700) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 42336231399437) (lf 1103512761730449446) (lf 42336231399437) (lf 42336231399437)) (lf 16376496348) (lf 126452897726522)) (node (node (lf 11208532131) (lf 8265096208204882935862) (lf 11208532131) (lf 11208532131)) (node (lf 52232775721031) (lf 747680006213517334) (lf 52232775721031) (lf 52232775721031)) (lf 3309873) (lf 774704906270769180))) (node (node (node (lf 1188972292932182022) (lf 100059450884136) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 62125695672361) (lf 1035933475868033088) (lf 62125695672361) (lf 62125695672361)) (lf 6913024067) (lf 3219847)) (node (node (lf 14161191059) (lf 918828890439909420) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705567) (lf 1103464382010146836) (lf 69823216705567) (lf 69823216705567)) (lf 16175194289) (lf 119855827861556)) (node (node (lf 990879889489084556) (lf 1117009263874179124) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1695947) (lf 16443179078) (lf 1695947) (lf 1695947)) (lf 3547567) (lf 1026926277217255488)) (node (node (lf 125355869642884) (lf 1008911876090232890) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526963769431) (lf 828753601236353050) (lf 66526963769431) (lf 66526963769431)) (lf 3211591) (lf 8412535038512355262492))) (node (node (node (lf 95118293049477) (lf 1008911876090232872) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 8855446078252865290324) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 85770967138332)) (node (node (lf 14295474325) (lf 1116987274044571692) (lf 14295474325) (lf 14295474325)) (node (lf 106115624272032) (lf 1103503964563554326) (lf 106115624272032) (lf 106115624272032)) (lf 1859795) (lf 136348770959412)) (node (node (lf 14966595743) (lf 1035951066443415604) (lf 14966595743) (lf 14966595743)) (node (lf 1974417) (lf 134705073340504) (lf 1974417) (lf 1974417)) (lf 3178773) (lf 1080981567373705302)) (node (node (lf 1333091880732508196) (lf 1008922871206674490) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 999920078253867210) (lf 7010528450110397169700) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359063) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335435) (lf 9150611967044938924060) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 1117015860944044090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69825498701855) (lf 999890383050309670) (lf 69825498701855) (lf 69825498701855)) (lf 3424613)) (node (node (lf 1433739) (lf 918828887084269612) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 1026940570264436826) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 129757540335786) (lf 94567060111404)) (node (node (lf 101165808402580) (lf 131948912001076) (lf 101165808402580) (lf 101165808402580)) (node (lf 12027736550504854511622) (lf 134701180977188) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16577650871) (lf 112159514787898)) (node (node (lf 123705863938193) (lf 1035927976698921014) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933972369429) (lf 999876089399148556) (lf 48933972369429) (lf 48933972369429)) (lf 3227943) (lf 1008892084880736284))) (node (node (node (lf 11074183301) (lf 3892740136) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 8486421113790339317824) (lf 11879702699) (lf 11879702699)) (node (lf 1843297) (lf 999903577189695550) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 10805715085) (lf 954857684640153644) (lf 10805715085) (lf 10805715085)) (node (lf 483357) (lf 16443179016) (lf 483357) (lf 483357)) (lf 16175194319) (lf 9328607284)) (node (node (lf 18143888236557) (lf 1008918473160097844) (lf 18143888236557) (lf 18143888236557)) (node (lf 182524098150412) (lf 1103492970789290026) (lf 182524098150412) (lf 182524098150412)) (lf 1720444884563509310) (lf 131948912001035)) (node (node (lf 11476983971) (lf 963870384271835190) (lf 11476983971) (lf 11476983971)) (node (lf 47834326425623) (lf 792716003695263766) (lf 47834326425623) (lf 47834326425623)) (lf 3506485) (lf 918820090991247388))) (node (node (node (lf 352267) (lf 105557411708968) (lf 352267) (lf 352267)) (node (lf 91882494649641645491191824) (lf 8265096220299510841420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1892579) (lf 3408255)) (node (node (lf 14161240211) (lf 954857687458938924) (lf 14161240211) (lf 14161240211)) (node (lf 864796144030826654) (lf 134702523645972) (lf 864796144030826654) (lf 864796144030826654)) (lf 974899) (lf 123154631229492)) (node (node (lf 2214846491) (lf 1026938369496236084) (lf 2214846491) (lf 2214846491)) (node (lf 16040714443) (lf 134706147819630) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 105562176995392)) (node (node (lf 88859811084653856798556166) (lf 1116998268757737530) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1549304248486510676) (lf 855768596159643674) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3342663) (lf 918820090991296540))) (node (node (node (lf 6346382602072256233604) (lf 1008922871206674472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3557072917) (lf 1035944470984310868) (lf 3557072917) (lf 3557072917)) (lf 13208400238163494748198) (lf 963856091224653852)) (node (node (lf 1237015) (lf 954863182198259764) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1103472079396962336) (lf 4765294659) (lf 4765294659)) (lf 2007269) (lf 9329164340)) (node (node (lf 12819095703) (lf 1035953265466703924) (lf 12819095703) (lf 12819095703)) (node (lf 5839167571) (lf 101166075904008) (lf 5839167571) (lf 5839167571)) (lf 3211543) (lf 119855828156506)) (node (node (lf 11745468587) (lf 1117009263874179130) (lf 11745468587) (lf 11745468587)) (node (lf 15101305051) (lf 999889283538681892) (lf 15101305051) (lf 15101305051)) (lf 3277145) (lf 7896161312436369653788))))))
set_option maxRecDepth 524288 in
private def p21670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca002c0490009188602d8ce8800f0584003461f80b632f2027c043009d015602180548257017409541dd808e0772038c05b00e107f602f81fc825b0174096431d80920c7218dc049063501b602d806c864b0184192431980920c6218fc049063d078602381e083cb011c0f241df808e077a0f1c04703c5042e022810a820f01140834109808a0422082c04502090c8e030832280df016c03746198c9a190a30bc64d0c4d17e632685f88b8b19342e245fd8c9a187a2f3c6590bcd152632285488bc319142fe457b8c8a15ea2b6c6550ad9150e32a85428b9b19542f045af8b9a16ba307c6190c2d182e30c860a8beb18642fa45eb8c3217aa306c6390c5117a631c85e88c0318e431044e78cba139a0dac65d0369172e2e586008ba7172c2e945ff8c1e18ba2e7c62d0c19166631685fe8b2f18b42cb45478cae151a2a5c6570b9d139e31f84e6836b16640da400d8a9600322a4c5490019151e2a3800c8a87150c0064cb781a2011465b4d2182be348266ac04d19a9327628b8c9c866701a4199408380c6020a0f3c04d03cd07ae02681ea83d301340f441ed809a07b2102c067040931660338c588223012c088408180c6020203fc06300fd0216031808488eb13fc23a43b38a020eca1d7c501075d0eae28083aa876314041d8452f89fa14ba09ac065026904ce0328132826f019409b4d2384a23312690c05d019e04f40954d1f88ca009a68ec4b10441346e11780bd05d60972672c169008e0a146724437889610da68cc4a70445162632a85889a2f016c05b820d006601b268ac06502fa3432689c1c918ad34160db824f009a3412688c173015d343e0db81d49a1b0324685c359015d34260cc82fa9a0f0bac0c54d05890607a2681c0af018203140ad4d018baa156a66cccd9031d178e2eb86570bc515c6033823f015d02460488571020d33fe14c82e699fb030467dc04d048202ba67cc1a505f10dbe1b780ae997b00a40384cb9836e085c65c45758aea0242659c0d301f915b62b680908c83196432084e690af0b4442b40578086015a2d1c04303e200b402745858abe16d2003c0b903e608b4003405180860142003c0430b0a183c2d181dd000e000c65945858086158c2c28cbc99ef025c0548cd699eb090c66345d18c8a1742679c1b90445177e2e585de99e300f410a8cef83720742676c1b70b1d33ae15d8a2499d3010c059806d00a2339e2af856a99cb03440824a17942e0aec4b94ce3870e10541f44ce1882a2a9a66fc381074933762d482e299b7334c32745a98c9e18e42d481f68b9319642e44cd98b02165266bc4d904e1151603180c1042e151266ac24103cd334e31c85a898db31b42224cd18cbe181632c8604999f06842264ccd888a31b4294464b8c9a192a2b9c573012117be32c85ee9997068417c4cc98a1e106c29f4cc782f60b9a32dc65d0cb632522bcc5790cae1572662c35b015d1ea615d87a899870afc46645ab8caa16aa660c2bb1161167e322859e995316542afc6450abd166e05582e68ad3195c2b4456f88da153e2738ca90c35151601e807e835f011c0d740058b36168c2a2854f0ab6177400240538ade0242002c00500a5176632285d8997f168c30785dc835f06bc0ef4cbd809e0004082425f84be02422d9c06d04ba15a432b85b2997701a41ab80ae8a9b153404845818c8a16022b8c5810c8a15ba2a6c54d0ae1097e2b9825f0b6f153c2db4005800a0c6a65cc03d03a115f632a857c994f013c0488ca70ab5163e126804d0522079a2c1c62d0b1d15362a68583020932be657859a996f059c0824cb58caa166a2c5c6570b15175632a85d48b2302f40c58091194e16422d0c5830c5a1682659c105009e32c62be8caf8caa156a656c5931957195c2bc4ca98cba18fa0ebc54f0b45074e0e9801503ad04e603280d9027116c612e80910b62329e32a856c994b013412681b703cd18de33184cd0aa7154c31b45518c96154431a84ca994714142ac853c9943005c01281d0993f019409c4c4d8a0a3132171c5050a4d0b8617180a905c1171e280840d0755155e2ab85c6993b14042974c79882231e22aac3a70bea14a42aa8650993732242acc5590cb53266087829e992f038408e4c958a0a14fa649c6490b7719642dd45598ab2191c2944c91818e06a2153c51909fa0a9c2974c8f918a0aec4544c8d8a0a14a2645cc65004d3226288853e8b8319742e04c87888617bc32c8612990b03dc0aa43ad8a020e2420780f70759320e1c083a69903100c29b4c7f8f620b244544c7d84e6076c14446438c86139a2f8c64d0be1180e32e860298f715442e2828a8bef19742fb426b85f209961358265015d31e60ce807502ad31de2758c5a98eb14ec639c4cb0cb619743184c718a4a31be2218c6d8c96193430a4c6b86fe0e92634c5db18cf18b42c14c65837606f427d4ba986c202ba5d3c0d7073510de1ac843697432ea45d083bd174d10de0bb8434879f091426343c9879e13cc1e44433886e02ac2194c6382ee112c630c3590871317e2588c5d89da316e208853698b306fc1024c578a4e11b462ac6490c3b196430e4c5389da12c4628c4090a6d0d9e1b38375015d313e282848509663136293853d0c8e29de32e865a94df29bc53b83d5151129be1eb83d914dd312e285852898930e341c78026988f1054622c38707cd) (ReplayFast.packedGroup 6 0x3324332860f1afe14dc303c40f0e6e244a2fcc5f308f20b0416287bb0586226c6d085151b2a140c274840b03361cec29b84131afd11e62f98da1121e11e431b89d688f30b1c45d82c90fba14644c982730a2e274c28a8d950a0613a420d84790a7619943078da30a6e12ac6ce89dc88f3145c4e9841b0a0613c427484b3096a277425584990a6e0c84207840513a227541bf83d3188e181c2fc84790c31368e20789d10e6f0f4c22146378be6243c16388bb05921f746d085151b2a13a42058537095636a22f9c5170a06038439b85f30c6e36846d18da505920b043ee89d313ba03dc25a89d11b5e36ac4eb4daf9a72106c2f68dad94ee14ea6d5c7370be618dc6d08da31b4a0b046d4c9dd096a0b243ee850303361cec6d3c41318e936966d185f30c6e368439b80e10a32145c28184e9122a23e448f890f05a612d416182c50a7a226c3dd865f01ee17bc4898d3906fe24641d4840b0a6e12c42578911061a246a6d1c5f30c6e368407085190a2e13a46d1891511f2243c16982c3058a226c3dd84ab01ee14dc489840b120e24626d1c5f30c6e368439b80e10a32145c28184e905920b1c16087dd1176264c4e980f7095609cc4e8853706fe101420589d513ae105469c83d30bda29dc2fb84e70a7611e623c83c29b43278416089229203248c16388cc8c6f24040cc82ab05ee146431b49018be61cdc48082c918421f9c6cdc5170fc61fc420d8503092636743f64c21855614646104901855617cc07085190a2e248c48a89011226366c48c8c21834a0bdc17d824305ce05fc0d282ab024524062f986bf0d760aac39b8901184135fe2558d9d123d308628b89151246246420d85031b3a124c48f45f38e6e146428b850309e20afc15d8da1055617cc07b87d10ce21f0c3dc866d05aa09d448087c70836332432f8605184214d420087c5070e311c320832108a21f2424c848d096631d43e64c2189e60eaa480c1a5080e35fa2f9c7371b420aac15d82bf01c2146428b85f30fa21f0c3dc87c105aa241c3e381a505ee18de17d824305ce05fc09145f38e6e368415582bd0576038428c85170a06066417b82fb059a090c12982e70156060c39d863704d2368c2f988ff121a241c48045f38a2e0aec15e82cd0be618de45388a31142241c45845f384a6090c16685190a2e145428182690c8a07b42f989670c6e258a2f9c5031b4617cc6104da392fa25e431bc4b50c6e14f22f9c9071a72263c6bd85f2984325644a78955108a106c6104da1857a0aec15f82b901c2146428b850309d2227447d87bd126e24a416a80f7124e241c496840b033614dc22684ab0826367e4998d9d896a31d26cdc90707a6106c69c82cd0bde0bdc309818508893666228846c9a730dfc1e983a69843076c25a8c20920f0dfc69c456f88a215ba39bc5190a2e145448387369b2f0f4c20d8cc9088a363e3078664920f0aec15f82b901c224c44c589610f96241c155819901ee0b5417b82fb12a6090c1bf82e703061cec4bb8d3987a633241d385f18be2198239dc40b08991cde28a891d05920b043f589db05561cdc28a8517140e28bc0708503033203dc17b89fb059a0dfc1d385ed14ee34e429f47378a2a1cdc39d8d8f123a286c16482c10fd6276c0cc840b055635fa6cac519123a0b2416087eb13b6364e0cc82ab1b230bdc17d824305ce05fc08f4d398a2e281c51784f30826108420d8a1114360ffc1fc8d390899363e6c88a2d07b20f5c4fd8a07075a363a6c8c517140e0f4c4fd8d9101ee363a6c8c4f30762103c6c7c91d05921faa6c6c4070a6d362e20383aa9b130e441fc4d8787160eaa6c2c4a10a6d360e061837a9b030aac2974d7f889a0bec69582f69afb129c29b4d7b8aa613426bcc419088935c62008d709aef17bc30e846b09c20e9219ec30d06790fbe21083ee9aeb0dfc2f783a49ae713fc29b4d7187160ec26b7c51f053935b61c483ae9ad70e241d84d698a3e043c14e4d6788ba12626b2c1a105ed358e201832b07ed358630984429abf147c08783ca9abb10641f54d5b8c9214a230ac6130c2a17bc32583a709ba14a26acc0fb0761355e1ec83a701c2056c0c284488e7303dc1d846eb84d20be2304c6eb05761ce22f4c5e90c113556030805b0675354e67186070c9614a26a8c38107d9331e1248cc698f3104463c80af00c6055a6a7c40307f9353601f81d49a970c6c680804e9a1705dc0638d0a9a93050c0364d4789fe07526a2c45f0931350e205815a9a8300bc18d8d0100a134fe217839107ed34f6258834c8b2701b42c9818c9a7705ac14281049a7303540b8814702651976251865c9a3f119c68f4d378a0214da31fc40f0a6d086e10d863e9a6b0e041f3412b857604aa0eec1ab0b4632bc0ee4cd78192335a699c04b02fe02ba698c0511a5f339c0374d2d894a127a688c04b1a2108de11b80529a57090c0c18d0c9753060c5d44d29898e349e22f849e9a4b0e242e34d2385fe0c6268dc4bf015d33a60698110997f05fc0258d228b2715a42c94cbd86c219125d4c2511751197622e849e8cb3128424f46578b1204b232ac5a103c90d26633800c82a3030c0a883490101193627e85368c8b09442634643874603b231fc34b010518e625382208c5f129429b462d829e14da314c60f08850a861038d1a85370a6c27a82a08c4f32fc18d45b380b6)) (q (ReplayFast.packedGroup 6 0x2ecc5f683bd0d320f3436881c90ee51a7e2b7869f09260b04376469f89261d6a2b7c51306fa029404a84c904e21a6412c86c10eae09cc0e4856e8d33003c00d81d5073a029c04a804d00322fb41bd8699180a0e8c5d180fd18be1a7a381c48b17861c0c16087588e07076c1608702979b1c0c12c870e97871adc0ed86e897272e540528095001e006c249849104e207545e1869317262e260f781f117112f0e007801b03aa02540528271009a2e145f98c0903ea1a4a5c9cb8103e62e4a5d8c0a70146012c21d8da908712e4e052800f0036335c24881d517f91c862288d990a26153a34bc04b07120f32346c0a70146145c21d45a38d2a0aac2d1804d183e012c5e887210eea1a5405280a305521a5c346828505ca310234bc1f319ae30ca2d1c72117262e543ba804b179e01345dd80a7014a0254007801b0922124c66b81d5179a0dec5e08bb1005e0bfc19a80bb03e6168c34b855d07a6152c1894b9585561a525c9c6950556013439083bd183a1dd434a80a501460aa45c9868d050a0b9461f4b93809a307405281f319ae30c23bac04b172a2dec1de8b928e431a54155804b07921d4416086d08d2b1c8402583c9009a30e461b8bc3182a0ef429785150a321dd438481db0d2936a61c883cc8e43029c0518da9087518a631486648d271a4c16086888d570aec390469f8d3e07140e486aa9b67101429b46dd8e5e0aec36e471585761c525fcc1f303e22fe2640c4b11901001600281de9b6310140ad4daf8476077a2f2c40f0755023e18d808f03bd17462e885e499ff093467f4dad846202dc02943f387e6327a085c16701a2042a183c30709f536ae160891e9b4b35fc1b34d7b82ae350c6b5c0d5193d349e02586e3834a047234ccd270d3207143714d278396071c3444ce78c9218742354c938a3e13ea63dc4e30501137e26f860108da136c271852719260a0226fc5bd0c9e0a0426f8526986b05d467a4c2586560d32611c5eb0c452f9e20c83e697c312c403e822297bb01a40338d268d7f094c26645fd8bfa18d2353c06300ca06640a946a38d461afc3534bdb8bee0f125d7c1c708e52e760348065080a0fea351c2bd0d451d760d282fa8eab17d41d246a385761a8a3a7c5271af6193a398c0630022019c00f81d504491cb603180670446087c25786b88d9f018c03382690d9d1c9629a82228e0f018c03287068d7f0b1c35f47198a16149a2ffc51b079915ce2038d6a897b12f42ff85728e170b546264707881606840ab47018392076c5d746db9a8e0892367c4ab04451ae6008801f03a919ee14586718bda149a329cc7b0cc1187e14585ed8aae194a00ec01d0cf60afc15d867085bf10641f442b397c22f9c09f8b9c813b00a40288ce70c3d007633d801d013a044438c870105661c1c380801d013a04441d6867b013e018c03282df03321c2c0a9815701c210142f682bb0d7117b6034806704ea142c15d86cf0dbe1b6c1c083d9074e17b4273844f093d0ace159819905ed1c1e03180650a6a055c089815885671c941d6806700ca1c2c3838c2305662f6a385c06300ca102c0cd81568e0f1c2c1ec874f059e1c1a385c755059e1c2a392c06700ca2f7461282b518691c660318065022e04540a94701803a0274088867b0e02066408b8da905721d72380c01d013a0444031806502a604546d482bb0ded19ee00e809d02221c6408a867b1b521d1233dcda50cf6007404e87190226038408883ad0e4a1c0403180650a16055c202840b0e5a1cc41c083d90aa91c666d2867b00c601940a981990e320b0435f4da98a2e14ba6d2c2c90d7d368e12381bf03d1368621d809706f5367e0bd81329b3b143429e4d9b82ea02ba6cbc177015d365611f82111b2706e4102465b8cb6191a6c8c47318ab31542934d7f80960f22695c4cd0aa6193a147c5cb0ac90a1e14384df051d190e01b864299eb019c12480ae9937129424d4579874601442bc80ec86970d2c04184ab06f5024602280908e7708ac0d6820903f91cde0bc80d90221185630a84428c33030404145f985aa326a2f9c41100fa056a23cc5190be611e415f82bb0bf2186467a8d930f8d186615e82bb057e0ae427487bd113a24b4303c40b1af917e628c85f308f20ae415f82bb057a17e428b85150a0613a42798607126224a43de88fb113a106c16a8cc90cca183c30c85370956367a30cc40f0e6e249a303c2bd05760afc15586190c0e1e9230cc2ab05720afc15d85f91b261f2c3e187b905aa332433185530c320bec0c28d97075e1f0230cc25304d218643e645f9926e364c3e844798be6146423c8d2b05921cec2fc8d930fe134ae28c85f308f233d449185f9123133d615581a51b21308612182e68e7711e42f985190592364c61087e68c6f34ac17d4607833236422fcc5f9059211e428a85f31b2a14646c98d9a8bf311e415585150be6365428b850309e6245420d85f90c0e1eec165889b0e760bd41348637123e18c425a8dac8e771eec165889b059a332433185530c6e0bec0c28d97075e244a31bc25304d2247c30cc4b50999181e20d819905ee0b3466486650c1e181a2fcc5f30a2e245420d8479055614546ca85190a0613a429b8d7f11360b2c3dd819905ee0bec67a815488f314542f98d950a32145c28184e91b4211e416182c50582226c3dd891511f20b4c2fc89190836) (q (ReplayFast.packedGroup 6 0xdbe1b1836e873700941cd4d538a12354a749c0ab06f53a4612b84cc9d1f0e4c27d4e8d9956175a745c41b1c093a26327860d08f93a1e20984429ceb049c73a4d69854a35a22f4c5e906712e4e0878b9285bf0e0416f4d2b84ae34aa3b8c5110ee13a16139850b05113a0e283898a9d0314142858507139539fe2888c74995b32b44b9841512cd32b620d841912b503b60768cad031938c620a8e31188d39c62078e7091c70b1c471463b8c7618d273ec4210e9934ae69582e29cf712d42654e7988360f5c2ac4e7798ca07421f6c12707d939d60c281549ce7038426f4e7181ee0eca541c419150520d60e581c9106939be28e846309f539b60e581c9107139ae2108419151539a616587d0950f10845434e67838e2152732c51b09f5223e0e2888e9cc710041c58e61807e0ec272fc1cb11011d566378c8c8c471d54311482f8396072441747b185921ec272ec30d1aed22060e288809cb7228416587c09cb3072441d4e5785961ee272ac41b0a75394e16587ca8f930b2c3e44e5188a2141c62b44e784e6144c2734e4f87b225da726c2c10f91392e2838526860f0c141834e4987aa0f645434e47858e1eb23d8c2c70f61391601e80808c97192c3304e438a12293a720c2c9100938fe55283d3152138f61868c6a9c770f544054e398d9a0aec3914e379c6e19e616482bb0cf138de33782bf0d7938d628d84849c1310841f347f98ff23822541c41b150535662068d5893eb0aec4fa4e3385762772718c6051ac1355e03e8d569c5f0ae448e4e2d923224b615c892c9c570aec4ff4e2985820aec4eb4e278576277a4f0c2bb13c1389616089d585762752711c917057224aa710c19905f1387e13982809aaf0f6429584110c9219442f7860f1aad387615f87c49c37146c1e34e198bea188a70bce051bbf377c3304e15821e0f22325c64b1919384e25a8ca29c2305e4707c0d90269383627283a69c1703fc1e447f985920b043fc4e098f9e0b1449a4e078c92149a6f0c6490a551fee3fd8de09c0b143425a853a9c070b244104e01839236626ffcd99099a07bc23e4dfd819209c23fdc2c905821fea6fdc38117cd37e61ca84fa9bef0b343b24df59aee19226f9c4190ec937c600b81d499d333a40914def84ce089a6f6cde91bd70aec16089d09bd3244c6f3c2b9124d379615c89228cb7196c2944de3883611126f0c7d1058a24da6efc64b05c5367625a8d9c9bbb05c40574ddb8a0a315a3dec7dd0f791fce6ed82c905821fca6edc7c1058a249a6ecc91f057e1f3233ec2c90cf9375e6e98dd585920aec3f34dd39232374615f87c69b9f372c6e6c2bb05921f826e5c7c1057e244a3eec2c105920aec3ee4dc9890a12526e3c5050a1624326e2c91b057e1f223decdc10f79370e1ec83d312c9370616282b90f751ef63de82bf121d35ee2058d7a8bf314442fc4593816a164a2d9c0b70b652e5605e8b948db714c436d4dbf8722357a6d6c05b1b59368605c818c80e30d646d04033806601c2612c40318490d2e061834a9a9300c46a443ef870e0fba310c0290c41339e1208ce698db05f46364dbd82fa2f0a67fc17f19fd086e061821a9acf128c6b340df82fa037a0a8c03b02a131661238c58800b11ec0024dbb86c2092c057473987161ce238bc2c105761c5a345c25305f118f60d2844c8c77192c29345eb839211b2107c4a10dde083c25386a104ae1a2a107c20f09421bba2d7c5eb0c75083e345805b00be129c25186a10dca071c10785af0c7a13426dcc1c71b3136de12081ec9b6b008400981d483d706dc0f54daf8176001214fc4f9053d36a617f831c99d333a4092400b81860212002c00b00090fce01f80fc81bf037c1f947ab8f561ec418687ac9b3f14d410082249a97118c0134a2793060aec51345598a0a15626a0c293198d339e24181ec98db0d741fa843898bf12942328329093130c66188c5f0f4a07243d84c5f838a071c3e44c318f2e1e840e587988eb7102c3ad4771896a14f433085c50c2e0a24271847c8ec7141c2288ce70a4d1d863b8876307ae1d823b8c3d907aa1dc2603c47b1b5d3016208815a972b050c5ca45598ab214ea0ebc1d703bd2fb6037813b1b3d2f361f1843497870fd409a4bb3814a02541364ba382da0f040834b95841a01b25c9c51f05451e3626984c6800f0a140034071841a01c23c0c64f0a551dce2848528800302ec0f9822d0ada02442ad8001009d08ce164867e835f08cc0d741dd83e207723b2c65b05c51d6e255853683670aec3a041b1836606c427347598b7a334c0fc44f189ee13c41e647578de61d4e16486808e9b141429d472186561262387cc6d0a551c0e18183228d3f100429b400b8016000c6a5469788a211aa34ac26905f51a4e25785368d1b09cc39045a385fe35022b7c6950b462e541548b930d261c0c248856f0d3e003c00d81d50d261a3405380a50146013466b84930d2e10d41c5870f0ecd1a5e34b874d05821b2a34fc491001e006c0ea80a7014a0254026849304e21a7c1bd85c70e1f1d34365876504b207245f6469f814e02543b386998b8e0dea2b7c6930d1a012c2b78699079a124c3c083d30eed1a6634686930ade1c0c248849309161c3c34f878c8adf1c0c24880a5012a012c26482710d322f3412c875307a61d441e6848b0ade1d6234cc00f00360754026804b180e) (ReplayFast.packedGroup 6 0x2f4461c811917d602e42c587490472001c0ee8c3317fe074410382170c422e7a2c5c41b0cb6241c3b4412b82561c04368412b8e2619f405380a3087619b4095856f0d3504ae33682c90a1e1b741eb804d183e012c5e88c43077e1a6433680a3003203dc09a8be302ce034465b857f0b1604aa336c56f0dba1bcc1eb86d701ee19b236bc6d70146006409d813517c604a435d4713814e028c21d838b08020fe405180190bca04ca384c7270da106ce0d986c18e121c54360470985820ae435d46cb8ea20b4c384462785821d4230ac3530356189a119c321093106ce38986cb0c2a06cc36e83d709e61d842f282328e9301340258c1f050a2f42389c7130dba1d240d94677859219da3a9c12919c51d262818c708e4f0aec39347138d9618543a487130ef51d2636e841b0e5e1b2a342c2c90d091cbe15d87488e270aec397470181ee08ca374c27505110f0e1bf83c28d9706cc36e86150da20f5c05380a308761bec20d86cb009a30740258bcf0cb630dc14282a50d6d1b2e36e86150da21bec20d80a7014610ec0d983d7009a307c28186ab0dd2147435b8699077e012c5e846ab88f6156234cc65b050a14b65ed87728367185436e81b30de61b442b7841b0df5062e05c818b0a2b32a402841b38a2a06cc30a852c8cfb1b743bf841b08321dba296c5190146006400782ab19d237fc29645158c2a1b74026804b0d3215bc28c85150cfa1b2c20d86ab0f221a740ed8bb717711b2e3bd8419180e1dba355c04d08360f041dc87910d3a076c60d46998d32012c090869b81ee1d4a34cc69b0c2a1de4007801b0d561a64244848f0f1e1e240ea81c90e02076c3654701809a2fc41de8bf28d970a94388469989e6029c04a86988d5713cc05380950d561c442e3837b009a012c007801b0912123c3c7878903aa1c02355c6dd014e0294051804d009614743c7843b0d562eec5bd8bcf08f607cc5e98bc109aa131a355c79508361de233ec70908361c4a30ac615014e028c6bf8c070871185628f85170dba35fc20986150d6e1bcc37d86cb07b2196c16a86ba8c2b1b74786867d1afe104c025811d01c21aac1ec86148cfb35fc0c284130a0633340cc867c999b0f646664f0d8a2e06ca6ffc19901f918ee31d84cc976f0edc5db4d75991a35d4324466188a2197c33086630c3a185c2a98dfe8f070ed43b0876907a61e0a5cac03117293b1e03e8ec69d7b0b046e04033816e00ca612c4a51849352605a8d489b0f101475e4c078802361a2a6c0450a99189e23d8627180d000e027800303bd3c2e1338263015d3c2630e84728d17149c32785530d161342783c4b309953c160638cc4834f069c17c4f03821e0482780c41919113b7610882f89bdf01cc6f74c59893631642424edb80c601a41a64ecf9db63b721fec40507f93ade2c5855c9a8706846a14e6b87020ea21feceb707fa34fc0be80ae953b0e2c1c78c9e950b39ac5428a9c94b73b3c52d4eff82ea054a77ec2b905a623e2747c51f1d1d3bee15c889a9df30aec4f84df98a3637e277bcedb19253bd61ac843a9de70aec4e94ef185820ae4161889a9ddf0b3c4864ebd82623af2649c391192508fe11f824509353bb60bd8c9e99830d5c1994b87858e2e1a50ac2bd198125c64b882bb14293bae06681069dd309a41134ee789b20be2182c3050665379617382f893c327841608de48f1b11743c64739881e1ce2772c10f193235bc12681e89dc705240a581249d9f28d416789cc97f30cc46b34b7f825e0fe230fc5050c3e32324d8c51d1db613ea43dcecf1361217e50f841b14112176015805090b3217443882cf10f5215e42f885710b11e163c28b7f17f22fba493c92705762742770c94f1dbf0aec4fb4edd8a3e37e276dc2771db52e1e15d88c28f0b1e145c3478d8f1a126a76dc279004d217e16982d510bd277e12781e8874b13741d249b193be0b544d84a8588362a123c2c1f503de2e0a0c8c12f032205523bfc7850efe10543bd4ed98eda0f4c3bd43958a3e0e5413c84fa9d773aec15c82c1107d3aee75d88409daf056c0ac8191193d3b562098dde9da738ac4ab4c998a3e3262766cecd14013b4651a82bb1321389e087829a93330b4416989988a5b14b428b811102412e1e6018bf9170d24d649a82c10572248249ace2712693b3e16982d113453b3615d89589d97101409783fc93c3278449b4ec982ee10ea763c4111a793b161ad84c69d6f10141fb469185761a42397c72f08361c9a3c6c48708ba129c24f835f0f1a3adc22e84a7093e0d7c04c84c1048a2f841bd4ec38576279a760c2bb14413afe03981569d7b0e641fc4e838a4e0b8c7414a31857628c275dc2bb10bd3ae647d82d5121d3ade27f86069bbf377c3a64eb585822912759c40b0a6d3ac6039826704453abe1d6896686870d0c29b4ead84860b92000cc2b178e2e3c60c804502da0002755c2c712913aa620783b09a970f5c53644618a3613ec2308d4a9d4f0f54546465b8a0a196a3c0c78108d9192e3258cc897b72f6c3234d5387ae354a41dc855058e20ea752c2c712b13a8e1c984611cc9334620c82df19a232223c0c6010f013a8647282c712e93a7e163897c9d3b049c0aa4e6791de0b1c4c24e599cb20b1c7334e599cb222c274dc3d31c79238e471896e9d3313741f44e978bfa134223ec1db08f93a5608a811702a9)))) (q (q (ReplayFast.packedGroup 6 0x19c4145828d059a07640ed82f90856006c40b81d31c6a2ee478547f58b5e0e7c26a80e707461e745ed8bbf0a1607246c845af81c2049408e810f054a16bc16087f48b5f038409282a5023a043c26a84fd0b5e0f64403c2c1149916be0708125054a047408784d5074609fc299815b00d629241b584ff100e22245328a4b06e62a3c12c84d10b5e0cfa403c7d5058228e23eac33f184611ca1cfc4d501ce038408e81250a660e7c39b8e950fa910ae27e82ad05f2043400e804b0a6613ac22680c90856343467d82451c6a201a5e9c21703a5006e55c8aff00362c5a1cfc4fd073e0f6415d89a2873f038409284fd055a0474086801d00960e7c2eec533089a0d642ee49c583e600121cfc39f074613fc27e89c3138a2f4c4e344d581c2047409284d5186e30bc28082bb132d30be280810f185d30de280894b021e23fa26ac4e909fa140427684d51296255c1e3850b0826149c3238a7712b2325416a891289ab135427e85011c55135613980e1023a03fc28585270c9e191c2a985c1051a0a2c16684d4983730dc27f8501183620ca61bc4ff0a02397a26ac283024a047429984e90a0213b416482c709aa0f1c39b8e950ffd135627e812505060ab417c81d9023a0074025818109aa30cc28086eb1066076c46d4c3389fe13f424a480789fe13f4132849489ab094c27584e90a0212142598361048a13542668a6b100d18461668610985f0a9475a4bd185f20ab22eec37506e617745e84c1f817201422eec4ff09d613f424a85dd05f233ec1228e348bbb13fc27584e909fa17741268dc894db13fc280887d14da07244a54c1d8baa17ea60dc1c911b12ffe0e388a097e313fc2808a7510fe07244a74beb855e0fa25e9c5050c4e381a40fcd0103a1067e13f8e5082ef2f440bb819f103d153e2a7846a903f2f4c05745dd975209446d241d78bba06ac11681d683bf06ac11681de900b13fc27e8805103d2f8e4ae8a49858229225edc4fd17b52efe27f8bbf12bd065e2998197030611325edc96509fa140453880e7101d162e5e084e909da162a0bbc4e909da05dc0b983ca97a710ac6d24bd1978214cc226842d06cd2f3e3408aa6900b13fc280880507b220525e0c4e909da012c1e64bbf81ce20325ddc84b01ce1e7a5dcc361078d29ae2998d02948b11442838d12812b00dc04a480b8a02202c4ae80e714d51fd62808a451252039c3fa4bb7877a0ee45b84ba1894e117c24d447d8a2611f25cfc0d51b792dee1908d448c7f140431f4ad18e121212567cd771ab5295e7678026935f3a5c23945ed85aa142c37485ed05c5241e1b0835d1a8922d61c883048dd3076c3744839836e35323c9c3890d3f147c08783cc8ba3140434f432588321d32076c509082a31c2066c0cd02c203b218ac301064a174418a479187120eaa3c7c4b50a1a31d23c1c06704963c123bfc53302a9180e52b89db05aa26ba002c353000914ee20c8a770c063a6429d477d8efa2be40a18ace8efb050409e8ad08ef3224c42981cb10711dd60e281c713051dbe3b78905038a22d23b7c1c9038e22623b4c02d00a11d86014806c8ebf03440834751880e34da101c4c50406126a3a4c58504b91cbe1de83dc8ae70c0c1a7831a876300a402840dd8ae6101c092844d023a0ec4152818101ba0442393c2bb11911c5614c829505e504160b08cd902091c4e0c08c608e1306fc12381e68e030d5422140418946010236ec045008e0a3236bc4ab04410d26146869d008a0d22368c32b1a9d12de25b841d0a75093e12781ec884f109c1ab83f68d97094c26846ab821e048a325c3d70c951a76144828d02d6041a34dc35d06651a66252864c8bfb132c2fe846a8d03286416a89c2897f0d5c25f84988cff0cc41fb467d854a0664179466d85c619ae32785531cf519a61a28d828cab0f546ba4653845a36ba313c61d0bde11cc13f83a88c2314443298c888b17342c1e3457982e204ca2b7c14b0269111e0218ca6877f00ac067813d017204b475b805085cb0d4469141d1869e0c0c18c41b1866e34c20c5c44102ca3682095c0d91b79029e0158578812b0bfc1d18312809b030c1ab83450102005c199404188ba126a00dc1630315001e05d804e8003012c0038121000e029c051843b0dba0134025801b0002141404a8c8d0c8e29dc020841b1992310c60f8bd117421d2411c83bf0d5603340b5810503621952020c0070da2012c020409580021b74003804b07ae1b44020c11d05820b243a881990cfd000636e801b000e012c000804108360f4c2b78769023a35c40c2877d088e184c3028ce31ce21a040948740808306cc368812b0ef1000600d8007014e028c21d81b30dba01043bc856f083a124c33480a501460254026804b1b020aa413882e50d960002095cd810c4d010636e804d0096010420d850f0ade1dd46218c1f17a22e84335802b077e033408e818502561da46b8877d088a184c308860514ee06c46238ce319920c0c1a48ce482570efc287841b088a184c30885ef14ee06c46358cc905fe0d2469d401b800e06cc36e80a5012a012c3bd811d030a006c3ca856f1b02124c33e875f04e21a743c98d7104b23b645df83c1185d006e3bd86dd07ae1dcc328860f0891001e003872f0df5001e07080a7014610ec36e804d00960064007801b025603f409d870908361dd42b78783183e) (q (ReplayFast.packedGroup 6 0x146c50189b316fe279a4dbc2d50ec9241e1638b669167147448388b293670f5471e49078a3a121c4e18af705c6192430285ef0a3626ec5db89b707aa38f44d984a70a3a146c4dd89b706fe241c4e08ec6976f13cc2f246bf894e2e8411084b30d7d22ce45982c7120527064e083211c112dfe25289078a3613cc3688d63025e241a5b3c2bd1231241e483843a95ef3b044be4ae3830610ea568c32b1a592a96061807e94db09446cd456f81aa15ba52dc0bd14b5135e0bd8efe84df091426b826e94d7131c1af849e864f0c9c532c4a51a891cee01681f5009e156c2d5873a94b708c40294a4f88ba11d2526c4a7044d29260648a48949707cc0034a49848a331251cc5870bbe0c7a2e7cc690211108e1db82e50846173c2ed49cb87820c7a2d0c17f0221042e14281e50b42042a4e2c163045e15b20f1ccaf03c5267e1fa8c9e930701cc0ad42c3900e0af4161890e8c07180c51782cf139523de4e48a55059e28a245dc8bb135a0b544ec48bb85a60b444ce488f8c060b4c168899e90f721ec52d488998962722435c9ab05aa275a427c45108fd211e47b88e907b2237a41ac89f057622f2413cabd05d62b02405c40516fd201e16082c7057622ea11ac23517ea08bc5fb4235845608d45fd47f5829a1fd2402c3bd00090276059809c8feb00ec07e47f3909e0aec435477f800a0e7e27e8501073e1dfc1e983d712ad1dfe1cf84fd0efe2fc21cfc4ff09fa0e7c5f883d5154a0724448439f89fe13f428083d307ae0e7a3d1c3bd076e2bda3cfcaf316de2b8c5db80048eff0f544bd400980120c623bec2d105a6266a3acca0b137e0b3c5274749908220bc43c473187123992389c4ab0e611b6e04f809300c6019c13882228dab01a403386588c8b0dfc1ea83a68c23129c5ee45dd8962316a2d7cd290939162e09f818c8a8b1d64140445b88b62b4226ac19901ee17ca217c4af1ae510ae03380690cb9030611280c1010103be27f8bd2803b0d7c322401b92ae0c344a34011803e019c00880630db61a8a002c01b09fa140400280ef085e252a002c01d09d213b41e6801b000a10ac26a819910160f645ed44d5800a10ac27e880700360f645f1442b8a020b243ff81991d6906a605d805081df10ac00ec005022e151400280ef0332045c55f802b09fe14040d4810f003a162c26a81d3162a306c4228bff12a1135611482e9040e098c17a8b45049a02ec594805103e61d220d4c50112960b243ff40ef800a045c55f8173003613fc26a810f018e06a45aa83a314da03bc58a80b30176074c569821716891356002811702e613fc26a81111b6a2c542a28a6c89ab007426a8005022e2afc2d7817309fe13ac27484fd0b1602b45aa80ef016602ec5698b4509b2091467e8dc881df04ec0028117157e00ac0538051019e157457e8cab1dc603bc56982c70c4116be00281170a8b0e8c5aa44d5800a05cc00d8c90873f29ec0e488828037006c002819b034a1f7200dc01b073e10ae27484ed07990e7e002819b034a24a416287c28037001408b81a5033614045aa83a30fe50016070853309fa049408e804b09aa0e8c002801b085611340c08545055a00742ee8533089a0d6427f895f108e071c4518f0b073d1516299844d0302012c27f84eb09d213f408782a5052a257c4b288470daa24a41b9836712c609643b18961090a09145a4442b800a1354070811d09fa10ac087842f9b862572215c4d5000a006c21784fd0382038408e804b024a13a429884ed055a00742158dc3021a0f1c1ac8f0b05f2088411380c319e910ae02584e909da257408683c708561c4a217c4ff09fa10bc1ec898310a6071c457442f89fe09964258975038e229a00dc00509aa0e8c0708125023a13fc217801b04c910be27f84fd021e0a944af8dc3108e24a44ae837312c609644d7401b800a038408e804b024a14cc27e82ad003a006c226835903023c2c299844d0302012c1cfc2f9059a14cc226841309fa17744b3876512c9006e070811d09fa049400284d5074613fc00d839f12f625d4481850b1b2110ae20984fd12f610bc785897d1bee0be21cfc13b01c2047400e84fd024a0ab41d1804b09d214c427683d91b8604341e3839f0efa383c2178f0b05f23504111439f89fa214c09d84ff15862c642a2803d03aa2d240db861080370e8c27e801b0f8e0f643e7401b803a13f415680e10a66056c3bf807300ee10ac39b400589aa0e8c070811d024a14cc27e85af055a007400d815b0efe1cdc002839f00e601dc215461183e62cb2215c04b09fe13a427683c716322c245618b6719e2085c0ea80b916760be45a481b704562ea459689c516d90e7e27f826583a62c62002c11d0efe1cdc0bc80d90a66056c00e84fd024a0ab402584ff09d613a4276800505f20f1c1cf826514d633f41228e3509290e7e2178c9e851720d444788e4800b05e41738cff045209445848b2d16da2b0c5b380b903e2001200dc5af073e038408e801d09fa049415684d500961fd4086801b0bba039c145880503922eea145c4fd087e0f6440281c90f45006e27e80e700360f6415d87ee803709cc07380e1023a03fc09286110a16006c338879f05160b34215461184e613f407f85331032113421584130c22209a00dc0e1023a043413984fd024a0ab4174801d01d2039c02580ff09fe13ac27484ed0a16) (ReplayFast.packedGroup 6 0x5de00081768de700043c146ed80023c2a360c0011ded0dbe000836e8d77000461a4571800215c235bc00119e91ace0008c788d630004685469980022ea2349c0011a291a460008d0c815f0004057436780020d9a013c001004d1a360008c488d170964268462389c2187a26ec30d159e136c26e862308d51a2672e8d5a87db0724346415980fa3b1c0ac832107d91a1622f8c588737104434c402180420e6a33fce5d1bc119de00083970cfe009a339c0011a3d1916201862e8c2b0f5c638413388060cac2528d6307f631741cc813283670a4438440018d82000415580011aea06cc297454d85fe0c4a27ac2ff0c290006000868900021a42217c4f909e906262098bf681db0f5c076410383121532007c1db0ee100060078000814710645ff404b894e126a007c3730d82003c1528d74801f003c051867301fa1c3438886b70096072473940fd881613fc25185368147003c0518d75054a1b02051c2c90d6d012e69386c08033095c3a7400f801e104c3608bf70c7a2f22007c6c11a4e003c07b87570e32191c53b80190d0a1bea00ccc9505aa19dc35d400f801e192432f87190f2a322416a8740801f1b04693800f003203f420580e10b76012c379827305020b1c0e486b3085e1e22025c5ef0b761b04693800f003203f420580e100961d9c376827305020b1c32281c90d621ddc3c38bc10d25012e28586c1034a0a0c051804b0eca0b3434540a584a61d3a025c5ef0b76012c3b686fb04e60a0432281c103921dec3c584f10205028e36080a501462ecc6f24d758d82012c0d2812297931b0400c800f01fa349a5d8c3e306652aae5558bc88b5701f42d540018366012c0008bb1079135ce0438050996332c40b34d659c9611447444d418e4213dc6b14315862a35425c2c1f517092f1e5558bc68f93067475f47b18f621f2445447b58f6a0b244564d3b8e6e046a69bc40f076534c6453828b87b22282132c28b04c9340e0328ddc8e6332b4681896882130ef408445cf82da0f042e78730863f0d4c18f49bf8a1226fa61fc407076530f616a89dc94af3a3c52b4aab95560f041dc8c3c955730fc1de8c4081f303e41d74317874600dc18b439787320e5c0134a3987aa0f64443410986a628e40844aa388ba32dc5fa45c98bde172254ac03d03a92a0615f82bb0f9d29be5378aab152a0f4c5404a8f95462a3c20d8aae9a53129c23382010935346e0338dba88df11440e4846e9a0725f4210895c950f2a1c553446588ca119c07c4d019d0e358a3d4c2c9058e1ea267ec1c7039222c267dc391079533c64b383d512b133961a985a282a733940a94ce982a6056c2028eec98d331a40b34ce59b6204e22f1c4630bc60742671c3b707722f1266dc32b14c9336628684190a7d333e1ec8c82998b0d7c1994cb7898a3512657c5950b02059a654ceef124523de4f183d913cd13d627a83cc917722ec47b4ca79bb20aec16487ec99230b2415f891499170b546644c8585aa322263dc95f05762812550caa118d7245415f87c295430b2415d87e2937f142c28289be93972a1455040f981e603e4013458b82be162a1dfc15f077d062e017818a8e630d444e5450f8a1e3952381c5010e6103760d280dc897f128425f4463869e1c0a161c207058509be064826e8407118c10143b181660ec236bc2690dad19a61ab866885cb0edc1724c6189563ba257bc14d15ed2dfe0a38b7e98b70e246c5413982f204e20c8c40503211d8613b8e6e8e4b074c0ea81b90e491d7e01f8c8a8b1702d42c5416782ce1d7a279c20b0ec10a7e279829e897b05bc29c84bc83db09340f64acf861a0f645674c4b9bea14aa623c4ab0c7d310e2078c849873094c31d4c3785aa384a374c5130dd12efe2558269177e3ba2617c0ff07a1308e28483d918e1306e07c83ae8cc3143425a86611c0918de31b8d6497ff0e0464183e901c23a725fdc4b51899185e30b84ca97ef102c667447d88a211f231ec4070c790ff61fe832f015e202e218880a81b7036c13d4bf5893e126412584c6856f12d415b42b598020ad46054a4f8946293a465c2bb11952fc61c88d628c2f18d430b847c97b722845e9c2bb117d02de05b833a977f074c0ea84ab19e5196668f865890db0aec4364bbb857621a2518ca31131915561bf85090aa92a960b0818c8baf117456884ad149e309401e82151549093e241824e87bb0d4422083b7063230741ee408b8bae157418c808b00a1062e0c58ca9183d029e06780a69773055c01d8154976f00fc01e81588c9b129c32645d18956174209ac0d502692dfe06a817102692bde05f8aad807602024d4c9991351277e5428aac938310a44054721894a1c82483c61d0b7631ec23648b392d621244528db912d919562938cdb03f119062608d1a8c3f0c3423545fd807e04822e4c4dd074d16ae25882268b1301a41ae8d96853b13cc27c829c8a07277c24d447584d20bd215bc4510bf9040e257847482032edc0808103090e0aec4ba41038202121c50c41018a06381c4598af70276140c2e485ef120e3b844e0827505aa2dfc1ea837f191a187c32d8ca30c82191c0818101084211542e0828904760aec3228655061e03ac2bb85ab0b1207f409682b696ff270428d82bb12b9270628d89071dc2280c2f789c1118617bc4d9860515ee0dfc50689e708420f9c1908ec69383))) (q (ReplayFast.packedGroup 6 0x299c18689f3186236643fe4e4990420b244c24e4786e6293c71fc523092938ee032806907f5231e2928649118e1ec2719cd4b058e21de43b88e4918f187434b847318620b2c4634e2f85760ae44924e2b896608ca07cc38901f1384e1ec82c9102d34261528d089c1f377c4804e0d89a2329a355c2a5034a1aaa704c2a508e9381e15280f70332049207dc40f002603ec76b475d854a1d726fec10f023d37e60cc8b809aeb066415286aa9a7f12743b88d2899d30aec3be480b901637bc20289df07fa1bb40ff822099c30aec4604cc1913e0af44884c0985aa3c025b3cb67114d2ff615d87ea97e70aec4f14bdd85921f4e15d87d2953f1ee415f88f894f71e64534c2bf107d226e15d879a8f531ea444d4a679aea396a51cc2cb0592229a4f9c2cb0592227a4e9c3611acd271e0be80ae893b01cc03b8771093923c62f688f09373271c4dc87f0938f0af415f87b690f3025c749452d8a1214b243bc3d911b121d651c8dfc90c7287c4ff83d314112186431886910ce13744304619807a1862439c87910e621dc26e88748cf7218c4338acf10c109d628582750cf526a650e89ed144a13744fe489184c60d9a40cc81914d1222e71f8a7a910721f4448888b07a6220a40cc3d314cd203e40c880907a6203a435c2570c751e261b58cc0860f0c1c1a646418c82126a24ec49d00ce19cc3c480268efb27cc1ea83d914050b3e167877d10d5266620984b31a8126564e080ae898f1044317440d881a18ba168c2d105aa0b4c4e742d1932a0b444d342cf9442294c16789c68137026404d84c68eb31d644d482d51332274a060c0c1044108162528d2d040a126254ccce1153d2a1621c83c893bf0cbc69f49cb950a277c4e5841515312e26740852688c32f7422f8df908c2009a5c2c45f0e052e0667482f894d705d4173424f8e12093c020424b94d6126a102c24b0409127624d849d00d219ca2dac5b517122e040f98bfc8b6b30245c28bf2800702ec116825d0b6a157c2cf80029bff0d64226459b815a166a3cac51f021e1e526fbc5090a0a3aba6fac2bb132537964cb899b133a13744ca4de191fe240c26e88fc9bbb0ae447c4dd985aa3672235c61d0bde11ac6ddc4e10751188e31186268b23132c224844309a21c0411881650b21320e1ea868882b3320c0708158844b019c031822494bf24e41ec893e93ab249415d89ce925727544954a5d94be0f5c52e4d1b9a36252c1eb894e9a6f038469b42c5858a39326d7c1db1261309e0f98c26913b253c344893e905f20bc3a481c711392ffe36585aa836302cc0d844dd87b21372279c0b309e506c601a81b087fb0e441fe49c5817a2712211c3510845194e0f986528f1b129c3c647ff97fe0f641eb87fe9b57255415d89fc9b4b0af4163891e97a72f4c45082bd12252f4e1638bd29b43320c6bc8d2105bd366e6cb8e331265365e15c8daa945f28bc4ec82bb125d35fe0aa87370239186610b86189137226c6bf87a49b130e4470d4d8390960f644224d319a620b2c3e083d90f8d35fe15e87ba9aeb0b247234d1b87b20f544ae47a78592346c3d34d5b85921f5a543c97907b225524d8c5090a1626f23fbc9b11c9a1fda541ca83150d352e4ba83d912a134ee7178930986b0aec16089da911f30d41ec8ea68c07223c301487f9c9221fa554c2c7057a246a463c2bf118d29fe53f83d915511e5e16482c70f2d349e7278952942b28543cb82c70f31285616482cb105126e616588cc9203285448048c5821a17fa454c9c707b226e2403c8c512360af4454426b8132025c04d819d05ce09aa161c80705863bec44e44bd86aa12f244dc2cb057e226a68fc30d1485346e1638e5686e30dc41104d1592120aec4d04d0d875a03dc0cc8d3b02a933d645682bd123d22de45b82bd13411ed63da8cf505961f32462c2bb058e231241bc837058e2132685c181086907a66d181e8834f1bb40d34d03807a00fc0ad4cf5858e1ed2393c2c70e4d14a629486490bde16ec706828099770aec4314c498152025c136486d90da21420f4cc4903d128e604c80ad06f521f651c887c8873060c21c4a6387b20f5453145039b46140a63cc1851b6131663f582bb0f953126120822093ef0aec4a949f393e60f5c4fb49299de624a261aca7907ae29ca5ffce3b10050dc6722822286cb0dc41b280ae945f0ae4160891a87ff0ffc29b48f391e60af45174a87950e2a6a405c391101520b65ff82bb058e20b25ffc83f057a20a25e4c41b0c291a36280868d0df52f061b48377015d29d61fb853309f521fe6a58a7490fb21f41eb887e97671f8c21087e4952b088454a822291c3106c470478b8a0a1e2a5d4c41b184510a61ff844d08520d9a536c98514af0aec5144a49854a18da4d8c2c5059224ba16ec2dd015d11861c98460814b14140c482cd014a332a3cac42519f51e2e20c8c708f130cc424c4787880a36223c1c07d0822055a3bdc4b31c6918de0d087070c6e2fda3bbc419088506260c4876482b310440ac477189861314057476d881e179407b819b089a037c0aa40018002346a3b3c0011a050e5e00083968ebf000452b40f9800203e2232c00108c91d5e000875e87fb00041fe4637800218da32cc0010cb11626000858888c30004230426b800209aa320c0010c811d060008cba8e230004524470d800229b237dc0011361) (q (ReplayFast.packedGroup 6 0x129c31f8959061a181c37f8263189605dc67841978eba065a363c0a50d2b1f442a8c2bf12450ebe16a85f904ea104c61742e78bfe125205fc151075d02961738019014a02fc2a88693127e1b1c25382e30c92181449c8911175224ec405893d05be106415787648aa3006425382e70d2a029405f863f0aa11a4e280840f1af9154605f82e30c9e154c34485510d960b8c324864f0aa61a2473d84a70bde179c110822700d60cec190869309663134166867c8d271a4c6a28da28aa30b8c324864f0aa61a2473d85ef0bce154425986cb094e0884113870900d61a4a2a8c55105c51a4e34984dd06762dec4a94693929e25dc4d9845f1c6a2572173c019014a02fc34a8a490c0e13ac25382e30c9e154c0cb82630426126c12584b30d7e313448482d5123d084e131840b0342084c0ab869317ed065e30384a719960884124819705cd1a5600c80a5017e062436784ab188e1a5449c893f17520f6449d880b0f1624f234ac019014a02fc62386d703fe09a40c48c6100d612ac6f786cf1a120b8c3238a770c92179c710859b05ce34cc0c1833f07920c344a588ff129e322c48940bf817e0e9425382e30c9e154c32485e7194e132c2688e7b0966094c113806b06760c846a28525923a051615f87ca817f051429280bf0f31149615f80bf107d051629285d1028a0b8c3238a771bae1a5415f87b918121f1234ac6d703fe1b3c47c89171e020b343758195178114960a285248d1325e426e89548a4b0e9423acdcb09ba375a0a2c14508d714042924145828a0e9417186490bde372c4d986ab18d505161d284a705c619242f7861d0a0a372c18686890c3e26cc3b1846b089e31ac002853708ea01ac0a28d9f044e1ee43dd87cb19aa1dec385447585c619242f3833e874b1efc15f8910814b006452782e30c92193c2f38553014a250423a8501074a103c2538d851302134426582531cf612cc113897f0c4f3514306c06b06420cea05fc2a5017d11d652786e712a20e9423a89751a962ea44af878b12d6129c405448184d2342223aca49074902fe63086d704d211d434a8785017e1aec6d18481097d029605282e30c8e29dc527890512ea18341d283ad1236322c4af460d949e02944ba80190dca1b8417186510c1e193c2a982e91a960e9409d860d0b222602306c90505c6191c53b82690dae38841668cc70eca3c04664841312d61e1c4af4525894e3632052c019149e0e940c480a5130106260d086eb059a06221d2ca4f1b89006600c890083b30c341d28688838f241c0708c3e8033071c00c8e070f51071e00c82e30c92071c52781d9058e189c16382e30c92187415d81c908e622fc18688bc83b30b8c324861d0a0a14940ec874f10861834422474f85c6192415e861d175e244c1868cc083b329240ec46a992860c344a9452583b20b8c324861d0a0a227c4508a490c19076617186490c3a28540ec82c705921e5a0ecc2e30c92149444f88a10f4a076426e8a388a4b18743d341d985c619242f7889f114226cc35588a2838f293c6478a4f1551067e16382bd1245006600c87a9081e231a00cc019149e067c41d82e3106e192431382c71086212c26e8844833f0064527819f1cce071c7528eab09ba3a7a0e3c8e911ae137446f419f949e00640cf85050a4a1aa416381c718ae113c3a7893f127212244a282571a56337425981d91c6a2ea449d474f858e141417186490c9e154c30e860d09122554356c25709a11aa652782e30c9218742828bdb106a1836567830d04ca11ca292caa90a4a04ec17186510c1e193c2a982e910ee239435686a90b22122447545258f5631fa00cc019149e183441d82e30c9217bc50a840b106e189c1638845108639744d9830d08d6029400285248c4f187441888291066188e186862281bb1384313401980321ed406e874f058e39a23a7c0dd0e9d1ed600c8a4f1cce33f43fe87b5175e3a941868eaa8ffb22e446b88df0a160c346c847b58c02193c29382c71b8d1d3e66187b680330064306c0dd0f51006652782e30c921874282860d15520b1c5d7874f061a0dcc00c89448e9f14141b9801912a918363068c8f05c6192430e850506e606241668ccb04a61d3c46e88ad11aa07243d9c30d08e5183630687ab85c6192430e87b1058e1e9e5d782cb14ce0c343df460d85c6192430e8c7f14ce18343cbcc310f5611ca306c2e30c92179c4f9830d08d6051419f419f833e20b2292cd8510a1067e527819f1cce33f472888f2833f1494280860d0f2e1e9c686819e8f4f149420787a88f2f14945278c55081e1ec2306c5250f2e140452787fd18aa231c0cfc2e30c9e183432485bb0f6a1e9c16381c90592387c0cf87b28f6b187445988ab113211f425a8d850f69315652787b1118f0eb407b81991afd1ff617186490c3a103c20087b10ffa0b1c459cdb91ca51ff63fe81c9059239443d947fd85c6191c53b86490c3a229c45988ab19b2106470b82cd0f6a1e2c1eb88a31ada046477340dd81ee03723cbc5250eda1ea2292ce471d02293c2928c551c660a2e3cb826505160f646c182c710651e5e2398d991a4e29fc1718649058e241c1d188da851709940e381c9051514964168a4f0a46125426c8a4f1c8e14940cc81ed85f207b42da45258a4a38cc3fe87971b051ff66988a67148a384a292ce810a4a192430e88c70f62) (ReplayFast.packedGroup 6 0x34a468181d483db129c1d7840b0342181c68184ed03aa06e41018eb1093e07b43c44045808a076673880dc808b087400681c108d21b5c295864906be1e04270844f1ca2241c07082bb0c8e29dc3028db501ba01144f384a7093a1bac0ec43af804a37c20ecc4a70d4e06644f289eb080a06446d889831a7d01161af826b043a14ac32485ef05d2037409d81d9075e36ac328860f0c9e154c2658443008a12fc29c876a875f14ac32485ef03b2166c53c435f81ba39c4135821d001a07043c084e309c2113c23486d70a56192430e84a708e639446e386470b8229dc30282e901ba04ec33b8de10616227435486eb0dba12fc49c893d175224ec28d8391075e244210ec35f08d2003406e81c10dae14ac324890701c2350c10b852301ba003423486d70a5619241af81a10816340c0ea81b7037a07041358e21120e03846a18983043a3acc274870717ee1a646e4435f801a11a406e81a10816340c0ea81b9037a009438381c10dae371c2938e510c921874253860708d634a4239849f1d6213b4354835f0ee2270419942878cee1b2c4be40458c8e17043248e5d097e011402382870e0912fe328860f0c9e154c32485e71aaa1642135c0dd08d209ac62386d684d711a406e86e10e2609a40068e21059a12fc13584c10966313424e8676898336d425582691a520da40ea8a9500ee00fc35d8b80897f36d4389840b03421d6c68184ed09d6351c5df84bf004a34a41008073098219640f683328dc311a436bc1d300191b1e48c83d91225196e65189990cb51a0e3418e3488eb05f41e44403882635020e3c2490d2903760e380dd04910d96201832b0c8a13b427583f71a9e1c840be84c106c9071e34a80dd81ba1294171864714ee192430286e10dae1bec0e382c9057e245c6eb8325194e12d448e845f0dd60e1c1c089151a4a372a0e3c6fb0dae1b8406e84a505c6191c53b86490c0a141437f871f064a106429f8ca70d8e12d416a81c708be1bac1c383810fc6349423a471f8f8a0aec3f246ff8dc2375a37dc36d01b91bae1928e2b17cd1b5e36b80dc8dc30dac06e46c797ba2a7a16fc7cd12de25544bc83d9199e1b1c16f46d78c8a13b427585508d8f04f46bc467b871615463908d6309663b5206ec46901b911d6401880118121f821d2cc570f02142c45441c7902e1f644098c090fd503760e380dd0dcd071e1d280dd81ba0b046e080dd81ba0b240e3855101b9071e28280dd0d0e070416482e3057e3944324861d08e60c340e38475123a1b846eb8bc91921071e34386c71b95037634381c10dd61b5c06e81c717ba394428585270c92193c32889070aa6183c0708d6d1036208c408848907ae19ea0e3c68703821f6c2858527038e192206ec7d30a16037429346eb8fa21b5e34381c10a0a0b8c62b864909c618742dd8473061a1b5c15d828101c237346b88c3f1ada0b8c3f386510c1e1f8c5d982128daf070417186490c3a11cc18685051ca21f2c3e086d70f8e1b845e487c28dc32e146b681bb1a991b5e18687c10d8f11ac0e946bf937a192c4e146938a12320a1d4c30d07511a2622f86fa8d0f00343de46838e122e8233fc815059225d233dc8250d061a1c2c8467792fa256426e89488c7b0f544424627857e28122c1cb8716cd10362518582834f140420640938126069a25ec23d0979183671d86768b0702b4551442781761cea185c6891289065e15f87b882ef05dc6e240a5857e1e6200cc2c9113500360068197014a109c00c830b0d26127677c82bb144213745004427832e0034052801908d60c2c30382bb13e221c450081c90cfe0f5400284de86170034052824985920aec3f84197801a02945278a56831334dc483400d803218f43498019094e065c0c4863d05c61944307864f0aa6192430285ef0a0a02945278249084e2fcc76183d91aee0aec185830f10c226a438f871d0e3607246898e51120e11540cc89eb01c2039435f800d0402160c6d089e5080a36c40c8849d02620552213ca4f094e0b8c32785530c92179c2828623057636ac43084cb09a2344c2598253089e089c3068498849300640c480a5149e092415d89e88493129c171864f0aa619242f38ceb0996134425984b504a60aec5118627044d084e1eb844283db1c1c20584271329065e00c863d0c0e13ac25381a10816065c109849b0966377c209844c831318f400c8c47149e0064052863d0dae06242558def049207b22cdc2e30c92188c76f42498d9e09a417186490b7614140cc8d090dd609242cd8d33057619ec6f281c9192e387a33ccac9169a07d458f41ed80321b5c052863d031209a452781991a121bac66382bb1886286443489f907b212240f6463d85c61944307864f0aa6192405282e9149e18f436386e102ee0b2415d8dd7194e19e43cd81c9120e038433a859107ae35b43f146c7814a1b1c16482bb0f36072472884890fd51b1e36380a48c471874311463d86e60b8c3278553014a293c0d286e10c7a104c3b282cd05f2094c70646e182ee1b84373c2bb05921f7a370c2e301bb192430e82c9057637343cd85eb061a0372363ca4f02ef0aec16487e8814b029400c8a4f130a2524363817712fa13744ac86cb82761be437e82e90332310c1d68df7024e259c2938d5307ae193c32889730aa6183c2e88591131d05de36380a5149e261400c81971292))))) (q (q (q (ReplayFast.packedGroup 6 0x303c5c183bd005e0a6c10681d1172e176c2ef8aad18ce159419a8167183e178c5eb8be507c605c42b7429b981a00bc09d81b1172e05340a58be517ae32c460f413f955a2e5a083c11317c903de606813f18220c04083839d005203dc5568b97006a0cdc18985d30aca0ec45c1413f9826041c014835706f60e746038333060a0bf41d58c0f05360ed41de813f17690a6e0a88b97181e30342698b83182e0ec41a9855b0baa348a0c3cc1d07bd041e6078c13066a0e740c38be5181a171c60382ff07120f7460a8363086a05740c1817d03020a6c5eb8bb501a20ef4083857f0b0e152c2e5831102f60f7a106c81f0761061e6098c0d0b8e301c1c4843716fe044c60a8bd7176a0ee463482e4827f044c5f283dd1a16305209ac207041a12b45f740658d720192058cb290a6d00ce09f83e3026a2f5a014c0b101862e5c5c1802900a215742b48b83018e2f940618b970192300c04c8033174a050c5ca8d4909e61b445f74033982615742b4855b0baa00cc60b8b8301862e5c0638be50192300c04b8187181e30341728c150df613cc1bc46fb827604fc5eb80d517851b866de8bd686f3125c60041879822303c609855b0baa00cc60b8b830086030c5cb805b018e2f940648c03012e0d3c0e88573138a0ed41db84771816305465e83791de900ce0648c0304622e0c02180c3172e00a402d80c717ca02c460f855b006630541aa81650ad900ce05880c901862e5c0638be5181a2e0c0148c1f006615742b48c030132061c5eb813f09e601b4368cc01040e364a0c3c55d0ad2156c60680c9180608c45c1804301862e5c014805b018e2f940588187138a15b46058161176a03645f683371822131e1fa8138830f0d4c60740338ac616dc2ae85690abe300c1188b8300861e145f78b950066345c1068ba5066e04ec09f825d18222f5c0c380d51b5a36f41aa8c14843b06743b3413386561032000c4a5065608740998c7718ba126424f8ecb00010e661c884c6826304c41cc86d08407129c113863900ee080a36ec41109fe18ba365c23f06e11b1e3638a2c8beb11c42fa8dba8d8f0aec4c446b38a2614344e6459b8b362f1a314c41b0c52143a34dc3f50d3508de2838d6480bf017c11b443387c610ca165c19d015d01be165806e8d531de435487751cda22ba354c8930eea23b222dc45b00811a9e16a86e88d0b073c0e680268cef1ffc40741bb9032298206dc1bb01b50a1e1438749125e0714468465d985630640f98b8e8c83236444089508c1b074c00682c28b6b272c00e834386862a0c54944ad891e074a1f5c32107d5103632e840d1b2507b627f84ac826707b409945ab8c92191c3028a770dd500262be85d507820d440048ba286872a0c54c434186820d0a138c0a904e1166e6718aaa84e3025c138450390ae2162085c3bd0215087e3848db7043d03160628270895b12b462844db981e0d4460a44c7821e17fa125c45d049513061c585011cc639da24ec41b0886363c702432d836e140a184c32d061101e603c8c248653117c194830887f710544b743a59502248416487ee86bf0d7c45782bd12410d7e16388ca861725ec6e1895685e7298c52e428b8a0a390a143c469105d09ae3b88c9a84cf12843204219896208643434203840203c207dc07701f506f65d0849f09860c120bdc36b02f504161428104834313dc33981310da1062661a8d3a82f70374738818901ba05ec291801d055a01f41038335173602745c64189803a06241ec8e29125a1b1a0c4cdeb1bce1b1a0bdc01d058503c62028d870c19028e1c8855080eb0e446804045875a037200ec01d008a037428084c6808b03740cc804480cb0ebc3ab404581ba007403a807d0822055c022817b198e30845f0404581ba0074208807500fa01140ab806508d203c40c480a305e6099c13183fd0272048a051c5f300fa10440ab80d500ca12c408a80a304ce098c29b83fd09da13a464f817d079503c6258807d040e104409d85371592188456a40a397c216ac1008d4c80eb06f400e84a501ba31dc05182030d46007402284a501ba062428d8685096601d408683c90826383a03ac4c3098a1dc43598075043a327c0788c04831333a468d40a384061a8c00e846903a60684252804501ba028c195872115a232dc25984c30e12087413681890826377c2da883a843b01d46124203808a11a474085270c92187414580450342007425280a306561c841ad8bf4837b066406e4189894a0cac39081ed0ee22fd2051c0dd082214ac32485ef0c0a062429586490c0a17bc06e8411037a0af405141bd923206f449141ed88220cac09783fa8147229c45888a1014622920dec9130146245a0d0c36d0039062616382bb1182230c46680a3117d01161b5801d801a070406e8203003a011406e8c57075a26fa022c4db0a4e0624324401d8406011400e82bb11ee080c00681c104d600742348db50dae03740d0844f09b6149c324864f120e188c2a980e10332129c6d584d10996094c259849b042a2e020d0cddb07490076234800d0dae09ac06e840b0342340c0ea81b9037a2fdc1ac84a703da34a424f801d079e332a101c0dd1ce200340e0826b1b8e149c324861d08e6315c3238a770c9e154c30284e1089e394402284690dae037435481ed050e0c2c0cc8a5f094e11a4186894f0dd6132c4a684b3080a) (q (ReplayFast.packedGroup 6 0x1b0203ac41301e1000603a896300f225540428979010e00041fd8c22810f260403a896300f225541ea87730c9217bc04289791a7238f44a2817b0506194430786470bee14241bf86ef0f9a038c4c7841b1cf2192c6f183c3078a08f41a9816b0205000603c895500ea258c1ea89810ee619242f78e3d00022512042c07512c601e44aa83d513021dcc32485ef1c7a0dac4a24075930201d44bc8d9b0d56007203ac085130201e44aa84dd128a261c72586510c1e192430285ef123e0af4456898f00f225541ec843f010e01d416f4087809a01f4612896e810b01e44aa83d91302137429589450ca2183c03c895507b2129422f898f010601d44b74083870216aa03cce71194d018e1c581310cf63564339405380f20684051404d87020562019c8b5078d00c6155800a8053102420586868047141c359400b970600cc5d2802b005204ec018800b1822303c181804900462f940308b29041a07440458b970bbe32ac0a4856517ae015442e80cf0176151c0758c03038618b45f7803d043500a6018800b1822303c1818033174a00a45c1802b182608345cb81d10116176c2a58c0d0b3202541d1833500a60f7a018c02317ca00c40b98c0f076a304c1db8c151dea303c60983b7182a008c2258be4806300cc5d28bb500163044607834f181a2e0c01883bd182500c601b8d230bb6177c63385651ae63baa011c18500660492005c023182a002c5eb8031172e304c5c180f70176300c1a28619181e013409d8062809b0edc0198ba50d0e30341d1818705c9008e08f835d00662e940058bd7019e00c45cb8c13005230340118085010604ec00b8b830c86029c1998577010e0f8c32b402380662e94606803706ba002c5eb80cf00ba00c45cb8029040e008c00b803d06662e0c5f783e300860efc5f28589045207fc60081ad03fa16b42a482ff181d008e6068031172e00a4040813b009a2f940a78022809b00cc5d28c1300162f5c06786430af602340c080b080472ca46be400b80622e5c5948345009a0fc4011813b1afa002a011c04d07e200cc6b8802900622e5c1a28c13174a008c0058e45181a1a1c1d1864d1011008e0188b97004630540a48be5170602e407b404d80622e5c0118c15068a0d5c6098033174a01341998149181a303c17e8be507460f72011c34507ea05f434d8023193d00c66098033174a00c40598be5016a050c0958c1501a62f5c60683a3098e2ed4066843f18d9034e05980d717c902362ca808c8167304c0198ba5170602cc0968bd70282034a096cb831826303c1d885610b3215742a5855b0baa04ac60a8033174a0fd421b8c0d076a0e8c17f8d231b520f7c18b8353046d04ae5c180b301ed047e594834081ef2e0c6098033174a00ac60680510ab617541728c0e81af00cc5d2813d1826035c5c1408d80521d041ab8033174a1634690808d180615c412182b4811b00cc5d280cf02be163409683e300521d040468c17017a063407b8c12820f057c02e804906a6296a07bc43f181a00cc5d280cf06ae190c2208577182a175421a83b5181e0d4c691408d848a0944601808d1815035e0198ba50172034e0538c0c81630614019811e811b02f4683406380662e940678c0d05ca3a3432140539c8a1a1a019c033181d00ee0178c1e8067304c029803b087e00cc1ce84070756035c0318bb5077a1cbc2fd85d50afa00240e88167182a1b846084063807600cc603839d181a014c21f8029022638445f28bd7170600bc05c80510aba15842a585970a9a162c19a813e806700cc1b5803a8067304c606805300522ab45cb806318220cdc0468bb5170606c41d8820d0ab60edc2e68113182a118c5f28181006502360318c11069e00a40298aad172e303419b8c13077a348c2f185db07c6319c0b38bd701aa04da031c02900a62ab45cb8c13007610fc0468bb5077a018c26d844b17ca02c45cf8bd6816332bc2c5408d982630340298b830762156c2ea82e5182a04ac046406380a6304c606803b087e0ef469185db18ce16640b383e117ae1a1c06a83f280a730340298b97029a2f940a58bd702be00ec09d843f170600bc05c85150319014e606805301662e0a029cc1300c62ed40298b83011b2f5c01d843f076215842cb858b020d014e0318bb501a604ec0bc814717ca014c19b8c111706062c4cf8c1480a700d40298b8280c7018c1de8c0e80c700ec31b813b011a176c0318c0e811b04ec01d843f18ce165c0b38aa517ae051c5f2406385fe00d421f82e50632074460a808d06a630442258c1717ca164c103826f1806082c1bc403b9652018c1a0803a80a70ec40598d2e8077014c09d806306ae00a41bd803b172e13645c18c03026a1882037cd1b061500ee03183570075014e031802900a60d14556405397062e5c02d806306ae30340148043076202cc2ad855f0baa304c60782e5182a01bc1bd84d909a6300c60b823106a6014c691815d076a3bd2037c3b10aba15a40598c0d006a0cd4037809c80c7018c609403b80760d2c0a880b080c705c45c18c0d18220c04607834f00c62e5c1d88337041a156c1da83b70b9a3054191835903022f32031cc11181e0d3c606802902e22e0c017804300c2018c07b813b029a052c5f28bd70172307c0c5815f0ab630542b68359030208a405740f7807603dc6598171982230340148bb51826) (ReplayFast.packedGroup 6 0x36cc0d841c385761bf20d8c2bf0cdd067e37a82bb0e8505e6367809e81f70e3c1c5838d004a03ec0134137826e07640bc817b003a275400e8693124d05e600e8045125204de06e8e7105720b040bd803102f22442022c01d026e067c02282c11bda1374018419f81ba0eb409b801d033e294c26e8a46833f00746f68137003a13744d580b5059e1d9413a84131c1504de00e817b00a611a409b8a43147a233c4d3801f146e0f64646864714ee273c1688c851e02104c51d8d89147e17b4439413782f60b0409b418d880a080c68180f082f305e415d818d09ba00744e8418d858205e600e84dd1bd1051e492813785722442095c2bb0582273a029c053040e1ea2029ce7100a6081c0cf82c70b060af45e98ba91229014e10387a900a6081c163858317a613746604053840e067c16382e30b06194415e8bd30d460f6430780530eee245a050c2db05b9027e0338069013e02842d740f9804a0752060c793075a0302079ccf3044d03063fc80bf81ba1fda00fcc071a4a009400f84d91a4a301c012801f091e1e4429a8389183602fc0a34025804a063200fcd6d0712306c3c8818b003e119429a8c0718b60eb4692879301f204ac0608487149e026c0ff8211026e046408a8a8505f103066b683890316033c060811505cd03061d780c0803f007c215817881831e4464e8d6d01e614d41c48c1b075a34943c98501149e0894060820101f209ec7518494831b129c233818c8343019c0ac418d840205620c5c3ad0f79061e73081d482f314d40ea822482e7044c2ff4171854a1ef20afc0cf0f79056624d8cc5093d05460c982f8829f2b7c29b414d829e0bea0a4c61f09c20ea20a3c725044d020616a800e80ff01fc68e80808287072418682810b7a16fc30085f4827f0aec503413d84e6144c2e084e7051a0df407f83cc826f12bc1258d9505f629ac17a413585922ff204dc45d0096092c04d86ca82630abc6ae412d83d6087a095c38d061104963678364823f1b54133410380022632080c4c3064d03de76d836e800707cc0014093812e024a071c451061a153a06bc2bb0061034e01882bb016100c60698031091225e2069c0d312f638b40188979091e035c4ba40d38062124c4bc4031806225dc24580d2806338b4018897501ee0a9c48180e30cc625f46ec80b081ef38b44bd80cd003900c671680f712f60a9c07b897b109638b4481824f006103de071864f1c95038e7168cd301c625ec0668903003a25d406989770162293c0e0884b03b6392c0fb864704a6170437482cd1c42375a069c97b019a25f40588e2d003a25d4481870b0966375c080845a819b25ec2648e2d0b0602c407b897712fa040c4ba80cd057e034c3e340f79c5a11dc07b40e381c6047c49f85830c02129c092861f1dc218fc6e9412588a2122c4bb40f78a0e03da08fc49112e901362f78605009900c60ed803081af035c00e41038162374452781cf039a25f4171864714ee13fc36f810301e20e5c20986890e9a12cc5fc410392fa0b8c3238a770c921814058896902061d343b284b3055e0fac6b34103949e073c0e684af09fe104c398846109f2386a07bc0b10a4e191c53b897912ee25f46ce84b5059a18ec12982bf0cfa1f1a06bc9771d06193c2a980b11ba239440e08523019a035c03e8bff18c225e206bc46904c9034e5b382e30c8e29dc32486050bde148c36f848908be03dc4b480d301f6035c4ae8e7d0966317c694868c81af14041c483290d11034e2918ee1009a35d403740cd92f624fc066897912fa0b8c324860501ae02c415f866d0f8e25dc1d680f7020625a2066c93f094212240588977057e03343e3830d01a5035e4bd895d0a12149c3238a7712f224fc6418ee1016225f406b89690e620e1c5f5853e820717bc7708e5d061a39ac03780e1054a06646fe40f792f60b8c32785530c9225e406b8ee101d624fc72e839900dd03ae7838cda81af25f4336897708be19ec280838b08d21d840068e6303a9034e31f8ee0819b1d8c4bd40ad815a0cca059c0b5016502c605880b38166287a058c0b1123202d40698a18816b0334058c9190162124c50f8489091e286c4338a45143102c606b89190162375c7038a1d12323b8405a82a501d6039c3f38199144203dc08184b51436046c22f851d096606646fe8a0306fe288407f81530a5a108450685390cb612140068cb90e29040e2828c4d059a30e433e40f79bfa1df2075c2a51e0603aa05ac2a501c202d4075cee114061df42aa40b581c224640758a4f143202d426f40eb8a3e038448c81c109be286422e84a3090e0cb4087829f0799034e069886681c70e6c6eb40d7943e246428c82c11b02275a069c52301a6121c50d40d3943e02c400e8a19143e266c0ed8719149e193c323824f0382334c2e0800b03ee3a141568dd504a60b3471040b38166033e23c8d80819b246400e80b0816b072443340b3923202c616089d6814f074c34340a38e1232941104095880e1132046cc271715022e3b7883d1056072c42d40879cb2225447781c51309021656c8005163d01e65588ab90efe2b22000ccf5131e000427f80790c0e329a03cc00108ba128c042896f00f225544bc8a8701063232042c001149e13fc03c89550de2128c22e898f19ea07340e7891f07fe25e45438ca701e22ea420989630ab217e4259890917f2))) (q (ReplayFast.packedGroup 6 0x13fc045849508ee13b401585ff15ea2bcc08e80050f460d642258ec8805700ac27f8db503a6004408b80c505060a5404e8b2d01122d22062c207002213f429882ad018a0ba417c83b501460014599800316990276015801105060a5404e8b3301122d3204ec3a30139031600884fd055a168417c409d8a02027204bc08b09fe13f42808ac515860bfc6da8495159211dc04b8ab3022a2ac41d18005076a0edc5658181022202761528dec812f13fc6da81d30022140429883bd000a0c7455885db1a9a0fcc63380f302ce052c55a408b96aa004427f84eb09d213f45a28abf005e125423b8b570116002c24281f31496194c2ad834f196a2d640d784971671022e0088b45017634146728b5e811307cc11681e31495021636b86a880c300bc0168b1880230044062808501de0a94582806105ee33fc5778161050613fc26c81fd08ee120c5af8b5702122d6a042c06109d614c43848ce70935018615a80c501de018417b848909fe13ac27484fd0192372465f812280c3122423b82ab01de0ba4062853309fe0a941768085087e0dd41b5844d04da055c1b3842900c206040ae811d004a353404b808915922ccc5b28af5050a022a044c08915762b145608ab3156a08e40684089813a022405c8b0116162c1c5738af901a306ac085409d8ed215842cb8599031e0f8458583bd15cd025e57d8ab915d22c3c57f8b1701a202e4082408589120b4462482070156025c23b80c509d613a424284b3010a0dec19a8ac916d22c345b7809d0172168c56a834f0cd22dd2042c489018a02140be8501010a13f427f814100de29bc129837b099e18cc48382c901c217cc33b414190fe222a077c0ef0482335a077ccd7048a13a427584ff09fa13646e440c581de136415580c481df0bc455f819905e214cc27f85010a62085c58a80ef03a636d41f98ad3040e15e40a7862102822bf210bc1a505e202145ad817d89fe13f4280806f11060e7c0e4887f1521055e27f8533003a0dac0d2844d0dae22440be821702ae05da11fc4ff09fa272c09b8342841f13fc27e85b4810b0b6c04241dd8bbe083a07bc0f70019022e5868b3316ca2c7c05c823903b9021e17882ef1add021627f823f03a6022c04382b509fa140427680850d521b5c00e86411c360dac209826507b21d52042c085162908fe043826300220ad4276823f01561a4470d423f810e004415a84ed118a1bb2045c0870116007427f8a6c811713f47684085876a13b42ff81150109021e04382db05c1021e27e82db055a2d4c04384d90a621b6c67b84ff09d608fc43d88bb06ce04da043ccf709fa0ab427f81d3162a0a1c0458ead010e0b4c5a942db89da1a7a168c4eb09d21c4424242b589fe13f426c8494855713ac298823e828f07fc11f8d1880bb106402e40d780ce01a469640b5945e051c06b80b4828f28bc6f684dd025704ac0a341bb85e606ea0a9c9e3057624e208dc15302350a9e0ab8d6b02b5089654d804d1dc1085e10b800c843336d4006418d8e5a1ae410c822480e7067404b8b9d094e1bb403980f303190a7616489108537095c5c4428b85921fc2140ca4f039a14ac32786510aa6183c4c384d10892110c129818508260634292413f827e258213dc66b04ad09d66d788fa84df32b4221425784ae149c28482e312ce14ac171825704ea223c293850905922044524826e84eb149c171850904ae259c1648e71102109be160828a84cf0eb44dc42578f26095a12fc3d91bd9073e0e78a4e84af095c08782a50d5614ac293850705c629fc2ff8e1507220a741ac843884af0b8c4f0405980b21642127c0590979090e02c89c4847b016452d423780b20d22114c059088d024602c8090843f01642a3421b80b2150a107c0590ae9083602c856c8417016412f420380b216c20d8c1b116b508061b08ae282870c340e4814309c613942388e19075107f6067849483d730f452c41d994aa347c52341538332054a0e8c96f03970aec50941c59c4a388a0e1c1db04ae16a438c41b1800a2b7a02bc58500ad067e15d886280c71c9c081406186b2271a02ec04d1ac1016e20e84bb1bbd01660cf805905c6070a02cc64900b207640f5805d00b617440e5405b838a38e40cf84a10bce38dc6d984ed09d6016c03082bb0e96154438e4061833e1bf42a886c480b7018402d833c80bb192403185010c92181402e8061094207143a881b10e561d2c6ae80b280c7181402e806100c607f415d81d083fb181439182bb00c507ae0cf85230e7e0aec08141d989fe1924302805d00c2076415d84ff033e148c08183730363192415d8031041e181402e80610dfa35740d886d883b31cfc3a584a906e602c46ae872b1b6638da0e5c1d90576072a0ecc6a5058e1af20e8cd510e55018e02e80610d9a354436c405980b20b1c15e86bc80b3074471b8649033e18142f3805900ba018402d81d9057607ac1d6874b0e520fbc19d872b00c61c720f5c2bb0c0a179c02e806100b61c8c6a8872b080a0cec0f5871c83b319240ec806100ba18143668d510db210142f3805b06761b140f5c07d065634f20ecc6490c8e29dc32785530c0a179c02e806100b60eb423586fd0da600c41f7833b1d161b6436280eb0c11074635282bb0d41072e15e86a0833f067c38b86c305721af20e2c73505761b920e1c1c30e95067e067819e8363) (q (ReplayFast.packedGroup 6 0x16001836d06e6001400884ff09d213f428084ed078e00240158141037600e4244888302fa013c0038b49168e2d2c5a8830d076e14e45394007808602ec0f98007165e2cb4595822f0091001e0088da3000e08d458c8b1700922c6a027c011169e2c840f98b351b46001a01cc4d3000500ae00184d316ee2dbc1a8800916ca05bc0088b4d045e001405d8043000613245bc8489049e2da423d802f166608a46d180070055002627684e9078e000c1b683730012001402180110072134c244804f16ee2d345b78b7906aa02ec118805515ea0f040b681dd1a45015629984ed05261cdc1fc823e809f140427f84fd028201bc0dd817d061a3b8415d804f07ae218a027c4fd0a0204fc7288a70807313b427483c7000600240028b6906e6004427e8501110605f45a481f3163233b45964009800600245ae8039009e2c141b98b5b08822d6c5ae84e909da2d5c1e383b717c5013e0048b5b16ba044c0d883b716ad00e600884eb05ea0bec0bf80c706d2018408f400996ba2bbc0028003024604841b68af715a60ec42ad800916ad001627484ed159600e45598ac907960ee40028ab1000613fc27e850106e60db40a0806f03762afc08c8ab708823b84545814310f900e655f8acb022a2b245588005076e2b12016c011165607cc5a3402b802219e2003c01109fe14c40db802a800713ac298800306ae0d6c24c4003800613fc27e8007163e027424a400780f200b40018011010a00e4027806700c201a42ad80071626292c58740078022001c59381f100a901a600885d5196a022403481f503be109c592408980222c4c5878b1103e606ba033c0a30ab6175465a80970022019c034cb4b164e2d2417f81f1011d019e0fa81df01162cb417f85731b520b9418d8b31076a2cd41a9806901122cda027c003005a01e40428039009e019c0df858f00c2028c2ad85d5160a02e45ab8b550b4636a41728353076a2d740448b5e8147004460f8b03000e2bfa030c0c70d75013e12680110a620884027855b00c2307c008853309fe13f42988007160605d435480f70585001e0fa8006809f00442988221049a175404b804f16762cf46d482e505fe15cc1da8b4106362cfc0c1835300d20d9c1008b42812f2c6c58c82ff0ae636a4172831b163a0ed4590835300d20224591404f8baa010c00881ad009e2d2c5a482ff1b52086c1da83bd01962bb414c85a0809f07d405d822b0412013c2b185b71de20972042c477186501e627e84ff00f211dc24a4079958a2b0c0018ab91592004455e802d09fe13ac27484fd00f22aec6e48251010a07bc0eb40859b5215cc172839f158e2b2c1ba81830e8101e60018ab9005a004427f84fd0a6201e41b58abf03660a441108085055901e627e84ff092a000c55c8ac909da05f403c85ff022a2afa045c0111696077c597402d986611dc0018011005a2c4c55c8b1b00722c6417f80610ab6175465a857306362c741a98b2309062c3c0f981af092e2c42030c01103522c4a024c16f06a20774172402d986611dc00884e909da02740168abd15822b140248ac305fe01840f78abb09062b341a9831b0bb2022c56583c702de14e40be843f084501860168ac318662b140088abd013a11dc00184ff0a0221b404b8abb00c2077c2d285df05ca36a456583bb073e0dac22582f9156e31d441381d8812f2b1456182ff00922b0423b84e909da120c5668353063617640458acb078e14e41db888c8117004455e800309da022c11e8ab7089605f40b9807881170d6400185330a0214c40b1816b02d22adc5598ab5018e318c22580d907ea0dec03c87f5069900b66198477002200b404b8b4b16c607d405d822f009e156c2b18cb50b6e077c597848316e6109c0458b3d16e2019c12386b105f22c2c15082c2812f00b40218c33013a11dc00880a316c22d2411781f50176013c2ad85d5196a025c5b581df165a120c5b68353063e090c1cf844b1611025e0b78096814700b423b801105fe028c06181f1168a2c9c2418b5106a60c6c2ef8565183e2c0c08c8add0efe001422583b7169d030e0168477002201542ad85d5196a0c6c0478353164e120c5a840a385fe00b423b84fd0a0207d405d886d009e156c2ea82e506360c741a983bb18ea18f444b409d88ee00445648b4d16de00b40fa80bb16d2013c17f855b0baa32d418d835316f2120c599808f8356023a04bc3510451022e0b78355045101865618ac5157213d455d403980c22b0c01c8ab8811309440c183670401000e001809680572a540e9400389fe13f42768495000603fc2ff80ff08ee13fc0e986b901160044298802b023a02740db8a950e12091c14186b10f3e173c044409d81fe0474063801109d613a427784fd0a6213b4242835b0e1a0a8c15686e3032a1bcc21d82230f3e19a453a820f01132ddc4028ae4805713fc6da81d30d72004429984eb09d213bc27e85010a6220e46a683f30232121407981b917c20d6c061837b089a1a641518bd0800713f427f808b092a11dc0e982071b6a1ae4008853309d613a42808531005620e46a683f3022a04642428aeb01e606e45f08aed15ce0d6c00180c306f61134175869915e100ae27e84ff0116125423b81d3040e0044298802b15c22b5c56e802f01120ab408b82e905f2000c0518ada8113004456e8283052a022456d402b89fa) (ReplayFast.packedGroup 6 0x250c5d4845f1276020c004800d075e101405689df00ee2edc68181470439029e00282bb129101b601a800508d201b434982b9000e24a2036c0051c5d00d601a800502a500d60538dcf0276021c12b864714ee193c2a986490bce014c1038dab01b23b8426584d1096608c405f89590d92244c28284b7094e3514190833b067202dc01a806d0ace083416b841f0ec902fe12b864f0aa6021c6d580531b9e37b426584d10462094c25982e9014e04ec32485e70c3a081c15d8a010a0a129c6a2832106760ce405b806b006a01b411385b30ad607042f5859f08aa01143108654814f029c4fb89fa814f021c6d5827b1d99021e1b98005010e11a405a4087800a0034043805304d234246e740878382001412b86491e120c3430e84891b3201ee4f582bb128500161b580c90012069c03d800502f6095c02984b10c92187400c82491b9a37542f5844f0105001603d80050f7901ee0618052800b05ec0298109000a01f403d8c2500a600c412b86490012013426a8958809b0f64026407b80a6001420880c5000205ec084803104ae191c53b86490c0a12c403d827b010e002419284b3034e029c22f8a6501060c840988912814f349c0268952810f014c002807d184900160bd8053021200c425882570c9e154c00280010d2a09ec292845f01d6002404181a71b9d00160bd8053021200c409281a70012001403d82cd1c11001601882570c9218142f7846912b201fc66780e1054a00146fe407f8fa2248c3a9896680f7095c3238a77189a32546f984b30225014e16184690dae032c3d4404584ae192430e8d990c9e154c669828303c2079412a8105099900761fb8008802b103c0d380fb0755001e0038523018202d2003c007085a3852003c79518b6001c12b86490bce1ef45178ded1af604ac035830d067d001e0228005034a1ef2002c01d000e0014087801500a601ec14f85fe80f70014087829709e202cc63183c880a7043c2178d68803b00140228170800f001c00ac0450f79001e0038005021e011415281a3003a005413b8c99010e368c687807f1499007600282a5000e043c022801d0bfa0a9434384b100f607a411382ef1c4d007600282a5003a09e4772401d800a0074087851f004e0e4c1e6401d800e01140c64007800e0014022801d082636fc00487b104ae19242f78053014e10643db88b111be039c66740a780a628e43d7401d800e001412b86510c1e01140c287b100a6029c51c801d14cd029e3d687af003b0f6422240078f2600160228005034a02fa002c045000a007c0d380a6800b011406e8185000a001c00e811712a224144c2850b199a104c20c80090722386c4bf8985109a046e2f6891a822f011406e8d5b008a03740028007003a06147208e030a0a3334164841308321e8400483911c3620742f687e8800f037400389ac81971044065411388060022022c1990226066c0228a2e822706641d6811704be044a08bc19b01a5044e0cc81850e1e104c087851f19f6002420c89e0822312ac066410b87b229f400f8266821312c42048066820b08c411d81f681ef0b6405d820a8007000c183406580060192079c0030d1103be0018d7c81b3000c30340d180060ffa066c0031b65032e001862e8193000c32240c780061d7a062c0031b09030e00185dc817b000c1ca40b38006324a056c0030d81028e0018eb2813b000c3b0409780063192047c00309f5022e05889c3190a2a9a044c3e91cea1112042c0ed154101e60018c8080d317242944067800614da030cc8d1111015654985f91409007600e867e8093000c255878b1b660022008c32f13a500260e280cf00220024495401185720b0448b400992e2285c024801d00aa09ec0e8897100920074008848100110046001801080ab000c03080550012019c03484111b0a072a034c971009200742348009001a03e401e803f03320a9408d406780c201544b88049003a0024240896e80c3000c02a8971009211a400486d708223614471405580aa0184033800312e20124008c46900121b5c2528eb300a63384008406780ce000c4b88049003a147412b86510c1e0024303845f019a01a41d6895b07ae09ba034c00312e2012400e80cd04ae193c2a98469142e00244a684dd175224f44ad841100fa355c5ff839506fa019476b4067800625c4024801d04ae192430e80090bd60aec2708607016639c44fa86231aae2792030c96d0576284202bcca1009f11742518159091e364c056840c809301240278971142e0b8c327855300ae0aec26584b5090e284202bc64f0aa6285c73d848712d9015642482bb10c9013e24781d08093283c15d896a80730f6425f402d817a080a015ce9b0be2322a008c8a500a625aa004c00905763872004c7e50592245a003c283017d001606e82c4800700140038183000613ac298803906b20ddc35b849a800f00ac024800909de13f40088b93000d0046008802b168e0024595822d158202ec016800309920ba402b82608057000c1b98049001213bc5c98049002213a4276802b05f20bd408b83cc809313bc027800306e6001400484e91dea06041518048809f0014001837306b22b8a024c00306e600141ac80111d922b8c17c802b16ca140427f84fd028201bc09b819e805713fc27e887b026e22ea004c00309d614c401c84891b46126a003c2ad16a5)))) (q (q (ReplayFast.packedGroup 6 0x175c004803505360aec058828b010610644fd8e1713f900d60f68066806700140bb80330006148c2478103038e095c32785531cf61492019c1c70006148c0198035123a392c327848f0aa639ec08140358006001c0a285ed032d00ce0018007000a25fc08d8904805b000c00388ff122617b44a9402183b616a47254003800a121c4038487000a000c01081a7021200b40198a2913922a9c53e871907b21924328860f088618142f783d9066a00142098bf10012105c0268cdf199e208401b8129062900ce2438003000a00b401a84b300420424171864714ee00cc5e78ddf064a104c6c48008806b117c341403385c6191c53b8505000600b428d80210132117c29e8c4f096634a40f3402d890e00140018021034e0424291814100c21944307802d0c8e29dc221808a805b121c0028003091200840d381090a460504030864f0aa60d0c0758a8e8043121c253802d01a20084019800514da129c06880350836034a01ac00518f500ce0028487000626c401980350eca149c328860f008a0b5410989bc808b00141098a04806b000c24380050d021d92019c005152618545534021894e008401680d1001a121c002800308be146c1c88097009238d425980330826377c4e48aa70a16042c638403388be146c1c8808f01b60f42016c021001a121c00280030c22129c22f8009004a0124016851b1c6a12cc26184c5006a313c6ef82cd08261064340809300660f2424f8d111db900b60048487000a000c25389b1005a28a45498527070e0afc41080d9010a0f5c553402d800a121c00189b10012129c22f802d00da10842938ddf0c9212cc3028044805b00240258487000a03641a1802d136e2812016c0d90012012c0028487000626c4253845f070e00b405885ab0a4d00b630884a705aa0054016404b800a121c00189b1094e117c4ce89bd0a4e0e1c15f85ab0fae03644e1404988be1c240f384c5009500b600280090a4600b41a1814100aa01841c38084805b001435f89c88007121c016860d000a121c0248002805b000c08484870059000e2438005100e000c24380c300cd000e2438005100e1224253800304f209dc27c82570a3a121c22f800501a605dc09d802105d2003403281d5007a3aa403f82bb13d21ccc512803913f101fe328860f000a25444c283d90106112463c80088043121c00c4003890e000c306848906d6121c002800300fe095c3238a770c9e154c22f800700421c8425980870e9a2a3c69588e111c900860d3800300fe117c28e808f06fa095c3248605090e0014004802106860f9c1908204810f23bc7488aae800700142438003009303640bb40038006034c03f8487000a00d420d8c7a806b121c02440038006121c12b807f006a001443f8c6f01a50216328860f0c8e29dc3248605000a00241a183e706423514259874d08862a9a01ac45f0a3a023c002803502ed000e03f8487034e129c22f851d011e0df412b86510c1e1924302800510fe019c208807d000630940048343044a2e9c044407f80fe0214252845f0166002438180bd0a3a023c1be82570c9217bc2438005010e0274208807d1dae03840698ccf0b5629f204ec64714ee192430280050139026622f80d7013202a40ff826a810f01fc042845f0a3a314c047408580fe129422f8487000a02cc28e808f06fa021404380a30f61021e0028ea0810b129422f800904ae121c00285ab1ccd01fe03f808508be02cc00487030a3a023c1be82570c8e29dc3248605090e00142538611004a031c043809d9c921bac069408788be129c0de80bd00ee021c0068d95007e37e2043c4870169021603f80d9090e019a03fc4870c19016602c8a2a80db0014313880c80cf00140bb4049800a29b2016c005100d00660028a2e800f00140248bbb009200640038e71009200b41ec8cba805b00b4247886c805b001c024852b0c9e19442a9860f05761a3c43882c7099613442248443083a107c25c82c1005901260248e7114f5014e07d85e4809300144268007087e360c42a8c8d0c9e154c024886d1cf6121c3f9404990aa001c21f8d8314d21e64024882c80532fc40044007800e00c4416883f01b20292003c2bb105a006406c80b0800b00a412b864900ce18140038005071600241c484f706fa014c253846b1bae16ac124807e80cf39c4003403587160e3427b84a7034203ea002c007000a362c09b4005800a001c2f287bc800b014c0028007001a095c324861d0382191c53b8d991b16019c036879308d200d46eb8401010a0022036cc070049019e0e0879308d2103c754818701c234a404e80d3120e12cc09f850f131500d60c3800c800f001c014c0dd00a6036409b4007800a11a412b86490c3a17bc01a806d0052019c0a489b30f6609fc003891480cf00a4002812a808b08cc622402980a601b401a82570c920014014804501b20a743ef4045806a021c002806d04ae192430e8053094e00a44f689f104f627ac03381c108e60c3c236845308aa138422f871b0bde11a405888f701060e9c00489110dce0394202821f054a06642ce8d03008a343c0054067800a0032014c053094e187426e87b301620704014806680db00d412b86490c3a0014029806d09ba1ecc0e0868701b2034a036c053094e01b4043809f006a095c00284690a46029c15d82bf0f7e040c06c827b01a6) (q (ReplayFast.packedGroup 6 0x1f246368072803f036401880110e7200cc00f80450722004470d869f082639fc01a401f87a618a2005c00700ce0044030805501b200c43c782b70836006c00f8044800f004401b800b0046015408180d90062121c030850d096a01040298da70722357c01a8081000d014e018804500de1272020c4b50a1a0eb4022841b18e9002e0118009095e0044081800b0062028c02a400b8016013436e804100a600ca020c41900d237ec1908d67096631cc02040698c161994020ce050081002e03b800a8083121c030403f98522f641f28c2c807b124c011c05900ae01a4244806106ee00f40ff807b01561b3c134805502a2028416680c5007e318408880090822311c06c806b091e019c069802300da07241c083ed00820c343ea40238046004401c8033006e00d466883810562038a034c26900aa031401f8c61029a03640698069000d00fe01e81ff00f609a410a8075007e015426b815080f71b3c5e04077857e00da03ac03d042a123c5df403d86ee03143678269091e12ac68c8639007a01d41b8811101f101d601e83471b6a1962036c2bb003101a6247806700d2180424480611c02003615d800c80d30aec152826900aa38840888009059a198c0108f01005900060008ed280cf000451340658002217a031c0011461018600086c680b700043544059800224d202bc00106bd015600083a48037000400d404f8002218a026c0010ded012e00083da809300041ef404780022822022c00112c9010600089b4807300044a340378002248201ac001121500ce0008956805b000451a4025800227ba010c0011345006600089fe802f00043a2401180022642006c00110dd002e00087ce800f000442940059b0e0022001c38b00110006006848f000e00040028959005a095c32785530006254c73d8954800f001c002c005094e18fc0194007800e000c14d864f0aa6000415d89fb001639ec4fe400b891e0032003c001001a00cc15d8ecd075a282c00380fd0161001e001829b0ca2183c00680050066293c0e681cf07ae110c07680188003003401986dd0276001c00082570c9e154c008801701a60f6401082bb001627c43a3803680430014006800104ae192401986dd149e070400b80d307b20044328860f0c9e154c66985ef0bce07340e78207000e009401086f91292132c2688443089212cc380810504b6104c0b28d6701e2083419080090ace0cec6a48cce80430014006800104ae00cc527801701a600440e6845d039e129c0418e17003301d40044017806603640024011801a00cc07e800d0a46004424781028023003415d800b091e28ca005c00104ae1924002800d0066293c0e080d307b201a407081cd08ba073c21584a7010600240c880f1082600446ef843b09662fe40564001801a00cc00582e901fa123c00b8005001a00040018e81149e07041038007053619c43278cd3057628ac519873d0162268402d81db1d0a00840fc822f01ed005e006800b006603f417480031d021b7452781c10276001c29380190caa010c01a801700620f6425f88fd129230dc48840178016000c74080070a4e003401986dd149e070400c8655008600d43278cd303ee095405d86470b8229dc2a986490b7603f4174813b057602c400b83d91d0a09cc70f828d097e03940b589f100b63a2c04840358ca2183c3278553001a123c01980fd05d204ec0018025057602c41ec80588033000c74080070a4e193c2a9800d001600cc07e82e90dba04ec023801900f6009415d803901610096002800d091e00cc07e839d08ba129c001898b1a4e00c40418281001100660ed8017057639ec48640179cf62692005c00d0016123c6cd400b8016001c0018005001a00cc5278523055a0a6c3278cd30f1a085410881c1040e04ec12c81fb0c422e62005c005094e003422e8003149e0cb429182ad0016001c00b81db1bea09d200bc005094e003422e80030066293c1968523055a002c3c6821105c2001c301808c801b00cc00284a7003205e401a8269019603340068219004a03e454a8077007e07fc5c0819d03260da40574005800a201c019848f01fa000c022829b0c9218145278133001210442068321002e3a0400380491aa2049c5db8cef008212cc025886b009a0aec2c18dfb116101360588dfb1199012e291848f00c5012602281a717a5011600185230066293c00b8045075a328429084c1009d0116022848f00060a6c3278553149e070400b804911ba237c73d88da8093000c00382bd132e27f40e189fa808b000c14d864f0aa6001c02286ad091e3692022c48f002e000c0038045116e23d447888c8808b00cc16180fd0a46000c14d82e90276011446b88e90d6a211c25f404580660b0c07e80030536193c2a982e9027639ec47388d30d5e00e200bc017091e00cc00b860d0822031200bc005100e00cc0658a4f00ae000c527840d002e0cbc01984a319de01041258251079e19f41614017949e128c0198017019a013a01ac0031c7d00ce033848f0f52129c0018067008a00d43438033013608440e387dd026a329c5fd82cd19f101163d48045003e329c01982bb01620924019800305360aec3238a770592000c62c8e8b0fc5011601a80330006001c6e7829b0c9e154c15d80b105920f6433a87df0fda00de34584be806b019c22e80330f52129c001848f034e) (ReplayFast.packedGroup 5 0xf44364027808a005c186803d00b200dc0268c88800312d4160806d00020aec013402d822a00b203ec11900590086010802c808339c43d4402d80c2010200ec01d19520122009c2bb0059001e009800680031234000407b802607aa03cc013031101de009850280eb004c138407380260b3a037c0130eb101b60098a2e80d7004c6cd406980260b0a033c01311750196009860280c7004c4f0406188f2000202ec5170001016e009892880b3004c520405780260b8202ac0131261014e009893280a3004c420404f802624ba024c013126d011e00988fa808314bc000403780262942016c013132500ae009890e8053004c4ec402780262772012c01313b500861548000803f004c75d401d80263bf475c401b80a20a3c024401980261fec00185e4802f37b4009c0cf0001003e09f89bb15122a3400788868023122c000400d881e0012004c4910001001e26c8874800b057c000c0011ce20152000c057000e015415d80050002038402c805701b20044058802d0032013c0238065033217cc0128443093a184c03085ef1c7a121c0334005801a0004070801100b2015c15d8019033217cc012800500ce00dc18689af0faa094c0358b81149a056c0098724800b0aec02c800101c200640cc80e901ca00b4006827d000a008428883b50022121c03084b503b6132c30b863508ae11642e28236800b01641528dfc8003003402b80d905760004058802d000a013c0328047190e34e2002c0570022016406c82bb005a005c0588001005200140338143120e009432f804d1c0a0184080809900821e0c2f980d5004e00ac0868474800b005c06c80b10022121c03084b50a1a293c63a84130832001400f801b0d0a002400e40298382293c01b40278052009c1b7404d882610640144045875a0154067818a806711346ff80328083064c1654039803e03ba01bc0670392001c02d403586ae2ec2019c3e3087900ae1f18c9e80130cc4004402788620022011c4250011007e202800880370e4400440158a2631f2008c02300c5002e6038008800f001c0118102800f001c03380110016002402a80d90062106400f878f00c2129c01b801506423514259801b0c62132a00dc41914ee14ec1578540802b00e40048015075a00cc00d85e91a6900560188009009a0114718801500dd007e00580090022015402c841100fa042401881a70066017403781990f060a9c09c84748017002c03c80388017001c0338011009a0cd4005803700aa016420280d90062007c2598ba11a52129c0ff8d4506620cbc02083fd015e01140c9812f177205541cb802701e600d407a802b0065010619780d9080a))) (q (ReplayFast.packedGroup 4 0x475e80d9006200f4234803900220012000c0490012000400880548003013c02880010042011c23e862b0aae1a9c015400580c601b403c806b003e106433040038042000c03e800d0765000e0028003008a10fc219800a800700340d38005087e015c022800f003200f41d5800710f2000c1c68a9d0832105401a803f152e223412c805a8033003c002804500de105420d8018801f002c0088009000a015c022800f00de019c0328387003a01dc1f68022801f003421f839d18822fa45c880b9076630ec016802f004e006a002c00f000a01ca007c01100ae00dc022803d001e0dd400683b3005a0eac00181a7073a01f404a876d008200cc06f8aad025a02a403a8ec5009a012c01d85e117562eb45e28bbd020e2f2a026c2b30cba1e7201dc04b0bf616642be856102ce2df422680df17aa00ec5ef403780ae00140068027005a0eca013c1a7008a00f4038859a800b1db400240238026377402340138582004a000c001096a008401e8d148003008c00084b5007a014a011c4b5007a365a000c2c10002008c1f6801e80470df40118017001a0eaa011c37d00c200042288273096a14341bf838100b600dc23d83c7079a04f401180ff0c360a342ab86670d2e00f403d8026806f1144139850d006e11fc3158557051200f403d403783b6) (q (ReplayFast.packedGroup 2 0x415d8028800b0b0400040038006005c00080050042004a002c001003e11441f681db06fe0014237861b0582016c02e813c800b0fb41bf8383070a076c0e4851304e6114418783a11c3e151448385b90086169c2e1862503ee005434e828d046e11f442780bb0b0205ac0da835300bd0006004806d00d2) (ReplayFast.packedGroup 0 0x82c10002000c15d80110049000e00280090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21670 : (runProg 6 (evenMask 217) (s21670,get4 s21670 0) p21670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u108 := (R u116 (R u104 (R u100 Z1861 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s21670 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5013,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1056 117),(R (R Z5550 u93 93) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u126 Z2380 126),(R Z7568 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3732⟩,⟨⟨Z295,(R Z5151 u84 84),Z295,Z295⟩,⟨(R (R Z1312 u28 28) u58 58),Z5786,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u116 Z2643 116),Z4114⟩,⟨⟨Z509,(R Z5318 u90 90),Z509,Z509⟩,⟨(R u1 Z1666 1),Z6298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4316 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5405 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2089 57),(R (R Z6802 u68 68) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425,Z4662⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5046 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),(R (R Z5571 u93 93) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2413,Z7631,Z2413,Z2413⟩,Z3780⟩,⟨⟨(R u71 Z326 71),(R Z5198 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z5837 u127 127),Z1392,Z1392⟩,(R u126 (R u117 Z2800 117) 126),(R Z4191 u90 90)⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R Z5338 u90 90) u93 93),(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨Z1871,Z6390,Z1871,Z1871⟩,(R Z3069 u127 127),(R Z4382 u93 93)⟩,⟨⟨Z800,(R Z5428 u93 93),Z800,Z800⟩,⟨Z2145,Z7050,Z2145,Z2145⟩,Z3503,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5075 u84 84) u90 90),Z88,Z88⟩,⟨(R u71 Z1161 71),Z5605,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2461,(R Z7791 u108 108),Z2461,Z2461⟩,Z3835⟩,⟨⟨(R u71 Z363 71),(R Z5227 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5994 u68 68),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u117 Z2855 117),(R Z4262 u90 90)⟩,⟨⟨Z657,(R Z5367 u90 90),Z657,Z657⟩,⟨(R u104 Z1952 104),Z6482,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R Z3235 u61 61) u64 64),(R Z4414 u93 93)⟩,⟨⟨Z864,Z5481,Z864,Z864⟩,⟨Z2207,Z7245,Z2207,Z2207⟩,Z3572,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5104 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,Z5715,Z1207,Z1207⟩,(R u121 Z2547 121),Z3883⟩,⟨⟨Z440,Z5279,Z440,Z440⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6138 u98 98),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u57 Z2945 57),(R Z4289 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5385 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2023 71),(R Z6570 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355,Z4554⟩,⟨⟨Z941,(R (R Z5520 u93 93) u127 127),Z941,Z941⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z7366 u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3661,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5019,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5557 u93 93),Z1077,Z1077⟩,⟨(R u126 Z2388 126),(R Z7584 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3738⟩,⟨⟨(R u7 Z305 7),(R Z5159 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),Z5799,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z518 u12 12),(R Z5324 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1706 u98 98) u99 99),(R Z6318 u98 98),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,(R u57 Z3021 57),Z4334⟩,⟨⟨Z773,(R Z5410 u90 90),Z773,Z773⟩,⟨(R u121 Z2112 121),(R (R Z6835 u68 68) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3441,Z4686⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5057 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5576 u93 93) u127 127),Z1129,Z1129⟩,⟨Z2431,Z7699,Z2431,Z2431⟩,Z3789⟩,⟨⟨(R u71 Z330 71),(R Z5202 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u76 Z1430 76),(R Z5846 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2809 126),Z4229⟩,⟨⟨Z609,(R Z5343 u90 90),Z609,Z609⟩,⟨(R u117 Z1903 117),(R Z6410 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4387 u93 93)⟩,⟨⟨Z808,Z5434,Z808,Z808⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7167 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3512,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5080 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5618,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3859⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5232 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z6014 u68 68) u108 108),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2878,(R Z4273 u90 90)⟩,⟨⟨Z680,(R (R Z5372 u90 90) u127 127),Z680,Z680⟩,⟨(R u104 Z1965 104),(R Z6502 u98 98),(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3321,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z879,(R Z5498 u127 127),Z879,Z879⟩,⟨(R (R Z2237 u99 99) u108 108),Z7262,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3591,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5109 u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,Z5736,Z1223,Z1223⟩,Z2560,Z3939⟩,⟨⟨Z460,(R Z5297 u127 127),Z460,Z460⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,(R u121 Z2949 121),(R Z4294 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5390 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6614 u98 98) u108 108),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3373,Z4582⟩,⟨⟨(R Z966 u84 84),(R Z5536 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7458,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3675,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5028 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,(R Z5561 u93 93),Z1103,Z1103⟩,⟨(R u126 Z2394 126),(R Z7591 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3758⟩,⟨⟨(R u7 Z317 7),(R Z5176 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5805,Z1372,Z1372⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z545,(R (R Z5329 u90 90) u93 93),Z545,Z545⟩,⟨(R Z1733 u36 36),Z6354,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u57 Z3031 57),Z4362⟩,⟨⟨(R u76 Z785 76),(R (R Z5417 u90 90) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u121 Z2121 121),(R Z6853 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5062 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5584 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2440,(R Z7715 u99 99),Z2440,Z2440⟩,Z3826⟩,⟨⟨Z334,(R (R Z5207 u90 90) u127 127),Z334,Z334⟩,⟨(R u30 Z1453 30),(R Z5958 u68 68),(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R u126 Z2818 126),Z4242⟩,⟨⟨Z632,(R Z5347 u90 90),Z632,Z632⟩,⟨(R u117 Z1914 117),Z6426,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3204 126),(R Z4396 u93 93)⟩,⟨⟨(R u1 Z825 1),Z5441,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2187 u98 98),Z7212,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3545,Z4931⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5085 u84 84) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1175 71),Z5635,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨(R u1 Z398 1),Z5241,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z6042,Z1557,Z1557⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z4278 u90 90)⟩,⟨⟨Z696,(R Z5376 u90 90),Z696,Z696⟩,⟨(R u7 Z1995 7),Z6530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333,Z4434⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5511 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2241 u99 99),(R Z7287 u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3635,(R (R Z4951 u90 90) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5114 u84 84) u93 93) u127 127),Z270,Z270⟩,⟨(R Z1233 u84 84),Z5759,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R (R Z2585 u54 54) u58 58),(R Z4060 u90 90)⟩,⟨⟨(R u76 Z467 76),Z5304,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1649,Z6198,Z1649,Z1649⟩,(R u121 Z2955 121),(R Z4304 u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5395 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z2072 104),(R Z6642 u99 99),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3386,Z4594⟩,⟨⟨Z973,(R (R Z5541 u93 93) u127 127),Z973,Z973⟩,⟨Z2330,(R Z7494 u99 99),Z2330,Z2330⟩,Z3710,(R (R Z4978 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5566 u93 93),Z1115,Z1115⟩,⟨Z2404,(R Z7601 u108 108),Z2404,Z2404⟩,Z3763⟩,⟨⟨(R u71 Z321 71),(R Z5193 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5816 u127 127),Z1384,Z1384⟩,(R (R u117 Z2766 117) u125 125),(R Z4166 u84 84)⟩,⟨⟨(R u76 Z584 76),(R (R Z5333 u90 90) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1787 u36 36),(R Z6370 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z3048 121),(R Z4372 u93 93)⟩,⟨⟨(R u76 Z796 76),(R Z5422 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2128 121),(R Z6982 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3477,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5071 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5599,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2451 u127 127),(R (R Z7763 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3830⟩,⟨⟨(R u7 Z339 7),(R Z5221 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5974 u68 68),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2834,(R Z4256 u90 90)⟩,⟨⟨(R Z651 u93 93),(R Z5363 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6454 u28 28),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3231,(R Z4403 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5472 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2196,(R Z7223 u108 108),Z2196,Z2196⟩,Z3563,(R Z4937 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5089 u84 84),Z194,Z194⟩,⟨Z1200,(R Z5651 u127 127),Z1200,Z1200⟩,(R u57 Z2522 57),Z3875⟩,⟨⟨(R u65 Z424 65),Z5271,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1572,Z6114,Z1572,Z1572⟩,(R u116 (R u104 Z2923 104) 116),(R Z4283 u90 90)⟩,⟨⟨(R Z703 u94 94),(R (R Z5381 u90 90) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6546 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3341,Z4450⟩,⟨⟨Z917,(R Z5515 u93 93),Z917,Z917⟩,⟨Z2254,Z7344,Z2254,Z2254⟩,Z3645,Z4961⟩⟩,⟨⟨⟨Z291,(R Z5121 u84 84),Z291,Z291⟩,⟨(R u121 Z1277 121),(R Z5773 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2625,(R Z4067 u93 93)⟩,⟨⟨(R u76 Z481 76),(R (R Z5313 u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6234,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2963 121),(R (R Z4309 u90 90) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5400 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z2076 104),(R Z6698 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3413,Z4614⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5545 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2344 u125 125),(R Z7512 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3719,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5014,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1062 117),(R Z5552 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u126 Z2382 126),(R Z7578 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3733⟩,⟨⟨Z296,(R Z5155 u84 84),Z296,Z296⟩,⟨Z1341,Z5790,Z1341,Z1341⟩,(R u116 Z2646 116),(R Z4117 u127 127)⟩,⟨⟨Z512,(R Z5320 u90 90),Z512,Z512⟩,⟨(R u1 Z1672 1),Z6306,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018,Z4318⟩,⟨⟨(R u71 Z751 71),(R Z5406 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2091 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3427,Z4666⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5050 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z5572 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2426,(R Z7643 u28 28),Z2426,Z2426⟩,Z3782⟩,⟨⟨(R u71 Z327 71),(R Z5199 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z5840,Z1393,Z1393⟩,(R u126 (R u117 Z2803 117) 126),(R Z4192 u90 90)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨Z1893,Z6398,Z1893,Z1893⟩,Z3071,(R Z4383 u93 93)⟩,⟨⟨(R u76 Z801 76),(R Z5429 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z2151,Z7096,Z2151,Z2151⟩,Z3505,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5607 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7827 u99 99) u108 108),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5228 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5998 u68 68) u98 98),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u117 Z2863 117),(R Z4263 u90 90)⟩,⟨⟨Z663,(R Z5368 u90 90),Z663,Z663⟩,⟨(R u104 Z1953 104),Z6490,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3317,(R Z4415 u93 93)⟩,⟨⟨Z866,Z5488,Z866,Z866⟩,⟨Z2210,(R Z7254 u28 28),Z2210,Z2210⟩,Z3574,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5105 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,Z5718,Z1210,Z1210⟩,(R u121 Z2548 121),Z3884⟩,⟨⟨Z447,Z5289,Z447,Z447⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6142 u99 99),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u57 Z2946 57),(R Z4290 u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z5387 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6574 u99 99),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3357,Z4562⟩,⟨⟨Z942,(R Z5532 u93 93),Z942,Z942⟩,⟨Z2295,(R Z7392 u108 108),Z2295,Z2295⟩,Z3663,(R Z4970 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5022,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R (R Z5558 u93 93) u127 127),Z1079,Z1079⟩,⟨(R u126 Z2390 126),(R Z7588 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3739⟩,⟨⟨(R u7 Z306 7),(R Z5163 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),Z5800,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z519,(R Z5325 u90 90),Z519,Z519⟩,⟨Z1720,(R Z6322 u99 99),Z1720,Z1720⟩,(R u57 Z3022 57),Z4344⟩,⟨⟨(R Z779 u12 12),(R (R Z5411 u90 90) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2115 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3443,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5058 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5578 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2432,(R Z7701 u108 108),Z2432,Z2432⟩,Z3792⟩,⟨⟨(R u71 Z331 71),(R Z5203 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1439 76),Z5850,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 Z2813 126),Z4230⟩,⟨⟨Z620,(R Z5344 u90 90),Z620,Z620⟩,⟨(R u117 Z1905 117),Z6414,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4391 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5436,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2183 u98 98) u108 108),Z7179,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3517,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z5619,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u104 Z2489 104),Z3860⟩,⟨⟨Z387,(R Z5233 u93 93),Z387,Z387⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6018 u68 68),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z4274 u90 90)⟩,⟨⟨Z683,(R Z5373 u90 90),Z683,Z683⟩,⟨(R u104 Z1966 104),(R Z6506 u99 99),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3323,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z882,(R Z5502 u127 127),Z882,Z882⟩,⟨(R Z2238 u108 108),Z7264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3613,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5110 u84 84) u93 93),Z247,Z247⟩,⟨Z1228,Z5754,Z1228,Z1228⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3967⟩,⟨⟨(R Z461 u12 12),Z5300,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1614,Z6182,Z1614,Z1614⟩,(R u121 Z2951 121),(R Z4295 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5391 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6618 u98 98),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3375,(R Z4585 u127 127)⟩,⟨⟨(R Z967 u84 84),(R Z5537 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7483 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3677,(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5031,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5563 u93 93),Z1105,Z1105⟩,⟨Z2401,(R (R Z7593 u28 28) u108 108),Z2401,Z2401⟩,Z3759⟩,⟨⟨(R u71 Z318 71),(R Z5181 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z5806 u127 127),Z1373,Z1373⟩,(R u116 (R u100 Z2709 100) 116),(R Z4138 u84 84)⟩,⟨⟨(R u76 Z573 76),(R (R Z5330 u90 90) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1734 u36 36),Z6358,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z3033 57),(R Z4366 u127 127)⟩,⟨⟨Z787,(R Z5418 u93 93),Z787,Z787⟩,⟨(R u121 Z2123 121),(R (R Z6866 u68 68) u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5063 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2448 u127 127),(R Z7727 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3827⟩,⟨⟨(R u7 Z335 7),Z5215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1455 30),(R Z5962 u68 68),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2825,Z4246⟩,⟨⟨(R Z646 u93 93),(R Z5349 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1919,(R Z6434 u108 108),Z1919,Z1919⟩,(R u126 Z3205 126),(R Z4397 u93 93)⟩,⟨⟨(R u1 Z827 1),Z5457,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2188 u98 98) u108 108),Z7216,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3546,Z4932⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5086 u84 84) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1182,(R Z5637 u127 127),Z1182,Z1182⟩,(R u57 Z2515 57),Z3864⟩,⟨⟨(R u65 Z415 65),Z5263,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z6062 u28 28),Z1560,Z1560⟩,(R u116 (R u104 Z2910 104) 116),(R Z4279 u90 90)⟩,⟨⟨(R Z699 u94 94),(R Z5377 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6534 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335,Z4442⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5512 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2243,Z7291,Z2243,Z2243⟩,Z3641,(R Z4952 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z5116 u84 84),Z287,Z287⟩,⟨(R u57 Z1239 57),(R Z5760 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4062⟩,⟨⟨(R u76 Z470 76),(R Z5306 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1653 u94 94),(R Z6206 u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2956 121),(R Z4306 u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z5396 u90 90) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6650 u99 99),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3388,Z4598⟩,⟨⟨Z976,(R Z5542 u93 93),Z976,Z976⟩,⟨Z2334,(R Z7497 u108 108),Z2334,Z2334⟩,Z3712,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5041 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5567 u93 93),Z1118,Z1118⟩,⟨Z2407,(R (R Z7614 u99 99) u108 108),Z2407,Z2407⟩,Z3775⟩,⟨⟨(R u71 Z322 71),(R (R Z5194 u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z5817,Z1388,Z1388⟩,(R (R u117 Z2767 117) u125 125),(R Z4182 u84 84)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5334 u90 90) u93 93),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1788 u36 36),(R Z6374 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z3058 121),(R Z4377 u93 93)⟩,⟨⟨(R u76 Z797 76),(R Z5424 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2131,(R (R Z6997 u28 28) u108 108),Z2131,Z2131⟩,Z3498,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5072 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5600,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2452 u127 127),(R Z7773 u98 98),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3831⟩,⟨⟨(R u7 Z340 7),(R Z5222 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5978 u68 68),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2842,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z652,(R Z5364 u90 90),Z652,Z652⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6462 u98 98),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R (R Z3232 u61 61) u64 64),(R Z4404 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5474,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2197,Z7224,Z2197,Z2197⟩,Z3564,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5096 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1201,(R Z5652 u127 127),Z1201,Z1201⟩,(R u121 Z2535 121),Z3880⟩,⟨⟨(R u65 Z427 65),Z5272,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,Z6118,Z1584,Z1584⟩,(R u57 Z2939 57),(R Z4284 u90 90)⟩,⟨⟨(R Z704 u94 94),(R Z5382 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6554 u28 28) u108 108),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3351,Z4458⟩,⟨⟨Z926,(R Z5516 u93 93),Z926,Z926⟩,⟨(R Z2263 u36 36),(R Z7353 u28 28),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3647,(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5126 u84 84) u127 127),Z292,Z292⟩,⟨(R (R Z1282 u90 90) u93 93),Z5777,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2632,(R Z4068 u93 93)⟩,⟨⟨Z484,(R Z5314 u90 90),Z484,Z484⟩,⟨(R (R Z1658 u94 94) u128 128),Z6238,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5401 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z2080 104),(R Z6761 u68 68),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3415,(R Z4618 u127 127)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5546 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2345 u125 125),Z7513,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3725,(R Z4990 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5015,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u93 93),(R Z5553 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u126 Z2384 126),(R Z7580 u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3735⟩,⟨⟨Z297,(R (R Z5156 u84 84) u127 127),Z297,Z297⟩,⟨Z1358,Z5794,Z1358,Z1358⟩,(R Z2665 u99 99),(R Z4118 u127 127)⟩,⟨⟨(R Z514 u12 12),(R Z5321 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),(R Z6310 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3019 57),Z4329⟩,⟨⟨Z758,(R (R Z5407 u90 90) u127 127),Z758,Z758⟩,⟨(R u57 Z2093 57),(R (R Z6814 u68 68) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3428,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5055 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R Z5574 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2428,(R (R Z7648 u28 28) u108 108),Z2428,Z2428⟩,Z3786⟩,⟨⟨(R u71 Z328 71),(R Z5200 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u76 Z1426 76),Z5841,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4199 u93 93)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),(R Z5341 u90 90),(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R Z1894 u53 53),Z6402,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4384 u93 93)⟩,⟨⟨(R u76 Z803 76),(R (R Z5430 u93 93) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7097 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3506,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5078 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),Z5608,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2477 u46 46) u64 64),Z3854⟩,⟨⟨(R u71 Z368 71),(R Z5229 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z6002 u68 68) u99 99),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u117 Z2864 117),(R Z4271 u90 90)⟩,⟨⟨(R u30 Z669 30),(R Z5370 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u104 Z1954 104),(R Z6494 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3318,(R Z4416 u93 93)⟩,⟨⟨Z875,Z5492,Z875,Z875⟩,⟨Z2212,(R Z7258 u99 99),Z2212,Z2212⟩,Z3575,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5107 u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,Z5719,Z1217,Z1217⟩,(R u121 (R u117 Z2550 117) 121),Z3885⟩,⟨⟨Z450,Z5292,Z450,Z450⟩,⟨(R Z1604 u127 127),Z6158,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2947 57),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5388 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z2059 104),(R Z6586 u108 108),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3359,Z4566⟩,⟨⟨Z943,(R Z5534 u93 93),Z943,Z943⟩,⟨Z2310,(R Z7413 u28 28),Z2310,Z2310⟩,Z3665,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5023,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5559 u93 93),Z1088,Z1088⟩,⟨(R u126 Z2391 126),(R (R Z7589 u28 28) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3754⟩,⟨⟨(R u7 Z315 7),(R (R Z5164 u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R Z5801 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2703 116),(R Z4130 u84 84)⟩,⟨⟨(R u76 Z526 76),(R (R Z5326 u90 90) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1729,(R Z6334 u108 108),Z1729,Z1729⟩,(R u57 Z3029 57),Z4346⟩,⟨⟨(R Z780 u12 12),(R Z5415 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2117 121),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445,Z4698⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5059 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5579 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2434,Z7702,Z2434,Z2434⟩,Z3823⟩,⟨⟨(R u71 Z332 71),(R Z5205 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5852 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2815 126),Z4231⟩,⟨⟨Z621,(R Z5345 u90 90),Z621,Z621⟩,⟨(R u117 Z1909 117),(R Z6418 u98 98),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u116 Z3106 116),(R Z4392 u93 93)⟩,⟨⟨(R u1 Z817 1),Z5437,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2185 u108 108),Z7193,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3521,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5623,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2503 u108 108) u128 128),Z3861⟩,⟨⟨(R u1 Z389 1),(R (R Z5234 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z6026 u68 68),Z1553,Z1553⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4275 u90 90)⟩,⟨⟨Z689,(R Z5374 u90 90),Z689,Z689⟩,⟨(R Z1975 u98 98),(R Z6518 u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3324,Z4430⟩,⟨⟨Z897,(R Z5508 u127 127),Z897,Z897⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7269 u98 98),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3620,(R Z4949 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5112 u84 84) u93 93),Z268,Z268⟩,⟨(R Z1231 u84 84),Z5755,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4058 u90 90)⟩,⟨⟨(R Z462 u12 12),Z5301,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1637,Z6190,Z1637,Z1637⟩,(R u121 Z2952 121),(R Z4302 u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z5392 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6626 u98 98),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3382,(R Z4586 u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z5539 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7490,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707,(R Z4976 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5564 u93 93),Z1108,Z1108⟩,⟨Z2402,(R Z7594 u28 28),Z2402,Z2402⟩,Z3760⟩,⟨⟨(R u71 Z319 71),(R (R Z5182 u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z5814,Z1375,Z1375⟩,(R u116 (R Z2714 u84 84) 116),(R Z4154 u84 84)⟩,⟨⟨(R u76 Z575 76),(R (R Z5331 u90 90) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1735 u36 36),(R Z6362 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z3046 121),(R Z4370 u93 93)⟩,⟨⟨(R u76 Z790 76),(R Z5420 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u121 Z2125 121),(R (R Z6878 u68 68) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5066 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2449,(R (R Z7737 u28 28) u108 108),Z2449,Z2449⟩,Z3828⟩,⟨⟨(R u7 Z336 7),Z5216,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1461,(R Z5966 u68 68),Z1461,Z1461⟩,Z2830,(R Z4249 u127 127)⟩,⟨⟨Z647,(R Z5350 u90 90),Z647,Z647⟩,⟨Z1924,Z6438,Z1924,Z1924⟩,(R u126 Z3207 126),(R Z4399 u93 93)⟩,⟨⟨Z833,Z5462,Z833,Z833⟩,⟨Z2189,(R Z7217 u28 28),Z2189,Z2189⟩,Z3547,Z4934⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1189,(R Z5642 u127 127),Z1189,Z1189⟩,(R u57 Z2516 57),Z3866⟩,⟨⟨(R u65 Z418 65),Z5265,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z6086 u108 108),Z1566,Z1566⟩,(R u116 Z2911 116),(R Z4280 u90 90)⟩,⟨⟨(R Z701 u94 94),(R Z5379 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z6538 u28 28) u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,Z4444⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5513 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2245,Z7298,Z2245,Z2245⟩,Z3642,Z4957⟩⟩,⟨⟨⟨Z288,(R Z5117 u84 84),Z288,Z288⟩,⟨(R u57 Z1248 57),Z5768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2611 u98 98),(R Z4065 u93 93)⟩,⟨⟨Z473,(R Z5311 u127 127),Z473,Z473⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6218 u108 108),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2957 121),(R Z4307 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z5397 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6658 u108 108),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3390,Z4602⟩,⟨⟨Z982,(R Z5543 u93 93),Z982,Z982⟩,⟨Z2336,Z7501,Z2336,Z2336⟩,Z3713,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z5569 u93 93),Z1121,Z1121⟩,⟨Z2409,(R Z7615 u99 99),Z2409,Z2409⟩,Z3776⟩,⟨⟨(R u71 Z324 71),(R Z5195 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,Z5821,Z1390,Z1390⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R Z5335 u90 90) u93 93),(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨(R Z1789 u36 36),Z6378,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z3059 121),(R Z4379 u93 93)⟩,⟨⟨Z798,(R Z5425 u93 93),Z798,Z798⟩,⟨Z2136,(R Z7005 u108 108),Z2136,Z2136⟩,Z3500,(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5073 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5601,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2453 u127 127),(R (R Z7778 u99 99) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3832⟩,⟨⟨(R u7 Z342 7),(R Z5224 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5986 u68 68),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2850,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z653,(R Z5365 u90 90),Z653,Z653⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6466 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3233 u61 61) u64 64),(R Z4409 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5475,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2198,Z7239,Z2198,Z2198⟩,Z3568,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5101 u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5708,Z1203,Z1203⟩,(R u121 (R u117 Z2538 117) 121),Z3881⟩,⟨⟨(R u65 Z428 65),Z5274,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,Z6126,Z1585,Z1585⟩,(R u57 Z2940 57),(R Z4286 u90 90)⟩,⟨⟨Z705,(R Z5383 u90 90),Z705,Z705⟩,⟨(R u71 Z2018 71),(R Z6558 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3352,Z4464⟩,⟨⟨Z938,(R Z5518 u93 93),Z938,Z938⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z7358 u28 28) u108 108),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3649,(R Z4966 u93 93)⟩⟩,⟨⟨⟨Z293,(R Z5148 u84 84),Z293,Z293⟩,⟨(R u30 Z1294 30),(R Z5778 u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R Z2635 u52 52),Z4082⟩,⟨⟨(R Z491 u90 90),(R Z5316 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,(R Z6254 u28 28),Z1659,Z1659⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5402 u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2083,(R Z6770 u68 68),Z2083,Z2083⟩,Z3422,Z4642⟩,⟨⟨(R Z1046 u53 53),(R Z5548 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2346 u125 125),(R Z7518 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3727,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5018,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5554 u93 93),Z1076,Z1076⟩,⟨(R u126 Z2386 126),(R Z7581 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3737⟩,⟨⟨(R u7 Z304 7),(R Z5158 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1362 u28 28),Z5796,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u116 (R u100 Z2695 100) 116),(R Z4119 u127 127)⟩,⟨⟨(R Z515 u12 12),(R Z5322 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1704 65),Z6314,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3020 57),Z4332⟩,⟨⟨Z761,(R Z5409 u90 90),Z761,Z761⟩,⟨(R u57 Z2095 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430,Z4682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5056 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R Z5575 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2429,(R Z7688 u28 28),Z2429,Z2429⟩,Z3787⟩,⟨⟨(R u71 Z329 71),(R Z5201 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1427,(R Z5842 u127 127),Z1427,Z1427⟩,(R u126 (R u117 Z2807 117) 126),(R Z4200 u93 93)⟩,⟨⟨Z599,(R Z5342 u90 90),Z599,Z599⟩,⟨(R u117 Z1900 117),Z6406,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4386 u93 93)⟩,⟨⟨Z804,Z5432,Z804,Z804⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7155 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3509,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5079 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5616 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3858⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5230 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6006 u68 68),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R Z2876 u127 127),(R Z4272 u90 90)⟩,⟨⟨Z679,(R Z5371 u90 90),Z679,Z679⟩,⟨Z1959,Z6498,Z1959,Z1959⟩,Z3319,(R (R Z4417 u93 93) u127 127)⟩,⟨⟨Z877,(R Z5493 u127 127),Z877,Z877⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7261 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3579,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5108 u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z5723,Z1222,Z1222⟩,(R u121 (R u117 Z2551 117) 121),Z3886⟩,⟨⟨Z459,Z5293,Z459,Z459⟩,⟨(R (R Z1605 u93 93) u127 127),Z6174,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4292 u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5389 u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6602 u98 98) u99 99),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3372,Z4578⟩,⟨⟨(R Z964 u84 84),(R Z5535 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7457 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3672,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5027,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1099 u54 54),(R Z5560 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u126 Z2393 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨(R u7 Z316 7),(R Z5172 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),Z5804,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u116 (R u100 Z2704 100) 116),(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R u76 Z529 76),(R (R Z5327 u90 90) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1732,Z6350,Z1732,Z1732⟩,(R u57 Z3030 57),Z4358⟩,⟨⟨(R Z783 u12 12),(R (R Z5416 u90 90) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u121 Z2119 121),(R (R Z6852 u68 68) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446,Z4702⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5060 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2438,(R (R Z7714 u99 99) u108 108),Z2438,Z2438⟩,Z3824⟩,⟨⟨(R u71 Z333 71),(R Z5206 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1450 30),(R Z5861 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u126 Z2816 126),Z4233⟩,⟨⟨Z629,(R Z5346 u90 90),Z629,Z629⟩,⟨(R u117 Z1911 117),(R Z6422 u99 99),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3120 u108 108) u128 128),(R Z4394 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5438,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2186 u98 98) u108 108),Z7202,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3534,Z4930⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5083 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5624 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2507,Z3862⟩,⟨⟨(R u1 Z392 1),Z5236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z6038,Z1554,Z1554⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z4276 u90 90)⟩,⟨⟨Z693,(R Z5375 u90 90),Z693,Z693⟩,⟨(R u7 Z1990 7),Z6522,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,Z4432⟩,⟨⟨Z909,(R Z5510 u93 93),Z909,Z909⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7275 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3633,(R Z4950 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z5113 u84 84) u93 93),Z269,Z269⟩,⟨Z1232,Z5758,Z1232,Z1232⟩,(R (R Z2584 u52 52) u58 58),(R Z4059 u90 90)⟩,⟨⟨(R Z466 u12 12),(R Z5302 u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1640,(R Z6194 u28 28),Z1640,Z1640⟩,(R u121 Z2953 121),(R Z4303 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5394 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z6638 u99 99) u108 108),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3385,Z4590⟩,⟨⟨Z971,(R Z5540 u93 93),Z971,Z971⟩,⟨(R Z2321 u61 61),(R Z7491 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3708,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5037,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5565 u93 93) u127 127),Z1114,Z1114⟩,⟨Z2403,(R Z7596 u28 28),Z2403,Z2403⟩,Z3762⟩,⟨⟨(R u71 Z320 71),(R (R Z5192 u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,(R Z5815 u127 127),Z1378,Z1378⟩,(R u117 Z2761 117),(R Z4162 u84 84)⟩,⟨⟨(R u76 Z578 76),(R (R Z5332 u90 90) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1736 u36 36),Z6366,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z3047 121),(R Z4371 u93 93)⟩,⟨⟨(R u76 Z791 76),(R Z5421 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u121 Z2126 121),(R Z6961 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5067 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z5598,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2450 u127 127),(R (R Z7751 u28 28) u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3829⟩,⟨⟨(R u7 Z337 7),Z5219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1473 u61 61),(R Z5970 u68 68),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2833,(R Z4254 u90 90)⟩,⟨⟨(R Z650 u93 93),(R (R Z5351 u90 90) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1931,Z6446,Z1931,Z1931⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4402 u93 93)⟩,⟨⟨(R u65 Z840 65),Z5466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2194,(R Z7220 u99 99),Z2194,Z2194⟩,Z3550,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5088 u84 84) u93 93),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1195,(R Z5646 u127 127),Z1195,Z1195⟩,(R u57 Z2521 57),Z3868⟩,⟨⟨(R u65 Z422 65),(R Z5267 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1569,Z6102,Z1569,Z1569⟩,(R u104 Z2914 104),(R Z4282 u90 90)⟩,⟨⟨(R Z702 u94 94),(R Z5380 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6542 u28 28) u99 99),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3339,Z4446⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5514 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2248,(R Z7322 u28 28),Z2248,Z2248⟩,Z3644,Z4960⟩⟩,⟨⟨⟨Z290,(R Z5120 u84 84),Z290,Z290⟩,⟨(R u121 Z1276 121),Z5771,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,(R Z4066 u93 93)⟩,⟨⟨(R u76 Z479 76),(R Z5312 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6222,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2961 121),(R Z4308 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5398 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6690 u108 108),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3412,Z4610⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5544 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2342 u125 125),Z7503,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3716,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5045,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1123 u94 94),(R Z5570 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2411,(R Z7627 u108 108),Z2411,Z2411⟩,Z3778⟩,⟨⟨(R u71 Z325 71),(R Z5197 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,(R Z5827 u127 127),Z1391,Z1391⟩,(R (R u117 Z2770 117) u125 125),(R Z4190 u90 90)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5337 u90 90) u93 93),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1790 u36 36),(R Z6386 u108 108),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z3060 121),(R Z4380 u93 93)⟩,⟨⟨Z799,(R Z5426 u93 93),Z799,Z799⟩,⟨Z2140,(R Z7031 u108 108),Z2140,Z2140⟩,Z3501,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),Z5603,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2454,(R Z7779 u99 99),Z2454,Z2454⟩,Z3833⟩,⟨⟨(R u71 Z362 71),(R Z5225 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5990 u28 28) u68 68),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u117 Z2854 117),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z654,(R Z5366 u90 90),Z654,Z654⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6470,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),(R Z4411 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5480 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2204,(R Z7244 u108 108),Z2204,Z2204⟩,Z3569,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5102 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1206,Z5710,Z1206,Z1206⟩,(R u121 (R u117 Z2544 117) 121),Z3882⟩,⟨⟨(R u65 Z431 65),(R Z5276 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),(R Z6130 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2941 57),(R Z4288 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5384 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2019 71),(R Z6566 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,(R Z4466 u127 127)⟩,⟨⟨Z940,(R Z5519 u93 93),Z940,Z940⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7362 u98 98),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3651,(R Z4968 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5150 u84 84),Z294,Z294⟩,⟨(R u30 Z1305 30),(R Z5782 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2637 u52 52),Z4086⟩,⟨⟨Z493,(R Z5317 u90 90),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5403 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2086 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424,(R Z4646 u127 127)⟩,⟨⟨(R u117 Z1053 117),(R Z5549 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u126 Z2377 126),(R Z7561 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3729,Z5012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21670 ok21670)
