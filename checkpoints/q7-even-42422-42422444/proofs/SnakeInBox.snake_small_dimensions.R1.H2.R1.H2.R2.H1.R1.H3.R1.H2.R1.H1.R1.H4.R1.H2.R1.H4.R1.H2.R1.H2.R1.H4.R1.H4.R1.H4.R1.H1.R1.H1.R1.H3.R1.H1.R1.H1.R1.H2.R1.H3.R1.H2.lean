import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105560230330379) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 1035947769519194202) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 8191246163922941165590) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301)) (node (node (lf 614411) (lf 16643866631) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 6124985639985762959368) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8781505954281794551846) (lf 130306155323533) (lf 130306155323533)) (lf 17249018081)) (node (node (lf 10403094675) (lf 16644735156) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 7969885227341442498568) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 990910679573217428) (lf 1071978769453793374) (lf 990910679573217428) (lf 990910679573217428)) (lf 3350935)) (node (node (lf 10671579283) (lf 1117012567777820744) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421881) (lf 7969930265536739541004) (lf 106115691421881) (lf 106115691421881)) (lf 53332690018385) (lf 819740897712504843))) (node (node (node (lf 1204359) (lf 1035940071326973963) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 126459139047526) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 936849887898239002) (lf 57729796874249) (lf 57729796874249)) (lf 1974385)) (node (node (lf 112711552835717) (lf 981870486714236956) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 5903651732698609958920) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7453376411968333201450) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 117108525670547) (lf 125359359426656) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 7969660049559096819724) (lf 1515703) (lf 1515703)) (node (lf 14564368585) (lf 891820485338775620) (lf 14564368585) (lf 14564368585)) (lf 3457357)) (node (node (lf 121506840682651) (lf 136353132757068) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 7305658332095684329492) (lf 14161584323) (lf 14161584323)) (lf 141302345441489) (lf 94567060389932))) (node (node (node (lf 4630683653) (lf 126452897726550) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 96766418878476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 972891882211803272) (lf 828759099197227040) (lf 972891882211803272) (lf 972891882211803272)) (lf 1153054011731607728)) (node (node (lf 1302663) (lf 900819993112412214) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 828753600028393480) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 7969930285327948841008) (lf 62128917192781) (lf 62128917192781)) (lf 3162391)) (node (node (lf 10671546515) (lf 16644472938) (lf 10671546515) (lf 10671546515)) (node (lf 12684976283) (lf 7453205258689818394636) (lf 12684976283) (lf 12684976283)) (node (lf 122610245066907) (lf 936857581124190278) (lf 122610245066907) (lf 122610245066907)) (lf 3440993)) (node (node (lf 2080595991) (lf 16644866260) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 7969876226739257507860) (lf 117111747322053) (lf 117111747322053)) (lf 129757741859012) (lf 123157383045216))) (node (node (node (lf 581639) (lf 1080987063388209163) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 130855843250256) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 936849888569327652) (lf 42336231399437) (lf 42336231399437)) (lf 140754200477880)) (node (node (lf 5436088337) (lf 1035937877538422856) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 882806691161735176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966728) (lf 936857586492899398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3244321)) (node (node (lf 14564139169) (lf 136353670496320) (lf 14564139169) (lf 14564139169)) (node (lf 12685058221) (lf 936849886958714892) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 999913473465630800) (lf 14832803997) (lf 14832803997)) (lf 3457393)) (node (node (lf 8191210140627843104918) (lf 1080987063388209238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 828750302432985110) (lf 1630279) (lf 1630279)) (lf 1071983720075411622) (lf 1008906381149601846)))) (node (node (node (node (lf 548871) (lf 105561572507659) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 136354072608858) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 828750302701420570) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574827)) (node (node (lf 1663115) (lf 1116987276057215004) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 7453151213295266594824) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 8191246172719034187814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248821441)) (node (node (lf 12013723795) (lf 15302295638) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 7674755336560062316552) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 7674737351848366751806) (lf 52232775721031) (lf 52232775721031)) (lf 3227973)) (node (node (lf 1286173) (lf 1080989268317175880) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 7305586274501646270484) (lf 106115557105825) (lf 106115557105825)) (lf 1585320401457315920) (lf 85767678558219))) (node (node (node (lf 1335435) (lf 14228185174) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 131956697186416) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 7305793443383040573466) (lf 110514274869385) (lf 110514274869385)) (lf 62129454063665)) (node (node (lf 7527046280383705464964) (lf 1117012564825030684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7305604282303086018568) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 891813893100847152) (lf 14966989007) (lf 14966989007)) (lf 3178765)) (node (node (lf 12147925125) (lf 136354475704416) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 7305586270103599759372) (lf 12953526453) (lf 12953526453)) (node (lf 16711950553) (lf 909834883848290372) (lf 16711950553) (lf 16711950553)) (lf 3408215)) (node (node (lf 121506572230797) (lf 1117024662674341964) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 7305703368091958116372) (lf 15235342531) (lf 15235342531)) (lf 8302034753247350751392) (lf 109963243479112))) (node (node (node (lf 11074084997) (lf 9060728918) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 130851279847436) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 972878685319921696) (lf 113813212455107) (lf 113813212455107)) (lf 2023603)) (node (node (lf 1695903) (lf 100067638591542) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 6494019600652427411464) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912858317001) (lf 891817192172601406) (lf 114912858317001) (lf 114912858317001)) (lf 3293463)) (node (node (lf 10805764245) (lf 16644472958) (lf 10805764245) (lf 10805764245)) (node (lf 104466222563498) (lf 828752500785184780) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867162) (lf 8781623065464292442182) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424615)) (node (node (lf 6375596055) (lf 131955623329898) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 7969885233938512265236) (lf 117111478853765) (lf 117111478853765)) (lf 129757741613220) (lf 126455917625355))) (node (node (node (lf 1630343) (lf 126459138850827) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 5682227753418909384712) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 891802893152731172) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2105581)) (node (node (lf 11879456909) (lf 116561924227148) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 972878683709308936) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 1071965575314260038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3162407)) (node (node (lf 972878685320429716) (lf 8855473088855513284672) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823350956087) (lf 7305766414088694906892) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1071978764487688286) (lf 69825498701915) (lf 69825498701915)) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 16644866134) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 909828289865531414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 197919610052710) (lf 100062672109579)))) (node (node (node (node (lf 286739) (lf 125357748445256) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 1035951068054077536) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 8191075029336124031002) (lf 48933703852101) (lf 48933703852101)) (lf 110621361578709332299202606)) (node (node (lf 81000833945388945089052676) (lf 136351522717724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 666607518621007880) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 8781650069469870669862) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 16644472918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8191291192222633558024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540282755513507910) (lf 8781541996272953114686) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3227975)) (node (node (lf 18143888187405) (lf 1035937873914544200) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 7674539170375017906196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123710025212065) (lf 125354794778635))) (node (node (node (lf 7158066364012550996100) (lf 126458065109003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 136354877915238) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 7453376403172240179226) (lf 119311039013061) (lf 119311039013061)) (lf 141303419363505)) (node (node (lf 1187979) (lf 918833291573428268) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 828750301493461000) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 999900284157935664) (lf 16040714443) (lf 16040714443)) (lf 3326221)) (node (node (lf 117108525670533) (lf 131956697628784) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581241) (lf 7231817308207136849932) (lf 1581241) (lf 1581241)) (node (lf 52232909840411) (lf 8191327254005001420868) (lf 52232909840411) (lf 52232909840411)) (lf 3391835)) (node (node (lf 8117414157133615939732) (lf 16644735062) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 936849887495585812) (lf 1613893) (lf 1613893)) (lf 9445746396616225063072) (lf 14228553863))) (node (node (node (lf 13221601413) (lf 125358956404826) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 122057602613296) (lf 12416508069) (lf 12416508069)) (node (lf 8043708269824413548682) (lf 7969885240535582031904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 135255098540210)) (node (node (lf 1140957193) (lf 125357211942976) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 765686710423339016) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 104465953521726) (lf 123709085556937) (lf 123709085556937)) (lf 3277083)) (node (node (lf 14563942551) (lf 100064014549046) (lf 14563942551) (lf 14563942551)) (node (lf 104465551409306) (lf 7453250294686092181516) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305051) (lf 8191291228506517274698) (lf 15101305051) (lf 15101305051)) (lf 3441003)) (node (node (lf 12819112095) (lf 131955623444592) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 909808495569223700) (lf 125907840311429) (lf 125907840311429)) (lf 57731273252903) (lf 16644472967))) (node (node (node (lf 1188989884648439812) (lf 15301853195) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11745468587) (lf 6493884492663606050824) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 855785095410728998) (lf 114912724082829) (lf 114912724082829)) (lf 1941693)) (node (node (lf 11879587985) (lf 136353133527116) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 7305766411889671651336) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 111063023288394) (lf 14295916691) (lf 14295916691)) (lf 3162411)) (node (node (lf 1269787) (lf 125358554284104) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 7674737324360576057356) (lf 12819292335) (lf 12819292335)) (lf 123710025195679) (lf 3383707)) (node (node (lf 10805813393) (lf 131949851967574) (lf 10805813393) (lf 10805813393)) (node (lf 927851487757353094) (lf 101165136936982) (lf 927851487757353094) (lf 927851487757353094)) (lf 1630363545428901930) (lf 116561117970443)))) (node (node (node (node (lf 1106053) (lf 109960223506504) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 136354475262048) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 7453250302382673575962) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317645164718)) (node (node (lf 112710479126669) (lf 1117004868243521564) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 7305586267904576503816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 936849888971980842) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 10537312403) (lf 1035947773143072858) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 8781623031379431981064) (lf 12416639157) (lf 12416639157)) (node (lf 123709622493385) (lf 7453376426261984362564) (lf 123709622493385) (lf 123709622493385)) (lf 3195211)) (node (node (lf 1279039888305586188) (lf 1117024662405906504) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 7305631310497920057364) (lf 5033730115) (lf 5033730115)) (lf 123710025113761) (lf 1080949679992307723))) (node (node (node (lf 1409392645) (lf 14228111371) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 108860778528776) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 7969930273233320935450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1153054011731837136)) (node (node (lf 1695889) (lf 136351522848812) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 6272631650169745866760) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 7305793455477668479024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293455)) (node (node (lf 10256632915856606773254) (lf 1080990366486626406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341483) (lf 7969687071156861091852) (lf 12819341483) (lf 12819341483)) (node (lf 190221619118106) (lf 7969903275824812474438) (lf 190221619118106) (lf 190221619118106)) (lf 3539291)) (node (node (lf 2214846491) (lf 125359359688800) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 1071957876316946452) (lf 125907571876035) (lf 125907571876035)) (lf 15504007363) (lf 119858848129114))) (node (node (node (lf 1105927) (lf 1080983764853276683) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 1507432) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 972865487422292000) (lf 981897982089117834) (lf 981897982089117834)) (lf 136356019617974)) (node (node (lf 2214731785) (lf 116561655791688) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 7453277314084833198088) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 972885284000301124) (lf 132505178579089) (lf 132505178579089)) (lf 3473693)) (node (node (lf 14563942549) (lf 1080989267109216310) (lf 14563942549) (lf 14563942549)) (node (lf 1548445) (lf 7969786150348663422988) (lf 1548445) (lf 1548445)) (node (lf 15101305045) (lf 8781650089261079969866) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 14966579355) (lf 1080983764853276758) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 999880488116797460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191) (lf 12080627723))) (node (node (node (lf 1138699) (lf 136354877718539) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 630578721601978376) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 101166210678822) (lf 121510062301381) (lf 121510062301381)) (lf 210015244632158)) (node (node (lf 1543675923) (lf 15302557876) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571364) (lf 7969876220142187741192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 121510599237829) (lf 1071971072872398928) (lf 121510599237829) (lf 121510599237829)) (lf 3522861)) (node (node (lf 120407194837147) (lf 1008916274136924232) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 7674755338759085572108) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926708908190) (lf 3539327)) (node (node (lf 12953329809) (lf 8855446081551400173658) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 8191210135125922136086) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177933) (lf 1008911876090232843))))) (node (node (node (node (node (lf 155653) (lf 1080969471201902603) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 136354072445018) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 891795196571336726) (lf 40136939708425) (lf 40136939708425)) (lf 1080994217999302828)) (node (node (lf 1155211) (lf 16643866635) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458380) (lf 828743704423596040) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132676) (lf 7305793449980110340134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17249018049)) (node (node (lf 12013707411) (lf 14228553854) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8191246156226359771144) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 130854232637544) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506497)) (node (node (lf 14698143899) (lf 981894678385999944) (lf 14698143899) (lf 14698143899)) (node (lf 106115691389089) (lf 8191327223218675843084) (lf 106115691389089) (lf 106115691389089)) (lf 53332690018337) (lf 918820090991050763))) (node (node (node (lf 1335431) (lf 112157300195339) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 131956697071722) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 999900282681540634) (lf 57730333745161) (lf 57730333745161)) (lf 62129856913489)) (node (node (lf 112711552966797) (lf 1008892084881113116) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 6493947543058389352456) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 7674737340853250474026) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 10537312389) (lf 1035951071677956192) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 666609717644263436) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 8781541999571487998020) (lf 16711885013) (lf 16711885013)) (lf 3490125)) (node (node (lf 86322065875085) (lf 1117012568046256204) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 747678908983590932) (lf 15235326147) (lf 15235326147)) (lf 123709622460577) (lf 1035922481355735084))) (node (node (node (lf 4630814725) (lf 126450683002891) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 108861046964236) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 7305703374689027883040) (lf 1663051) (lf 1663051)) (lf 1153054011597390000)) (node (node (lf 1433735) (lf 116560447832118) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 7305658325498614562824) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 8191327243009885143088) (lf 62128917192777) (lf 62128917192777)) (lf 3211543)) (node (node (lf 12282159251) (lf 12080627818) (lf 12282159251) (lf 12282159251)) (node (lf 12819259547) (lf 7674566187574735667212) (lf 12819259547) (lf 12819259547)) (node (lf 122610245001371) (lf 8781587036667273412678) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 4228112411) (lf 126458065141862) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 882786897804951572) (lf 125907840344261) (lf 125907840344261)) (lf 129757741858980) (lf 15302295687))) (node (node (node (lf 1122439) (lf 136354475335776) (lf 1122439) (lf 1122439)) (node (lf 101166882275492) (lf 130856782774366) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 101166076461092) (lf 44535388872717) (lf 44535388872717)) (lf 1153058410315055288)) (node (node (lf 5436219409) (lf 109963243241544) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 891813890416492552) (lf 12282405043) (lf 12282405043)) (node (lf 8265082710607389065360) (lf 972886383511928902) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277089)) (node (node (lf 14564139145) (lf 1117012567240949824) (lf 14564139145) (lf 14564139145)) (node (lf 12685058205) (lf 999900281742016524) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8781650092559614853200) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 1318945) (lf 136354475016278) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 8191075027137100775446) (lf 47833655337027) (lf 47833655337027)) (lf 1108012517094375590) (lf 1008906378532012043)))) (node (node (node (node (lf 155659) (lf 116561655423048) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1080989269927788640) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 7305631313796454940698) (lf 57730333745223) (lf 57730333745223)) (lf 69826572574823)) (node (node (lf 1155085) (lf 116560313417756) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 7674512142180183867400) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 891803992664358950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1157561459784024256)) (node (node (lf 14161207443) (lf 126455917625430) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7969903241739952013320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 7969885257028256448574) (lf 52232775720983) (lf 52232775720983)) (lf 3342661)) (node (node (lf 18143888236565) (lf 136354744303688) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 675621314945531924) (lf 106115288670369) (lf 106115288670369)) (lf 1585320401457315872) (lf 981870486713761803))) (node (node (node (lf 1335443) (lf 119860995612762) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 136354877751398) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013063) (lf 7674728324857902694426) (lf 119311039013063) (lf 119311039013063)) (lf 1657386792662138960)) (node (node (lf 7527046286980976582794) (lf 1008892086894460956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 7674539163777948139528) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 909828291610361904) (lf 16040730831) (lf 16040730831)) (lf 3195149)) (node (node (lf 14295408773) (lf 123157382938720) (lf 14295408773) (lf 14295408773)) (node (lf 1515701) (lf 7969669056758351577100) (lf 1515701) (lf 1515701)) (node (lf 16711885001) (lf 7969930296323065118788) (lf 16711885001) (lf 16711885001)) (lf 3424599)) (node (node (lf 88521223348365) (lf 1080976069211586636) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 792714905257377812) (lf 14161633475) (lf 14161633475)) (lf 9445746397716005191840) (lf 109963242962955))) (node (node (node (lf 13221568645) (lf 8456421387) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 111061009776666) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 999900283084193824) (lf 120410416455883) (lf 120410416455883)) (lf 1859795)) (node (node (lf 1695919) (lf 116561118920768) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 828755799051681800) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 936853188446388286) (lf 132505178595533) (lf 132505178595533)) (lf 3326231)) (node (node (lf 10134659209) (lf 8265006136212335362102) (lf 10134659209) (lf 10134659209)) (node (lf 104466222563482) (lf 7305658327697637818380) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253801626) (lf 999907975907491910) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342697)) (node (node (lf 6375858207) (lf 16644735082) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 8191246162823429537812) (lf 125907571875973) (lf 125907571875973)) (lf 1892455) (lf 12080701546))) (node (node (node (lf 1122313) (lf 15301689355) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 5903588682303826657288) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 7969930278730879074340) (lf 114912724082885) (lf 114912724082885)) (lf 2105565)) (node (node (lf 14026940557) (lf 1008918478797406284) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 999900281473581064) (lf 1499315) (lf 1499315)) (node (lf 8855446076609772716176) (lf 936859785516154954) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3227943)) (node (node (lf 972878684649324680) (lf 1035933475868033088) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732417495893667069982) (lf 7453340366678639755276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 69825498701911) (lf 3219847)) (node (node (lf 10805829789) (lf 15301853270) (lf 10805829789) (lf 10805829789)) (node (lf 98531217821735768159698950) (lf 936849887629803542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 1080963973643681803)))) (node (node (node (node (lf 548883) (lf 1035937874518523976) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 136354475098208) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 7305649328194964455450) (lf 57729796874309) (lf 57729796874309)) (lf 132507192058031)) (node (node (lf 81000834017446539126980612) (lf 954873082634895388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 8781316786604770230280) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 828759099868315690) (lf 5436465223) (lf 5436465223)) (lf 3260675)) (node (node (lf 1220629) (lf 12080627798) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 936823496263729160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540282755513507862) (lf 8191327250706466537534) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3260743)) (node (node (lf 1279039888305635348) (lf 1080973869248757832) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933327044768) (lf 7969687075554907602964) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123710025179345) (lf 1035913685262712860))) (node (node (node (lf 872488965) (lf 14227947531) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 136355548889194) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 7674737332057157451802) (lf 114912455598217) (lf 114912455598217)) (lf 132507191877809)) (node (node (lf 1187975) (lf 116560313548844) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 7305631303900850290696) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 101166881767472) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 117110136348821) (lf 16644866228) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 7305604284502109274124) (lf 16711688377) (lf 16711688377)) (node (lf 190221820584010) (lf 972885278631592004) (lf 190221820584010) (lf 190221820584010)) (lf 3440987)) (node (node (lf 8117414157133615939724) (lf 14228111446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953832472922519257092) (lf 972878684514615316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15504023779) (lf 14228553739))) (node (node (node (lf 11074183301) (lf 125358956036107) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 13289062470) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 891800694129475616) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130791)) (node (node (lf 2214731789) (lf 105565196730432) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 828759097586614280) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 891820490707484740) (lf 132505178579145) (lf 132505178579145)) (lf 3326235)) (node (node (lf 14563860617) (lf 1117012566569861174) (lf 14563860617) (lf 14563860617)) (node (lf 1581245) (lf 828759097855049740) (lf 1581245) (lf 1581245)) (node (lf 14832853205) (lf 936859780147445834) (lf 14832853205) (lf 14832853205)) (lf 3457387)) (node (node (lf 14966595743) (lf 16644735102) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 7969930269934786052116) (lf 125908377182341) (lf 125908377182341)) (lf 61029808136231) (lf 16644472843))) (node (node (node (lf 1122437) (lf 126450951569419) (lf 1122437) (lf 1122437)) (node (lf 11611234467) (lf 828739306377019400) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 936849888703545382) (lf 121509793849541) (lf 121509793849541)) (lf 1810621)) (node (node (lf 14027071633) (lf 14228553814) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 7305793433487435923464) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 972891881070067792) (lf 14698569923) (lf 14698569923)) (lf 3244331)) (node (node (lf 10404098780955983101962) (lf 1080980472224153672) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 7969885229540465754124) (lf 12819292319) (lf 12819292319)) (lf 123160269373646) (lf 3408255)) (node (node (lf 12953329821) (lf 16644030550) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 1071957876451164182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 199018785882154) (lf 105562176667712)))) (node (node (node (node (lf 1204357) (lf 981896874993221643) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 126459138883686) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 7674611231267590848538) (lf 57729259970569) (lf 57729259970569)) (lf 131957436039342)) (node (node (lf 112711552868493) (lf 116558702231580) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 7969669054559328321544) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 999900283755282474) (lf 6375989323) (lf 6375989323)) (lf 3482023)) (node (node (lf 12147925139) (lf 1080983769416859738) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297269) (lf 999873891047030792) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930389) (lf 7674737355146901635140) (lf 136904298930389) (lf 136904298930389)) (lf 3260747)) (node (node (lf 88521223397525) (lf 1080973870188331080) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 7674566191972782178324) (lf 5033746499) (lf 5033746499)) (lf 123709890961617) (lf 85770362912779))) (node (node (node (lf 2483134469) (lf 119855827861590) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199971) (lf 122054918258696) (lf 30239724199971) (lf 30239724199971)) (node (lf 936859236700815496) (lf 936833391868379162) (lf 936859236700815496) (lf 936859236700815496)) (lf 1153054011731837104)) (node (node (lf 1302667) (lf 1026932876769853484) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 6493992579054663139336) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7674737344151785357360) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 10256777031044682629126) (lf 136354878357606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819341467) (lf 8191048000041778364428) (lf 12819341467) (lf 12819341467)) (node (lf 1558297154224209946) (lf 909835983359918150) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3318163)) (node (node (lf 2214846487) (lf 136354475966560) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7305766418486741418004) (lf 117111747289283) (lf 117111747289283)) (lf 15504007331) (lf 119858847760395))) (node (node (node (lf 73735) (lf 119855223881739) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 15973417070) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 999887085186564128) (lf 1679437) (lf 1679437)) (lf 141303956299961)) (node (node (lf 3288473609) (lf 109963243077704) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 7969786148149640167432) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 999906881764573252) (lf 132506252353737) (lf 132506252353737)) (lf 3490077)) (node (node (lf 14563844233) (lf 8855473083357955145782) (lf 14563844233) (lf 14563844233)) (node (lf 12953559221) (lf 882806691430170636) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 8191327260602071187536) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 12819095703) (lf 136354072313942) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1071938082557460500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 135805189808295) (lf 900819990092513334))) (node (node (node (lf 106507) (lf 126452897923174) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 5534689829625983565832) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 1071957877524906022) (lf 130306155323589) (lf 130306155323589)) (lf 210015244632126)) (node (node (lf 1812111379) (lf 126458065748070) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163571348) (lf 8191237149027105013768) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311307415701) (lf 999917876880851032) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 10537361555) (lf 136352864321608) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 7969903243938975268876) (lf 175926223028272) (lf 175926223028272)) (lf 123160269275294) (lf 9060401163)) (node (node (lf 15100813457) (lf 1117015867520712794) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 7305793441184017317910) (lf 1646665) (lf 1646665)) (lf 16175177901) (lf 125357210992651))))) (node (node (node (node (node (lf 286725) (lf 136352327852096) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 1117024663613866074) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 7969930271034297679894) (lf 48933703852103) (lf 48933703852103)) (lf 1957999)) (node (node (lf 1269899) (lf 131949851967499) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 7231790284410349322248) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 7674737338654227218470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248952545)) (node (node (lf 14161191059) (lf 119858847760470) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 891787499989942280) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 7305793463174249873470) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522881)) (node (node (lf 14698111123) (lf 1117015866312753224) (lf 14698111123) (lf 14698111123)) (node (lf 106115691323553) (lf 972854492306014220) (lf 106115691323553) (lf 106115691323553)) (lf 53332689952801) (lf 116558702632988))) (node (node (node (lf 1597575) (lf 1080976068271767563) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 15301853290) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 101165405372442) (lf 114912455614661) (lf 114912455614661)) (lf 62129856913457)) (node (node (lf 6346382602072256233604) (lf 85770363387932) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 828747002958528520) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 891806191687614506) (lf 14027448523) (lf 14027448523)) (lf 3293449)) (node (node (lf 12147990677) (lf 123157382774880) (lf 12147990677) (lf 12147990677)) (node (lf 16711622839) (lf 5682272791614206427148) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 7674755369545411149892) (lf 136904298930377) (lf 136904298930377)) (lf 3539277)) (node (node (lf 103914386186389) (lf 1117015866581188684) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 828755799856988180) (lf 13624729795) (lf 13624729795)) (lf 141302345375905) (lf 1035922479140667403))) (node (node (node (lf 9463472261) (lf 7114244107) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 114358605185036) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 891813892027105312) (lf 58829979623499) (lf 58829979623499)) (lf 2023651)) (node (node (lf 1695879) (lf 1008906384169500726) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 7969741112153366380552) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 972874283515314224) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227927)) (node (node (lf 100615985488019) (lf 136355549446256) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819194011) (lf 7969714092754625363980) (lf 12819194011) (lf 12819194011)) (node (lf 120410684874907) (lf 8191327255104513048646) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 6375596059) (lf 1080990368634110054) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 7453376399873705295892) (lf 112713432342661) (lf 112713432342661)) (lf 125909249589412) (lf 15302295563))) (node (node (node (lf 1237127) (lf 123154363039840) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 15972810856) (lf 96768164659336) (lf 96768164659336)) (node (lf 12248998395249496195084) (lf 7674737337554715590692) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905708208312)) (node (node (lf 9731940489) (lf 1080973873812209736) (lf 9731940489) (lf 9731940489)) (node (lf 1482931) (lf 909828288926007304) (lf 1482931) (lf 1482931)) (node (lf 8855378520966094717072) (lf 999907981276201030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195173)) (node (node (lf 828750302433935496) (lf 8486511185782886891584) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992669) (lf 101164465848332) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 999917871512141912) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 53330676293661) (lf 123153758814294) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 7305658333195195957270) (lf 47834058006599) (lf 47834058006599)) (lf 1108016365720617126) (lf 1035927978913873974)))) (node (node (node (node (lf 286731) (lf 109960223178824) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 136354744500320) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 7674566195271317061658) (lf 48933166964745) (lf 48933166964745)) (lf 69826438324327)) (node (node (lf 42334217805837) (lf 1008905283047260188) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 7969660047360073564168) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 972868785957175334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3195139)) (node (node (lf 12013756563) (lf 12080463958) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 909801898499457032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 8191246185913173721150) (lf 48934106488855) (lf 48934106488855)) (lf 3162439)) (node (node (lf 18143888236557) (lf 1035937872572366920) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 828747003763834900) (lf 141300197695665) (lf 141300197695665)) (lf 1585320401457250336) (lf 1008892087498440732))) (node (node (node (lf 1597587) (lf 15302557707) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 1117024664419172454) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614601) (lf 7969876230037792391194) (lf 114912455614601) (lf 114912455614601)) (lf 1657386792661942320)) (node (node (lf 7527046286980775231620) (lf 1080989265364385820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 693629116385280008) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 936849889374634032) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 14295670933) (lf 126459139489894) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 6272586616372495335436) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 8191291225207982391364) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3490135)) (node (node (lf 6936696433977169445004) (lf 119860995244118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235375299) (lf 891813891221798932) (lf 15235375299) (lf 15235375299)) (lf 9445746397716005126304) (lf 112162266734668))) (node (node (node (lf 10000375941) (lf 1008926172358901850) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 108862389141536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 101165808025632) (lf 120410282221763) (lf 120410282221763)) (lf 1859763)) (node (node (lf 7600842271574581133446) (lf 105565196566592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 7305676339897124077576) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 972881985465417790) (lf 132505178595529) (lf 132505178595529)) (lf 3162395)) (node (node (lf 14563860629) (lf 8265042165009354391606) (lf 14563860629) (lf 14563860629)) (node (lf 104466222497946) (lf 828755799320117260) (lf 104466222497946) (lf 104466222497946)) (node (lf 990912328639266970) (lf 8781650087062056714310) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359083)) (node (node (lf 10805829787) (lf 14228111466) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 891794097059708948) (lf 125908377247941) (lf 125908377247941)) (lf 61029942616135) (lf 12080463883))) (node (node (node (lf 1188959098322862084) (lf 131956697071627) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 6051162634893771505672) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8191327236412815376420) (lf 121510062301387) (lf 121510062301387)) (lf 2105533)) (node (node (lf 10805715081) (lf 125358017249356) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 101164197412872) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 972888582535184458) (lf 14698586323) (lf 14698586323)) (lf 3260711)) (node (node (lf 972878685320429704) (lf 1026932878648901704) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575607) (lf 7305793435686459179020) (lf 12953575607) (lf 12953575607)) (lf 69825364451415) (lf 3416479)) (node (node (lf 12953329823) (lf 126452293746774) (lf 12953329823) (lf 12953329823)) (node (lf 127007083520195) (lf 972878684648833046) (lf 127007083520195) (lf 127007083520195)) (lf 199018987479114) (lf 900825487650652224)))) (node (node (node (node (lf 548899) (lf 1035937872303685643) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1117024664016519264) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 7305658335394219212826) (lf 44535120437257) (lf 44535120437257)) (lf 131957436235982)) (node (node (lf 112709673787525) (lf 1117002669220233244) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 6493929528659879837704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 7305703380186586021930) (lf 6376005711) (lf 6376005711)) (lf 3285391)) (node (node (lf 1243008891726479364) (lf 1008926175378800730) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115288719541) (lf 8191327221019652587528) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 972881980096708670) (lf 1777753) (lf 1777753)) (lf 3293511)) (node (node (lf 1279039888305635340) (lf 136352864485448) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602263833815416992) (lf 693635713455046676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025179297) (lf 1035913683047514123))) (node (node (node (lf 1409359877) (lf 16644735111) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 16644030570) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013001) (lf 891797395594592282) (lf 119311039013001) (lf 119311039013001)) (lf 132507057660081)) (node (node (lf 1302673) (lf 1008905284121002028) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 7969714090555602108424) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1071957878195994672) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 15302295678) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 7453178237092054122508) (lf 16711688377) (lf 16711688377)) (node (lf 190221820583962) (lf 999906876395864132) (lf 190221820583962) (lf 190221820583962)) (lf 3473755)) (node (node (lf 8117414155484147122316) (lf 1008926177526284378) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459205866317692932) (lf 999900282278887444) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 15369789635) (lf 12080701526))) (node (node (node (lf 13221666949) (lf 1035947767908483083) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 14497022040) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 936836690403262496) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712130743)) (node (node (lf 3288473613) (lf 136352328220736) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 7010555456314998652936) (lf 16174686381) (lf 16174686381)) (node (lf 114912724066449) (lf 909834889216999492) (lf 114912724066449) (lf 114912724066449)) (lf 3375389)) (node (node (lf 10805747849) (lf 8486511180285328752694) (lf 10805747849) (lf 10805747849)) (node (lf 1548469) (lf 7305703363693911605260) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 8191327257303536304202) (lf 14832853197) (lf 14832853197)) (lf 3506539)) (node (node (lf 10671579287) (lf 125358956036182) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 936830093333495828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1612349146718330950) (lf 16644472971))) (node (node (node (lf 1187977) (lf 1080990363466727526) (lf 1187977) (lf 1187977)) (node (lf 11745452195) (lf 7305541231908302716936) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 972878685722574886) (lf 112713566560397) (lf 112713566560397)) (lf 140753327849660)) (node (node (lf 14027202705) (lf 119860995981402) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 7453367386077380771848) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 999913478834339920) (lf 14698569875) (lf 14698569875)) (lf 3375405)) (node (node (lf 85232590831888008332066826) (lf 136353670561864) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 891789699013197836) (lf 864796144030826654) (lf 864796144030826654)) (lf 1008928926708908190) (lf 3473791)) (node (node (lf 15100813469) (lf 1026943874973302874) (lf 15100813469) (lf 15100813469)) (node (lf 1035937878814244998) (lf 7305766419586253045782) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1630363545428901930) (lf 981890277923356683)))) (node (node (node (node (lf 1335429) (lf 1008918473160097803) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1080990369707851878) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 882806692369694746) (lf 57730333810761) (lf 57730333810761)) (lf 1080995317645164718)) (node (node (lf 95118293049477) (lf 1035944472997576732) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 8191029983444245594120) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 101166479114282) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 14295408787) (lf 136354073051226) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 1071931485487693832) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 7969885260326791331908) (lf 15101272277) (lf 15101272277)) (lf 3342667)) (node (node (lf 88521223397517) (lf 136352864649288) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 123709890961569) (lf 98967589584907))) (node (node (node (lf 4630618117) (lf 123154362794070) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 81373255860236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 972862188887408666) (lf 972888033719779464) (lf 972888033719779464)) (lf 1085498367919390896)) (node (node (lf 1433739) (lf 1117004869317263404) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 828752500516749320) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 7969885249331675054128) (lf 53331750395977) (lf 53331750395977)) (lf 3227925)) (node (node (lf 10256777044239291965446) (lf 126455917822054) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685041835) (lf 828750301761896460) (lf 12685041835) (lf 12685041835)) (node (lf 121510733373595) (lf 7969930297422576746566) (lf 121510733373595) (lf 121510733373595)) (lf 3375457)) (node (node (lf 4228128799) (lf 126459139752038) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 855765300040679444) (lf 125907840311491) (lf 125907840311491)) (lf 125909316706469) (lf 123157383012448))) (node (node (node (lf 188423) (lf 1035951066443415563) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 122059347443786) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 828755800930730020) (lf 44535388921925) (lf 44535388921925)) (lf 136905775325369)) (node (node (lf 5435957257) (lf 1008916279774150728) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 792708308187611144) (lf 16174817457) (lf 16174817457)) (node (lf 132505178546321) (lf 107764488405060) (lf 132505178546321) (lf 132505178546321)) (lf 3522845)) (node (node (lf 14564139157) (lf 1035927978309894198) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 891813890684928012) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 972891875701358672) (lf 15101304989) (lf 15101304989)) (lf 3375473)) (node (node (lf 14966579351) (lf 125359358738518) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 828747003898052630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846534) (lf 918834384642424843))) (node (node (node (lf 221195) (lf 126452293746699) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 5682263782215928414216) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 7305766428382346068006) (lf 114912724033677) (lf 114912724033677)) (lf 210015244501054)) (node (node (lf 1812127763) (lf 14228553834) (lf 1812127763) (lf 1812127763)) (node (lf 828761849185206420) (lf 882780300735184904) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510330671253) (lf 118759604682840) (lf 121510330671253) (lf 121510330671253)) (lf 3211569)) (node (node (lf 120407060603027) (lf 109959619199048) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 8191264172823892541452) (lf 175926223028256) (lf 175926223028256)) (lf 122610177917086) (lf 123154362793995)) (node (node (lf 15101075617) (lf 1080989269525135450) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 15906676941) (lf 1035933476472012864))))) (node (node (node (node (node (lf 548869) (lf 105562176995392) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1080983765792981082) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 972859989864153110) (lf 57729796874311) (lf 57729796874311)) (lf 62129856929895)) (node (node (lf 1400971) (lf 810742501396021276) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 7305577260705321746440) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 7969885243834116915238) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248952513)) (node (node (lf 10403111059) (lf 123157382692950) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8781541966586139164680) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573102740) (lf 7453376422963449479230) (lf 990910679573102740) (lf 990910679573102740)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 1008916276150272072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 8781623033578455236620) (lf 106115557171377) (lf 106115557171377)) (lf 53332287299617) (lf 116558701756427))) (node (node (node (lf 1204363) (lf 112158642372619) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 136355549839472) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125765) (lf 7674701303260138422298) (lf 119310502125765) (lf 119310502125765)) (lf 62129856716849)) (node (node (lf 7526974222789667537028) (lf 8265123215508996046876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 7231817306008113594376) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 8191291210914331230250) (lf 14027448519) (lf 14027448519)) (lf 3326217)) (node (node (lf 14295474325) (lf 1080987067951743072) (lf 14295474325) (lf 14295474325)) (node (lf 12953526453) (lf 828744804203675660) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 7969903274725300846660) (lf 15101272265) (lf 15101272265)) (lf 3178833)) (node (node (lf 103914386186381) (lf 136354744336460) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 765693307493105684) (lf 14161600707) (lf 14161600707)) (lf 9445746397716005191888) (lf 105565196386315))) (node (node (node (lf 10000343173) (lf 16644104278) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 122055186694156) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 936849888300892192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635)) (node (node (lf 1433759) (lf 125356540854326) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 747672311913824264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298454544) (lf 8781623053369664536624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277079)) (node (node (lf 819742003734659206) (lf 131953475960944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12013887643) (lf 8781370831999322030092) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867210) (lf 972886378143219782) (lf 999920078253867210) (lf 999920078253867210)) (lf 3539297)) (node (node (lf 4228112407) (lf 126458065305702) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 7674737328758622568468) (lf 125908377215173) (lf 125908377215173)) (lf 1062975421309026468) (lf 126455917895782))) (node (node (node (lf 1368199) (lf 123153758814219) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 5460866824533992112136) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 7969885242734605287460) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140754200232120)) (node (node (lf 10805715085) (lf 136352865091656) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 936849886690279432) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 108864000032838) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3309861)) (node (node (lf 972865490509791368) (lf 1080989267780304960) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 1071957875780075532) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 1071975465952804952) (lf 53332690034775) (lf 53332690034775)) (lf 3449251)) (node (node (lf 10625612834976808796176) (lf 131956697071702) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 891813891356016662) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243913) (lf 1035927976698888203)))) (node (node (node (node (lf 548875) (lf 1008916276754251848) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 125359358984288) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 7969714100451206758426) (lf 57729259986953) (lf 57729259986953)) (lf 110620845065368920025317422)) (node (node (lf 80999653353768227677749252) (lf 98966516351004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 8191020976244990836744) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 999890383721447462) (lf 1695823) (lf 1695823)) (lf 3219847)) (node (node (lf 14161240211) (lf 131953475846230) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 7969930263337716285448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 891817186803892286) (lf 52232641372183) (lf 52232641372183)) (lf 3211591)) (node (node (lf 15944730714125) (lf 8855473093253559795784) (lf 15944730714125) (lf 15944730714125)) (node (lf 7121298999747529801888) (lf 7305604288900155785236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123710025212113) (lf 1008892084880637963))) (node (node (node (lf 1597603) (lf 126458065379430) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 1080990362862747750) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125705) (lf 882790196339834906) (lf 119310502125705) (lf 119310502125705)) (lf 141303419363537)) (node (node (lf 81605370723245044590002182) (lf 136349911695388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 6493974564656153624584) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 972878686393663536) (lf 14966972619) (lf 14966972619)) (lf 3260685)) (node (node (lf 99516339626117) (lf 15302295658) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 828747003226963980) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 936856481612562500) (lf 1794139) (lf 1794139)) (lf 3359067)) (node (node (lf 8117288054694580748428) (lf 123159530176598) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8338874188302428700867) (lf 909828289731313684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9445746397715736690848) (lf 112162266251275))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 12349390886) (lf 11879637157) (lf 11879637157)) (node (lf 120410416439491) (lf 1071957877122252832) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 1187857) (lf 1008911881727639616) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 7969759126551875895304) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 999903583229689918) (lf 132506252353743) (lf 132506252353743)) (lf 3195163)) (node (node (lf 10805764233) (lf 1008906378532274230) (lf 10805764233) (lf 10805764233)) (node (lf 103366039781530) (lf 7305676342096147333132) (lf 103366039781530) (lf 103366039781530)) (node (lf 999919527894007962) (lf 1071965570348154950) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391851)) (node (node (lf 10805829783) (lf 136355549708400) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 8781541973183208931348) (lf 117111747289221) (lf 117111747289221)) (lf 61029942616103) (lf 131953475846155))) (node (node (node (lf 9740205138888510980100) (lf 16644866183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 6272523563778688778248) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323595) (lf 972867686445547556) (lf 130306155323595) (lf 130306155323595)) (lf 1941725)) (node (node (lf 14026940553) (lf 1080976072835465292) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1071957875511640072) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 999910180299456586) (lf 14295916739) (lf 14295916739)) (lf 3309863)) (node (node (lf 972878685320413320) (lf 1117004871196311624) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575583) (lf 7453376395475658784780) (lf 12953575583) (lf 12953575583)) (lf 123710025195727) (lf 3359103)) (node (node (lf 15100813471) (lf 16643866710) (lf 15100813471) (lf 15100813471)) (node (lf 127007486173379) (lf 999900282413105174) (lf 127007486173379) (lf 127007486173379)) (lf 199018987479082) (lf 918839882200645643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352864723016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 1080987064327864416) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57730333745221) (lf 7305676349792728727578) (lf 57730333745221) (lf 57730333745221)) (lf 131957436235950)) (node (node (lf 95118293082253) (lf 918820093004709916) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 828744803935240200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 909828291207708714) (lf 7449747535) (lf 7449747535)) (lf 3293443)) (node (node (lf 151734014066692) (lf 125358956773466) (lf 151734014066692) (lf 151734014066692)) (node (lf 12416639157) (lf 972852293282758664) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1071961172301643838) (lf 53332287348809) (lf 53332287348809)) (lf 3342663)) (node (node (lf 1279038238836817932) (lf 109959619362888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 828750302298767380) (lf 4765294659) (lf 4765294659)) (lf 141302345490641) (lf 85769020735499))) (node (node (node (lf 2483101701) (lf 16644734987) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 136355549003888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819716) (lf 7674755346455666966554) (lf 972891882211819716) (lf 972891882211819716)) (lf 141303419117745)) (node (node (lf 1433745) (lf 125356406571052) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 720650714149552136) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 7305766433879904206896) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 1237015) (lf 126455917658214) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 7674539165976971395084) (lf 2039993) (lf 2039993)) (node (lf 1558297154224209946) (lf 1071964470836527172) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490139)) (node (node (lf 8117414157133615890572) (lf 136354073313370) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713432342723) (lf 101165002719252) (lf 112713432342723) (lf 112713432342723)) (lf 15369789603) (lf 12080300043))) (node (node (node (lf 13221798021) (lf 119853881704459) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 14899675230) (lf 11879637129) (lf 11879637129)) (node (lf 981896882577490058) (lf 8191327234213792120864) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577781943)) (node (node (lf 5435957261) (lf 918844287226576968) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 7305703361494888349704) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 936856486981271620) (lf 132506252353741) (lf 132506252353741)) (lf 3391773)) (node (node (lf 12416458901) (lf 1035953270835429430) (lf 12416458901) (lf 12416458901)) (node (lf 1548461) (lf 7453277316283856453644) (lf 1548461) (lf 1548461)) (node (lf 14832853149) (lf 972888577166475338) (lf 14832853149) (lf 14832853149)) (lf 3539307)) (node (node (lf 12819095707) (lf 1035947767908483158) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 972858890352525332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 127008828350631) (lf 12080701566))) (node (node (node (lf 1646729) (lf 1080990361923141643) (lf 1646729) (lf 1646729)) (node (lf 783720904639398026) (lf 7969624018563054534664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 999900283486847014) (lf 130305886871693) (lf 130305886871693)) (lf 69826438225983)) (node (node (lf 1204243) (lf 123159530864736) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 7674728314962298044424) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 114361558171728) (lf 119311307530437) (lf 119311307530437)) (lf 3506477)) (node (node (lf 10671595675) (lf 981894675970048072) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 8781541968785162420236) (lf 1581121) (lf 1581121)) (lf 123160269373598) (lf 3506559)) (node (node (lf 123708011454621) (lf 8486511200076538052698) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177416278150) (lf 7969849206241004863510) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16175177957) (lf 1008911878707740736)))) (node (node (node (node (lf 1597573) (lf 1035940073541779532) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 136354878750822) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 891813891624452122) (lf 48933703852041) (lf 48933703852041)) (lf 131407076245678)) (node (node (lf 112710479093893) (lf 1080980469271363612) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 675614717875765256) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1071957877793341482) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 99516339626131) (lf 119858848055386) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 7305577262904345001996) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 8191246189211708604484) (lf 136903762026697) (lf 136903762026697)) (lf 3375437)) (node (node (lf 103914654638235) (lf 136353670594636) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 720657311219318804) (lf 13624713411) (lf 13624713411)) (lf 123709890896033) (lf 819749699241558060))) (node (node (node (lf 2483200005) (lf 123151745466379) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 87970325725196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972891882211819656) (lf 828755800662294560) (lf 972891882211819656) (lf 972891882211819656)) (lf 9445818464107209818288)) (node (node (lf 1695883) (lf 136353670332460) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 6494001586253917896712) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 891809490222497840) (lf 62127843418185) (lf 62127843418185)) (lf 3326229)) (node (node (lf 84023517546408279781031942) (lf 131953475846250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685041819) (lf 7305631306099873546252) (lf 12685041819) (lf 12685041819)) (node (lf 122610245066955) (lf 8191291226307494019142) (lf 122610245066955) (lf 122610245066955)) (lf 3408225)) (node (node (lf 6375612447) (lf 15302557802) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 7305793440084505690132) (lf 125908377182403) (lf 125908377182403)) (lf 130307497435301) (lf 123157382692875))) (node (node (node (lf 319495) (lf 123152416636939) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 122059750096976) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 828759099465662500) (lf 44535388921869) (lf 44535388921869)) (lf 140754200477912)) (node (node (lf 3288604689) (lf 125357748813896) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 855785093397463048) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 909835988728627270) (lf 132506252353681) (lf 132506252353681)) (lf 3211553)) (node (node (lf 14563942537) (lf 1117002671636152384) (lf 14563942537) (lf 14563942537)) (node (lf 12953559197) (lf 909828289194442764) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 8781623070961850581072) (lf 14832804045) (lf 14832804045)) (lf 3408241)) (node (node (lf 14966841503) (lf 1035951066443415638) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 7305604289999667413014) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1108016365720846502) (lf 116560447463478))) (node (node (node (lf 352267) (lf 131948912394251) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 5903624711100845686792) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 855775195645329446) (lf 121510062301325) (lf 121510062301325)) (lf 17249018097)) (node (node (lf 10134659219) (lf 131955623886960) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 7674737322161552801800) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573217476) (lf 122058139566174) (lf 990910679573217476) (lf 990910679573217476)) (lf 3309887)) (node (node (lf 14698127515) (lf 8265123239698251857992) (lf 14698127515) (lf 14698127515)) (node (lf 175926222913568) (lf 8781559983183671934988) (lf 175926222913568) (lf 175926222913568)) (lf 1843297) (lf 98966515712011)) (node (node (lf 8265006124671624773776) (lf 125358956331098) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964805) (lf 7969885235038023893014) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 1035933474257109003))))))
set_option maxRecDepth 524288 in
private def p23019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a86350806c8edb0e741ed476b8e0a0df23b4c55b03fd0e8e1d183a10ca11d9e15f83748d771aec03647658cfe199a3b1c7430b110b1e06a803b05020b1a189c0f309c50c2e1858649062500260408008858f01ec163475b80be37da057c05f015d1c6e0dd871a8eb3126c70347538376390a3a6c1bb1c4d1d260dd8e048e4f01ec3934745883e36b2038c05b00e101be02d806e82e701f40b9423d80be08f2049c07b012505d603e8174811f01ec04743e980c20fa21f5c06107d5090602f82408277017409d413d80ba04f209cc05d0271111e0408446812301ec048472b8ece1d22383c7670e551b5e3b686d68d231d9434846bd8eca1af2359c7690d651c1638387048df31c1c37c46dd8e0e1b723a1c7450e851cde3a287368e5b1d1439647238e8a1c8a36dc7450db51d2e3b187528e431d8c390473b8ee21d32380c7010e951c2e380870a8dcf1cec3ad46e58e761b9a371c7590dc51a363b5868c8d2f1dac37240178d2e005a349c693002d1a4634880168d1b1a3400b4df580be37d26e7c5611b9d374e1aa8dd29b8f0d546e342b5810e0ad2216c069085936060778d8088a3022422840ad810602b2054c0830151114e044845288af022422b424d80ce093213bc08704ed0fce03483f2828f01940a340a78106029a052c083014902ae04180aa9ae702146b94187810a061a1fac06907e90fde03483f69bb3194c6ec4da5874a36926b7c0671add392e15f8e129c1f16d41d741af81b6383a0d6c1af0ce606b2724c6010525391e300848287f301a41fc4e458b2a074c2bd46ff81e613921c9c73b0dfd0e3e1c9866d071d1c76380871c9c371aa4366c7690d991bbe00b8e1b0ddd390e07c81389c8300b41ee4e3f820200c20a1c143022138f615c861e847f017c11f4e3b81ea38e625480cc9c6f0b3c06646958d2a1a726f6c00300db016c03640af9bda02ba6fac2a31be91c663b587189c6b021c15680cc88ab022422a4e3385b20332714c05b1c5137c60578df1027538a671483e888b3022422c4e31895215f2717c3050d4938b625b857c9c5738ac22c47278066024a379c6a10de5131639384c49c5700940664e29800e01ba713c05b0275131e2c284c68d671acc0574df79bee08fa364c3050d91389602d803700d9381606c829d0d4937fe02d870c8d930a9c352c05b0d4a1cec377823d002200146ff46a580b61a943648e049bdb37b4120468f802e02bc347868c9c470acc30f4d8d819613a2384c7650e111c5e3808716898f02bc2638d8d0d65388615986388d771aec08a4e1f877235fa70ec6a10d5938362b3853484df01fc137428d810603a41468e0c9c371cec34b4e198ee61cc63b687308d731ae40574e178ad619f270ac4310c8506ae07381aa8d771aec3b5869e9c2712ac0664e0981ca3822378c7690de11bae3b286ea9c231b84350c7650d41383e02f8e0e827f01740578df1027d383e01a806c8d571dac35546fb8df60b22706c04f014937b66f686ea83ef07dc1ca4e0b815e024435987690d513826041804501491ade35b80ae8e231d943884e078736143c1f54e0580da000c09c42c7811e0b1c37ec6ab0ed61bf2701c0891c0312940664dfd9be202ba362c7650d8937c63628ded8eca1ada0d5c083035637b2360c7690d811c6e02e803701b21c3603680af1be21a72368c7590da11bb621283d88dd337f437446cf8ed21ba235ac76b0d9d1a563b4870c8d1f1dac35a400982ea1b3c368868f0d2a1ad438d80af0012111a363c6c70eb21bb26ffc13900da1b046fec7690d3937ee19083109b4702246d146998d321bba6fcc7730e9f1db43a74df78dde02bc34c86b89beb081411e4df3858e1bee05786fb1be31da43594def873e17026f6c04d01491d8619186608d371a6c3b04db5845636d26f5c4b30b4d37a6255861e9bcf0f046f2c55f09fd378e04c848c9bc303cc0ff4ddf85c60bea6eec0cb0af5376e33f86609bb319fc32f4dd7864a19926eac359024a374e1728dd1865e0bea6e7c1f1024e06c26e5c3551b95373625d86389b970cac6e34dc980ee10fa6e3c2e5025a0bea6a1c60b07ce350a397c72f0ee21b526e2c10f021a19426e1c7710e5d37061a5834d05e209da15ac2b504ed1dbe2af85fd079a120a275c76f0ee21d72270c4e1017213aa6dfc5c11b7b19bc27f4dbb803600b41eb420b841608241a74db986960d3c0438209056e09da6c5c3a51b1536de04484ad074a11626dac32706b60be26d8cdb1161e101c5804db38d02199a6d8cdad1626102c57f4daf86ae0d3a6d6c41d080a2c121f8c06907e136ae3ac86c69b530d5417282f89b4f02fc0628030841b082c10686509b4b01a425683f09b4712bc22c4da18c72190c1598d9f896e03326cec55b0911366e34186669b33194c3324d978ab612326cac0b3018207fa6c9c5250ccd364625484e89b1f031c0ff4389871203c41704d8d8ed21c9a6c5c089095a11426c4c5a50b3e19d26c3c5970b1e19d26c2c4a909d202d42bc4d8381120e7c6c14577894e01a4212839d07e515ce2bb80c90ae536062538d809b0711ac2528450885b129c21683f09b0310b42744d7f846a08840184d7d8ac619d26bdc55b0ce935e63b8876e9aef191c6bac681064a14a43314d73821e061a6b8c4ef09e200c26b7c20f056a09326b6c5670a6535ae25f84c31349) (q (ReplayFast.packedGroup 6 0x3c6e32986608d1f0e6c3474f1986623c5e34186609e2b07f41ca4f1383fa0e42788c5f70ce93c3e2b184888dcf146427f46118c221ae637386b89e1b11142994f0b811202142a984ed0a993c263bb87430b193c1e12e83949e0b13a42444f038322062c59b4b45831e2d12780c05101513bfe10982150ca13bf67778365014d3bee2bd80b509cd16562ca857a9df303d42734ef7893a0e6c2e983ea81fb03f43794ef38102126c3594ee1854e072c35b4eab81aa037c5354ea78b06161c5884e3982520c0270cc0f103a7074c0664535896a0fda1f4c0571cbd01be03783e88593386429a4173838203f40b9403b81ae189c01d82c88c6f03440198e390b32138c0c486369be3021c15b80cc8de701746f8426f8de609ba74fc20504dd3a7602b80309bfb16e437ec6570ca10b2622f828101261bf4164487d83aa041c0a3413d837637f409e487985c60d8c17d48778bde0d9c136834890e71cd43a586090bd921a62b180a3036d21766bc867890ab14a46d948438ad6385c2c588318e861dda3cac3331b351c9611182f88deb1a0c33a453b8ab213fa1efc6f51d3e1d543ab86dd00fa01ec1ef8795032e044c391853b10ba3aac39288308a771b6c03e807b07be1e540cb81130e6e21f40408ebf10623ba442a44658dae1cfa1efc86907be21742ae88790d02119442a887d00fa0204421856d0a761cd43a58ee10e430d6433a43df9062020403e887d08ca215475f87350e421bd42b083df0e49208627f87c98c961702392c725010201ec28383b1078211a441046f590f2148c41844658dea119409287c88fff13b46f347a5856e0dd238ac4ed09fd1bd61b187c888cb155c43c84650e2a21da232c5570dea19d42328ede8deb1bd474e885c8deb21e4418851b1dd1119643c887d010201fc340885d08ca1e9405188211d421c7c39d887288cb21e434187ff0d02217403d807f058a0a0c37a86f71b861c8c434846510611c5633f87150ce9205625b861c8fcf03ac27347259062205443c87e70d02217433f8877098619ac392887d09fe13b4753885510861cc42b485171d911f9e3f3811310fa01f4040807b1dee217477988310ac2154c3ca88551d7e1ce436e81969de71c947794ef790f2197c75587251ded3bce7798ef78c8e13fc4184ef38cbe21e2392c7251de620c277ac67f0ce93bce1e688689de317dc3214725876201ec04088210fce20c423487250dba044c03e807b032e1e541efc1330f910f561ea801f07bd3bbe07580a89d9f014423a8d77873e0f5a5c1c65f0c8a170a3f3c815106221f403e808100f63ba442a87e70abe1564410885d097a3afc39a872108cd1f9e774885510fa020403d85070a023a9c42187370e6215b43bb873f1dde19f43f3885d0ae616246aa8b83097a11d441047e78c8e21e4340866310f221f46bb83351d9e1f9a777c87d0c8e21e428b885d0d0235dc33187e7066a1ffc776c3690cf93bae2b4858a9dd3154c27685009dcf0b941a74ee58ada14ea771c4ed0a093b8643e808100fe17dc43988769dbf05fc0da446590fa01f4040807b1d4e3afc42a85530a0a0ec41e383cd102a208425e84649dbb1a1c16e863a9d973b2c2f84edb8d0a19d276cc68509b616c276bc64b0b86170402b83a107ad3b5610e80309da70d6c33a4ed1879a171a439c8730be318242f84ecf86d21ffa766c5571d8d3b2e39d871e9d931cfc2c44ec782fe1522762c3c71b7d3b0e2db80309d8319c433686389d7f15a429b4ea780fa02042768ea69d7b1a1c16e83949d7704c42824eb98b6e16d40184e3389da151a166c2cd1c653ade1ab86749d6b14742d34eb3824e1402758c2c505053abe11582f89d5b01f404085389d5715644184ea986a619d2753c53910a93a9639087349d3b3a7438a88769d47082413b4e9d9d3a3a7a750c08100f63a6a74fc08100fe17cc4394e9d810201ec3aa87231d3a17f44344e9d90423a6e26084669d3301f403d81e503293a5e25484df01991c562fb88688d331c8436c400d80be1c5438886990d6e003411f4e95810212743594e938aaa1532748c39d084e0fc2747c051014d39ae22a8459073e365a71cc0f31cd51a560e980f31c710e4e01c805d01a60e4c3a986c10d510e4e0c8808e86d70a7c1bc86b907260daa037c69500dd3a3602280a69d1712ac30c4e898c02122a2a0c5411ae516be29385a98b5e19ac2d44e879b3636cc0ff4e858642051a741c1c7060a04e2740c0cb09c939fe254857a9cfb158433a4e7b85620b8273cc3a9074e1942374c36305f101c620785d100e21ba411f4df5860a03e46fa86c7027139de1d183d69ceb129c1f94e738c8a1982738c2e305f139be15982e10bf218c433a463788b6024231ac6370c6a19d272ac0d11ca939b606584e29cd716640ff4e698abe19d2733c37505d60d3a732c3650bf60a5a71dc2b103be38ea6cfc1df1b3d0e5e1cb83e89cc703fc0a34e6180ae0f5a725c1db00ca392a72fc3a307b5367e15f8d9e8d7b12cc1fb4115822a1af43564e119c2207a272ec39d1cb712cc1f84e59894e393a72bc46301213956019806c9ca7129c1f84693827636ac3494e518d3a06ba727c39d07e139361ce83d6898b1acc2624e43857e1872713c39d07f1083610682369c0f129c1fc4e0589b6190a6fbc4d30c8536b607e81b90d521b340b947718d5a) (ReplayFast.packedGroup 6 0x1434040849901a604f456a833b06722a8c56482a301f92c560348063162a2c0c2058b1a9847009400c847909fa0f5a1d8cbd9151e018c1d88c230b2605745754c23951e0ec46118ea900c605745764f6987ca1e82754c063080e3aa2611c3b11ee22a3a1d8cbd9151e308c201841b082a0ec40348f690b26352a7b4c06902ba3da2611cbd9151e01a4611859302ba3e0c6708f85881e33da7c1c06908123e062108ce69eff10846904c23984605740ac8c4a984701a4611815d19c9308e1fd8409081e35842cd85a1184613ec69a4c239a6a0364012801907b60f5c2fe845b08fa19d40ae8f6518461dc45b14f7d95da10045704bd9893a2f627bdc41b1a8d3dc6034806302ba2b8a5e5cbcb083e10846a34bcb9a7a108c6a04a8f80d2018c5478a8717962f1c7b0c42117992f2e547849d00c601a45438bcb179a108c5e4859317b318744314a8f951e1024207840d17ae2f545ec859319211dc60c6877098172a342028a8a951f018c547806514f62a0c24e8c0b14fe058454684050a1a2a2c2cc883c9817018c547806503c6059c7b0859318153d860318f60981735a4545449d80c615fc24e8c0b1ec3324454747138e261c446d586b7001604ea605cf610afe1274034806318162b8c0ae8b009ec315fc7b84c0b8c3a3d846054f7988022bda605c49d00c63de46058aec9ef31274031815d19222c52605c3fb00c61274574861d0802302c5704f778b66170a7b6c5631c153d8e03182649d5305745734bcf9d2a1a722f2c0810e35127624e8f6d1a9a01a42f28bcf08463aa40ae815718a13aa60ae80d90836108c1fd861d018a02cc0348d1d1a7a138c22d847d16e600cc036869f0d5602440c480210032323c705c32b0269323e09687d0979f18747b08f628ffb1a1c75445e5881a3db424e815d081e03146478d64893b12742078c9117b112767b68d4d07f6187406280b300d22f1c5e684e909c63224211841b08b62f245df846b08fa2f1458f803301a212745e7863317520304034816106620c845cc88050ece0de45dd449d810201a45e680651712019c5d080590c0a0aa42e7849d0bc23b740b087fd173207940dd8e0a8bc3179432285e09eeb00cc3864f6d80d23db45dbcbad081e2eda7b6cf6d02b23dce0348f6e9ee318747b04f6f9ede108c2068ce69edb01940318f6d02d93dbe671840f19f93db61fd861d00d214b427d8f6b9ed6106c2018ce69ed7334c2078cdc9ed333842018cd69ecf18d41344f65804200640d283550269302e27d852c8ee300cc3b88090822b064408a4b3f9eca302c0c78b3e9ecb06440c58b329ec701a40ae8d46827b0c14153813c9ec3145c4234a3980c601a451c4f5f8c02028c2464f5d804a00642fc85f707b13d6e1cd8446954303040108d7d030d29ae06180c107020dd2534ca6914fe299c0c68a7c94d329a4535818f154129a60c8818b14d1045608a80909eb301a40318ae3080e2bb26b4c06900c62a442038a868fbf0c8c7a9461d8fbe18746a6cc911ad118766a6861d018a030c06083371ea60dd47ac88191eba1fb41b4857b199d3d66295861c9e9f0d647a74d4d86661a0c30e87df0cc2194c6488d691eb635347ac4f5d8a561f6a6a6c0671a9a31da7adc52b10253d262fb85c0863f195418f8f169ad301a40318b191a9610845814b198812101c58d47e58bfe19d230ec61d066e324467d461d8fbe12ec0328063066e2c64648816d02d6187433186831b2a35a409387e5083e202a6b4c80d080a3d6258cc06900c610fa54ec65506363d2243dc06900c62c642e98b008fcb01a40328063162a2a742868b028fbf0cdc3ef8c911ad1187632a8653018603043338d9b0cfe0dd430e87e510f6333a6b4c06500d2019c67d8ce517de31dc28686650ca621046a6c5d119fd32460628c8f818215ea644c0c5016613a42fc84e28c3b0314061806900ce172c30e882f905e323c64485cd192120be4178d4b0b9e3532417c5d10ba635a23efc3370a463d4c3ef8f5d1ea60304062857b0a5614540618f59105e0dd4667887b1ebe0f9c7ad4f5f90320da43f6487b8ffa0da443d4f5d818a030c03480670ca619842f2867f0c3520be06080c50af63d6429185151e2e194c7ad8f5d07ce20ba7aec5230a56202a7adc0c1018a15ec0338849107a21042c4873d1af219e42e985cd191d3d660348ce49eaf19f47aac7630eed3d4e03380650caa3d46175831086f70dec382c7050ef121a61b288689e9f155c0bf81b09e9b0b041324f4b86aa19d27a4c06700ca0b8c1884f478bfe17227a2c5b30bc538a63518713081238a27a1c29d00193d0614e875a9e7f0bac70dc357069503ee06b81c5031e14c472b8e1b01f508fe10082a9047d3cf625a83f281f703ec0c781749c0f02940548d7d86b235f2320c3ad0ca118f631e86690c811ae608581468c1f1ae4307472f8e961cd20cac72f032910f621e8e0708813cee19186629e73147c6f34f378aba16b243cc31910f13cd60e88df09e6737e433c4f3190e63caa797c6710cde06cc0d8804d01513cb62d985c09e5715a429943cb86ca1804051829487730ee41e580309c83006c720437d86d20df2794c05101593c9e3298f168463020c04385ff04620a5a792c6830a46198a791cc9d16ca09f46594f218a521e5278fc281169918ae25f862a9e3b022404285570a95))) (q (ReplayFast.packedGroup 6 0x32f45ff8c870942036c0e4829d08d611f469c8b730d2f3bcc019869d00d917960348423081a179441e8583179a055c62945e58a2e169619b88628b2f3dcc1c6c06900c60e342f2803701fa165c34b81570b4a01a403280630d9d1a5e1fd80c50166138c034806700ca018c02c8adb16022a6c562849f03922c5c20085d115f211ac23e8b0b14ee1d6406a8f428b2f03f403480630b2e2c042b285e50d6a0fec58b840115f211ec33a86810d2d165e07e85650bca1ad41fd8aa308f61e7c33a86810b2d1e7e034806500c62a6433a850b0d02211a3c9c40b082e2bca35ac66d02ae16aa2f2c06900c61ad201bc06900c600dc2f286b5950e2a342058a908bcb00dc2f2840f081a2f5a2f2c0691792108c5e6458f80d2163c2f28bc9083e2f1a2f2c40d08122f4a2c7c06900c6302c543403781fa00dc11f80690b1e3dbc336856507f60314059806900ce019412d81570b5613a427186330bc21794207840d191a301c6b3850f0ba621022f2c06900ce0194250846b0d6a108c6338c5117fe321c6a485e51a711ad6034806700ca353c6348c8b1806314c69d85e589460aa42f2458f8cda15941fd80c5016601a403280630b1e055c2d584e90c661ad458086cf95322acc285858310791ad603380690bc2019403185a515362b1443d850f108116960318509081620f42c18ab68b1f01a4031838d95c62ba42058aec806f0fec06280b300d20194031803705ee3dcc5718ae907fe18d457084e908f636240b642f780d20bdc1c6840d081233ca1c6cce3083e338201bc037047d0e1e03480630d921ad201bc0fd070e0e341fd80c5018602cc31a84e909ca096c17086810b4a116c13c858f0d2e0ec4207840d08fa3164637803717091a5e07e806500c6165c54d850f108d165e07e8509108d163e05983fb018a1394034806500c6163c5808a990a16211a2c7c45b00d2128423e858f0846319c628803716e5163e0348c5318d22dd401bc0d9006e389470e80928943128468e84231a41128620c8f7a8763100c207840d1a650e1e2b283fb0cea055c2d58c89047d0e062b2806900ca018c5598b011d4e2a64285883c847f01a4031823f0e8a0e043cf8afe8703102c2068b12847f08fc34b879e847f01a40318db1162d03f61fd8a8f17b20ec407e83810812100c207840d09421e4c6ae83fb0812100c20684a1081e165c0348d3308f619d43d08f6f018602cc033838704b631bc62c8c8d006e0364036869d0d9e0d5c17086331ace174c11f44a1894234c42c78d2a8f2703f41c0840d08122a3c5ec83b10b2e1e4c67981570b611e4e5478bd9076203f41c0840d0f261e84207806900ce01947b78c59191a301c66280d903761d2414e8e2f060629ac68a47a18b32055c67d47938b2e1b24206840f08060fec33a847b1a651b262068697881e10246ae4381876203f40348bcb17b20ec407e87930b2e0fec060806900ce01942c785990d92338c5ff8c8718a203640dd8d470836347423d86750d2e32f414e87491c5e0c0c68583810ece18ec2f08d490b9e189443a469780d20e1c12d8c67006e01a40338c87018602cc036869d0d3e1b3c34b87a105c218cc6a485cf047d1e861008279042d1b261d880fd00d23dbc07e842308322f641d887930b32163c2cb83fb00d2314c690832108f619d43648a6b1a1d1b260328069180606ec06c80670d92322a23dc0c5016611ec7ae84e48f2701a43d0459780d21e4c3cf85970f4335142118d4a8f3f01a45e547938812103c2068d650b2e357236fc1c71c5d03f61d8806900c603f46d88b0500d2018c35acdb1162e01a40318db1080a2c4a250c025003213f424ec55b07ad0bde034806315c62ba42028ae681fb2f641d88b1500ca018c2cc816d17b22a3c1d88b150b2e163c24e83fb018a02cc034806700c6009400c80fd09ca0bdc250840b082e2b0c5798aaf07ae0f647ae8a751b0e1ad431985e1160e173c40f81270f2602341ab87a28d6b018c0348d870b322acc0338ac300ca2a6454a8713044e1ad4554834106762b341908af104fa0c143cf46b581a6018c0348065153206ec0c681e90dbe1ad40b9471380ce3d8a250c3fb0b2e163c25080b3018a13940318aaf14f112860338063158e0bdc0348063159e2c141fd80b3018a13947ae8d8700f61664032806300b22a7c55b850d0376034c3d08633163a0aa425085d30e251e860318065153e143456e835715aa2b4413e87a095ab030c0118276959f01a40318ab5960a0ffc57e47138de61c4c00983ea85ef018c2c7859701660fec06284e5155e29dc58b858f0b2e2b5417b835700ce018c5628069160217442cc8ab5159e2a5431985e10f8d2b3e0338063158a01a458080d300f6019454d81bb0186008c14e8ad704fa09dc5674ad78c4201647b486fa95ab018c0348b0107f619d458b8f5d08022be2557c0b300323bf477785fb0ce903f61d8806900c603f45578abf96022be42008b16955f03f4551c06900c62a8c579841716092a8e03183ff08162bf207ecbd9151e0ec458a80210032008c23d8d8705ee03f41ac8135079a0d5c11b40fd97b20ec458a846b08fa11ec1988d8709ae166455180fc952b01a40318a9481fb030c059835705c203f2551c06700c63d3254acadd15ae102c56d40fd80d2019c032806300b22b5c55f8adb155e2a5456c8a710376) (q (ReplayFast.packedGroup 6 0xfec24084e91912006435a82911c0d1ad633680b300321c4c16a8e068d2f348c20d8d4e890328e401b80d9006a120435086e0890315fc51c803701b201a4033806503d206442408b4b167e2ca434b833b06822da46fa8b4e8d2f03040c4802100d200dc51c8481167e061c2a8819102260fec34b847b16da106c5ba469780ca018c33a85a102cd12060c4806302260fec05980650032029c2ad86970902059a34bc0b3031200642cbc357014912762c28d4c870f06441c343eb80fe0814346438781a6024207dc0250032156424e4041808203ea09ec64b0a0903f62af83cd002b1f24282400d8ba20a7406f800d07d6003c00a8f40806f04f407e806900c600dc7be8ae2806f04f401b806900c60e1c0ae8a868903168433a8669018a02cc2408aaf09c911ce2038f78870f03f409e8037070e018c200815d15090e1e031815d152108fe708806c827b0e1c20d813d047e11cc0348bcc847f03f411f44fd8b46322227ccf7f1a350e1e03480fd027a334c01b815d177d0dae2fb8f2c85ef01a4690423f80d23daa09ec0fd00d23dac01b80fd0806103c0ae8bc281fb00dc1fd80c50166009400c836b01fa0f5c27d823f0812103c09e8bd4847f018c1fd802500320f5c27d80c5016635a4545813d8a3a138a07ec23f006e057422d80fd06d6127c1fd803700ce016427e83870ab6165c28784f9081e2f545d1847b08d611f42d185a117a22c8c5cf86750102034417b813d172a0cec5de44f98392127c06280c300ce018c02c8a8b150213e4548846b08fa135c2d185d11512299c53f875901a61c4435b82a90c362a4a2cbc06300ca165a1c3c06306d603f403283870a1e165e53d840f17150e1e27e80fd06d608fc1fd8037070e103c1c3845b093e0314059806700ca01645ea8ba3171611ac23e84e903922f4459180810b2e3bdc5ed86330d2e2eaa2cbc0d10102019c5d180c300b2008c38787110d561adc39382a304f209dc5d3438780c6116c24f80c100ce019402c8021151629ec540847908d611f4544839b152217443ac870f0e32111c297853114fa0e1c0c3858f82c206da27ec36b00c610242038a9089f301ec0408a6708ea2a221b5c06900c60dac27c8bc71ec22a1a27cc23f08e7057401b438d8c160e061b4867a86d708fc01b80fd07f60e040ae859b00d211ec2d086750b46009400c8b9906d614741eb4387818200841ac818686d7018c0348a8700ca2e240e4845b08d611f426b8bc5163e020424d82f7171e018c0348a8701b201945c480671742030c059805906a60d5c19d82e117762ea4182836a87030fec11f803701fa159406280b309c611e4235838109ee151c1c3883d109a15b44324387806e0fec07e8565047e031405984e308d60e0423c84f70a8e0f3442885690ace21221c0c3370a5908fe1fd803701fa0314059806900ce018c012801907020e1c23d838d07ae116c235847d047e2eb45ae847309d213e47b28f6689f301a466f8565183e152c298882a88e7018c0348ae301a2168c2d08c450cea3d943b88c1e847f0e1c1fd802500320e341eb846b08f60e04031803701fa1594032847315062a5c572850f09f2168433a8f65154a152c11f44f980c6009400c83d708d62b9423e845b018a02cc2748aed0736018c0328a970392019c560849f0182016401085d10eb21c3c38c84470a5e14c45528f65030e18d40cd8ad31d563d0a239c0fd071a01942078bf10a1e20a21c6c063006e01a427d8bb715050e1e0318387071a3e14573438d870e10247ac438780c601a45718f8119c10e061fd803701fa01a401280190cde19ac27c83d70ab611e42aa847315420e1c1c08bad19c2337c60f853102b221342c28c44870f018c3378025003213e41eb866b0aaa2a8423984790ab62b9c5418ae5154a14c40ac884d0b0a2ac21c0c66f07f6009400c803709f20f5c3358555154211cc23c80fd00ca10245f58ceb1842143c11fc531107500de1fd80c50166009400c8037047e0e041c3838d08f20f5c2ac84e2871b01a4031838d15c61064669438d881a0ffc5704387870208fc01b83fb00d2018c5d98ae919c6308c2018cd8870300dc1fd8025004200641c3855b0aba15641eb83811c160e321c0c02100320e04034806309fa2a1c20c8bbe89fb10341ff8a84870f08fc01b83fb018a02cc032806309c6157c2b18387106a059c19a8d94871b01a40318a8d1792100c5e04387806e0fec11f80c50166138c2b1855f004200641c0c135065e20d217bc0d90ee108fe01b80fd0aca0fec03480250042006417b858f047e055c1c38381071a34f420a8d1d09fa3db41eb438d80d2019420c841f1a362ff427e850b105108fe0ab85a8806f08fc032838d0b2e103c2068c0701fa00dc1c68597081e103435a86cf19891ad60338c8c8b2f0e3403480670b2e321c2118c8a8b2f0e3403480650b2e1a965ff84231805165e01b838d00d2165c2f2ccbd084632fa2cbc29d071a036c07e81c9006e165c2f285650d4a38bc18186b50a160cdc42346b587f601a45e48d0b0d6a1bcc33a877b88f61282379c0c301821a241ba46cf893e01640e4850f0ef61a5e06d829d0d661bcc34e8dec8bcb17941fd80c50166138c033806500b21b3c20783b1198a3234603846b08fa036c14e81c91aae1a5c5c246cf8bca0fec06280b309c601a4033806500b2) (ReplayFast.packedGroup 6 0xcdc19587d0806f06440c58b388033018c0d780191eb22b9a00cc063035e04547be803700c601940d78a9701f2019c560811507f60314059801914e600e4137845b08d611e4572839b01f613a402c86c31d0604e456f81c1154a0cec7b3405980f6019c0318ac10186016401186ab0d1a0fac1008acb157a09dc13c8285012603545694139835e018c02c803700ce2b040328a9707f60064539826f08b604542358ae509320e6c0698ab101f20314060813b0a1a143c574859515d5034e01c807b01f206ec1c380d30d5a1aa436286910d6608ec09c40fb88fe00dc089806500c603ea137c03702260fec06280b300ca018c271847f01f7168c0b5401988f60314059801908fa138c2728efd0d0a03ec33a41af822a0fec06280b300d2102420781af01a203647b58f6f19ee2d94626847d0b46138a10bc6e5042d06be01b803500da04542078409006e00d41fd80c5018602cc034806700ca0164011869f0d563dac7b78c7917e233dc23f85a301f2138c22d846b08fa33c45b2839b01260fac13c82771939069e6808cef0bd6326a0b9c1c90a1e04ea08ac069147205cc7b581a7147200dc0348173022a00d41fd80c50166339c2108ce108f6168c27184e908b611e423e8b5d01a201b434f86ab012206243fe8d94834f28e40348f6f02e7045451c803700d2069c1c485e507120bdc08a8037147206bc03483fb018a02cc00c8173179609bc2718efd1b1106be24080f901b6044c1fd80c5018202cc034806700b22f2c24e84f90522108c6458d3b053a06bc34e869f0d821aac7418d0f070618dc2488d4a8523036c06280c1016601a40338059190e0a4469c829d035e0e0c34e869f0d5618dc2488d4489f3009400c846b1b063ba41eb449d96ea108c5b9449183923bca240c06900ca1a921c4c1610229023e140808e85ef045451c806902c21282148c0db00d2019c0328bff190e342c14e86de834f069c1c583fb00d209bc27e8291055313e420a841b1a810a4606180b3004a00647ae82e10c0217fc1ec426f87f601a43bd8bca834f01a408983fb018a02cc0128019034e05845e584a109c60f5c1ec859f0a02192c11fc25b0b85069e1c581a700d20fec06180c1016605845e5826f047e07fc26b8357071108fe1b2823e84df03140598d890c6a13a211fc06917960e2c0d380c301660b841ac8634834f030405985630ed105ce5e5847d0941045608a80691499045608a826f147210840b9803701b200d411f81a684df15fc24e41a780d20194601411582e6045451c803700ca01a45fe80f901b200d435d4173822a28e401b80d9016601a40338065003206240c8818b02e632145fe8b71186606ec0528279034e0a341438c651946389410082a304dd069e032806917fa019c6428cbb052206bc717869d1a121bc41a28e9f194505ce51c806900ca10846018a39084201a40338c8b006e062451c8421034e0644034817316e90a2e2aa848882e70304010818702e628e401b80b30032029c052828b051a0a1c210841500d2120417b8475055231a465280810b2d0bde210841505ed1206034849509220aa423a85431a3d0aa60348d3a851706ec21080d900d20a4424082a90516124469d4481852202cc00c80a7014a18040608021030e15540dd841501b201a423a85431972347c33a87490b0a1254717830305163414379877c855301fc0408ca1068a38bc683429180d20a7415382a3196e0d1464a428b8376036401a80590e19069e0c58069186905ce08a8a39006e01a4059806700ca006415481730312062c0d384150842120459f8c151852029c052847505160a446188c17182602042488bdf0b2f0a8c38d41a780d22dc40d38c3282e704540b9857f147200dc06c803500d201942cb8bfd047f06ec11f4597947200dc0b982a90afe036401a806900ca1084240806d0d461b8c0f481bb03722f7a240c069034e2dd2154c1150ce619b40b985b1006e06441ac851d0f0905ce08a847f055228e401b80d9006a01a4032806d0d3a1b342408bfd1866062c0b94481893a1692154ca3900d2069c1548b7108422dd223fc037022601940318164855300dc0c881a7055206ec51c80d9006a01a4033847f093a32141a0833b194634241518e2e88ff06ec06c823e855300dc034806517fa2ca424e82a8834f02cc00c81a70b2d0aa60c883590f19045608a81bb00ca01a40df8c01147200dc03181130552164c0b342a980ca01a406c803507f6031405984e308b6300c20d8bfb00da11f434f8b290d560e1a08aca39006e00d41fd80c5018202cc03480210902138c64484e908b61ad408a82a908fe158c2aa8479030e2cfc317841b0d2e1ab41c38b748d2f036401a86a08c5f01a40328b6d17f630a46d6838688ff116c06c803500d2016433a86350c5e11fc20d806d0d3a1a7c355838716aa2ddc5b6829d08d63a545b7447f806a2dd465f83871c3a06ba154c0c501660fec2748c8909c611f4238847f01b200d403480590cea18d4317869705521b3c20d8d19179e01b2367c2a901b201a402c8d3b197e3a547284115818a02cc1fd84e3147201a401b8067022a2d2c23e8c830836322a08ac06500d2019c5f280f9018a02cc271845b01b200d408a46b58d6a0fec06280b30902138c22d8a39006e036401a806900da1a7c355838714851ad633680c50166)))) (q (q (ReplayFast.packedGroup 6 0x38da3b0c6550ec12bc64ef8af0969723e44ef8453094a12c43608900968b013c0564b298a2a376235ac55706b21ad2320c3ab0c812c8e7bb85e1163b093c31e46cd8c1a17b2360c67f0c711aee26d86388d4b1aec36086a5041e0224366835902fe06cc06580c9089e369c2a481b51b82084c323814902ae07cc1888374962b195c18647598eb209da585c67f15d11aee015802d0d752c1e16a8ace96030b0414a46058c0a3732578c45315d3129456fc4b10c712b7613583b305312b6e4ef845295b316cc2e185c104660e7c6d3845295af1294258863e95ab13d40c2854895a7129422949c7938e250a568c3a5095a114a3bcc12303691dae3b58778959f089c1494acd851a1722565c1871ccd2b1e175837306912b160eb8186958700644074abd86ae2af255bc2cd156e087c1494ac185aa0a5255ec4710c6a0a5255bc2cd0062028414a4ab38756043c6d384589553157c23584a509fe13bc27684589503129427447c38f862a042af8a7515520d5c13980a3151e13ec0448d710d3d2a3e0448d7109fe14041cf8121006113ee044839f09f600c40bd81b495031f0c139808914ea2aa46b8855f15022a3a549c273011229d45548d710abe2a061e68505023a2a02547c9330f862a4c2918273011229d45548d710abe13fc1cf8459006203241798e1b04e22a3c1ba8aaf8caa375a554c55f003e0f3c0508aa588b212942464aa18abe007c1e780a108b2132c2464a9f81920dd2549c2730f8629d40448a9f1ae21f0c54f827314ea157c044880b15422a8c54983cd0a0a04040c38031016a03241d6851d09d2171c144848c9547022427f8501073e38fa549ca9312652a863e18a9f06ae29d4550855f1dea24ca4eac56b13a92a86139855f01120f34282810115032a040184a9f8036007c54dc18701921162549c55f0f862a6422c80c91526061a54cc39f15151f0e2af84ed0f86152254ac55f079e3aea549c1011523148c2804a8f86ba1bd2546c51d0b551f0e225844d09da022439387c30fa1205e00c88168fdb00643f647c38abe1f0c1e68a8b8a4613fa405c5211bcd1c9e0c2827306ae13b42af87270062026c1e7848d0a0a03d44054a8981961162543c7311d912a161e186f889ab13540664a81875a170253ac02514e929fe340867494fb0b5414c4a7b83d6033253cc24b0bc129de0f881b294eb031422c4a6b8b82299e1d68458949b05ec08c81b4947317cc3978538943f11644efc3ad1bdd1d6615687588f5f08543d749c987863cb20eac1d5020e061a4e3c3691191271607984e8938712c430d49ad923a3cc44a4498d91fa2634481499387861dc24c8c5b310e9263e3058678931b23d447f8f3111ed214642889c890f709a4142826690eb194c2ee48518c16270a426ccad1882161465848498c1218344c748478c1218344e248418ad215ac4d6483b8c12183449c447b85aa18f21fdc3fb08f520ae2b689de905335e4776473d9b861cf240fc6850b5916962d2816c9017014c14c47cd8c0e271a2eac3e70ba917d630685f48f8b08242e344818902264a3dfc4d70c851ebe10485c28f5713543d4c3c509191e8e2f886090f431d2c3cfc7750cf51e361e887858466171a3bec1cd01990ad616b82b48ef700643d44771844e17223b4c0191015064e0f281928eb30ae431d4753820204d23a4c943127e238c49b890d0986350a3a2c1cd03fd1cee16a86428e4f09c40c180cc8e370ae430d471983ba051a047c0df011d037606e8e288e27017c77044a189523bea24ec4bb093911ce207847287630ec4250471181ae395a387c6851c091c362fc8df68dcf156437346378aa618da137c1d904dd0e1e01c83868df3158c7af46f3866a3c92378c1df0ecd1b9602e87528dc7034439346df8d02364a30bc2e50c2d08c61b082308a8307642a046a9814e014435446a58d4a1b0405446cf88aa114c276839f0a091b3622a845307563b1a364c2610c791b0600e801f0d7709dc06584528d6b05fc2a4864f069d1aa600f804d1dc6115a352c0b7017209dc01784528d4712dc15c80cc8d4312cc748469f824e141234ccea10d323a6234bc081108a35b442b469183fa16aa31bc17f07110c36175830c8a4b0cdc33342838d22020403d82830f5618dc3e784bf08ce1c7c39d807f0be61f32141c7c50c6e1f3c141866f0cd2020403d85fd0f9a1ebc34b87550e961c8c3ba8ea108ce1efc25d86270d3e169c29287d28d3f159433c87d88d2f18dc3e7808100fe17c43ec46918f5e17f43e246378bee1f12141c08100fe1f342f987570df201ec03f82830f3a17fc3e2462f866e198230cc6531e31185e1aa83488c2b19342f145e585ca0d541a545a59cc605ba055c0eb0155168625882b90c31166e02981348b2f0b2c11b459599e2340c2f58c9c806f00dc5a28c0e8aff156428044fd81ea03c42d444f98bce287a24ec4090551124624089910c0e265a240c60b0c1226321fdc3fb1b6111fe1a782851b7111ee1fd8b130e8a2c5a1fdc6c917950fae10082a704790ece0728e8c871313b42a4432f8ca20e8c17bc5bb00610ad6343863e85230dd41a9834e841f083c15a40438086104c1d9426f895e150c2bc423b8cfe06be19786608277076c1ba4139840e093208ac6150196185a07dc0510149023e0c8808e8127157c28240598b36168433a40198032) (q (ReplayFast.packedGroup 6 0x2a96552848a955303ac27446c9855a09da354c3590ac217f436485050d522aa424546a98bfa1aa2585c4ed1e1618dc0bf854d095e29ac2bd4af1879a2b6e1cf845295b31114798453b8ac214ea568c2510cc12b3619b8d988ec7145c3b148778c1a21dc33d4ac7897a3542562c561024e14842834abd888a2e9a00ac5f700292aa60d18a94954317dc77a4a998c8e13dc32f40158ac2122c1ac8a950346005254ac5c116ea172200ac5fd00292a4e2f185df151f12d41f84a6b818e077c6e049c98bfa272250fc5fd1af9258e2d98962861b0d9c18649d58ada21cc29944658c9611924b1c9910bc612c415e861a861b195417583590692083c18648758bfa0f34796453b8a4614ea3fec52b1b311f0e329856302fe1ad42258549041e1c6c32585de8ef716cc2e245c78aae1ad435285fd0b8d1cce1e685fd158d1c9e1cf84568d9f144438387328d9317f43e446a98b8211962af83cd0a0a17f453a864d0b6e0eb454d8459020203242528a95030d081e2fe85c08357009410381ab08ae2e7c49741ab840e29dc23281ab1265162e0f2858a8a77049c28341ab8bf2081c50f8a770abe0f3424687fd14ea06ac1ab8aa10df22b3429d8a930a0a0a4c562821f176e29aa29dca7501121b3c1398d7083570f342fc87fd03562b1c547451b8a461e52103c53b0cfe081c012851b125d081e29d8a770aa617e477a844b0a4617e433f8dd91552081a29dc0251281146e2fb8af08333129456d41938c3e18f2012ca77004a19fc0c985590a36169c2528aa91746114c276839f0a75064e0c98a77004a119422a8457094a12c436083ad1b6e21d4221819889f715a44ea44658bf2157c585845907562a620c9ca7709da154c012846515a22a6422984a509621b0427d8523032513ee33f851f0cce1b2421f446594ee13b42a98549004a19fc2fc8675067e3ce456a808908ca194c54583cf0ef60cba0ccc935124224b40cc890888cb29dc012855309da112c33f85f90cea2a2c2358206861b0c94186420796ee3b020ccc56b174d009653b8025033215643428ba31d690666012819908ae2e7c4994199804a24744948a770abe17e453a8db7088625242b4872706ae2a8475b87c3157a066405183cb0df20a5c31884fb040e2e9c2f0893a833317e42af8abd123a25242b487fd11aa224436786a903ca13fc282848d0a2a044c045858b08ca0662393c929004a24744a4856914ee110c5d3893b12c61c9c277845909962c8c49947278e4e24ca4b1ca770ffa06ac499495392a6258c1b48a088e4f287c54782f106b2157c2fc83cd0e4e141424681a3069d2b2e2b6856913c52a4e2fc8a9314ed1e8649a87a112591a7e2b0869e958f16dc2e04ac585d62b1c080834e95830f3c2464a958abe022454a8031073e12340d1850495370d3c1a582b704ed2a3e1ac87fd0abe17e453a83cd143e277c3938a8f091a1164175809f176d2a3e1ac855f0bf20f3450f89df0e4e123422c834f013e05ec6d347fd8bf2157c3fe4a8984ae18f2367c64f09e21b3c5628dae8f8b049c00a472793be2a243e244fb86b213ec54746cf8c9e13bc2788a9b06a11b3620e84170816346a354c3570bf211d456041ab8abe17e457483cd143e277c336848d08b2032c05c80c90f8a029400d8aca804b29dc2a980250ffa17dc49941938aa613b427f8ee9073e01541ec402594ee13b42a9854902e22b5431b84431266064c01288d5112224a40d58ad90d9e1b3449d41ab9122235449481e511e217dc4ef88b908a6023405c86a90e8a28fa0c9c9330bee29dc27685530a9205c456a86370112110c226844b079a14141b581130fa22354448893b0e4e06ac49481930d9b1b643a586cd12912ade2db821d0b851c9e2fb818306ae1c9c55b41ab89ae207c0d58d9695b317dc7bb821f15b11b3e2fb81930226141436783d3073e369c551c5b7043e170a012cbc308a600bc012801f0a3a2a8a5e1c685094a3ad25e0c5210a012eb62a984ed1753015c0298504973f17dc4ef4a7794ee24045cf85f9175a23e25cfca77173e2ea23d0c60d0f421b32360c5f70d812ea653b845501962404064845707560eb45df8375005e2ea413b8b0b0ce20d24324867f0c5d2ea633f8ba8977f0bac32a86508f8b1f1413b4bbd91ea240c47b8bbd11f52e7e22a84a509622e7a15ac5fb0569287e2fb84a5143d2ef62b48ba6964717dc6db85b31646170425883bd08b12eee1758350976f022406580c9089200c41ba82f306912e9e3668df9174d2ba62fb8ae89767158c6f140d380be034a5d4c5fb17511f162db87c48c0b19e43028588975b277c22c8457099612c43604ba3894a2e8a5d5c05707b52ea616a8ad6974f183433c49dd8ada277258ac24b162927ae2b389ea9747135c22a4ae993be2ba422c4ac785d60d3c563818696d3156c5b44ba18c9219342ee4acb830e2b2c1a64a7794ee17dc47c45af89b616ba5cfc2dd0c792e562958794969715ac33c4a779696155456a844d01121ec447c8a771715175630685d4971717242e183d11d852e26710864286f70dec1c04b779c46190a2e3c3590aaa112c0bf86b50a92192c3278db90696171c15b847504ee06cc04c80231e692dd63268db896e70bac5b8c657062129de1168ed48133026453b4b6f8cfe1d825b6c4d70b592da626b85a696ab193c1a84b4f85be) (ReplayFast.packedGroup 6 0x541ac872f0c8e193c27684f315360d3c00e820f07b602645e5857b0f4a2f241928477062205440a681b081330d640bf872f0c9e13b42ab8dd501320d2c1b3834f029600542a5844314ee1f0c22585a109d21e846d28748829711d42ab817f002a0d6434a86470c9e13b427987bd15360d3c1a5801d0046083c15b852b01ce0f743528bcb0b8e1e942bd832509660c440a584388d4b155c0bf86a50a951a562ab817f06b23b342a68bcb122511de32786470cd23cec34a44758a562abc1ac85570a5611dc77a817f0e5e191c325864f0f7a0d3c1a587a5041e0adc06481eb14d6186c0d9854b0bbe11d423880c5086d11de2ab817f06b21a5432786490c9a3a4c7668089089a11dc3bc8bcc8d2b155c0bf83590f7a1e940f58a6b0d291cbe0bf83591d263b342258bcb0af51a562a58477036515d61ac82e50266374226ac4af0ae9132626484d48d171cbc2f6420b8c86097421d40c59cf20fe200ac0c50aae05fc00a83590d161eb43d88aa10415171e77786950365082e105835902fe155c2e38bcb0f5e300c3d2864f1167244c2a647af8b8e1eb42ab83590dea1a0c0bf8bcb0af602fc06580b9095e3704797854d0706191c330468b86b203140bf82e50d151dce06484e28e7f3be407a80cb05c11a2e6dc812505fd1816115832b1b51119606484e6818b03142328015139511964d6801511f903160628015136e00544d688f484431cfc3b98604818b031411080151375088600a89ad11ed031611080c50f5a0b946da40c584422e540624221818a11942b183c3143e2f442fe82210f5a1a2c269848314ea1eba110c359152a17042e4808502f605dc2da8bc304421ee430e4465802a11944e9801506b222cc4814465818a005423287ad133e20d42228f310f5e273a232c569002a26b44748465088a19fc574857314b926b61ac88b385ca22ca3d7c35905ca1ef411a8bc30bee2ff47a487af0b852636257845491670cb475747af82f6387a3b4c22b0b891d7625284548e7b162426189a8818b03143d680150e7a1da41ac82e50bfa26b40bd82350f7a2f0c2e085c3077a35fa39ec0c5002a26ec00a8359018a1eb41728bcf02e2274c4db89cb12ea267c2b48445097a18dc39e446591d223d447e84451319031600a835918162a1c2b18bd10bfa2a8456280c5077a119447b8c0b150e2f442fe856306b22a8456280c5077a119400a88b311fa236447f890311ea232c2618609058a15a43ae862c88cb17f43d7835905ca185c1a781d702f608846d48b8b0636008c232422184422a746bf4a87802a2a1c6ea88e8950f00546ea8a86953b2a74232c35905ca1ef4018846501860dd430b4235825e08d417f4a8791ee23d447e88d91206111425e898d177a2ca45434c0b802a1a0c50f8dd511d223d447e8445131a302c5de46058ad61812607c56b131d302e2fb865306d63ddc6058f16980705fc1ac87ad0aae2a842e385650c3a082c1758655153626b400e86691806039c0ab866097a718241c040c597a2158c2fe80c517a5302e02b85b307ae0e7412885e28f4b0d3c3d2834a8417158c2fe8359152a0f0c1e88ac50415217615683488ebb21743ae4c0386b22f2c7978c01817215ea5ffc4af08a5171e0bf85570b8e152a5fec5f7135a2a5417882f307712fee2fb8f7697cb17dc2e44bdf866205ba543c569150e3caa5e7cbcf1b722a6c00e802f07ae1712073c1b1036a039c0544bdb803a00bc1eb4bd98096099237ec5b30df92f5611685c897a717045e1c5b70b6a2f0a105c359179e17f42e085c3077a082c5e14bd18ac617f400f809f07a22a925e7c64d0b6e2a6a5e6c65119222dd25e5c0bb14d52f262548b0b8896120a562c083011202c405f8f048c6f18dc4dd49d59aba31642c28d6492c72dd41a447af8f5e11962328bc28f7b02140148a9a8f5b005448040c58166031231bc9b10a2e25d2062c0c514ea13a4241401592c6375400a83cd078e0d642b089631542138431b85730f5a1ef43dc88d714bd258e00a83d3078e0efc2b0835912c60b940998b2305fe088440b8bc292c700544b186378ac213b431b817f0a9a12bc57848d78982130c46b4963802a0f341e383591252258c0b88561024e373c78081b4935b2a6c3d7834e92c7258c3dc88f111ce12f44d68905121a111439e49ad928e24724b1c8e70a2e24424a3ce0d0ace2a1a2f7c6070bdd1cf62c4873d0a6d00562b0835916160052489c4af0af51f2e2f3893a8f8f178c2ee82490c35005629d80148f7b1ee43de87c70ca636dc4b147c791de246c49f88e5088a2b1a3dcc7b9123e159c48947bd921e23bc48d893f128e24e42b38abc8f7315ac2b48904802b049c00a47ad922a241c47589251256249c354c44513a911960618276802b158400a86a90a0a192c56284f109de141c1ac8b230b8a11945e48945128224744788445135911962328928802b15cc2b083590bee0dac00a85c10b92192c32685b70b6a14146dc8457024204c409980850062369c06187b90fae1eb43e587bd0f8e187c2b4860d088a35625e4c2351b8e35fc0b080b3015206da232cac31afd00562fb856106b2005423281ab1da20b941108235026636e45598504978f0d2c1a6808716e92f16042808706992f0e1ac8b75006205ec54d4bb781723c025d1c6690b852dd617882f300612c8e04280830369))) (q (ReplayFast.packedGroup 6 0x1c141be4b8f8b4e03cc2d54b1f971e2c7a590cb21172606345ce4b8f973206345c74d15967a062c5974c09831e3022684c52f030d10962128e589a0f02d406484e495b7129456d4d058ab23412677c01b19dd32fe02b8031077e32fa682c51d0b6133be01683d899bf01fc14d827b1be533362ff85c08f631ec41a443a5895a0e941fc4cc3873e2ffa45dc5f71db922c645d88b0997f015c11b48bd8cd23cb245dc8bd117632f6196822b17460be4338866d1ce6170a5d1c6490c9a2e8c3304cbb935e00c408d82fa99730d5417f4cb78ce2170a658c64b0a9215341d68bfe995f155c77a457585c615d2652c23904c5328e30c8333063e35bc1314315862a377a3f3c057179111c623887e698eb01945e3810700612f2e2e985cf19cd2f0613880149587073404280f31c01201e6d986670cfe13a21c4c55307111f5e63a830519991ed63eb88070fbe15ac3da48078c3a1f423f9c7df100a1874403856b0fe5219632486470a9219cc1a548638ac23aca41ec561024e2f02407c4031a5d203600c880d0ad620623fbc3c71e911f86198816c8fbf218c3ef861d00d20064407883d0a1e142c19b852b19c51f7e30e80c3018201943ef87e110ca2f2c561852b172a20f43fb83750a120da45fb4bcb866e01a40328be68007143c0014aa38bf61a1c16b863a926316cc034806712611bbe2fb83eb878e3cb2047c2010dde0faa01cc039011d2426051890893730d8c4dc47a186b61e820a5c561029508d61b182348f1b18043c648ed8bfe1dc23a6c5fd1da11c562ab88ec890f17fc551448586aa2f2a06ec5530e2901be32a8d748027121c3378484800703742048dab0e9a004c001806e9943089c7bb472586c21c9264ec5c1156e0ee264dc05507ad32560a382e905f5324e0798e12992314742bf4c8d85663862348c51d0d212dde5bb86388cfb15a433e4c8b816e02e430d4a75818e032430d40218bee00841b1822b065629d255fc0830112122a4fec085011215324ecc3b1157d1f163368642804300842b185f712020f343e241938bee0f445ea40218bee2adc62c8365044e0b545838f770b92170c14c80870c9a19142da8051012e276473b8193004227f2644c65704962a4a072c0e5015132162da83bf0b81320e2e485c30b6a0f5a637c5f707a62f52634c30b049e170c3268645061d319e0b0815f04cd319605d857a98bb05740ad826898b317dc611cc23002927f65ba89fc98af03bc13449fd8ac235c44fe803098a716dc6094c51806205ec5e34c418232050a61aca510c7d30ce43e816a986307443d24c2985c637f2611c35913b1305e0428087069d305633681b6982717dc2e14c0b99263c7c62e4c0394a218f25e4c08917912ff60ef834a97a339fc2a548ed82fa23b25e7c57b0a952e7e5cf84528ee702d43b94bcd94a218ea388c0570b8100f601e871097970b9417d47ad93b61eb44f74bc9873e00c2228c3ab08a12f0e56589db0ad627ea3d8c64f0c9a1ec2012c0b500492ef6092816a96530afc30f4ae9889a120a426cc571a260de46614149909a0de40a441939b4e00c427180c303252b5e73a8f3d0c792a762ab84f502fa2a74550cbff0a992a762ab88ef0a92114c0be8da6953305e42a44a9595ae11524fec9fd02420d640bd811102a206c250fc643143e18ea548c311150f042c3284a7b9a962c646b04a77880e10845714a758b86193417c4a6b8b8619342da85b705fe047e08f8030935f0b9c174803085db0bb44d74a5d83ba05b2528c0b70172187a50fc4ab09c526be1778030908321044d749fd8ac235c401881210a0127662ae8eda9377028c78749b9824a0c024dacccd195e0de462449af935e15b44da49ad83ba0c2a4d5c1790a9904164cd84bd1355040e08181050ca124c632985e28b1f15842c78500922707c453d49098ac63a22477c5570a8d23b627a854891d323bc25e88e4916f013c05447c3896610fa224cd9d1cd611246d142b9989a32cc1bc8cd0855b09dc15c82ad0c791ef605b80b506e91ec61d78b748b8f0e741fa44b18962171a3d7c25f02cd1eb622289a08f430c9c75e477985620dd23b5c74905f10b262948dd8826715b41648678804b02e42be4015802a009449982e502650bde2dc82f68d4b05fc1a5413386b21a94099832b05f51d2610d822900611cbe15f82bb0bc11bee1988ebc8de717e424646a5804a00544e0469581c6189c2d0c2a10df50c362b0830c8aeb0c6c2d04025804a00544dc857512410dee1b4860906f5171e0448e2a861b13b40a54025802a00946ea88f90ac21bcc323814a8133158c07340258132005418685730b8e375449a84fb11da24bc2228ad914ba009449845c79baa245a29dc5610a762a640a545a182660bea221c32d0cc910e619b8664861b110c0b883590ac6039c04c8015087213ec2d0896713fa279c70687370eee3bb433e830d12b1168600a8099088605c421c8dd50b42005427d89091c1a1cdc3bb86790c1224ba2d0c015122d11de3b58e1688eb15a42b589d88887375404c857306b2158c0738015087213ec2b188d1116e24c449782c50c12294453188f91b9e39ba21ccdd51269052e0938a908293161466540e78bf23bd204cc0990aae05fc1ac86950c8e193c54d834f003a083c07386a5179615ec3d280b9064a02a41888149036502660a5855702fe) (q (ReplayFast.packedGroup 6 0x1b1437580111d0518462a18da28397072c33b861091a719143268e28911f0f0c24147438d0a2da2376ce870b4914ee1ce86ec81bb2504486853b128619fc49f86691c2224942b580dd125e1d0c7968ac911c6130c47e83cd09c2297a3a1c9431c2224942b580dd127e24dc08a860b14c514ee47e890d0a76223c3a185230cbd23262fd8d4a8ec71d8c00a47ff879a23b23a1c74311a638444928655128623241bec56b06f91d8e3008d7c8e87250428d88fc8c4f17dc6b4443f8ca63ddc1288f4486ff189c1bf43358882389c21f430d8a3e1ffa06ec941061a238c2958e110ae623f406e83c7125d0c3674f893f1c2224342b989251286145c4a0833511a61d8c3bb87430b1623f4186888e8ec7234c49f89431c2224946078e17126e0d9c4e3832516290cd6708892509860cd43b18777181e3c9c49b47639c221d8c4924ea986ca1d3274fce9f128219fc32f852311f93a7e74f88fc9d4f14ac2924e9f8c8e250c74f888f0296250274fce11124a250433f851b0ec2234c464837d83ca0df274ec6810cc13a5603781469d1b1ae473185009c4b09cc1a74ad18a3a218a33dc6530b663ddc5688a9289d719ec275862c9c23250465dc529066e36ca5b6c0dd15b638ca567c21d1c491a462ac8690946f1a142ad8b6c94670f341b5435d8bfe0d741688ace945b39bc6b78348945728ac516860d146528ae304860b145528c65188a370c0e28d2068c07b00b603447ba431989563842094c319197604a46ef4e8586ae0a6273ec5fb044e2fec71e8b069ce31a247694c8d991a190a737c2bb049939ae0eb837486370c6c738466385f21924331457586c615d216dc24f0c7507e60fc82da9ccf1824799496d882625b216dc2db0729399633f8aba9caf0f0c5ce408b811609f46054e519cf20fc24b6c46312d92f6e015802f17b62e2c1ed4e3f80aa397a347c0810d1d38de05880bb03fd38be71e8b29069138ae08081869c5339e41fa4d879b0e241a513cbc3143113e64c584f9144d2a662b88a989c4b3ae42e243ad875a115a711c5f90d0a35ea117c12f045d29f62fd822514f932762778c8897ab327455b8eb907722f521b0c52b0caa199216bc6870bf60b5c32142ff86c226bc17f4093879e024a710c2e3063204a417e4e1f86ca06c222cc053009205aa111c36104462e4a1cfc48d09120e7c22c422f845e32e2503c5590b61074e04484af03a527de2b389f093af275c2b589f693f327e423a8a0690e715a44f04537888a21cc29b49bb81ea3642369c3c70a06192c7a446d183be15ea363c60100291abe33586690906122c223c0eb01490b1e30089ba821f037c087424197ba0634593417583220b1a047c0f9060a023a048c3050dca1b1c1204007892a035c22f853102ea1b4c368871d0d5e111c0038090982b19ac60a431586b60c52001c0d9000532e61728cb8821f0a8435b410d821a043c70c445388b2114c2aa85489c3b386c13b4e198bae176c3284e139c36083c1a84cdf86f2337a708c63309d1382e337864287f312d41fc4a8783b6051a184c309028e042454344c7892a131a11ec3a31d390046008823c9a8712bc6a14adb88d62b6a702c13904d537be1ab8dee9533155c54c4e018ac6120a6fec5ad0a5937e602a81349bef075c0884df5828204426f9c1830bc937be6d781d7069137b60f785a89bcf15e459f80cc8a4b19fc2924d3f88120ff457e4d3d882634f2406c01d005e0f6a3efcb11081e34fa30ec61d101a1f7a6f1c2dd04d5375e0b78e8502cd2c8e0928b229b9f02240438085069a0d44339864f0a992f3e1e3877a964317f45e74037806e2c825e7c55f079a2afa345c083010e39921bec37d1dd914ce222868b0a652cfe05f80bb011202145e74ac98ca610e6295843895770b5431d429195721f541488337017a02ec043808515760dd41a8834d0c9219b433042a9881e0aa2148c0bd0176021c042831f1e322b243248290963f19b460b4abb8caa2aec330468f89321a3a562c5fd15892aee3368aba958b2b141e18abe95770bac60b4a7195721f52537cb3f163d29b65378abb14da09ec5384abb84fa09fc55d4dcd8b66194c2f18ad11eed185632486149b6315442a64c65817e3192564c087010a2b226d6c087010a0d5c1a64ac986a60d3255cc087010a0d547734a6f94de2ae41408ac89b5702fc05e861b1bb2187a5c5c5fd17151d362fd8ef4827b157c1e6813d0e992b0604d83570c020a5c14c827301ea2b0401843c19e720f042778aa49b3b0d5c6cb827312c5365e0188185178d36561dd844d1d11364e225856f0a8d1e162ff83d30f0936262db821f0e991b8e70e86e29b0f243c26188da9aff026c14c4d7588fa3a3a6b6c1fd0df52f7e0f98bde991b323431c4d6989ba190a6acc6130c7531e663c8bf1060a33426a6c0970531352e1b28e7c9a870eac29f84589a77040c0184d3984e636ba691c2271a3f17fc2e14d1b8abe0f3427f4c8d896e323268cc5f70c712ff60ec8bfc9a2b15542a34be3838206e40e28be2858f0de414f82c6804700bc0148023003a0d644b14ca18aa619d2072c51d0a0d011602280e498e3015427f4c098bfe3282458c8b1181234525cec5fd0b912e662b0850497270c5c73848b1832234523cfccc90ba231c2120c2a70481118613f8461116117b63cf874b0bd91c1625383f686fb) (ReplayFast.packedGroup 6 0x3b12020c5210da5000e67f8ce7093e339c6268cf717e2000c57640078bb2001c2168a88807b00f40c7818d173500f651e818b1685002645388a30ada22aa003c3f10966123c2ec82571b4a10b40318073048a001c041803104b2175c2ed81c304a6011c086803d00860624004815f0f72024c2968e010cc201143358e1e801300c407b877b1b32010431b800919b233cc20989890c4618a466340099a66331461e8d5d1ace35946ab80e3054214c40e2845d0011010e0318083006217646d2810d0bae176c02383f109660324216825303861dec1d98e0904f20bfc30082f31c26120c4f183090cd6157c33086370a5a03540218cc5180e30f46ae8d6700ba070424b40d5985a34c4693853113b5010e46f80430826356a021c8df1342104c431403d807a0ecc704855b1c8d00f60fa8f370aba19b40d84007800e0fc201dc0850ef9001e12282490496095c03982590bb2070c1298063017e369c003815f008204340af8155029e12cc25684a7091e1dec01e803a808335c4120403d82be366406480630c6e07f42888375178d00ee0098cd900762e045ac8b8516562e1c5bd8b390c52038c209805d03820a84040845d098900ee01d8c3d12da30e201dc03d007625b45eb403d80f630146608d5d1abe31ac431805d0382035414085a0807733b40c7803d0d5a1c242318041073235940218c6c800f09140398da70192092c35c81c304ae091403980bf04b2175c2ed825300c6011c1228da701ee129c25685d90966032405f82490496176c3bd81690f72024c4bd866d182a043414c820f00762814286801301ae0a94458845f037211844d3800688c325b460e445f9932335c630846119d5001e003896d19a9001e22f8007034e225a502ca3d171a2ec45da8b97175e2f8c0c6800692f705a42ed86610a5a16b43398299072a04341ba8a628127024c6b88e188f7319a433786610a1637f201dcc631a0632cc5b28cf719e20a8401d44c78f7225ec48a42a5964e2d8c0e48b6116ce2d6c5938b4d16c62cf4209862300ba0a9426340d781ae2d840718b5281af035406b8cac8b0f316c2c38d608d73042435c8e18885310a42e341c38852070c2e3427b84f62d220e1c42900960e741298063140a393c05f82451ae2070c70c4a0587b60f5c2fe8f769407100469e49fb9a66351c1fe8d5c93df35146ad84071ac9038607180e08a7f01ec0408b3488a314fc257845081c3038462145ed8c1217b24f4c3570691143603f807b01022d42285cd710a09140e281850f0a16342a281cd0d0a1a344a120c11d0a0504a604482410251278e32889dd89ea13cc0184241875630a20dccbe117ba2fa45938bef048206e400349a7826e06ec5f181c9182126960e881fe9347137c31f49a19416279c2b58a28892f01f424b46a3810e1a8a4a6c94d12aa0f9c4a7497d816a0324274497b925615b4483495393ba283a441c5690ace25f2440c1ab1285160e2c18c550b022752023c063008e34ea2c1c58313a9218e6af86251981073e0e7814681b300d406c806c8edf01fc14d86b68e7b03d42744731945628c2396c6850ab6135c394c643091203a407d42258bfe089424383b88d9f14242858bf481f7122407d84828c1f028c3008aa482870bbc0a1457f85aa15fa1cfc6730ce20e7a2bfc3650cda19c4113857e8bd712ac27445df844e0b542bfcbe51de2250474245118ce619b42538dea844b08942e0438b805a007c09a42259d7208cc2e442198432089401843839b7637e215ac22717c908460848a868387024c327806905e2070c08e857e83870bc4049864f00d204745ba85031dd20bcc175864f0126218c02a83c900ae012c028850107e219bc33980cb017203240a3818702d6059c0ff838b07060a6453140938c9a192429083f5012608445494093856a01a429083f1017e0474291851d07ea172c1f8848f0a2a0f84049888313de26544408a13146a159c28887290e5a1c1c39887770e82383470b8b4b1dd6162415581c301c2130c30740939b4a0fc425989431ca614541f086cf0126289c2f589a50ede2832049cda51ca60fc405f84b30d9e0fd4547851507c2159c2f585110e0e1d04049876f0bbe1cf44b7409387c2159c2f5864f00d224cc4d38093135d1b3e4a189e30d9e1dbc4f446cf8f5a27cc4bd89a117862b1a2f5c6cf1e190ad629083f11b4a12cc4a18523056a26022efc64d0c92177a15ac52107e2369425989430a4614744fd85230a4236947298a8f07e202fc259894300d204745488a090a2a28144a180cb0c9e280c54e8ab30126268c25e8f571aa217ac653827705d60ad44a94ab3817e2dd254ec0bf0c9e358c25e89a301262dd2502cda507e212cc4a18a8f1ca6280c50284c30c12358a2efcbfb163a177a548c52107e2369425989430a461474535cbc31411047608e812b0061276e4fa89db0ad627fa531cbc51b81297e2a98b6c938f101c69f49938aa63652497c02b125d260e24c8f5a863303d418c46918d121a424bfc60113250d86192836092ef15446c94471894a11c24a1c5531c6525060758d748293078c0a4493f86c629aa49bc35918a11a561778a90892f125c34a492f80362a722c7c1270b1d24962aa8ae8921b17fc58347ab8aae1c822a2c5451565025604a87aa91fb25dc4c1856b12fd238e6d28e5909111bae70282688023))))) (q (q (q (ReplayFast.packedGroup 6 0xe4ff80029137055478344818902265a0d7c653035d0a5e40b8ef0827b14743e44019827a0f346c482330031020e0438083052d1a2e34582cd1a9a0332449c89b113a0f9c449477198121dc2178c12706ae305c08e82f104e60d3c6f78e2a927f00bc16a82190bf60d5c49f4a8589da2a841c449a38bfa0ef4492496d8042134c542474990c23a643cc4131826204843f942358df21c241634231845608c42ff85c30c9a08d2157c2af049908d611a874887830f345ce430d861a0f0222ec2e508b90606179818084870c5c12140679e3a019a497c6851345204e01488128d6b081c35a47db8d1225b222fc55708bd14fe016892e840f16d4103430780fa14fa108c3070421023e02f808e816302c43ed4a89866e05a20a4c565029129f62bf8e7c8d1f018434743c18abe0f023d8cbc50f61022e160808a9027007440948059b9e201253bcbc518e9203e6d6880e8fa32f143e84a6399ba339c1fe8cf6875f0ebc32385e28ed30e8c1eec05507b919c6170826a85fb0b9472f8e3f045232e217cc6690cda0a4a173c22b05ce0cac17e82f9023619c2173c64d05ce0ba41dc876888bb0cac1aa845d09091f8619581fd07e216940ed87e08f9317f43e44a218c1228824ebc4ab0c351d9e1e38be48c2f075c3b345e58bca185c0bb8bc10199218e1b2809d14f920f6604897f0ee120ae0c186e90a96193c5fe46e983061532369c1ab0a9513c64eb85691055128e0938521107a13c44314065894608a410d806489470d8c3748301025e1b4a032c36300ca1b4c17d41cb8946072a4fac2e506aa36a44fa8e6b1b7127d617283551b523a8c1a447718bf60b542bf8771044e27d414c447386ca17fc23945df8bf6177a239c18f0532027464142a9855211cc579841315fd27fe53b8ae7081e33824f5c9eb13fd06060c08df4946b0d4c6b647bf8d0a1efa518c15902ba0e42515c0b905c124362bf890c840f0ef410347b58b663d141ce8a928c4f0b7c313443d878e01dc290843d0b6a13bc6df46718ce21ed2509c8210a8d283e116821d006128362818a06941317142e4864b1b79139e05b80cb09cd17ae64585ea940b15445024a07823a3242502c5710b5927d64a089f487f30fe431c49f59d1e03a460149e38ee637824eec2910b92170c4edc3d30fe51f261e687c91a35271e2b38a10935f16dc08e49a789b2132c06642ff85ba0bfa4c4c0b9019207fa055c70501562d724bdc96301f525e62a8867492a7254c4fa45058a0210c4282496d8a3a07f45034963816a30023e2c6710f89137626684dd019924fe1398292926f0dc41b980cc9227115c1e280a115491cb62fc872c8a0f157c283850109fe0eec08e45078abe13bc281811d079e141a2ddc5bb122524c62bd81d90a99244e32585b9023a1402484cc710a0113f634284fd09be382c5c748b180ae2f62106c4ed041922ae0ef80cc841b2eb410642438486086c13344ad84523882117c563095902ce0bf835905ca02cc11781df0f491efe2fc87be914f1a1426b855b0b61228e47e85690ada25e244bc3650146158c0d9488f8d123c52437c8c9002906560ca853885a702dc74042cb85960b4c0664869816e363a431c16f02d607ac0a3449d86ca1272285c64b1939006600c850a8d470064351403b803200ea41ac01913c5208600c89dc8253006409442198032086208ec0190239089600c822490330064646481780322d3a0e9c01903a5204e00c8bda85ef006417b48118032380a11ec01904791f9e00c87e6901f00646ce48058032365a3f9c0191d711fb600c8de68fb7006456047d7803232fa3e8c01912c51ec600c87b08f73006464947b580322f523bec019126d1dae00c89128e93006449f470980322f22369c019135d0bb600c82ec8993006426446bb80321d2235cc01916e91ad600c8b8a865f006419743b980320ee2356c0191e691a9600c8e348c3b00646f842cd80320b322edc0191d2d175e00c8d9e8b43006471d451180323682066c019019900c600c80308a0700646b844c585ca0cac39244ad8032028c43486f912122b0c0da449d8c02028c14b44978bf63992231cd351a5214c4617404d815a3ca4026850488c33b5c2a3445f86b23b7a22ec11b066508be1178066866700643b5411f80322b3a033c0190d6a3b3413989dc80cb0064097811e80c71a1435d40198032018c199806300ca019c295861d00c5019e0318d9b0031018e00c833100ce018c133886f04561f421f8c32906b60d7e3448f12861317f42ad8e7085ff1a1c77842a58bf239a20fbc68906be07da150c56b19f509062fe888e80cb14a400c806500c607f40b641f98aa63b8a0e0cd171902174468840c38a062fe200cc0190656030c3e8418f86ca028c07ec6010531030e19b801880d30494242401980d2006441a8521191e03f2060c7d717d902ce17286a480d3205c00ccf53003207e406080b300ca018c2958bbd0dd9006606180c106ea063c00c806900ce1f6c40c881106d224c40e0879f102507e636f87b4838b15642d341c180ce019463c418f8fda20140c786df0fe506e62818bf6831f0cdc402418b86aa388a0a7c4ed1ae5043619881f881af035c589880f1a8103f6031806502d503de1948dc681af12744e38b0481ab17f407e40938786081a023c3c70a3e197c334866b1041010e32286470a3e) (q (ReplayFast.packedGroup 6 0x2d423241298fe620d208dc9a70f8903fe2fb870e81af17ec345406981ea138a001c00315720d5417284fb062e195c1258b711bbe2e4c07f821b047a0ccc0948e7901ad01962b1860e80070ffc1968cbd000601a41b1856309f615d45b78879063604bc10d822b164601943b081150cd2068c0c5857306b63402034c3ff065a32f400184fb04460b8c32a8485025a12b4211811b0ec21994335815b1c7e090c03444859ba60ffa23ac9a70c790ffe3028dcb1381068e2b18821089a3a4c47789ab034639fc787432b902e190a146c28d0c8501a633486af157e0ffa001c003065601a2229c7c3066908ae32a8e9c80070cac0018da90456372c2298b6f1381114e6e5847506aa0cac6d482e50e4a36e42428ab90a7a061435d80030456270432a84230ed239e4229866488eb0cac6d48dcb000601bc23a453d85ca0d5419584851b52086c392853c88a713842294603878e28222ecc8170f7d165616f85948b73111c241459594a224ba29eca9b1c56075e063827703ad13ee195800289f326544b78445130113c675184d186920dd40ebc34903ae0d3a262c0cb0499120607a8e7b10ba0b82132c24504c9117629a87050c71110e55b82ae883f148c3b2400386aa000a1ffc64100610f6652e85a4876f39fc4bd43af931227121d1c48d06532a0424542fd828e0592009cc8b0025000e03480028453032c54f41af8a561d920c5c3ff108e21420b6c5cf0b9a31f206bc5b9075d004e15982e08007000c1148ab9098a371c22e860501ae110c0b6839d0d5e0ca44fa80b7014a004c2688705035e27020b6c44301ae2ae422e802d05ca000c194855b031612041ec814709e6151c4bb82fd02da033420f83a309a20edc21b43a39b660e8a1ffc9d10f9a27321d1c6051572117417284f10cb2262c27c87310746353c6b383ff1a6d13c612485e0883f1bc4351834882db01d40fd816c85fb035c194855b08862ae422e8003005a0b9424083d909e6151c24286051b8e131411485270b2627d405b80a500260bf420f82490bc209241598c5c8653110c06b8ab908ba13140018329005a0b941ec855509e6151c27d857a890313140018329818e27d2193c329064d11b63ef842116322c0a221c0d71572117401684c505ca000c22689f5018e0f6220fc5290cb1035e3028dc7083e035a1f8c3f10d9a120469784051a41035e55c845d005e121426282e50006035c2218ddb0a4a194c0ad8a2d04d20b3c4fa43f189e227ea06bc4c5090a18146e3800308da110c1f880d707ee13ee06589f481af0fc427080d702b613841ea897114c61b34278ca031a56101c68e448188220ffc6a040d787aa035a237c0f505c111b60018605098a371c2428ab908ba0b9422183f10ca636641ea84e11cf2114e0ad80d781ae25c2221c6051b8e2702211c52b0885107e42a89c0845308a471c43f180ee1ff4295852507e21694376898901e60cd2157c26b055e099a17acd6b05e910662a4854f0cde11b456f845287e3031c1f886ea881b032c51543f1818e02d417043d9830e1e92173c6c9041e09a2001cab900060b9c07b8b9513810ec63038a20872322cc2a4435b92a613ec4f5432989e228042b389ec864f13c450843159786289c53583018ace27ca17dcbeb19960c1463942e994d2103453741f78a622c320f6c6430c76136426582bf1c9637dc0664125824a07b42118417083a2bda0f9c9d907621e4c1f8412583da049420c84111625049657e841f1a5d00d601683da800700d42378327006a000c09281f704ba26e2092c00307220494193803500060d6c18a830105f6097417481f3071e2a1c0b4403580060ca4341803486530ca400183910d1200d21c8c0f70a590ca6001812517bd07b60f683290826105458b4329961e106c6ae42f5933225bc2608984806b07cc0928034854b0a941ec400381ee000a154cde51642140a0d3c1a7090108ee2af848a83db34cc695842115f104362ec85348007000c1ad8329021a14f4194868706b6226c242410d8652000c6f1800304760ca4343835b05ea36d43d0810d03da056474389c084770ca4343835b05f6192411d803503da07f429682a8806b0ca41ad8035072114f618081551d790aa66ef82a888db11b45694491842211fe6678bef060a31da23ac22b138111be194835b1b363c5c0ad86491ba1000e00189cb000632f44df42a9992a05aa108c8a311fa220c4c3403585f608440b24033806a00cc51e41a78922069a06bc2a901ad0fc61d88ab4872b094454940d193fe0342184c3cd09c10a3e2878ce881a32bb467b840919cd01c603880d0834f21244cd40038006069c4ba8003051e069c4e081a707e20d9c1ad8329111e0b0418489d3133e182425f84ea86df13e4681428f939e069e1ad8329111e1a2403785290cc609743f040038006069a137c4bd1351069e194852d0c6e2952001c3291b36186400140d193c2285c2b689f880e311d44fb89f880070454341832906b6374c1728da9023605640ad814d14620e541b7847f051a093c1a281870006069c2488d0317e631ec64f8c4f15de2d9c0dd8205054603440198071091e0fdc67441a794b2179c65e89bc80070d6c4b98cbd0d060e5408a81a70a7a369413786f5051e180c2378002834f165454889a1034d2a4635e89bb13fd2a3e0c68c1e932f33a463d85d11a05) (ReplayFast.packedGroup 6 0xafc2a58183134d03a60748c3482bb04d42aa85f91e96112c0d585430cea0574107c1ab011217e432483510237077c40b811b0d7e18fc26b8e7e823717e408d88171ab105762aa85f91e9618bc49941358bf2155409a83410ce904d62fc82190896021c2aa815d026a15c42ec4135805208642aa85f9089a05746a18759089604d45bb820f07221b446f9880b11f1083e10a82130052083c2bd8bfd06aa0a2c54941358052005410c85550bf205746a1875904ea112c04384d309b211ac4d382511be63bfc09a828b8ca624ca09ac759042a084c015801d041e021c71e81350c7505767a581aa826b2ff46a185a106aa1944145813509fe011c0ae830b0cb10a2e0fc88f8843317e42aa8675067a0ce41a08e9309da13cc10c828b0916135c26984cb07b6007415242198aaa00a42fc87ab0cea0d0419c833d0432029407d801d09ae132c152c5550a963874063857a843317e42aa867501d213643e240298bf215541ab8675043215543428b3f099200a428c80a301420a942a083968a330b5401484b7099618f2152c3571d26193c712882084330d5c2fc85550cea0b54152844d011217e410c835705320be4050827300610a96014844d0896150c044855506ae17e4015801b05e620145fe834f0c3a0b34138809b0532174c15286850da10a9600d85551e221c3415240298e2e155456a831b0a8e13cc26480a1005113262aa8357105617e414585190992269a38bc0030355161e21986ea87f312ec4d143a98b661704748843e84173bc412e85f71e92082c1d483f8846f00bc00f8236854b0a945d540578ca63cb47bb8661087e015c72642db800623da09cc139057a0b6a153c2a70b0e2752385ca4f1796265a365c79f19a11afe25b8b2889271c2c35f4397926215ca0b9c3fd092605cc28786cb0e2e0e5a3e1c67f1e351efe778825d18251ea62fb86c10cfe12dc78d8b768e8703fc010470f800623e2378c9c900411a8e1038a0f0d69046e40b811a8cdf089c69186450782000c3178900877b158c1b2874d12d9020e1de80a30ac60d942ff82270106293435143bd877a16d466646039b121a5428e8d1a81cb156407244c984e20a5204fc6010992027c11a45a789920b1a260c00312750a3e680828f17e5071600181b9898206e434285a70cde190c12d8db283731a140e289008187030c0dc44c189821a142d385510aba19cc33781c50e86180c5f285c318a6177c6dd86f08c07149434287430e1e13040e283d50c0612d43ea8ded102d1c3e3428e0b0b4d1bc632686f08c070fc447344c18d0a169c2d481fb1bda19bc3878525059e372425a87d5019909662b58f551695095600180dc84a312a445541118c961934088421b84b23bc2056c33700da000c12a80ad04a20cdc49d89491266251472b8603043623c428a8929098216244884255866e095212cc67f17ca17dc2188b8284ab000c4998003015a09443b38900815b095412c825100060cdc47387cb126625140108c130b6a2b5c4808003112231bc1e088f10ee202b445c820f14da02342078a428f43233c49382c5116913de27b83da8f270cdc499452f8a5e15ca0c6c18d16c90e562d9865307291e1600188e48ed3000c46d45098a12143c6034575866e15d2119c233043e00c2399c6b906a101b60018900806700cc03647258bee19fc5bb415d8a5a05742b9406180c2020424c86b68877259c45681e514150fe61fc843a8e133cf473a86388deb000c49946cf8412000c11b43c3878600820a5c5230296191c33240c38d9e030a379cc311c3500d600d80348de3075c0c38a9a8dcf02dc73646e38bfa35ea01eca69007a102453746cd8056006c11b46c992ea274c4d889b70ada11b235dc32707ce0842098c3c70262170201ec03d181a00f47818b908d5f13fc1df811c87ff15a41ff46a3890e00c411986b48d2b192c3c285028d23156428e8a0d0a060efc27f414f829e38ac648468b8bae26b42884689878e1b9a020c5f70fee010464289ae8d0717dc55b8193040e00c231ac7330c69198e4d3848888db11b453d4635840e047406a45898ad61622315c8d30b8e17022c4c5891062263a307c9db0261181632a86610cd23cb47bb85b304963d1434a839d141d174e4d386f28b73182c5124329865213822c1c64108ad111e0ce8294809f013c22342f59b4a238c245426f85ea28541378998805300a4018423b8abe16e411d45758a46366229ec523155d0c2e1338153061514ce41d80dc8a3318d424444fb896e18f2011c273004512b606380c90c3d027e2b1809f0f51046657681cf16c9038e0bd81190361036e07180db15cd12160778bb288cb03342648b0a8847343c2e98c7e87ff15ac4504363805a061a1adc56d0a6507f619881fd0a3a1f6c34884a907b201dc07784e485530f341544029805224fa182c553150908be1b2822e823f007408f4011860a0042023c337083d010e021804681672ae405942ab803e244a0e5c2ab0395023e01f808e8163157c058411f8052047a153c5650b05004615380108667182c315432d81de287a18dc0850112152a18bc709142505760ae81f885cb0e0c0b341318c9604c45cc42e39b62330c2a44243895638f2111c4bf11ae237210dc3c70a3228220e7c6e31ca905ae0b781cf02d5068e71782cd0c7904be3428978825b267c04688be816b))) (q (ReplayFast.packedGroup 6 0x45207dc3f30b8e16d47a440198abe0062074c6530cfe19846ec85f706d610fc213839d0cf502ae33f877105aa086c23940a58c120962027c207072900960128551009e029407f84db1db2046c5fd85b306d6109c0558647049e178a055c04f004a154405284db01fe1a142d6856f140a27f440b40a5804a17dc05280e9015636c42a885470ade15c44fe80fb025e013c342812b10fa04a4017802d003e16d46428c830b820d5419f859b047a205c778863b0b26176c3098a890cb104a601285510bee029407480ab0a8e15bc2b88db113fa1a1440b8ef10c76176c15e8185156e04a44588030815717dc4ef80aa825700942a885f7014a03a44fe812f0d0a000c55b857f0ec21d6417586fd02361654267819904121ba40c280cd102e091c09488b10062321448041298b9217042da8a0e823700942a8804f0bee1a142d6856f16ed03ee0128551009e17dc34280fb0b5a16c42b7864316ee046c5fd836b13fa093c35086471e89046e01286850bee154402780fb0b5a15bc502832a81f717dc012812f014a14fc342804f09b6133c0108b9f01d223bc54c8db10b263a540d28b830f5e36ca074c4ed1dad02ae0128551014a013c5ff8ad3103d029e0c2830480c71d8409c4025804a012628e852900d900de00188e6804b17dc01b8059004a018c342801f0c9a013c2d58673003600742ac855d009202940538be51936059c0b78321028e1dc40eb40a7845a00da02cc7110b8500de2fb80590b8202943428025009e16ac2ac806307ae0e7427e855d014e012400185250706059c0ea88e711220ba401b4059804a1a1402785ab014a15642fb80631906012432285b50b6616f432f870903e625d2024c063004a029402785f70d0a01242e18be50c9a19140258e770ab22a32024c025014a013c342825d04a6097c1138855008a012433985ab18ba14740a98685004a013c2fb8ab70eb2190c0528a9500c6293c010850d00b202ac61f8b4d03222e92055c2a3040a04b45a98b3d16c62d7c59380df037e126c3d6850f0eb6172c0554059915e22a444c8889088a2d7c64b827d195501262fb868504ba190c26f8ab7044e1d6412f88550c76013c3a18059009205a40ea82911c960d32024c06300921a142fb825d0c86000c12f8855004a013c02c85ab0ab21d0c11380a5008a094c1c583830ea60dac38484c11122293c07485d101562a3c62240e9984a063462640598d0a17dc12e80590c85018e012804f0b5d009602785f70d0a03a403180ff09b6189c25b82b30c3e2fec127825d04b6009405d868b0a4e0f62074c0fb0bee1a14012811b00421d945c18dd904b603a208dc0a50d0a17dc01281df03b203ec55b87710eb2046c09584ad025218ec11f864d06a1009601280bf0af904a62fb8685156e02943b887590006013c0ec81df03ba0d4432681290b8104ae2fb8685156e02943b8875901f6013c2ac8c6f190a16c471880bb03b2077c399411b814a1dc42fb8685156e1d6407d8003009e2fec1b5822d052200940ec81df03ba046c0948c850e6504a61c18168823708b4001825f0d220b9207dc6850b2617dc55b864305aa1d6431c84b71c5a2ddc0ec81df17f60dac12786a10c2a0d42074c4ad0c7500960128e310a21029602788a7146e135c2fb8685014a1b043d48b89096e0ea430f40a589ae1a14052802107861bc41058e56814b03ec5fd84d70bee1a1408d80e9026a064c052411b81f6013c34284d7146e17dc5fd855b091212bc5bb40fb809e28dc26b85f701f600a422440fb89ae17dc342828c809f013c2fb822d156e000c14880fb0d22240207dc0fb0b46149207dc5f70d0a1b042948dab10320712027c5f70d0a013c2948b82809f000c342811b1a3204a408d81fb03ea17dc02781b90a4e057c0b081510a3a04ac0a781ab01f5053e09581358d0a19ba095cc5317f614d42fb86851de22f941578c690cea3b5c19d82e30d9104a608d8bfb0bee1a1409480bd103104a608d86851a31046e2fb84d70b3e16642d184db0236297c0cc8460823717dc0fa811b03de135c26d814f030e006c641411b89ae2fec260811b11e2252448e80dd0c1a0d6c488411b8b3e166436940bd817a02fc30f404f8b3a16440dc40298252000c09a81f90256013c3428135005200542fc811b047504d6014804f0cda15543428b3f02520eec1e786b9002a17e4001888102362ff41db4129809e19fc036411b809e1a1433681ab0aaa2cfc225844d0c221b4435c834a809f17e402785550e41013e09a804f025200a42aa85f91e96046c11b86110896057433a820f041a23e2104c937177505761048758809f04d4014811b025215542fc8f4b046e1cb40ae84cb009e13b41cb4135825200a42aa85f91e96046c11b81ab11020574027c5f909a62eac027848a8237155408d831b15aa1a0a08dc5f9005204a410e87590aaa08b408d8d4310421cb459f411b840e04a411685551e2217e44fe86b90d06061474983510896046a094c0290bf2155409a8c1317ca064c325864d0c8a16dc3ac89fd0252061456a8e9306a2112c56d81df052d05762fc8728826b057401485f9026a308c3968555167e084c16f82cf01f6269c2658183042a1b442a54213805217e409a8c230aaa3d2c0ae872d167e18ec3218213042a269c15e879304c508560c18b550dd1084e26c85550bae) (q (ReplayFast.packedGroup 6 0x12ec1388b010c59019e104802306ae180453f80a101ce03dc03c807b00ce12341e88bab059603f2033c4bb075e17ac3168379168d019605086010aaa0c345d683cf01620e8a02bc5591a0a14740728c911282360c2d58541060d008e10480f71976005404e806706ca01c404c80a300ae1354011405782ee07ac44b402380ce01c41b285630046225c0da807d00f6055c597402380e2019c0118345079606343bc4023804605ec033809d00e20d9404c80a30106158c3638065016e032c5e08057093a0f2c3f38597055607ea032c17b00ce027403883650132028c03c809f00ca1be411a804b1b6e0cdc03d8b6301a20842032c07902f6027c1b280990146158c3b186c708d612944088485045e07d40c783cb00a60d1c0328a670a8a19045df86530cb61baa051c0830d8e01e4040807b00fe3c3c5a8830704e205dc1a289d70b4e2dac5bf8d8516fa19dc438407180ce020403d8173014602742b9806700f602040b9807f16a20c1c1a28b6b16fa02cc2b08070816705cc040807b00ce2df403f8b51060e0d145b580b300e33aa403840b382e6020403d806716fa01fc5a88307068a2dac04e81a1107202cc0918b4080e3027403881ed029e1fe41b487e282e7375404e8067001601f403d8d8b131a1d741d6872708ae11540d5802d075603245df814703522ccc59d8b31166e05cc59241a9813a084c10a418d80f601fc1928b4c824701f4040807b00fe19dc5bf84ab16f216144278a3910bd02ce033807b01020c1c03f8b51068a2dac0bb809d06ca01e42bc80b316fa19fc464874d059a20e40d08b5716820de43fa85690ff102ce03d808100fe2d4438d857916fe2df433b81ec81470c8c5af409d80ce0d9403c807d00f601fc2ab817f08be0c1c0d98b2d04e609c404e853f0ed6048c2278da6813b155c1b2817f0366112c3b540678352019c33f88c9105a19fc46485fb013a028c03e808100fe08c40c68c1905120a1c5c18c831c2a3d1a033c0a300ce02cc0f6c8670436209a059c1a900ce02cc051814f109e088c2b6883e829f020410c881b1e62208a059c07d01022184401888510b23afc2b487370eee3bb43f58f3f06ce19f204bc14f07bd019e0d480a3046e02cc4018825110a019c3c284bd012e0d9c1b48f3f0fd5019e0d482370146155c0598885013a01e404080670a7e32c443f856503da2e9c27983df0a9a194c1f684af0f8d025e0518557047a025c04e807d010201fc61b8c1b184e0adc03384af03be1fb2059c09d014602ca11ec471016a2f4211dc0030f4d02ce2ab807900ce14fc658856503da13cc5df80b304761fbc400820b101108ee3ec808100fe08ec41187dd06d21e8a11dcea104161c7c41487e8846f155c0d4809d0146020403f87f910c2219c11b80671962217c22886090be22efc3a587e30eea0e0211bc07d0102292a0d4c17f0351088e03e881d10be21844338537109d06a60d4867f00fa088c42f886110ce213c3048133107d088e0518213842601f4040807f0436086443f8a3910b1086e03e808100f6221442d884b1d363a947064219810201ec74d820b0e3e370c34b4215810201fc3fc885f10c2219c2f8874b0eea2f4c3f1817f0caa0bac2c142138102209441388231e6205fc40d41a983520d94106867481ef084c41b821301ee1f4a109c0030f2a148c3d9420f8aae154c3c3420d80060a0a105c08100f601fc7658e9a8413000c3e942059d321dfa0fdc0a306521be20fac0f509c2180419441ef8fa20d8c1a641ed80621ae469c41dd995233241bc8c4483ab02dc6c640fd87aa0f6c02880fc824b0fec2e38124830f061c67741c587ea0fdc01784c4837f000c48541b9800625120d2c0030025066626185170149059e28b8166831b3aa40d585571319061e01580270a0e00d20b7c6530cba18ac0684167898616220b0c3a109ed038e1ac80e282bb0bbc620414f8b66347a00ccb21003104e65908634823f00ac08f4135804e07b2098c31b062d035e1b280d680af2ae42f2404f8bee19fc027836b0cf60efc02b412f8006237a055c67f0bbe089c33788c9015504b64aa8a1106d22592094c2850c76090c321411b85ae2a8c2558a7c802724a408d892100260b441ae82271945013e329867f0cc2013c5fd40139242004c4918c090235004e094812d1252172c467811b0f822dbc49389210bce24ac46e80dd0a6625fc112801311d6241c29f835b122904b64628129119e2484494892b0b96046c096812f124e1d2c3ba838c825f24a449585cb02361f042438d2311da0374326860d025a249c2f385ef11ba09b41dc897f1b5e05ec009412d844e17fc16a84970cfe086c528866f143d04a649482db125604a449388cf025a23141c6812f11ba010c490412f8eea1a6c08d833312421ffc475412d8252249c495811b0f82248402188dd025a1dd434d833311d6157c6c483cd0d2a2a2a096c92100862374495811b06ae0bac06e88770ea21cac2ea89068253011c16d411b924224a43e0812902362314095c3230c09046e49580dd0236249c49481290c321e841bd88ce825324a419b89230236249c06e8607022a296a08dc2db008e24a207fc5f702620082009c2db125623ac06e888d06ee1884483835b01fe245445a87a10aa613b4046804d1482004c52440ff91d618844948921008613841118a611812) (ReplayFast.packedGroup 6 0xe0c0b2887d028e21943b9800911c2084402b8a4e80130f8401e846d0d760022013c67f0cce14ac013804f0cfe19843228c1304ba3d243238dbb00c6205c05b844b1a2902de013804f059e19fc33086451826097403189a70d8217dc55b80ab05be0ab402c80c5096202da062c6730ac607ba05bc027009e0b3c33f86610c8a304c12e80630bee016416f80ab1c0e198a031c14103c204040b2404f8cfe018c2fb85250c8610d4077862f0c8e009450f86451e9211ac23c8547066e057c0ad8649009e18ec05e8683026a0e3c0558207085a035400a80e705b6077444981e518960844193884107ce26ca031c52500c617dc33f8643085618ec255842506d603ea031c5f70cfe373419b867f04d2018c135400980120ffc45240ab8006002a041c41913be153a005c083004a0d5c0058c650bfe2ff460482b5121a0b541138271053202dc27d80aa816f12a406b894081570d5c0d140838c9a348a005c00b1a45003e56a81308017003c41e800f0c9a002c1ab8487023600942ff80ab0ee20b541138193027200a40918113021e045c4b083151099003e326800b06ae305c2da848710c61df2005c3570c9a305c08d800b0452020c007801b044a2dbc010400f8016003c012808310de0ef42d980c901960d5c3268c170bfe1fcc0bd834f0252320c26e873a8107177c007c11b00160d9c1ab864d182e192c0d58487004a19ac33f8547001e18c425584b5016e008418a80fd08da0314041863713dd031601080250bfe14b40b18139044e2b7205bc4ab0c96046c11480b90bfe090411282270b920a4c742834502ba3a3a007c1ab0016003c253847a801f19fc25c84cd099600843b8400b86ae193460b85b30c8a192c0d58487004a17fc71780c501a219ac33f8547027e0b3431e800f06e224dc23a84dd01d603bc14c82950b7a0d1405b81f3001613fc31b413f9c5e0dcc007ca2d001d03462d983570c9a38bc2ff8aba816f0bac10f852d0d2a034417880b6824714541548636822f0d5c4348989007607fc37983730695044e16c8d7e821f0f0429640fd92be261444a899d0ed2079423b40f782da108a073c003119503962fb85c3004a097419687be81a313bc70740b7828608ca059c24f0c661c2a000c0010d2502c600081ca815f0004087408f8002023a051c0011bfd02860008f40813f0004389409d80021a3204cc0010d65025e00086b6802f000400b4095800202ba046c001027d022e46b88e881071a543578500810308a4368407f854e253203ecf1b0cd23dda03dc003123901e6001891e80e3302c045827f18bd019e07886a480cb019465a862919f1019631186251959015e67f85d119c9008e4788891011a22e2007c315105e1302005c2110ae613e46aa400181ee08ec000800b00061e72005c00b00f601fc001800f00463ac437b86db1d32004a011c00f00060824011828300261f3c102867f0a4a1b5c28a87d904421eda007ccbb0411002e01180648003000441c8209001e0004433868100461e6c005885b00fa020403d8539032a1ce40f186dd032e044c02b4001801e002c03e80810002213c03386d51b863b9441f40678412003c000806700fa01ec0cb81131ba6004a000c00b00fa020403f80710eaa1cdc03c80011472002c42940018016019c104868100e21d5439187570dba009404188590002206c1ab86e2810701c43aa87371d5901e603e808110ae3b9442240718412020403f807110d617c42fa886d05920f7a038c2090d0217fc0388eb70ab220ca038c08100fe17d460483de80cf003c011808100fe1e3c03387350e961e5c2f88799004a1e42033c00b00461e2c03e80811dca1e22007c02300ca03dc005807d010201ec007885b101207940ca400f8006002c03e8081001e3a6436a8dc31d7e1eea005c00b00061f62032c0030efd003e07b87a680170824011835700ca019c03c80710016217c2a8820d14fd002e1048023010201fc2f887570eaa1d2c36e87230eea2f4c04180010f1e01bc3c04001801e002c000807d010201ec2348467032e12fc1da8493022d020e104881d00de1f72038c083041601c43c140838f2e1a64411407980ce0d5c104807910fe1d342a9883280f30d5c03c8209010602543a685510aa60b6a04ac8610aa21f9443640838cfe1a04430407980460d5c10480710f32083c3a64071810201fc74c86d90e9617ca033c06506ae082407b88010fde019c401867f0bf632843f8406781ee082410587f90d0215443f287fa80cb03dc11d82090aaa008c1ab860114fe039c032864b09ea13cc276807100f2217c422856b00cd01e604085ed06ce203c3c6882c80cb019403c82090aaa0d5c3008a7f05e606145fe839080f301942b282090aaa0d5c3008a7f01ce008c033879910c21d2403881e50dba1d1c43683f90b19019e040807f00f2399c2f840658412155401183570c0229fc0738ad50a8e1524226818300e2019c03280798f2e217c0f28e990daa1b7436d8d790e8e1c0c33c837f0b19019e2aa83570412039c3008a7f15aa151c226806700e3008c03c808100fe21fc3a486d90e9621b42fa8233012d019e2aa85490306151c56a820906ae180453f806510be15ac422406588961134104855506ae180453f80e700f2020403f85f10f4618243a783670ebe203c050806500ce0f1404a848d08ca)))) (q (q (ReplayFast.packedGroup 6 0x840558bfb0dce08746048277001e0efc50785f70b661dcc4a080f306ea13441a8811d0cda041c072816504b6287c06780331475044e0a180fc81870f3437a40ab8016008428580ab01860a441dd82ed0496195c2128c890bc20bdc30989a7028a37ea061c24b0cae0a4421287b50c2a33bc19740ab849610942f086331161003e14881128017002c0d981a48017003c0d9800b01561bd41e680a90dea1b9c00188d51bd222ea055c00f0041002e007800b00430f1c37a400b801e000c37a83cd036602a4010877305220ddc37380f31282002c043c8910046079451f404782de0962007c0470a3606cc04384e10abe25f405480ab0606003c2bb814b015a148c73f8e8d0186279a0a5c00f036602a44b380ab06d228a2056c7bd045213a2043c1b301560c0c04340ab801e06cc023853d01522562043c43301ae10c405a84e70f2a0cdc0a585a5010e1baa054c3c70611003e291800f01520f1c5578003118d02a6291800f0c4206cc05d84e1079a2abc4ab400f8c4206cc00784e1079a02ec001892c801f06cc2bb843308620f1c00740798222050c280400f8c421e5418180d7016a139c1ba86211d160c0c25d80ab000602a44968369001e01e405682c11c09003e0078369015106ce0d983c719761bd20d9ccbb09821bd401280bb037106ae0ca8cf683532b2c1808a18834f15ac0b7858a806f0f8c01b41a387ca00da0d0c3fd006d067e20380368333101401b4197880600da0cac409006d064e20a8036831f108401b418d881e00da0c2c41d006d060e20580368303104c01b417f880200da0bec41b006d05e6261803682ef105c01b417387ce00da0b7c517006d010e2a4804282db152c02141678a9a010a0b1c54f008505760bc804282b30614021415782fe010a0a7c5570085050e2a98042809f127c0274063870a018a07fc00901fd050655786ec8003017400040a786ae1bca04dc52109fd0066499800b128a302400c89490982095430588f112220d6c0218901044e17fc05389dc8033006448087d50c050066005894512921f540098141008624046c48019013604720a0c25512022b6447880d7006e0664488413f80462912053c02d014d026e30080d7089a264c1dd8943013636444924135886e0fc401b4125824a00da098c42f0d7904be25e803681e7009407984dd004207fa094c56511020c52091c17d0085046e01286f4822703fc37a40c5929203144a2407184de01c2041c715008501a60348082822313b402140fb863a03ea087c1f9008503f62a3804281f70db41a9835e81ef0e2402140f19e9e010a075c1110fe503a6553853115e9037600188cc81af035c28f8f390c8e199419b80d7800624cc4e4843c81ab0bd42538aa881a317dc0128edd05fe12ac18983530df5033632a866080f7339c2848cfe80f3182c27540438006010c0668acd00f5010e48c8079120a010c01b807b122e002448d81671976004a066c07b0a4623d2021c91700f6010c47a40c58c12037205dc5e7006d02de0bb80cc816712fc01b40ab80062342054c0031269023620880368117077c1ba408781e207fa034c0690c1a181c514408394360ec450e40698b72288a01bc00300d200dc2ba88d880d301a400188e080d301a42e581a7022a00dc19b8a5a80e3138467c4069806e002409740538116004a027c1c90a1e023200bc217002d00f6605807104f62d4a014c4ab0dfd0026004867f004a17dc0148c6512c639fc28840299d4e00240ef81d9019202ec07485f7156e02ac33f87590052081c0c9873280531c9433f80250bee138c0348bcc804f030c0df800f81ee0702004cea70cfe013c013825b0cc219147a480090c9208b42fb8b6f059e0b7455b80ab001e19cc2784027809e17dc0138ab7059e2dbc074824d066e099a013c67f04ba09847398c12801317dc33f80e908ba002402783370c5e1914609825d19ca000c055804f05ba2dbc0148063059e04ec2fb867f01d22adc16f8047066e18bc0b282af0c9219140298f491c0e009c02782dd16de00a43bc80250cfe17dc05580e9064e08a422e8ab703ae02cc1cf40298bee19fc55b804f000602ac0148047066e18bc324864500b2304c7a4825d007a05940138d7d0ea60b9c1a8403d96de21f42fb867f0c5e192455b80ab0eb20d42014c67f009e0b7416f85f700522adc1678b6f01d20934633825b0156009401e8c23131100f605585f7156e19fc3ac86610c9200ec1a840098bee2adc02782cf16de03a4126867f005200246338ea7009e0b742fb867f0052002412d86610c8e0b7c012803d01061d140cf8cae807b013c16e85f70cfe00a4004825b0cc2191c16f8025007a05646be81ff1c6e0604341406383a21de201ec04f015617dc33f825b0cc209740148009156e0b3c5b780e9049a0b7c16e8003004a00f462c81ff02a207440b78491118100f60128c5913c500a65c1825b0ccd00262918515009e0b745b780091d4e0b3c09d80030cfe0cdc317864518263d2412e8165004e00a402782dd000600945b7822906ce0f842fb8ab7059e03a4126867f16522ddc25d8013098e20bc7ab893c804f02ac62c838280130cdc33f86610c92107c01380090d06021404383508013013c16f85f70cfe19843228059015602a40128003156e2dbc1f08f491826097420f80271d4e0b3c074824d18b2) (q (ReplayFast.packedGroup 6 0x33ac022842919c2126403080af0ede0a7c67c8c99199620541a28086808b02943358669195a02240af8c4701be054c5f581bb02b6335c241817f0766011467081891c3e0be409881e903ce0d140a48cf4814b006404485231d9e369466b817f19c1026e00c80df18c200fc67b80890a4635bc0e28c9919c2080c14d817f0d1e335c67588131d9e39bc5b081751995014600c8ae70112148c0378cf7004605f40e28cd70ca601f41ea876d0c5e0144334866b05e9022600c8d99011233cc2e38cd702ee33da044ccf319c2060c67b4087801e05b2042c179020900be01786b904e627a2041c0ed024901e602180e70106021403c82db010e0df400188c2810b0064191822b010a021e0018902810b006416d80830caa10e400c804305d615ac07381e5064619540b781a710861d041b38707061e04dc2894083800623ca03cccbb00310106020852f029e055c1a5864f02cd01b6409811e8087010c5ca80188087006430c80190f2a1454001804311e623e447d800911fe240c038806d002501c60bc858880db3c8400c405580561b34157404d809a063c0c0819f15e501360268afd03422c1200fc01f00aa01b4038817d01522aaa038cd250a6230aa036c18f030203a202ac055031e060457d4055962205f4696401f803e118c0c980aa809b064c0ca8d20808f02cc0118ae28087146c00c40238166008c67340318032194c78d87b5117900a60df89550ad62572012c97d075e0bf2011c18f19c100860b78ce2803300a4001801911aa1bd40368071022203bc01880250d1200840778043004622e437a8031004a011c16281b8808f03bc37a8031004a01b403881110d12050c021804d0032291452082d308dd00c603880ef0086011c018806d02860444026801911e2004c011812f010e278c522403180da050c08880850dea1fdc3b385b70b6a2ea4018404781de01b4038811102861bd4023809b04dd011e37a8055098216cc077804680ab010c4888945002622444a4856b03ca3c24607404380e2020c03686f50286044404280890246183c65b807101120574077806d00aa01e4093806d0286043c0db8bb7008501e6038806d0286006437a8111010a03fc02a808902ba020c0cd819d00f2043c0af858f03e2010c065867080871bd40368af10af6010a02ac06d00e20152044c07101de01b40a1811101ee059c661869e810701b403881110dea020c1df869e810701b40388143022203bc0448079014a048c0418167095e39140d688b71922258a052c06d0dea01c40a18111010a283a044c06d00e2050c08880a5010b021404440a580da048450786f480e31bd403680ef052201c407f86f5004a06a429788f11292008c0528a471e520daa038c0ef122223c40388948814b1bd401281a909822af412a4071928a1aa412a401980da039400c404181aa074a00cc00300320102023c945008e23c2020c6f5008201c400180c300da21d40528b45018a0fac05e40c5808201b443a80c3014a2d1410e822d0b6601c400185bf14e2140c6df8521017b1384137813e814b0104036887500e2000c0618bcf0ef613841378f29027d011e009894900da244412a80c5014a1aa4023851502223b12038c071008201b451986f4808f24444a48047002501c637a806d00821bbc0684041800624cc077807105ba1a1c03680f30bee22ec05e8a510082287a077c0ef00d901c6198806d022a1cc407d852100e20dbc09c806c80e301b407d852101e61cc408a833100e103ee0798731022a0cc403680fb0dea10f403840fb80da1f2437a40f380da039651a80e501f607f2077c1390de90396036813d0de9010e0888112806300c40ac804281ab031c6ee409b878e026a061c029002901be192806f0caa0c7c29e87610cfe030c57680e519ce065c0598cdd09c2116c23e8b6501aa32cc0778c6301e632cc0778c6304d2089c08c82471d463c8a079c2eb07d10356270845b0e7a03d406580d481df2d94140811881cb1d8433f866b0cd20c94557853d00de36940678cf703263374748839d0b8e02fc07240c38ec219ac33483250a7a0a4406180b301de2b8c5738da503022b841ce80e50b8d03be14887610cd619a4192853d02fa063c66b8ce1073a0fd46d280e581ca1224028812b0ed903967308f7707a9030e3b0867f0cd619a403783250186033c52940d585c209e40e740cf81aa1382061c06f0ec219fc270845b064a25f473f8aaf02fe06345708aeb08fa11ac5398ae5018603940df80cf0a1e260c54b871d029a05443588a83070e2ac2072c5cd0ba22bbc52782bd1d15033e0df856d138d030e1f085eb14f102ce059818d033e2b9a059c1ab15d9010e0b38bff008502ae61d8d610a62354a054cb090a622c42044c08902cd01560888ad0806705bc4a3402980060062007c00f19d500864a280b311e1007e58d81f7155900765b08cad05023182007ccf50a623082005c00f0aea002a007c00b001e0084019801d0036007c1e483cf009601542128d070ab20a44503851d0b76191c6eb80290bb900ce37a800b077e0084148803301ea03bc506821d04c900ce00786f5079a0f1c00583bf00420a4427284a7095617841228a0c8043003c05486f4801f003c1e986f4801f046c06180210ee639fc00580030c42172c14886f50bd20efc38086b90d4e04a406882910016) (ReplayFast.packedGroup 6 0x339a02cc0950086171c671819f19f9010e25d8015012a010c66c8c490342338c35e8cfb0b5216140d240438976005404a808d0332334c1fb86bd0b52066466984b319b616040d24041802605e449c403f9b4a1af407e403b92fa39fc27484a501f9005604b80a9011e19a433680450c92005401f86470cd6025405880031c360d2408a817110fa09c46b7827310f603b4039815501ba00ec03b8501008205ec0ce8157004e0bd4253803380a60002013c097015200a404a8027008612ec38581bf00660362021c135046a0f5201fc0a101861ab403180a7088e037200ac0a9012e00fc0508015008500fe0228649011e19b40548029012a02c41a4834b1ade21f40e6803f04c60074033403f88b21b3a014c095016202a40478045012e19a43228d230b8200a4049806f000900a60478669156e025405480450c9219b45168097016201641a5887d00be00fc4be8bfd039a00a202fc0950162045201fc095008a19146918097016200fc00a80db0106017a01fc0a9008a1924047866d0cd2191469185c3007e032c069403f81520114324808f0cda01641a5887d0cd22adc04a8a2d0c8a348c04b80b10af600a405e8c5709d100a604786690c56011432285c3012e0004092825d005206640cf80c100fd00a604b81dd00c200fc6a480c11a8e351464385cf005100fe0b7818518f200fa02cc0450c92023c33680a900b2076c43e809c80b3023c33480450c8a170c04b80a90b82348c3368649156e016454d8c1700060d140598015015e05a408087d70ea501be273806f0b0d01e62b381a480db01e444e4007843a01b2002c005000d010e02189a4804b010c01240ad808602b2037c0430e7d00660378018819b033400c40dd8086045a004c009003101f603e80188103010c04040db80860eba06cc0430259029e02180a681a7010c27840d184560062062cf1b0031030e0218228817b010c24040b99bb6006205bc6df003102ce02184d081631d9400c40af808621a2055c761003102a65578018814b2e8c00c40a3900e0062050c0430f79027602187a48137264400c4099808604ea04bcdb3003102566cc8018812314ac00c408f8cce0062045c655003102263298018810f010c4b240618086037202fc04303fd017602182e080b7010c4b440518cc20062022c665003100fe021894a8073010c4b540378a460062011c87313e10076021840c802f01e444f400f866e0062006c0791115001600c85750a460012003c019035e010c00c852b0ffa10e403b8dc90c8a110419a83a5073a032c05c80c90dd605041708d23058e39041ee816a800b01dc2518335017203240a0400180320004295843900ee1ff46e483610cce191c19a8453074a19ac05c80c901fa16940a0800f033630ca000c019000201bc00c80070002195404481531ea1000600c8007149e0224000801d0046054c0ad815f17d62ec462380050b96194c3e180910c5e332c335800d1b4a39443278343008900362f0872f0c35001600c80430112008c0a98beb02be311c0dd8cf7000232b400b801d000e293c294803707ee33ac67084990ba2003401c80048047000400382688003006400380010112148c12e8ae719ee008c0be8cd70b8e0e740188baa803b010c2478cad003a08a4665401d802e001c527829d00be022400e8099012e1a740088beb02a605340a88ae717620364623401d8112071c0de8beb02a2311a00bc08901b6037c0af8c46800b001c527829d0112028404a800505f6028c0a98ae6800f010c000825315ce016c00385cb0496093c65680db19ee008c0be810d19ae33e40328e4f1cba08a467a80b11995001e00c825300de094c0e280228003006404480070f862dbc00b815302b6057c5f58bb1188e06ec07c80010136095c65640018032010c044801702a62fac0ad8bb101f2318401f815f188e06ec0038b6f0f8614a45278201006e33ac00e8ce10736023c0008ccb0073143c0408cf4803b00640218a4f0112005c0a9800719ee2dbc3e185290a6a04c41fb8cf919ea08a42e782fb0051005e0288266800f001c11c8267008600746758c61000e080402f808902a6056c0af8beb1762311c0dd803f01f200e400b8ce10736023c04e800119961b0c28782b10dca33d4181808a802f006402180390112054c5f5815b176203e4630803f02be311c0398075003a33ac003820100be148c02e85cb00fa02443b68ccb19ae39ec1cc8279002d017629a88d30b8e33e42e2806880733294003401d9b4a001c11c801d006f00640448da519c2148c67b80b3014a17440bf815302b6057c0398b61037e335c5f58bb1188e35dc0d1803708b6034a00ec2630bc20acc4e14007803202240018a4f00a2056c0af82571762311c67b80390ca618bc334866d000e02945b0801d182a0a640c88886800f006402180510072194c317866b049201f467b829104ae32b4044815f188e01d4294805d19ae05fc670810d000e01941d383ef087602dc022405d8032010c67586530c5e19ac125807d0112057c62380df02a62fac0dd805d00e6318429181c302c2397c6708ba10932011430b83471996337c64c40458032022429481670a5e003a01cc01900a2095c656808902be311c06f815317d606ec0ad8bb101f2017467b8c6101360c0c3b082470dca19ac36186c50d561b8401c8b61014a))) (q (q (ReplayFast.packedGroup 5 0x40198a4f002a1254008403b8012000c382862b000217f4029401d802e0014014801302be094c12e8037005e002c527801d0002005424a8033002300ec0b986cb17ce0384008809e8077002c014800900060102019c013002e094c00580290012000c0618e430e16010200ac00b002a020467f819f19c9005600280290026005c0af825304ba0024005803300b21c2c02d8043002a0772019c013002e094c52780290012002c667805700850076004897d1cfe3a2c0c5828e802f005c02380290026089c004800b03aa011200bc0290026089c00481c507ee00741344013805200cc2e1864500a219ac2e4807d156e0abc025864b004200bc3158009022a029400580050a2a00dc0ad80751cee2b140758171002612ec4be81d5015a39fc01d824d00f2251c23f882f12a9004e0058005006e00a401080090006000400b801302f2274200bc005005201f40198ab7055e056c2e185c90096002c32280510cd6002401080a5006e39dc56280eb02e21fcc0178003002e048c2998132802f001428a82db00da01c400b4033804200a40058009000617f42708032805f00bc0304045804e1baa017c021005200bc03e80c50cd216cc2e0866b0112002400580030f6a09241298d87000213844be80cf158a1a8c04d803982061ee40b2402f837e00a4004800b000a00e44a889e513e202440148009001600bc05d81790bfa000455b81d5015a093463c403980520024001890f004200e401480090016182c05d8179000207547458a64807300a4004800b13c2253c30580bb06d2334402f8d02805f06942708085000100a600280370e1d009e07a805c804302440024015833e3342005c049000b00840228647011e19ac05480b7000a000400a80b10006002c47980d709fe02d421985a4801700a400188f900420114323808f0cd602a405b8005000200a405880d70a0a13fc48480b5094214ec731800b00f500860548027000a000404a80b100c2025c4be8e7f0042021c01c816f05410086013806102e6025c0028001004e018404a870500420692013c0270142001400080c30145009e0028001012a1c1400a802703ba26d40c182b8804f001400080b1004e025c2704027800a000407a80950e0a02c40318257011e025c051866d063226ec252801d00e6009c23e82870f61009e058808f0cd6025c0028001008a191c01d80a3094a02fc4be8649012a1c140148e89030e051c70d802f02e23424283802680c7001400080150162025c4be85a48087016c06c8179145e0da44ad4005815212ec002804280bf030c721405b80b605e4043405981aa2052021c0950086171c02c81850332) (ReplayFast.packedGroup 4 0x313c1c98b6680030014000803700121c3a000c007000a01240488021002a075427080010bfa09a400880268003002c0028091009200544be81470212000443e80210006004c02a4015801600140488001002a00840234001800e00140248037012200840058031002e178453a85eb028e000401a804c802f002c002814d01120144335887d02a219b40d88007012200c402480370042005c00e8719028e032400f40078016001c15d8098800f001c0448005001605440a68049012221f401080510cd619b40d8801b0e32051c01280c9008e007e6d28e91003e05b200dc00b000e0224028866d0056006c0168a76800f00140058049012200840e28007028e00ac12681d5008d001e0028049006e024401080c712fa09340008007101a0132010c00b02a6001200ecda5005a042c01a8e5b003e058a00bc00b000a0534729802d004900461138010802b0fd41fb802d0192051a009c3570139004603e84428017008400980290012002c0088089018a16cc01886690cd60924129801509c225f40678207158a026c01c8a0e802b00a4005802f0022031433485b30b82005472e866b1b4a022400980051d2202fc1f78a0f1b8a05b403c8a56802b00a400880130062094c02340118052004c01780090016001400b825d04a6057c01d801d03aa)) (q (ReplayFast.packedGroup 3 0x24400c8007000a14bc01b800302b6057c078800c800f001c000808b01720452003c00101160014003800b02a6094c7a8400b80020014004c0910031001e00080050122001c00c80010116001401b800302a6095c18880a511f1001e000808b01720014048800700122bbc65a8d0102a6056c0af8bf31772313c07c80df019a340c335800b1b020fd41d3803f00ca01e4011400b80022fcc680830319d20a3c02780610586279a004c0070002022c05c8068800f000404580b9000a00dc04880ab00320294334866b0cda054c039815b02be170c1878c83163e1ad4075834501c63924704803d031600041818bf31772) (ReplayFast.packedGroup 1 0xf0002034400080050012000c00281530002092c5b9400380020014048800300d60062001c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23019 : (runProg 6 (evenMask 217) (s23019,get4 s23019 0) p23019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h93 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4455 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z5831 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z7275,Z1821,Z1821⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4713 u60 60) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z6735,Z1088,Z1088⟩,⟨Z1966,Z7604,Z1966,Z1966⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u122 122),Z6865,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2185 u122 122),(R Z7767 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3613⟩,⟨⟨(R u93 Z637 93),(R Z5685 u60 60),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1633,Z7027,Z1633,Z1633⟩,Z2459,Z4063⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4535,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5856 u50 50) u127 127),Z899,Z899⟩,⟨Z1837,(R Z7357 u28 28),Z1837,Z1837⟩,Z2878⟩,⟨⟨Z292,(R Z5021 u107 107),Z292,Z292⟩,⟨(R u7 Z1139 7),Z6764,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z7667,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨Z473,(R (R Z5397 u26 26) u50 50),Z473,Z473⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6897,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u76 Z2283 76),(R Z7801 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3675⟩,⟨⟨Z682,(R (R Z5723 u60 60) u107 107),Z682,Z682⟩,⟨(R u65 Z1694 65),Z7100,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2497,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4602 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R u58 Z6057 58),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1870 u116 116),(R Z7434 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z327 71),(R Z5315 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z6808 u28 28),Z1182,Z1182⟩,⟨Z2044,Z7723,Z2044,Z2044⟩,Z3422⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 Z1481 93),Z6940,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2334,(R Z7825 u116 116),Z2334,Z2334⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,Z7148,Z1749,Z1749⟩,(R (R Z2607 u116 116) u122 122),(R Z4288 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R u58 Z6685 58),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,(R Z7526 u28 28),Z1931,Z1931⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z343 7),(R Z5358 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R Z6840 u28 28),Z1232,Z1232⟩,⟨Z2077,(R Z7749 u28 28),Z2077,Z2077⟩,Z3471⟩,⟨⟨(R u76 Z591 76),(R (R Z5615 u42 42) u60 60),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1544 126),(R Z6996 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z7846 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3829⟩,⟨⟨Z754,(R Z5799 u107 107),Z754,Z754⟩,⟨Z1765,(R Z7192 u28 28),Z1765,Z1765⟩,(R Z2662 u116 116),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4467 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z5837 u60 60) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z7297 u28 28),Z1825,Z1825⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4935 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z6742,Z1108,Z1108⟩,⟨Z1974,Z7615,Z1974,Z1974⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5384 u26 26) u50 50) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z6869,Z1384,Z1384⟩,⟨Z2194,Z7777,Z2194,Z2194⟩,Z3635⟩,⟨⟨Z652,(R Z5695 u50 50),Z652,Z652⟩,⟨Z1646,Z7046,Z1646,Z1646⟩,(R (R Z2475 u46 46) u64 64),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4554 u42 42) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z5861 u50 50) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,Z7370,Z1848,Z1848⟩,Z2897⟩,⟨⟨Z296,(R Z5034 u60 60),Z296,Z296⟩,⟨(R u7 Z1148 7),Z6772,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z7690 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372⟩,⟨⟨(R u76 Z480 76),(R (R Z5401 u26 26) u60 60),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1432 76),Z6910,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2287 76),(R Z7806 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3718⟩,⟨⟨Z687,(R Z5750 u60 60),Z687,Z687⟩,⟨(R u65 Z1701 65),Z7121,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2502,(R Z4266 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4618 u107 107) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R u58 Z6097 58),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,(R Z7449 u28 28),Z1898,Z1898⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5323 u26 26) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z6818,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2057,(R Z7734 u28 28),Z2057,Z2057⟩,Z3428⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5417 u26 26) u60 60) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6949 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2344 u125 125),Z7829,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3787⟩,⟨⟨(R u7 Z723 7),(R (R Z5783 u42 42) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,Z7154,Z1753,Z1753⟩,(R (R Z2612 u116 116) u122 122),(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4675 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6715,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7550 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5363 u26 26) u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R Z6844 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,(R Z7753 u28 28),Z2081,Z2081⟩,Z3498⟩,⟨⟨(R u76 Z595 76),Z5644,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1560,Z7002,Z1560,Z1560⟩,⟨Z2404,(R Z7852 u116 116),Z2404,Z2404⟩,Z3866⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5805 u50 50) u60 60) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R Z7251 u28 28),Z1787,Z1787⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4490 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5846 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z7304,Z1829,Z1829⟩,Z2850⟩,⟨⟨Z269,(R (R Z4950 u26 26) u60 60),Z269,Z269⟩,⟨Z1119,(R Z6746 u116 116),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z7631,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨Z436,(R (R (R Z5388 u26 26) u60 60) u107 107),Z436,Z436⟩,⟨Z1391,Z6875,Z1391,Z1391⟩,⟨(R (R Z2210 u41 41) u59 59),Z7781,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3645⟩,⟨⟨Z663,(R Z5701 u127 127),Z663,Z663⟩,⟨Z1655,Z7063,Z1655,Z1655⟩,Z2484,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4571 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R Z5868 u60 60) u127 127),Z908,Z908⟩,⟨Z1855,Z7377,Z1855,Z1855⟩,Z2913⟩,⟨⟨(R u71 Z318 71),(R Z5197 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z6783 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z7694 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380⟩,⟨⟨Z484,(R (R Z5405 u26 26) u50 50),Z484,Z484⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6924,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2310,Z7812,Z2310,Z2310⟩,Z3735⟩,⟨⟨Z701,(R (R (R Z5759 u42 42) u60 60) u107 107),Z701,Z701⟩,⟨Z1712,(R Z7132 u28 28),Z1712,Z1712⟩,Z2506,(R (R Z4274 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4626 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R u58 Z6521 58),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1919,Z7470,Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z335 7),(R (R Z5346 u26 26) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R Z6827 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2067,(R (R Z7739 u28 28) u116 116),Z2067,Z2067⟩,Z3446⟩,⟨⟨(R u76 Z579 76),(R (R Z5480 u107 107) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6976,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2377 126),Z7834,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3805⟩,⟨⟨(R u71 Z739 71),(R (R Z5787 u42 42) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z7161 u116 116),Z1757,Z1757⟩,Z2623,(R (R Z4306 u26 26) u60 60)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4691 u50 50) u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1051 93),Z6720,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1954,(R Z7588 u28 28),Z1954,Z1954⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5371 u26 26) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6849,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2119 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3517⟩,⟨⟨Z599,(R (R Z5666 u42 42) u50 50),Z599,Z599⟩,⟨(R u93 Z1590 93),Z7017,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2431,Z3881⟩,⟨⟨(R u76 Z795 76),(R (R Z5815 u107 107) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1813 u107 107),(R (R Z7255 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2743 u54 54) u61 61),(R Z4431 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4510 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R (R Z5852 u60 60) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z7337,Z1833,Z1833⟩,(R Z2874 u117 117)⟩,⟨⟨Z288,(R Z5010 u60 60),Z288,Z288⟩,⟨Z1128,Z6757,Z1128,Z1128⟩,⟨(R u7 Z1990 7),(R Z7647 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u76 Z467 76),(R Z5392 u26 26),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1423 76),Z6880,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2279,Z7797,Z2279,Z2279⟩,Z3663⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5705 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z7075,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2489,Z4111⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4587 u42 42) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R u58 Z6001 58),Z917,Z917⟩,⟨Z1866,Z7388,Z1866,Z1866⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z322 71),(R (R Z5206 u26 26) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z6794,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,Z7705,Z2024,Z2024⟩,Z3388⟩,⟨⟨(R Z514 u12 12),(R Z5409 u26 26),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1475 93),Z6928,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z7819,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3741⟩,⟨⟨(R u7 Z707 7),(R (R Z5768 u42 42) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R Z7136 u28 28),Z1741,Z1741⟩,(R u121 Z2547 121),(R Z4282 u26 26)⟩⟩,⟨⟨⟨Z88,Z4639,Z88,Z88⟩,⟨(R u84 Z1004 84),(R (R u58 (R Z6561 u28 28) 58) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),(R Z7484 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5353 u26 26) u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z6833,Z1224,Z1224⟩,⟨Z2072,(R Z7744 u28 28),Z2072,Z2072⟩,Z3455⟩,⟨⟨(R u76 Z585 76),(R Z5496 u50 50),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6988,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2386 126),Z7841,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3823⟩,⟨⟨(R u71 Z746 71),(R Z5793 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z7170 u116 116),Z1761,Z1761⟩,Z2658,(R (R Z4311 u26 26) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4703 u60 60),Z194,Z194⟩,⟨Z1076,(R Z6729 u116 116),Z1076,Z1076⟩,⟨Z1961,(R (R Z7595 u28 28) u116 116),Z1961,Z1961⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u122 122),Z6859,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2173,(R Z7762 u28 28),Z2173,Z2173⟩,Z3534⟩,⟨⟨Z629,(R Z5673 u107 107),Z629,Z629⟩,⟨Z1614,Z7022,Z1614,Z1614⟩,(R Z2451 u127 127),Z3886⟩,⟨⟨(R u76 Z801 76),Z5820,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1817 u107 107),Z7262,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2812 126),Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5833 u60 60) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z7276 u116 116),Z1822,Z1822⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4715 u60 60) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6738 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1971,Z7605,Z1971,Z1971⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5381 u26 26) u42 42) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6866,Z1341,Z1341⟩,⟨(R Z2186 u122 122),(R (R Z7768 u28 28) u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3618⟩,⟨⟨(R u93 Z641 93),(R Z5686 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1638,Z7031,Z1638,Z1638⟩,Z2461,Z4079⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4539 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R Z5857 u50 50) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,(R Z7359 u28 28),Z1838,Z1838⟩,Z2884⟩,⟨⟨Z293,(R Z5022 u107 107),Z293,Z293⟩,⟨(R u7 Z1141 7),Z6768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z7668,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u76 Z477 76),(R Z5398 u26 26),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1429 84),(R Z6899 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u76 Z2284 76),Z7802,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3677⟩,⟨⟨Z683,(R Z5730 u60 60),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z7105 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2498,Z4234⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4603 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R u58 Z6073 58),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z7437,Z1871,Z1871⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z5317 u26 26) u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,Z6811,Z1191,Z1191⟩,⟨Z2047,Z7727,Z2047,Z2047⟩,Z3424⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5414 u26 26) u117 117) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1485 93),Z6941,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2336,Z7826,Z2336,Z2336⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R (R Z5779 u42 42) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R Z7150 u116 116),Z1750,Z1750⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4290 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4666 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R u58 Z6705 58),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,(R (R Z7529 u28 28) u116 116),Z1937,Z1937⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z344 7),(R (R Z5359 u26 26) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R Z6841 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2078,(R Z7750 u28 28),Z2078,Z2078⟩,Z3472⟩,⟨⟨(R u76 Z592 76),(R Z5630 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1545 126),(R Z6998 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z7847,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3830⟩,⟨⟨Z758,(R (R Z5800 u60 60) u107 107),Z758,Z758⟩,⟨Z1767,Z7199,Z1767,Z1767⟩,(R Z2663 u116 116),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4474 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5840 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z7300,Z1826,Z1826⟩,Z2830⟩,⟨⟨Z247,(R (R Z4942 u26 26) u42 42),Z247,Z247⟩,⟨Z1110,Z6743,Z1110,Z1110⟩,⟨Z1975,(R Z7616 u116 116),Z1975,Z1975⟩,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z5385 u26 26) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z6870,Z1388,Z1388⟩,⟨Z2196,Z7778,Z2196,Z2196⟩,Z3641⟩,⟨⟨Z653,(R (R Z5696 u50 50) u60 60),Z653,Z653⟩,⟨Z1649,(R Z7051 u116 116),Z1649,Z1649⟩,(R (R Z2477 u46 46) u64 64),Z4091⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4558 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R Z5864 u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1849,Z7372,Z1849,Z1849⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z297,(R Z5041 u127 127),Z297,Z297⟩,⟨(R u7 Z1149 7),Z6774,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z7691 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373⟩,⟨⟨(R u76 Z481 76),(R (R Z5402 u26 26) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6913,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u76 Z2288 76),Z7808,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3719⟩,⟨⟨Z689,(R Z5751 u127 127),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z7126 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2503,(R Z4267 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4619 u107 107) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R u58 Z6269 58),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z7450 u28 28),Z1899,Z1899⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5342 u26 26) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R Z6819 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2059,(R Z7736 u28 28),Z2059,Z2059⟩,Z3430⟩,⟨⟨(R u76 Z574 76),Z5436,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6964,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z7830 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3800⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z7155,Z1754,Z1754⟩,Z2613,(R (R Z4298 u26 26) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z4679 u50 50) u117 117),Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),Z6716,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,Z7557,Z1951,Z1951⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z364 71),(R Z5366 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6845 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2082,(R Z7754 u28 28),Z2082,Z2082⟩,Z3501⟩,⟨⟨(R u76 Z596 76),(R Z5646 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1574 u29 29),Z7003,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2407,Z3868⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5806 u50 50) u107 107) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1791,(R Z7252 u28 28),Z1791,Z1791⟩,Z2735,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4494,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5848 u60 60) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,Z7313,Z1830,Z1830⟩,Z2858⟩,⟨⟨Z270,(R Z4992 u42 42),Z270,Z270⟩,⟨Z1124,Z6747,Z1124,Z1124⟩,⟨(R u7 Z1984 7),(R Z7633 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3323⟩,⟨⟨Z440,(R (R (R Z5389 u26 26) u107 107) u127 127),Z440,Z440⟩,⟨Z1392,(R Z6876 u116 116),Z1392,Z1392⟩,⟨(R (R Z2212 u41 41) u59 59),Z7791,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3647⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5702 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1657,Z7064,Z1657,Z1657⟩,Z2485,Z4102⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4575 u42 42) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R (R Z5869 u60 60) u117 117),Z909,Z909⟩,⟨Z1857,Z7378,Z1857,Z1857⟩,Z2914⟩,⟨⟨(R u71 Z319 71),(R (R Z5198 u26 26) u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z6786,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R (R Z7695 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨Z485,(R (R (R Z5406 u26 26) u50 50) u60 60),Z485,Z485⟩,⟨(R u84 Z1438 84),Z6925,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7813 u116 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3737⟩,⟨⟨Z702,(R (R (R Z5760 u42 42) u107 107) u127 127),Z702,Z702⟩,⟨(R Z1735 u50 50),(R Z7133 u28 28),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u121 Z2535 121),(R (R Z4275 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4627 u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R u58 (R Z6541 u28 28) 58),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),(R Z7472 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5348 u26 26) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R Z6829 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2068,(R Z7741 u28 28),Z2068,Z2068⟩,Z3449⟩,⟨⟨(R u76 Z581 76),(R Z5486 u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6982 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2380 126),(R Z7835 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3806⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5788 u42 42) u60 60) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,Z7163,Z1758,Z1758⟩,Z2632,(R (R Z4307 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4695 u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1054 93),(R Z6721 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1955,(R Z7592 u28 28),Z1955,Z1955⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5373 u26 26) u42 42) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6856,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2126 121),(R Z7759 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3521⟩,⟨⟨(R Z620 u29 29),(R Z5669 u42 42),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),Z7018,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2448 u107 107) u127 127),Z3882⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5816 u60 60) u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1814,(R Z7256 u28 28),Z1814,Z1814⟩,(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4523,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z5853 u50 50) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z7338,Z1834,Z1834⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z289,(R (R Z5012 u42 42) u107 107),Z289,Z289⟩,⟨(R u7 Z1132 7),Z6760,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z7649 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335⟩,⟨⟨(R u76 Z469 76),(R Z5394 u26 26),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1424,(R Z6881 u116 116),Z1424,Z1424⟩,⟨Z2280,Z7798,Z2280,Z2280⟩,Z3666⟩,⟨⟨Z679,(R Z5706 u127 127),Z679,Z679⟩,⟨(R u1 Z1672 1),Z7077,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2491,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4590 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,(R u58 Z6017 58),Z928,Z928⟩,⟨(R Z1867 u116 116),(R Z7390 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z324 71),(R Z5262 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z6795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z7713,Z2030,Z2030⟩,Z3413⟩,⟨⟨(R Z515 u12 12),(R (R Z5410 u26 26) u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1476 93),Z6929,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7821 u116 116),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3756⟩,⟨⟨(R u7 Z710 7),(R (R Z5772 u42 42) u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z7138,Z1743,Z1743⟩,(R u121 Z2548 121),(R Z4283 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R u58 (R Z6565 u28 28) 58),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,(R Z7486 u116 116),Z1924,Z1924⟩,Z3104⟩,⟨⟨(R u7 Z340 7),(R (R Z5354 u26 26) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z6835,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2073,(R Z7745 u28 28),Z2073,Z2073⟩,Z3456⟩,⟨⟨(R u76 Z587 76),Z5500,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1539 126),(R Z6993 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),Z7843,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3824⟩,⟨⟨(R u71 Z748 71),(R (R Z5794 u60 60) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z7172 u116 116),Z1762,Z1762⟩,Z2659,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z6731,Z1077,Z1077⟩,⟨Z1962,(R Z7596 u28 28),Z1962,Z1962⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5377 u26 26) u42 42),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u122 122),Z6860,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2177,(R Z7763 u28 28),Z2177,Z2177⟩,Z3545⟩,⟨⟨(R u93 Z631 93),(R (R Z5678 u60 60) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7023,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2452 u107 107) u127 127),(R Z3939 u107 107)⟩,⟨⟨(R u76 Z802 76),(R Z5821 u60 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1818,Z7265,Z1818,Z1818⟩,(R u126 Z2813 126),(R Z4447 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4462 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5835 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z7283,Z1823,Z1823⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4727 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z6740,Z1103,Z1103⟩,⟨Z1972,Z7613,Z1972,Z1972⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5382 u26 26) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z6867 u116 116),Z1358,Z1358⟩,⟨(R Z2187 u122 122),Z7769,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3619⟩,⟨⟨(R u93 Z644 93),(R Z5691 u60 60),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1640,(R Z7032 u116 116),Z1640,Z1640⟩,Z2463,(R Z4082 u42 42)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5859 u50 50) u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1845,(R (R Z7360 u28 28) u116 116),Z1845,Z1845⟩,Z2885⟩,⟨⟨Z294,(R (R Z5028 u107 107) u127 127),Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z6769 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z7671 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357⟩,⟨⟨(R u76 Z478 76),(R (R Z5399 u26 26) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1430 76),Z6901,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2285,Z7803,Z2285,Z2285⟩,Z3679⟩,⟨⟨Z684,(R Z5736 u60 60),Z684,Z684⟩,⟨(R u65 Z1698 65),(R Z7108 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2500,Z4235⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4607 u107 107) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R u58 Z6081 58),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,(R Z7446 u28 28),Z1879,Z1879⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z329 71),(R Z5320 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z6814,Z1197,Z1197⟩,⟨Z2053,(R Z7728 u116 116),Z2053,Z2053⟩,Z3425⟩,⟨⟨Z531,(R (R Z5415 u26 26) u60 60),Z531,Z531⟩,⟨(R u93 Z1487 93),Z6942,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2339,Z7827,Z2339,Z2339⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R Z5780 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,Z7152,Z1751,Z1751⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4291 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R u58 Z6709 58) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1946 u46 46),Z7547,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z361 71),(R Z5360 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6842 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2079,(R Z7751 u28 28),Z2079,Z2079⟩,Z3489⟩,⟨⟨(R u76 Z593 76),Z5633,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),(R (R Z6999 u28 28) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z7849 u116 116),Z2401,Z2401⟩,Z3854⟩,⟨⟨Z774,(R (R Z5801 u107 107) u127 127),Z774,Z774⟩,⟨Z1770,Z7220,Z1770,Z1770⟩,(R Z2664 u116 116),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4478 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5841 u50 50) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z7302,Z1827,Z1827⟩,Z2836⟩,⟨⟨Z267,(R Z4945 u26 26),Z267,Z267⟩,⟨Z1114,Z6744,Z1114,Z1114⟩,⟨Z1976,(R Z7628 u116 116),Z1976,Z1976⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5386 u26 26) u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z6872 u116 116),Z1389,Z1389⟩,⟨Z2198,Z7779,Z2198,Z2198⟩,Z3642⟩,⟨⟨Z654,(R Z5698 u117 117),Z654,Z654⟩,⟨Z1650,(R Z7058 u28 28),Z1650,Z1650⟩,(R (R Z2478 u46 46) u64 64),Z4094⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4567 u42 42) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z5866 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1851,Z7373,Z1851,Z1851⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z298,(R Z5044 u50 50),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z6777 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z7692 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨(R u76 Z482 76),(R (R Z5403 u26 26) u50 50),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1435 84),Z6920,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2289 u107 107),Z7809,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3722⟩,⟨⟨Z699,(R (R Z5753 u42 42) u107 107),Z699,Z699⟩,⟨(R u65 Z1704 65),(R Z7130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2504,(R Z4270 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4622,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R u58 Z6321 58),Z969,Z969⟩,⟨Z1902,(R (R Z7451 u28 28) u116 116),Z1902,Z1902⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z5343 u26 26) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z6822,Z1212,Z1212⟩,⟨Z2062,(R Z7737 u28 28),Z2062,Z2062⟩,Z3441⟩,⟨⟨(R u76 Z576 76),Z5447,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6972 u28 28),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2346 u125 125),Z7831,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3801⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5785 u42 42) u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z7156 u116 116),Z1755,Z1755⟩,Z2619,(R (R Z4299 u26 26) u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4683 u50 50),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1023,Z6717,Z1023,Z1023⟩,⟨Z1952,Z7561,Z1952,Z1952⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5367 u26 26) u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z6846 u28 28) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z7755 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503⟩,⟨⟨(R u76 Z597 76),(R Z5657 u50 50),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1580 93),Z7009,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2413,Z3875⟩,⟨⟨(R u76 Z790 76),(R (R Z5810 u107 107) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1794,(R Z7253 u28 28),Z1794,Z1794⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4495,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5850 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z7325,Z1831,Z1831⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z286,(R Z5000 u60 60),Z286,Z286⟩,⟨Z1126,Z6753,Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z7636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3324⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5390 u26 26),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1421,Z6878,Z1421,Z1421⟩,⟨Z2242,(R Z7792 u116 116),Z2242,Z2242⟩,Z3649⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5703 u60 60) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1658,(R Z7066 u116 116),Z1658,Z1658⟩,Z2487,Z4103⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4582 u42 42) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R (R (R Z5871 u60 60) u117 117) u127 127),Z910,Z910⟩,⟨Z1862,(R Z7381 u116 116),Z1862,Z1862⟩,Z2920⟩,⟨⟨(R u71 Z320 71),(R Z5201 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z6789,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z7696 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨Z491,(R (R (R Z5407 u26 26) u50 50) u127 127),Z491,Z491⟩,⟨(R u76 Z1439 76),Z6926,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7815 u116 116),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3738⟩,⟨⟨Z703,(R Z5761 u42 42),Z703,Z703⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7134 u28 28),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u121 Z2541 121),(R (R Z4278 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4631,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R u58 (R Z6553 u28 28) 58),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),(R Z7481 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5350 u26 26) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z6830,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2069,(R Z7742 u28 28),Z2069,Z2069⟩,Z3451⟩,⟨⟨(R u76 Z583 76),Z5489,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6985,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2382 126),Z7837,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3808⟩,⟨⟨(R u71 Z742 71),(R (R Z5790 u50 50) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R Z7165 u116 116),Z1759,Z1759⟩,(R (R Z2634 u49 49) u59 59),(R (R Z4308 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4698,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1060 93),Z6724,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1957,(R Z7593 u28 28),Z1957,Z1957⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5374 u26 26) u42 42),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z6857,Z1322,Z1322⟩,⟨(R u121 Z2128 121),(R Z7760 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3527⟩,⟨⟨Z621,(R (R Z5670 u42 42) u60 60),Z621,Z621⟩,⟨(R Z1604 u127 127),(R Z7020 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2449 u107 107),Z3884⟩,⟨⟨(R u76 Z797 76),(R Z5817 u50 50),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1815 u107 107),Z7258,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z2745 u49 49) u61 61),Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4527,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z5854 u50 50),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1835,(R Z7354 u28 28),Z1835,Z1835⟩,(R Z2876 u127 127)⟩,⟨⟨Z290,(R Z5016 u42 42),Z290,Z290⟩,⟨(R u7 Z1135 7),Z6761,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R Z7650 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨(R u76 Z470 76),(R (R Z5395 u26 26) u60 60),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1425 84),(R Z6883 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2281 76),Z7799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3670⟩,⟨⟨Z680,(R (R Z5707 u60 60) u127 127),Z680,Z680⟩,⟨(R u65 Z1689 65),Z7078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2493,(R Z4191 u26 26)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R u58 Z6029 58),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),(R Z7393 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z325 71),(R Z5266 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z6796 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z7714,Z2041,Z2041⟩,Z3415⟩,⟨⟨(R Z518 u12 12),(R (R Z5411 u26 26) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1478 93),(R Z6936 u28 28),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2330,Z7823,Z2330,Z2330⟩,Z3758⟩,⟨⟨(R u7 Z713 7),(R (R Z5774 u42 42) u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z7143 u116 116),Z1744,Z1744⟩,Z2596,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4655,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R u58 Z6661 58),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,(R Z7502 u28 28),Z1925,Z1925⟩,Z3107⟩,⟨⟨(R u7 Z341 7),(R Z5356 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z6837 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2075,(R (R Z7746 u28 28) u116 116),Z2075,Z2075⟩,Z3458⟩,⟨⟨(R u76 Z588 76),(R Z5502 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R Z6994 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z7844 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3826⟩,⟨⟨(R u71 Z749 71),(R (R Z5796 u50 50) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z7178 u28 28),Z1763,Z1763⟩,(R Z2660 u116 116),Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z6732,Z1079,Z1079⟩,⟨Z1963,Z7598,Z1963,Z1963⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5378 u26 26) u42 42) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u122 122),(R Z6861 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2180,(R (R Z7764 u28 28) u116 116),Z2180,Z2180⟩,Z3546⟩,⟨⟨Z632,(R (R Z5679 u107 107) u127 127),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7024,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2453 u107 107) u127 127),Z3947⟩,⟨⟨(R u76 Z803 76),(R Z5825 u50 50),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1819,Z7273,Z1819,Z1819⟩,(R u126 Z2815 126),Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4466 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5836 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,(R Z7288 u116 116),Z1824,Z1824⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4921 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z6741,Z1105,Z1105⟩,⟨Z1973,Z7614,Z1973,Z1973⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5383 u26 26) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z6868,Z1379,Z1379⟩,⟨(R Z2188 u122 122),Z7776,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3620⟩,⟨⟨Z647,(R Z5692 u127 127),Z647,Z647⟩,⟨Z1643,Z7033,Z1643,Z1643⟩,Z2472,(R Z4083 u42 42)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4551 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z5860 u50 50) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1846,Z7365,Z1846,Z1846⟩,Z2888⟩,⟨⟨Z295,Z5029,Z295,Z295⟩,⟨(R u7 Z1146 7),Z6771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),Z7679,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3359⟩,⟨⟨(R u76 Z479 76),(R Z5400 u26 26),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1431 84),(R Z6907 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u76 Z2286 76),Z7804,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3689⟩,⟨⟨Z686,(R (R Z5741 u50 50) u60 60),Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z7116 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2501,(R Z4263 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4614 u60 60) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R u58 Z6089 58),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R Z7448 u28 28),Z1893,Z1893⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5321 u26 26) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R Z6816 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2055,Z7729,Z2055,Z2055⟩,Z3427⟩,⟨⟨(R Z545 u107 107),(R (R Z5416 u26 26) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1490 93),Z6945,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2342 u125 125),(R Z7828 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3764⟩,⟨⟨(R u7 Z722 7),(R (R Z5782 u42 42) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,Z7153,Z1752,Z1752⟩,(R Z2611 u122 122),(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6713,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7548,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z362 71),(R (R Z5361 u26 26) u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z6843 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,(R (R Z7752 u28 28) u116 116),Z2080,Z2080⟩,Z3495⟩,⟨⟨(R u76 Z594 76),(R Z5640 u50 50),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R Z7000 u28 28),Z1553,Z1553⟩,⟨Z2402,(R Z7851 u116 116),Z2402,Z2402⟩,Z3861⟩,⟨⟨(R Z779 u12 12),(R (R Z5804 u50 50) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,(R Z7250 u28 28),Z1773,Z1773⟩,Z2672,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4486,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5842 u50 50) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z7303,Z1828,Z1828⟩,Z2848⟩,⟨⟨Z268,(R (R Z4948 u26 26) u117 117),Z268,Z268⟩,⟨Z1115,Z6745,Z1115,Z1115⟩,⟨Z1977,(R Z7630 u116 116),Z1977,Z1977⟩,Z3320⟩,⟨⟨(R u65 Z431 65),(R (R Z5387 u26 26) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z6874,Z1390,Z1390⟩,⟨Z2207,(R Z7780 u116 116),Z2207,Z2207⟩,Z3644⟩,⟨⟨Z657,Z5699,Z657,Z657⟩,⟨Z1653,Z7061,Z1653,Z1653⟩,Z2482,Z4095⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4570 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R Z5867 u127 127),Z907,Z907⟩,⟨Z1853,(R Z7375 u116 116),Z1853,Z1853⟩,Z2912⟩,⟨⟨(R u7 Z317 7),(R (R Z5052 u60 60) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z6782,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z7693 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376⟩,⟨⟨Z483,(R (R (R Z5404 u26 26) u50 50) u117 117),Z483,Z483⟩,⟨(R u76 Z1436 76),(R Z6922 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2295,(R Z7810 u116 116),Z2295,Z2295⟩,Z3733⟩,⟨⟨Z700,(R (R Z5754 u42 42) u107 107),Z700,Z700⟩,⟨Z1706,(R Z7131 u28 28),Z1706,Z1706⟩,Z2505,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R u58 (R Z6409 u28 28) 58),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1908,(R Z7452 u28 28),Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,(R Z5345 u26 26),Z334,Z334⟩,⟨(R u84 Z1215 84),Z6825,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2064,(R Z7738 u28 28),Z2064,Z2064⟩,Z3443⟩,⟨⟨(R u76 Z577 76),(R Z5474 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6975,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2347 u125 125),(R Z7832 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3803⟩,⟨⟨(R u71 Z736 71),(R (R Z5786 u42 42) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z7157,Z1756,Z1756⟩,Z2620,(R Z4303 u26 26)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4686 u50 50) u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1044 u29 29),Z6719,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1953,(R Z7562 u116 116),Z1953,Z1953⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z367 71),(R Z5370 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z6847 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z7756 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505⟩,⟨⟨(R u76 Z598 76),(R Z5661 u60 60),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1582 93),Z7016,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2429,Z3880⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5812 u60 60) u107 107) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1803,(R Z7254 u28 28),Z1803,Z1803⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5851 u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1832,Z7336,Z1832,Z1832⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨Z287,(R Z5008 u117 117),Z287,Z287⟩,⟨Z1127,(R Z6754 u28 28),Z1127,Z1127⟩,⟨(R u7 Z1987 7),(R Z7646 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R (R Z5391 u26 26) u50 50),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R u84 Z1422 84),(R Z6879 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,(R Z7796 u116 116),Z2247,Z2247⟩,Z3651⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5704 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z7072 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2488,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4583 u42 42) u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R (R Z5872 u60 60) u127 127),Z915,Z915⟩,⟨(R Z1865 u116 116),Z7383,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2924⟩,⟨⟨(R u71 Z321 71),(R (R Z5202 u26 26) u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z6791 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z7698,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨Z493,(R (R Z5408 u26 26) u117 117),Z493,Z493⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6927,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7817 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z704,(R (R Z5766 u42 42) u60 60),Z704,Z704⟩,⟨Z1739,(R (R Z7135 u28 28) u116 116),Z1739,Z1739⟩,(R u121 Z2542 121),(R (R Z4279 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4635 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R u58 (R Z6557 u28 28) 58),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u117 117),Z7483,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z338 7),(R Z5352 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z6832,Z1223,Z1223⟩,⟨Z2070,(R Z7743 u28 28),Z2070,Z2070⟩,Z3452⟩,⟨⟨(R u76 Z584 76),(R Z5494 u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6986,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2384 126),(R Z7838 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3809⟩,⟨⟨(R u71 Z745 71),(R Z5791 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z7168 u116 116),Z1760,Z1760⟩,Z2655,(R (R Z4310 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4699,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1072 u117 117),Z6727,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,(R Z7594 u28 28),Z1960,Z1960⟩,Z3231⟩,⟨⟨Z387,(R (R Z5375 u26 26) u42 42),Z387,Z387⟩,⟨Z1326,Z6858,Z1326,Z1326⟩,⟨Z2164,(R (R Z7761 u28 28) u116 116),Z2164,Z2164⟩,Z3533⟩,⟨⟨(R u93 Z628 93),(R Z5672 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1606,Z7021,Z1606,Z1606⟩,(R (R Z2450 u107 107) u127 127),Z3885⟩,⟨⟨Z800,Z5818,Z800,Z800⟩,⟨(R Z1816 u107 107),Z7261,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z2809 126),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5855 u50 50) u60 60),Z897,Z897⟩,⟨Z1836,(R Z7355 u28 28),Z1836,Z1836⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z291,(R Z5018 u42 42),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z6762 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z7651 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨Z472,(R (R Z5396 u26 26) u127 127),Z472,Z472⟩,⟨Z1427,Z6894,Z1427,Z1427⟩,⟨Z2282,Z7800,Z2282,Z2282⟩,Z3671⟩,⟨⟨Z681,(R (R Z5715 u42 42) u60 60),Z681,Z681⟩,⟨(R u65 Z1692 65),(R Z7080 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2495,Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4595 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R u58 Z6041 58),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1869 u116 116),(R Z7424 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2928⟩,⟨⟨(R u71 Z326 71),(R (R Z5275 u42 42) u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z6807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,(R Z7716 u116 116),Z2042,Z2042⟩,Z3420⟩,⟨⟨Z519,(R (R Z5412 u26 26) u117 117),Z519,Z519⟩,⟨(R u93 Z1479 93),Z6939,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2332,Z7824,Z2332,Z2332⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z7145,Z1746,Z1746⟩,Z2605,(R Z4287 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R u58 Z6677 58),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R Z7512 u28 28),Z1928,Z1928⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u7 Z342 7),(R (R Z5357 u26 26) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z6839 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2076,(R Z7748 u28 28),Z2076,Z2076⟩,Z3470⟩,⟨⟨(R u76 Z590 76),(R Z5596 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1542 126),(R Z6995 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z7845,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3827⟩,⟨⟨(R u71 Z751 71),(R Z5797 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,Z7181,Z1764,Z1764⟩,(R Z2661 u116 116),(R Z4330 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z6733,Z1082,Z1082⟩,⟨Z1965,(R Z7603 u116 116),Z1965,Z1965⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5379 u26 26) u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u122 122),Z6864,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2183 u122 122),(R (R Z7766 u28 28) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3611⟩,⟨⟨(R u93 Z635 93),Z5680,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7026,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2454,(R Z4059 u26 26)⟩,⟨⟨Z808,(R (R Z5827 u50 50) u127 127),Z808,Z808⟩,⟨Z1820,Z7274,Z1820,Z1820⟩,(R u126 Z2816 126),Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23019 ok23019)
