import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s25796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618807350) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 810742498443296812) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 17181868268) (lf 8191075027137100775446) (lf 17181868268) (lf 17181868268))) (node (node (lf 614411) (lf 14630551559) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 864790091213045812) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082829) (lf 1103472078994309146) (lf 114912724082829) (lf 114912724082829)) (node (lf 3244331) (lf 909834889216999492) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 810731503863889944) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 112162669101132) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109332) (lf 1103490772168654896) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3539301)) (node (node (lf 48930482233365) (lf 7822230220953321111580) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719541) (lf 128656551477324) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025179297) (lf 972878683709308936) (lf 123710025179297) (lf 123710025179297)) (lf 128653329661963))) (node (node (node (lf 1597575) (lf 12483354726) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 864785693166534700) (lf 53328528777241) (lf 53328528777241)) (node (lf 954875284410613892) (lf 1103512759717183496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 112710479093893) (lf 9060532324) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589991) (lf 954862084565925940) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 91270202834976) (lf 6375989323) (lf 6375989323)) (lf 3506485)) (node (node (lf 29139004465157) (lf 8265006119719660945432) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446957) (lf 128657894359136) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 1103490773108179006) (lf 66526963769369) (lf 66526963769369)) (lf 3506553)) (node (node (lf 101715631349897) (lf 954865386053599260) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 116556286427220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195719848296484) (lf 6272586616372495335436) (lf 195719848296484) (lf 195719848296484)) (lf 954857684640038923))) (node (node (node (lf 4630683653) (lf 128655746490432) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893777) (lf 954857687056285740) (lf 106113677893777) (lf 106113677893777)) (node (lf 1777873) (lf 1103489670241091596) (lf 1777873) (lf 1777873)) (node (lf 3244301) (lf 7231871362397781671968) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 6641530511643681980440) (lf 1302667) (lf 1302667)) (node (lf 102816082665643) (lf 128654941028404) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843418129) (lf 1103473179177041956) (lf 62127843418129) (lf 62127843418129)) (lf 3227975)) (node (node (lf 117108257235077) (lf 954846691403137048) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170915) (lf 981901279884902464) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 1103503968992739416) (lf 120410684874907) (lf 120410684874907)) (lf 102264783069208)) (node (node (lf 120407194820755) (lf 8265060165114212745244) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292319) (lf 123153356193888) (lf 12819292319) (lf 12819292319)) (node (lf 1071985919098699946) (lf 7305604288900155785236) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 864790088797028363))) (node (node (node (lf 1122439) (lf 119860995612756) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 981884786404933684) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 1103486372243030036) (lf 129207314768067) (lf 129207314768067)) (node (lf 3391773) (lf 855785095276511268) (lf 3391773) (lf 3391773))) (node (node (lf 5435957257) (lf 981879286967664664) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 1053965470321606710) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 12349390886) (lf 14295916691) (lf 14295916691)) (lf 3539285)) (node (node (lf 10256524826167014998022) (lf 128653061980184) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 105561170149440) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827035) (lf 6125039683181291503624) (lf 1827035) (lf 1827035)) (lf 774704900767711243)) (node (node (lf 1279039888305586188) (lf 1008892085954936860) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620231119024) (lf 16443113520) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007267) (lf 891813891221798932) (lf 2007267) (lf 2007267)) (lf 98962757812235)))) (node (node (node (node (lf 548869) (lf 112162669387852) (lf 548869) (lf 548869)) (node (lf 10805829783) (lf 1053942379905990700) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 1103478674856214536) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040845503) (lf 8781415873493153955862) (lf 16040845503) (lf 16040845503))) (node (node (lf 1663115) (lf 15705260167) (lf 1663115) (lf 1663115)) (node (lf 11611185285) (lf 7822338320538517733428) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 134702523695130) (lf 130305886822541) (lf 130305886822541)) (node (lf 3457325) (lf 1071975470918910040) (lf 3457325) (lf 3457325))) (node (node (lf 10403111059) (lf 864793393237590040) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 119860996030548) (lf 7449600047) (lf 7449600047)) (node (lf 14564352151) (lf 134703329247300) (lf 14564352151) (lf 14564352151)) (lf 3408241)) (node (node (lf 10330573015638421454856) (lf 810733701679185948) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12416639129) (lf 1008926177526284372) (lf 12416639129) (lf 12416639129)) (node (lf 141302345441441) (lf 6124985642184786214924) (lf 141302345441441) (lf 141302345441441)) (lf 85769960259595))) (node (node (node (lf 1335443) (lf 12483354736) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 7822338316140471222316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106338197510) (lf 84671790792716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3326211) (lf 7674566195271317061658) (lf 3326211) (lf 3326211))) (node (node (lf 7526974222789667537028) (lf 7517011979) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 128657491656756) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 12349341728) (lf 7449862223) (lf 7449862223)) (lf 3244351)) (node (node (lf 83418980840614172431630340) (lf 864774699392434200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795126800) (lf 12483166308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272277) (lf 118760007204926) (lf 15101272277) (lf 15101272277)) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 128655343976476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732417495893667069982) (lf 116556286525524) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 196819494158374) (lf 7453250294686092181516) (lf 196819494158374) (lf 196819494158374)) (lf 119858310512651))) (node (node (node (lf 10000375941) (lf 119860458258443) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 128657491591212) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 1103496267310956556) (lf 1663051) (lf 1663051)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 7822122132363240767512) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 1008908583326974006) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716473473078771728) (lf 12349374500) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162443)) (node (node (lf 117110136348821) (lf 128657491427352) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 954868681635692608) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 5903624711100845686792) (lf 120410617757850) (lf 120410617757850)) (lf 119856969080856)) (node (node (lf 8043492070650799079562) (lf 918820093944234012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 15704391780) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307833036972) (lf 7231844334202947633172) (lf 130307833036972) (lf 130307833036972)) (lf 918833289358835764))) (node (node (node (lf 9739988966106397196292) (lf 116554944118795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013887651) (lf 918836590645182516) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 1103512760522489876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3522845) (lf 936849888703545382) (lf 3522845) (lf 3522845))) (node (node (lf 9731940489) (lf 774702706307989528) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510409228) (lf 128655075246134) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 1103496269055787046) (lf 14698569923) (lf 14698569923)) (lf 3277145)) (node (node (lf 10671562903) (lf 7527046286976412385308) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296204436) (lf 981901280690208844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827023) (lf 7674566185375712411656) (lf 1827023) (lf 1827023)) (lf 102265051471900)) (node (node (lf 88521223348365) (lf 85769423978524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 16443293766) (lf 1597507) (lf 1597507)) (node (lf 1859763) (lf 8191291198819703324692) (lf 1859763) (lf 1859763)) (lf 128654941184052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560715931732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 1008908582655885356) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 1103486371437723656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140753462083774) (lf 891813891356016662) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 80999653353768227677749252) (lf 14630871152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368103) (lf 1053954475070947380) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1103492969715548186) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 1008908581313708056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 116560715710548) (lf 11745452199) (lf 11745452199)) (node (lf 122060287918230) (lf 134703731900490) (lf 122060287918230) (lf 122060287918230)) (lf 3506545)) (node (node (lf 101715094462613) (lf 7084369465202851627036) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 119860995489876) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564843680) (lf 7453151215494289850380) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 102266124468231))) (node (node (node (lf 1089541) (lf 12483387512) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 918828888829296684) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027382981) (lf 1103473177566429196) (lf 14027382981) (lf 14027382981)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 15704580208) (lf 647185) (lf 647185)) (node (lf 1515697) (lf 1008905279423381556) (lf 1515697) (lf 1515697)) (node (lf 13893198023) (lf 108862389141536) (lf 13893198023) (lf 13893198023)) (lf 3440961)) (node (node (lf 117108257235091) (lf 918817893578801176) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 12483231856) (lf 12953460911) (lf 12953460911)) (node (lf 15101272217) (lf 1103503967650562116) (lf 15101272217) (lf 15101272217)) (lf 702645113813434392)) (node (node (lf 10404098780955983101962) (lf 7822284264148849655836) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575611) (lf 15705260132) (lf 12953575611) (lf 12953575611)) (node (lf 131407411962059) (lf 5903633724897170210836) (lf 131407411962059) (lf 131407411962059)) (lf 94564711235595))) (node (node (node (lf 13221666949) (lf 128656551280647) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 1053965469650518060) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120410416455883) (lf 1103469879568367636) (lf 120410416455883) (lf 120410416455883)) (node (lf 3277079) (lf 7674728328156437577760) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 1053928084912439320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 1053947878135300150) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 1103492970386636836) (lf 15101206733) (lf 15101206733)) (lf 3457357)) (node (node (lf 7822230220957885309074) (lf 1008889886260592664) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 128657491755072) (lf 1482805) (lf 1482805)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (lf 128653062103064)) (node (node (lf 18143888236565) (lf 954848889755303964) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 16442785800) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040943823) (lf 8191075026037589147668) (lf 16040943823) (lf 16040943823)) (lf 954862086377865268))) (node (node (node (lf 1188963496839159814) (lf 128657088217099) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 29140078338083) (lf 102266661797940) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336231399437) (lf 134702523662358) (lf 42336231399437) (lf 42336231399437)) (node (lf 3178789) (lf 909828291207708714) (lf 3178789) (lf 3178789))) (node (node (lf 10805715081) (lf 7527082313574408159256) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 119859653853248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922882998340) (lf 1103478677137915946) (lf 186922882998340) (lf 186922882998340)) (lf 3440993)) (node (node (lf 1253401) (lf 774704904525938716) (lf 1253401) (lf 1253401)) (node (lf 170428463505430) (lf 954875279242330188) (lf 170428463505430) (lf 170428463505430)) (node (lf 53332690018337) (lf 7969741112153366380552) (lf 53332690018337) (lf 53332690018337)) (lf 954848891969896476)) (node (node (lf 87971467526284) (lf 85769960947740) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 16443621486) (lf 13356277955) (lf 13356277955)) (node (lf 2007221) (lf 7453178242589612261398) (lf 2007221) (lf 2007221)) (lf 98965107179572)))) (node (node (node (node (lf 1335429) (lf 123157785698400) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 102266125090860) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 1103492968507588616) (lf 14295867589) (lf 14295867589)) (node (lf 17248821441) (lf 1071957876451164182) (lf 17248821441) (lf 17248821441))) (node (node (lf 95118293082253) (lf 123152013983755) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 8265096207105371308084) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 1103503964831989786) (lf 5436465223) (lf 5436465223)) (lf 3375413)) (node (node (lf 46732801122323) (lf 102264782913560) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 15705260218) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 14497022040) (lf 1777753) (lf 1777753)) (lf 3408249)) (node (node (lf 119307817394327) (lf 1053942378832248860) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155454634) (lf 1008922872280514644) (lf 104466155454634) (lf 104466155454634)) (node (lf 128658095751330) (lf 7305586270103599759372) (lf 128658095751330) (lf 128658095751330)) (lf 918828887084204043))) (node (node (node (lf 4630585349) (lf 119859652853771) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 8265096202707324796972) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630345) (lf 96766418878476) (lf 1630345) (lf 1630345)) (node (lf 3260681) (lf 7231862355198526914592) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 15704612984) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 98963563511860) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1103500666699710496) (lf 16040845519) (lf 16040845519)) (lf 3178821)) (node (node (lf 86321931657349) (lf 8265096191712208519192) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460881) (lf 918839883811356736) (lf 12953460881) (lf 12953460881)) (node (lf 14564368537) (lf 1103496271471706186) (lf 14564368537) (lf 14564368537)) (lf 810731504870522904)) (node (node (lf 120407194837147) (lf 864776897878818844) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 15705260152) (lf 12819325111) (lf 12819325111)) (node (lf 1071986469458690250) (lf 7305586274501646270484) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 94567060668460))) (node (node (node (lf 73735) (lf 112159246647372) (lf 73735) (lf 73735)) (node (lf 8265006124671490523280) (lf 128654404157484) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314784459) (lf 1103475377126588436) (lf 129207314784459) (lf 129207314784459)) (node (lf 3522841) (lf 828753601907441700) (lf 3522841) (lf 3522841))) (node (node (lf 3288473613) (lf 837764098891808792) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 954863183406465078) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322190992) (lf 1103503965503078436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244369)) (node (node (lf 1237015) (lf 128653061816344) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 1053965470992695360) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321375) (lf 6493929528659879837704) (lf 15101321375) (lf 15101321375)) (lf 83571944390680)) (node (node (lf 10477894764999764770828) (lf 119857237229596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 16442982432) (lf 106115288670369) (lf 106115288670369)) (node (lf 202317723713616) (lf 7305649324896429572116) (lf 202317723713616) (lf 202317723713616)) (lf 119858848161844))) (node (node (node (lf 1138699) (lf 116557293224020) (lf 1138699) (lf 1138699)) (node (lf 55528357404677) (lf 7527136372163099492404) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495237412451287052) (lf 1103500666028621846) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 7674638256168252833928) (lf 810731502521712664) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693858444) (lf 105565599498304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530389) (lf 111062083518506) (lf 119311307530389) (lf 119311307530389)) (lf 3391845)) (node (node (lf 18143619768329) (lf 6715425576528734748700) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096552530070) (lf 119860458553420) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1585320401457315872) (lf 855785093397463048) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 85768618082311)) (node (node (lf 6375612447) (lf 7822230229749414133804) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1103466580228128776) (lf 13624729795) (lf 13624729795)) (node (lf 25233924184) (lf 7231844335302459260950) (lf 25233924184) (lf 25233924184)) (lf 954863185621057590))))) (node (node (node (node (node (lf 90117) (lf 100063611633675) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 810742498980167724) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1103473177297993736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248936159) (lf 828752501456273430) (lf 17248936159) (lf 17248936159))) (node (node (lf 1155211) (lf 14630838372) (lf 1155211) (lf 1155211)) (node (lf 12148056227) (lf 1053947878001082420) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 1103473178505953306) (lf 112713566560397) (lf 112713566560397)) (node (lf 3309867) (lf 936856486981271620) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 7084369463003828371480) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 128656552181836) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1103492971191943216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359079)) (node (node (lf 48929945329673) (lf 981883685282676764) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 112158239916108) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490641) (lf 1071957875511640072) (lf 141302345490641) (lf 141302345490641)) (lf 128653330571292))) (node (node (node (lf 1204363) (lf 15704997895) (lf 1204363) (lf 1204363)) (node (lf 53330676293661) (lf 1053947877464211500) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 112711552835717) (lf 15704293387) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450151) (lf 954862085102796852) (lf 1450151) (lf 1450151)) (node (lf 7449731147) (lf 1103475377931894816) (lf 7449731147) (lf 7449731147)) (lf 3522869)) (node (node (lf 46732801187861) (lf 864774698050256920) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 123157785477216) (lf 62125695672337) (lf 62125695672337)) (node (lf 1549291054346960920) (lf 1103492972131467326) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3539321)) (node (node (lf 119309428072601) (lf 119859250954268) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 128657088364628) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7453178237092054122508) (lf 61029808136231) (lf 61029808136231)) (lf 954857688331354156))) (node (node (node (lf 4630814725) (lf 105562176946240) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 1008926174841929772) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564335753) (lf 1103490769752735756) (lf 14564335753) (lf 14564335753)) (node (lf 3162383) (lf 7305658338692754096160) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 837755302798655512) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 98964100481076) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192721) (lf 1103475378200330276) (lf 62128917192721) (lf 62128917192721)) (lf 3260743)) (node (node (lf 117110136316053) (lf 954846691940007960) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 8265096213702441074752) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244874) (lf 1103512765085892696) (lf 122060489244874) (lf 122060489244874)) (lf 954846692946640920)) (node (node (lf 120409073901723) (lf 918820092602056732) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084410014100092207262) (lf 128657893752928) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906726093) (lf 8781343814799604269076) (lf 15906726093) (lf 15906726093)) (lf 864790093830291508))) (node (node (node (lf 1237127) (lf 119860995194891) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 8264961099116549947444) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 104463537258516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3440925) (lf 882806693040783396) (lf 3440925) (lf 3440925))) (node (node (lf 3288604689) (lf 8264916047727113371672) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 128655075082294) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 1103486373450989606) (lf 1794259) (lf 1794259)) (lf 3178841)) (node (node (lf 10256632912558071889926) (lf 83570937692184) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098979476296319124) (lf 128655746269248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070879) (lf 828750301493461000) (lf 14967070879) (lf 14967070879)) (lf 810733703893778460)) (node (node (lf 88521223397525) (lf 1008892086491807772) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119008) (lf 2007224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007251) (lf 936849887495585812) (lf 2007251) (lf 2007251)) (lf 128654940471303)))) (node (node (node (node (lf 286739) (lf 112162668904459) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 918836590108311596) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 96766150443016) (lf 55531042086981) (lf 55531042086981)) (node (lf 17181819102) (lf 7674638250666331865110) (lf 17181819102) (lf 17181819102))) (node (node (lf 1155085) (lf 15705260043) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 981896881033019444) (lf 12148056197) (lf 12148056197)) (node (lf 1062963875027697860) (lf 12349292570) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3506477) (lf 8191291225207982391364) (lf 3506477) (lf 3506477))) (node (node (lf 12013723795) (lf 918836588766134296) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1008922877246570580) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 13154844740) (lf 14967054487) (lf 14967054487)) (lf 3441009)) (node (node (lf 10330573015638421438472) (lf 1053941279320604700) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953526453) (lf 119860995326036) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564909264) (lf 6272559594774731063308) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 85771236081692))) (node (node (node (lf 1597587) (lf 12483166219) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 981896880496148524) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893165251) (lf 1103469879031496716) (lf 13893165251) (lf 13893165251)) (node (lf 3449251) (lf 8191075029336124031002) (lf 3449251) (lf 3449251))) (node (node (lf 7527046280383705464964) (lf 9060679780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450149) (lf 119858847940660) (lf 1450149) (lf 1450149)) (node (lf 14027448523) (lf 104464342564896) (lf 14027448523) (lf 14027448523)) (lf 3309887)) (node (node (lf 83418980840616371454885892) (lf 7822338305145354944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124835161333678096) (lf 12483231844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777877) (lf 1103512763341062206) (lf 1777877) (lf 1777877)) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 102265051283484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1432179319744348190) (lf 123159932862560) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 131407546245323) (lf 882806691430170636) (lf 131407546245323) (lf 131407546245323)) (lf 119858311290924))) (node (node (node (lf 11074117765) (lf 1008918476045942860) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454617) (lf 119858311069740) (lf 123708011454617) (lf 123708011454617)) (node (lf 12175202411205714526218) (lf 114358605185036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3293455) (lf 936849888300892192) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 8264843990133075312664) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 102266796015670) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448525) (lf 1103486373316771876) (lf 14027448525) (lf 14027448525)) (lf 3244363)) (node (node (lf 117110136283269) (lf 119856968892440) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 954868682172563520) (lf 12550824099) (lf 12550824099)) (node (lf 999919527894007962) (lf 6051198663690790535176) (lf 999919527894007962) (lf 999919527894007962)) (lf 83571944226840)) (node (node (lf 8043618172539944263818) (lf 981901277468983324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 15704457316) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999)) (lf 954862082686615559))) (node (node (node (lf 9739988966106397196292) (lf 116557561495636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 954865387664212020) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1103469879702585366) (lf 1679437) (lf 1679437)) (node (lf 3178785) (lf 972878685722574886) (lf 3178785) (lf 3178785))) (node (node (lf 10805715085) (lf 774702706844860440) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 100063612108854) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1103500667102363686) (lf 14698569875) (lf 14698569875)) (lf 3277151)) (node (node (lf 12282175639) (lf 7822194192156302082076) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 8265096220299510841420) (lf 1499191) (lf 1499191)) (node (lf 1826975) (lf 7969714090555602108424) (lf 1826975) (lf 1826975)) (lf 102265050595339)) (node (node (lf 87971467575444) (lf 85769960849436) (lf 87971467575444) (lf 87971467575444)) (node (lf 4765294659) (lf 16443375696) (lf 4765294659) (lf 4765294659)) (node (lf 1728691) (lf 828747003898052630) (lf 1728691) (lf 1728691)) (lf 98965107114036)))) (node (node (node (node (lf 1106053) (lf 14631256071) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 102266124927020) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 104462731952136) (lf 13758931139) (lf 13758931139)) (node (lf 15973728446) (lf 936849887629803542) (lf 15973728446) (lf 15973728446))) (node (node (lf 81000833945388945089052676) (lf 14630838392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10846928735012479320070) (lf 918833287546896436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062963875027648652) (lf 111061009776666) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3244337)) (node (node (lf 1220629) (lf 102264782749720) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 116560715776084) (lf 12819226795) (lf 12819226795)) (node (lf 118761350283414) (lf 134704134553680) (lf 118761350283414) (lf 118761350283414)) (lf 3539313)) (node (node (lf 119307280507029) (lf 7822239228152575868956) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 1008922871475208276) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1153045214162190496) (lf 8781316788803793485836) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 102266124468235))) (node (node (node (lf 872488965) (lf 954868683179196480) (lf 872488965) (lf 872488965)) (node (lf 123705863954589) (lf 1053954474534076460) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630405) (lf 1103475376589717516) (lf 1630405) (lf 1630405)) (node (lf 3178761) (lf 999900282681540634) (lf 3178761) (lf 3178761))) (node (node (lf 647215) (lf 15704391691) (lf 647215) (lf 647215)) (node (lf 1450121) (lf 1053965470187388980) (lf 1450121) (lf 1450121)) (node (lf 14966972619) (lf 1103492970118201376) (lf 14966972619) (lf 14966972619)) (lf 3506497)) (node (node (lf 99516339626131) (lf 1053954473191899160) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 7822338327135587500096) (lf 12953460909) (lf 12953460909)) (node (lf 1777817) (lf 1103512763743715396) (lf 1777817) (lf 1777817)) (lf 702645106632753163)) (node (node (lf 1270030489893355530) (lf 981890282352541724) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 12953575607) (lf 14630649956) (lf 12953575607) (lf 12953575607)) (node (lf 131407411962027) (lf 6051207677487115059220) (lf 131407411962027) (lf 131407411962027)) (lf 128654404280364))) (node (node (node (lf 13221798021) (lf 128656551764044) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 1008900882584829996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 129206509478091) (lf 87970862596116) (lf 129206509478091) (lf 129206509478091)) (node (lf 3293463) (lf 7969876233336327274528) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 702645112269930520) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 981896881167237174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027432081) (lf 111061680865316) (lf 14027432081) (lf 14027432081)) (lf 3490125)) (node (node (lf 7822230218758660702340) (lf 1053965468308340760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 20669964324) (lf 119859653247040) (lf 20669964324) (lf 20669964324)) (node (lf 123710025195727) (lf 7969660047360073564168) (lf 123710025195727) (lf 123710025195727)) (lf 128653061193739)) (node (node (lf 18143888236557) (lf 1053958871506911260) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 16442818572) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943791) (lf 8781370836397368541204) (lf 16040943791) (lf 16040943791)) (lf 119858847449095))) (node (node (node (lf 1122437) (lf 128657088667732) (lf 1122437) (lf 1122437)) (node (lf 55528357404707) (lf 128655344173108) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388872717) (lf 12349259798) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195173) (lf 7674755355251759988778) (lf 3195173) (lf 3195173))) (node (node (lf 11879587985) (lf 7822230218754297856024) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907620) (lf 1008911882130292800) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 186922882998292) (lf 134702523826218) (lf 186922882998292) (lf 186922882998292)) (lf 3473761)) (node (node (lf 18143619768341) (lf 1053936881274028060) (lf 18143619768341) (lf 18143619768341)) (node (lf 170427993604118) (lf 1008926176989413452) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332689952801) (lf 828755799051681800) (lf 53332689952801) (lf 53332689952801)) (lf 954848888546885643)) (node (node (lf 2214846491) (lf 837768498280562732) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1103458883646619656) (lf 13624713411) (lf 13624713411)) (node (lf 25233924184) (lf 8191048005539336503318) (lf 25233924184) (lf 25233924184)) (lf 98964099989515)))) (node (node (node (node (lf 1597573) (lf 12483354724) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 7822284272944942678060) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 111059801817096) (lf 13758931077) (lf 13758931077)) (node (lf 3162371) (lf 8191210135125922136086) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 128657893621771) (lf 112710479126669) (lf 112710479126669)) (node (lf 819750800901554310) (lf 954862083760619572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 1103512760925143066) (lf 6376005711) (lf 6376005711)) (lf 3391797)) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 14631256176) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 134705074077790) (lf 66526963769429) (lf 66526963769429)) (lf 3424633)) (node (node (lf 88520954912905) (lf 819740901605031964) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155454618) (lf 1008922872817385556) (lf 104466155454618) (lf 104466155454618)) (node (lf 23891583044) (lf 7453160222693544607756) (lf 23891583044) (lf 23891583044)) (lf 918828891312324652))) (node (node (node (lf 1409392645) (lf 105559827677195) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 954857685714108460) (lf 88521223381137) (lf 88521223381137)) (node (lf 1712325) (lf 134702523580428) (lf 1712325) (lf 1712325)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 9060679792) (lf 1302673) (lf 1302673)) (node (lf 10994466657705893576714) (lf 98964100382772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 118757993938976) (lf 1712209) (lf 1712209)) (lf 3195205)) (node (node (lf 99516339658901) (lf 954846690597830680) (lf 99516339658901) (lf 99516339658901)) (node (lf 864788446912544912) (lf 1053954475876253760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272217) (lf 1103500669920936016) (lf 15101272217) (lf 15101272217)) (lf 810731499300257803)) (node (node (lf 102814874558611) (lf 864776898415689756) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 14630715504) (lf 12819325103) (lf 12819325103)) (node (lf 1071986469458690218) (lf 7969669061156398088212) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 94566053412875))) (node (node (node (lf 188423) (lf 112159246712908) (lf 188423) (lf 188423)) (node (lf 2617548835) (lf 94566053969964) (lf 2617548835) (lf 2617548835)) (node (lf 120410416439491) (lf 1103478675661520916) (lf 120410416439491) (lf 120410416439491)) (node (lf 3162395) (lf 828755800930730020) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 7084324427007554584600) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 1053958873251741750) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 1103512761596231716) (lf 1745107) (lf 1745107)) (lf 3342673)) (node (node (lf 30238247673875) (lf 83570400722968) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740181) (lf 1008911877164236864) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321423) (lf 828744803935240200) (lf 15101321423) (lf 15101321423)) (lf 83570936971275)) (node (node (lf 1279039888305635348) (lf 128657491460124) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197695665) (lf 16443015204) (lf 141300197695665) (lf 141300197695665)) (node (lf 202317723713584) (lf 7969732111551181389844) (lf 202317723713584) (lf 202317723713584)) (lf 1008905279020367879))) (node (node (node (lf 106507) (lf 116556286296075) (lf 106507) (lf 106507)) (node (lf 55528894275589) (lf 7822284277342989189172) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920055308) (lf 1103503964563554326) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3260711) (lf 882809992917844030) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 810731502655930392) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 954875283671515212) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1103503965905731626) (lf 117112149942421) (lf 117112149942421)) (lf 3424613)) (node (node (lf 48930482233367) (lf 837768497206820892) (lf 48930482233367) (lf 48930482233367)) (node (lf 828762948696850582) (lf 119860458618956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401457250336) (lf 882806691161735176) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770967482396)) (node (node (lf 2080595991) (lf 981883686356418604) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 84671522357256) (lf 14161600707) (lf 14161600707)) (node (lf 2105589) (lf 7305631311597431685142) (lf 2105589) (lf 2105589)) (lf 100064618643510))))) (node (node (node (node (node (lf 155653) (lf 105565599039499) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 7822239236948668891180) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1103475376321282056) (lf 1613893) (lf 1613893)) (node (lf 17248936127) (lf 828753600967917590) (lf 17248936127) (lf 17248936127))) (node (node (lf 1269899) (lf 14630551563) (lf 1269899) (lf 1269899)) (node (lf 99517413499043) (lf 864790092018352180) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871693) (lf 93468823470106) (lf 130305886871693) (lf 130305886871693)) (node (lf 3391789) (lf 972886383511928902) (lf 3391789) (lf 3391789))) (node (node (lf 12013707411) (lf 819738701910687768) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 112162669199436) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 1103496269726875696) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3457383)) (node (node (lf 48930482233353) (lf 8264952078723155656732) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107974297) (lf 128656551493708) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025113761) (lf 7969885227341442498568) (lf 123710025113761) (lf 123710025113761)) (lf 85769423388683))) (node (node (node (lf 1335435) (lf 15704998023) (lf 1335435) (lf 1335435)) (node (lf 53330676293657) (lf 864785693971841068) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468216364241534982) (lf 1103464381473275916) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 3293443) (lf 7674755344256643710998) (lf 3293443) (lf 3293443))) (node (node (lf 112711552966797) (lf 15704612964) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515687) (lf 1008926175378800692) (lf 1515687) (lf 1515687)) (node (lf 6375989319) (lf 96767761055776) (lf 6375989319) (lf 6375989319)) (lf 3359031)) (node (node (lf 83417800140907063963435012) (lf 1053947876122034200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 123157785542752) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248486494232) (lf 1103496270666399806) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 1008908581582143516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211759) (lf 128657088446548) (lf 35738356211759) (lf 35738356211759)) (node (lf 196819964190790) (lf 7674566187574735667212) (lf 196819964190790) (lf 196819964190790)) (lf 119858310512647))) (node (node (node (lf 9463472261) (lf 105561169854475) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454621) (lf 119858310971436) (lf 123708011454621) (lf 123708011454621)) (node (lf 1777801) (lf 1103492968776024076) (lf 1777801) (lf 1777801)) (node (lf 3211535) (lf 7674593220167616217120) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 7084252369413516525592) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 918836590779400246) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 1103478676735262756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293511)) (node (node (lf 99516339626117) (lf 1008926173499752472) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 954868680830386240) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 1103512765488545886) (lf 122060489244826) (lf 122060489244826)) (lf 954846689523597323)) (node (node (lf 120409073868947) (lf 1053954473460334620) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 128657893818464) (lf 1581121) (lf 1581121)) (node (lf 15906726061) (lf 6125039689778361270292) (lf 15906726061) (lf 15906726061)) (lf 918833289090400308))) (node (node (node (lf 1368199) (lf 1008922871206674443) (lf 1368199) (lf 1368199)) (node (lf 15235063971) (lf 819754095744565300) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 1103496267847827476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3473693) (lf 882806693175001126) (lf 3473693) (lf 3473693))) (node (node (lf 5436088337) (lf 774702705502683160) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458380) (lf 100063075139638) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 1103489671985922086) (lf 1728707) (lf 1728707)) (lf 3211609)) (node (node (lf 10256632915856606773254) (lf 6641602571436743295004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 128655746334784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070927) (lf 7231844327605877866504) (lf 14967070927) (lf 14967070927)) (lf 810733698323546123)) (node (node (lf 88521223397517) (lf 85768752889884) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 16443228222) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2007219) (lf 972878684514615316) (lf 2007219) (lf 2007219)) (lf 128654941151284)))) (node (node (node (node (lf 548883) (lf 116560715898964) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 954865387127341100) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150469) (lf 134702523547656) (lf 55530505150469) (lf 55530505150469)) (node (lf 17181819070) (lf 7969786155846221561878) (lf 17181819070) (lf 17181819070))) (node (node (lf 42333143965709) (lf 14630838384) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517413499013) (lf 8265060178308352278580) (lf 99517413499013) (lf 99517413499013)) (node (lf 936861435992506508) (lf 1103489671180615706) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3522861) (lf 8191327254005001420868) (lf 3522861) (lf 3522861))) (node (node (lf 12013756563) (lf 954865385785163800) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 116560715612244) (lf 12819243183) (lf 12819243183)) (node (lf 14966907031) (lf 134703463465030) (lf 14966907031) (lf 14966907031)) (lf 3457393)) (node (node (lf 88520954929301) (lf 810733702350274588) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 128657491918932) (lf 106115288703129) (lf 106115288703129)) (node (lf 1013431976446263456) (lf 7231790286609372577804) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 810742499986800684))) (node (node (node (lf 1597603) (lf 12483354744) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 8265060173910305767468) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630403) (lf 87970325725196) (lf 1630403) (lf 1630403)) (node (lf 3482023) (lf 6272631660065350516762) (lf 3482023) (lf 3482023))) (node (node (lf 7527046286980976582794) (lf 9329115236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515685) (lf 119858848006196) (lf 1515685) (lf 1515685)) (node (lf 14966989007) (lf 1103489671583268896) (lf 14966989007) (lf 14966989007)) (lf 3350935)) (node (node (lf 86321931657363) (lf 981896879153971224) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 15704998000) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 1103490773510832196) (lf 14564368537) (lf 14564368537)) (lf 98965106622475)) (node (node (lf 7969822190145161560200) (lf 102265051349020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691405487) (lf 128657894621280) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407546245291) (lf 909828289194442764) (lf 131407546245291) (lf 131407546245291)) (lf 1008900880973791243))) (node (node (node (lf 13221601413) (lf 112159246549068) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454609) (lf 119858311135276) (lf 123708011454609) (lf 123708011454609)) (node (lf 1486229663507824650) (lf 1103503963892465676) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 702645111464624152) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 128655344189494) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709085573325) (lf 1103489671851704356) (lf 123709085573325) (lf 123709085573325)) (lf 3391821)) (node (node (lf 6641530511650192507012) (lf 119856968957976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824083) (lf 1008926176184107072) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (lf 83569594793995)) (node (node (lf 8043618172539877081226) (lf 8265096193911231774748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 8053981284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129856897103) (lf 7674566191972782178324) (lf 62129856897103) (lf 62129856897103)) (lf 954862086109429812))) (node (node (node (lf 1188959098322862084) (lf 116557293076564) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8338730055520019054755) (lf 119859251150900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244321) (lf 882806693443436586) (lf 3244321) (lf 3244321))) (node (node (lf 11879456909) (lf 837768496938385432) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125901) (lf 918839889582719040) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1103503965637296166) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 12282159251) (lf 981879287236100124) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 954875277900152908) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 828752500516749320) (lf 1843297) (lf 1843297)) (lf 102265051504668)) (node (node (lf 87971467575436) (lf 128653330350108) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 16443441240) (lf 5033730115) (lf 5033730115)) (node (lf 134155586912434) (lf 7010456384819777716246) (lf 134155586912434) (lf 134155586912434)) (lf 98963563118603)))) (node (node (node (node (lf 1138821) (lf 14631256075) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 128655344107564) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 1103489669972656136) (lf 14295802051) (lf 14295802051)) (node (lf 2105569) (lf 972878684648833046) (lf 2105569) (lf 2105569))) (node (node (lf 81000834017453136196747268) (lf 14630715403) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144907794593103878) (lf 918833288083767348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1103496268250480666) (lf 1695823) (lf 1695823)) (lf 3260721)) (node (node (lf 29139004465171) (lf 128655343943704) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 123159933567072) (lf 16040452267) (lf 16040452267)) (node (lf 122060287819926) (lf 13960151120) (lf 122060287819926) (lf 122060287819926)) (lf 3252619)) (node (node (lf 88520954929289) (lf 981884784794320924) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 1008922871609426004) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442819) (lf 828744804203675660) (lf 15772442819) (lf 15772442819)) (lf 864785690750451723))) (node (node (node (lf 1409359877) (lf 954868683447631936) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 918828889500385324) (lf 106113677910169) (lf 106113677910169)) (node (lf 1712327) (lf 93467883945996) (lf 1712327) (lf 1712327)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 15704580216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515657) (lf 1008905280094470196) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 1103496268653133856) (lf 16040714443) (lf 16040714443)) (lf 3522881)) (node (node (lf 117108525670547) (lf 918817894920978456) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 981896881838325824) (lf 11879686289) (lf 11879686289)) (node (lf 15101272277) (lf 1103492972668338246) (lf 15101272277) (lf 15101272277)) (lf 702645114081869848)) (node (node (lf 1270031589404983306) (lf 864776897073512476) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953575599) (lf 14630715492) (lf 12953575599) (lf 12953575599)) (node (lf 131407411765419) (lf 6124994653782087483412) (lf 131407411765419) (lf 131407411765419)) (lf 128654403534859))) (node (node (node (lf 7231862348606289805445) (lf 128656551280651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624773776) (lf 128654403993644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 3408153) (lf 8191237162221244547104) (lf 3408153) (lf 3408153))) (node (node (lf 1140957193) (lf 702645112806801432) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 1053954475205165110) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 1103496268921569316) (lf 123709085556881) (lf 123709085556881)) (lf 3539277)) (node (node (lf 7822230220957683957892) (lf 1008889886931681304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 20669964308) (lf 119859653312576) (lf 20669964308) (lf 20669964308)) (node (lf 15101321435) (lf 5903633718300100444168) (lf 15101321435) (lf 15101321435)) (lf 128653062135832)) (node (node (lf 15944730714125) (lf 954848890426392604) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 16442900502) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407344681134) (lf 6125057704176870785044) (lf 131407344681134) (lf 131407344681134)) (lf 119858848129076))) (node (node (node (lf 1187977) (lf 116557293158484) (lf 1187977) (lf 1187977)) (node (lf 55528894275619) (lf 102266661896244) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920104516) (lf 104463671476246) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3227941) (lf 882806693846089776) (lf 3227941) (lf 3227941))) (node (node (lf 14027071633) (lf 981883685014241304) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907596) (lf 105565599334464) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 186922681532436) (lf 12349423658) (lf 186922681532436) (lf 186922681532436)) (lf 3490145)) (node (node (lf 13745439023113) (lf 774704905331245084) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 119860458455116) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 828759097586614280) (lf 53332287299617) (lf 53332287299617)) (lf 954848892238331932)) (node (node (lf 2214846487) (lf 7084360466799689891884) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 76974940848136) (lf 14161584323) (lf 14161584323)) (node (lf 3080313) (lf 6125039690877872898070) (lf 3080313) (lf 3080313)) (lf 98965375615028)))) (node (node (node (node (lf 1204359) (lf 12483067915) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 981890283426283564) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295801989) (lf 1103496267042521096) (lf 14295801989) (lf 14295801989)) (node (lf 3187075) (lf 7453367393773962166294) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 123153356161031) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 954862083894837300) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (lf 3424565)) (node (node (lf 46731190542357) (lf 7822284261949826400280) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688749) (lf 14631256184) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287332377) (lf 134706147819630) (lf 53332287332377) (lf 53332287332377)) (lf 3449251)) (node (node (lf 101715631349909) (lf 864793393506025500) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155389082) (lf 128657088348244) (lf 104466155389082) (lf 104466155389082)) (node (lf 23891583012) (lf 7674521151578461880332) (lf 23891583012) (lf 23891583012)) (lf 954857684640038919))) (node (node (node (lf 2483134469) (lf 128655745875975) (lf 2483134469) (lf 2483134469)) (node (lf 106113677893785) (lf 1053958872580653100) (lf 106113677893785) (lf 106113677893785)) (node (lf 1777861) (lf 12349177868) (lf 1777861) (lf 1777861)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 8053981195) (lf 1433745) (lf 1433745)) (node (lf 1342096881098178570) (lf 128654940880948) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 62128917192783) (lf 1103503965234642976) (lf 62128917192783) (lf 62128917192783)) (lf 3162439)) (node (node (lf 117108525703317) (lf 954846690732048408) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282405043) (lf 918839884616663104) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066907) (lf 118761215164496) (lf 122610245066907) (lf 122610245066907)) (lf 810731505138958360)) (node (node (lf 120407060603027) (lf 7822338307344378200092) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 128657893654624) (lf 12819325087) (lf 12819325087)) (node (lf 1071986469458493610) (lf 6125012668180596998164) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 102266661404683))) (node (node (node (lf 319495) (lf 112158239719435) (lf 319495) (lf 319495)) (node (lf 2885984291) (lf 7084369478396991160372) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 134702523645972) (lf 129206509461699) (lf 129206509461699)) (node (lf 3244315) (lf 7453250307880231714852) (lf 3244315) (lf 3244315))) (node (node (lf 2214731785) (lf 7527046284777389129752) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 119858982060086) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1103475378334548006) (lf 14698586323) (lf 14698586323)) (lf 3391829)) (node (node (lf 30238650343447) (lf 83570937593880) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 128655746170944) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321375) (lf 7305586267904576503816) (lf 15101321375) (lf 15101321375)) (lf 83572212826136)) (node (node (lf 1279039888305635340) (lf 1008892085149630492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695649) (lf 16443031590) (lf 141300197695649) (lf 141300197695649)) (node (lf 1657386792661942320) (lf 7969741118750436147220) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1008905279020367883))) (node (node (node (lf 221195) (lf 123159933149280) (lf 221195) (lf 221195)) (node (lf 10773132750418740527108) (lf 981890283963154484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724082885) (lf 1103512760656707606) (lf 114912724082885) (lf 114912724082885)) (node (lf 3309863) (lf 891817192172601406) (lf 3309863) (lf 3309863))) (node (node (lf 1812111379) (lf 1053941279052169240) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 119860459159628) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1103512761998884906) (lf 119311307415701) (lf 119311307415701)) (lf 3457381)) (node (node (lf 48929945346057) (lf 7084360458003596869660) (lf 48929945346057) (lf 48929945346057)) (node (lf 855785096552431766) (lf 1008918473428697164) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1585320401054597152) (lf 891813890416492552) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 85768618082315)) (node (node (lf 4228112411) (lf 8264952087519248678956) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1103469878763061256) (lf 15235342531) (lf 15235342531)) (node (lf 2105581) (lf 7674566193072293806102) (lf 2105581) (lf 2105581)) (lf 128655075369014))))) (node (node (node (node (node (lf 286725) (lf 112162668904455) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 8264961094718503436332) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 93467615510536) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248805055) (lf 828755799991205910) (lf 17248805055) (lf 17248805055))) (node (node (lf 1400971) (lf 14630838374) (lf 1400971) (lf 1400971)) (node (lf 12148121765) (lf 864790092555223092) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323533) (lf 1103478676064174106) (lf 130306155323533) (lf 130306155323533)) (node (lf 3440941) (lf 936859785516154954) (lf 3440941) (lf 3440941))) (node (node (lf 14161191059) (lf 1053942378563813400) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 112162669264972) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070629994644) (lf 114361021104176) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3285391)) (node (node (lf 10330573015638421454868) (lf 810733701544968220) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953526455) (lf 128656551575628) (lf 12953526455) (lf 12953526455)) (node (lf 123709622460577) (lf 8781623031379431981064) (lf 123709622460577) (lf 123709622460577)) (lf 85770967646236))) (node (node (node (lf 1597579) (lf 15704997899) (lf 1597579) (lf 1597579)) (node (lf 53330676293649) (lf 864785694508711980) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 1103466580496564236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3318163) (lf 8191291199919214952470) (lf 3318163) (lf 3318163))) (node (node (lf 6346382602072256233604) (lf 9060614244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1368201) (lf 119858847842356) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 134702523744288) (lf 7449731143) (lf 7449731143)) (lf 3522871)) (node (node (lf 83418980732527781374738436) (lf 864774698855563288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 15704997988) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549304248956297240) (lf 1103500668712976446) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3219847)) (node (node (lf 7969822190145161576596) (lf 102265051185180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356211743) (lf 128657088512084) (lf 35738356211743) (lf 35738356211743)) (node (lf 196819964190758) (lf 828755799320117260) (lf 196819964190758) (lf 196819964190758)) (lf 119858311258156))) (node (node (node (lf 10000343173) (lf 954875276826345483) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 119858310987820) (lf 106113677861009) (lf 106113677861009)) (node (lf 972891882010476680) (lf 111060070252556) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 3244303) (lf 882806692772347936) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 7526974227183351070744) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 954865387798429750) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540220432) (lf 134702523777060) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3342663)) (node (node (lf 117108525670533) (lf 119856968794136) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1053958873922830400) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 5534689829625983565832) (lf 122060489179290) (lf 122060489179290)) (lf 954846693215076376)) (node (node (lf 6862900449933387776138) (lf 918820093407363100) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 123153356292192) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906480301) (lf 828750302298767380) (lf 15906480301) (lf 15906480301)) (lf 918833285130780683))) (node (node (node (lf 1630343) (lf 116557293060180) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 864793395116638260) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 1103503964429336596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077))) (node (node (lf 5436219409) (lf 1053936881005592600) (lf 5436219409) (lf 5436219409)) (node (lf 1351104630041640972) (lf 128655075180598) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 1103492970520854566) (lf 1728659) (lf 1728659)) (lf 3227993)) (node (node (lf 10268893331) (lf 837764099160244252) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 105561170247744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070879) (lf 7305631303900850290696) (lf 14967070879) (lf 14967070879)) (lf 810733704162213916)) (node (node (lf 86322065875085) (lf 128653330251804) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 16443277380) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795)) (lf 128654940471307)))) (node (node (node (node (lf 548899) (lf 116560715481099) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 119859251085356) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 12349145096) (lf 55531042021381) (lf 55531042021381)) (node (lf 17181687998) (lf 882806692101259286) (lf 17181687998) (lf 17181687998))) (node (node (lf 42334217805837) (lf 14630649867) (lf 42334217805837) (lf 42334217805837)) (node (lf 810742502000967812) (lf 918833286741590068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062963875027697804) (lf 1103490770692259866) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3178801) (lf 8781560015069509140550) (lf 3178801) (lf 3178801))) (node (node (lf 14161240211) (lf 119859250921496) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 128657089052756) (lf 16040468655) (lf 16040468655)) (node (lf 122060287918278) (lf 13289062470) (lf 122060287918278) (lf 122060287918278)) (lf 3482023)) (node (node (lf 84122774184073) (lf 810733702887145500) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 119860995424340) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564909216) (lf 7305577262904345001996) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 810742494416699403))) (node (node (node (lf 7158066364012550996100) (lf 12483231755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357631641) (lf 918828888695078956) (lf 88521357631641) (lf 88521357631641)) (node (lf 1695943) (lf 1103472078054785036) (lf 1695943) (lf 1695943)) (node (lf 3514795) (lf 828752501724708890) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980775231620) (lf 9060679782) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351817) (lf 1008905279289163828) (lf 1351817) (lf 1351817)) (node (lf 16040730831) (lf 1103490771094913056) (lf 16040730831) (lf 16040730831)) (lf 3408193)) (node (node (lf 99516071190675) (lf 8265060162915189489688) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 15704998008) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843417) (lf 1103492972534120516) (lf 1843417) (lf 1843417)) (lf 116557292929035)) (node (node (lf 1269787) (lf 7527136358968959959068) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 123159932960864) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307900137643) (lf 936849886958714892) (lf 130307900137643) (lf 130307900137643)) (lf 94567060504620))) (node (node (node (lf 11074183301) (lf 112156897542155) (lf 11074183301) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 1008900881242652716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 113813212455107) (lf 1103464382010146836) (lf 113813212455107) (lf 113813212455107)) (node (lf 3162391) (lf 1071957877122252832) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 702645111598841880) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 7822284278442500816950) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101206735) (lf 1103490771363348516) (lf 15101206735) (lf 15101206735)) (lf 3440973)) (node (node (lf 7822122132367603810436) (lf 1008889886126374936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6863008549520194945170) (lf 119859653148736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 192420910841886) (lf 828743704423596040) (lf 192420910841886) (lf 192420910841886)) (lf 83571944243224)) (node (node (lf 1286173) (lf 954848889621086236) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 15704457328) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129856897071) (lf 7969714097152671875092) (lf 62129856897071) (lf 62129856897071)) (lf 954862082686615563))) (node (node (node (lf 1188963496369373188) (lf 128657088634964) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1351717) (lf 1008908583192756276) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1103475377260806166) (lf 44535388921869) (lf 44535388921869)) (node (lf 3277089) (lf 891813892698193962) (lf 3277089) (lf 3277089))) (node (node (lf 14026940557) (lf 7084360455804573614104) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577741) (lf 954868686601748544) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 1103512761730449446) (lf 48933972254741) (lf 48933972254741)) (lf 3408225)) (node (node (lf 6715326495144419672198) (lf 8264916049926136627228) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 170428463505446) (lf 1053958874728136780) (lf 170428463505446) (lf 170428463505446)) (node (lf 53332690018385) (lf 828753600028393480) (lf 53332690018385) (lf 53332690018385)) (lf 918820090991050763)) (node (node (lf 86321998758028) (lf 128653330415644) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 16443490398) (lf 5033746499) (lf 5033746499)) (node (lf 2007253) (lf 7305604289999667413014) (lf 2007253) (lf 2007253)) (lf 98965375549492)))) (node (node (node (node (lf 1204357) (lf 14631256203) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 102266125025324) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1103490769484300296) (lf 117111747289283) (lf 117111747289283)) (node (lf 2105537) (lf 999900282413105174) (lf 2105537) (lf 2105537))) (node (node (lf 112709673787525) (lf 14630871160) (lf 112709673787525) (lf 112709673787525)) (node (lf 10847144912193109417990) (lf 981901279079596084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 114359544709146) (lf 5436465227) (lf 5436465227)) (lf 3309873)) (node (node (lf 46731190509587) (lf 102264782848024) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 14631256164) (lf 12819226791) (lf 12819226791)) (node (lf 122059885166742) (lf 134704671424600) (lf 122059885166742) (lf 122059885166742)) (lf 3375481)) (node (node (lf 101715631349911) (lf 819740900933943324) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911211163) (lf 1053965472334872660) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442787) (lf 7231799293808627335180) (lf 15772442787) (lf 15772442787)) (lf 918828891043889196))) (node (node (node (lf 2483101701) (lf 119859653435456) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 981901278542725164) (lf 123705863954585) (lf 123705863954585)) (node (lf 1777863) (lf 1103478675124649996) (lf 1777863) (lf 1777863)) (node (lf 3227913) (lf 828752502127362080) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 15704457227) (lf 1187979) (lf 1187979)) (node (lf 828759099600830600) (lf 1008905280631341108) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714439) (lf 114359947362336) (lf 16040714439) (lf 16040714439)) (lf 3547567)) (node (node (lf 117110136283283) (lf 981901277200547864) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 8265060184905422045248) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622493337) (lf 1103496271203270726) (lf 123709622493337) (lf 123709622493337)) (lf 774702707851493400)) (node (node (lf 102815008792731) (lf 1053947876390469660) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 15705260144) (lf 12953575583) (lf 12953575583)) (node (lf 129207851638955) (lf 828744804740546580) (lf 129207851638955) (lf 129207851638955)) (lf 94565516541963))) (node (node (node (lf 1105927) (lf 128656551796812) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624741008) (lf 94566053871660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129206375243971) (lf 1103473178103300116) (lf 129206375243971) (lf 129206375243971)) (node (lf 3490073) (lf 7674737335355692335136) (lf 3490073) (lf 3490073))) (node (node (lf 2214731789) (lf 6641602569237720039448) (lf 2214731789) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 8265096208204882935862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206673) (lf 114360215797796) (lf 15101206673) (lf 15101206673)) (lf 3178833)) (node (node (lf 7822230220957885309060) (lf 1008889887468552216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 169328347742228) (lf 1008911876358930496) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843423) (lf 6124994647185017716744) (lf 1843423) (lf 1843423)) (lf 83571944325144)) (node (node (lf 18143888187405) (lf 954848890963263516) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 16442933274) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856716849) (lf 6493992585651732906004) (lf 62129856716849) (lf 62129856716849)) (lf 119858847449099))) (node (node (node (lf 1253513) (lf 116555749425163) (lf 1253513) (lf 1253513)) (node (lf 55528894341157) (lf 102266661961780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 1103496267982045206) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3162407) (lf 909828291610361904) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 8264952076524132401176) (lf 14027202705) (lf 14027202705)) (node (lf 1062944631225090188) (lf 128655746875456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522401300) (lf 1103486373719425066) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3514795)) (node (node (lf 48929945346069) (lf 774704905868115996) (lf 48929945346069) (lf 48929945346069)) (node (lf 855785096552530086) (lf 128657491853388) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1585320401457315920) (lf 7969786148149640167432) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 119857236639755)) (node (node (lf 4228128799) (lf 7527082324569524437036) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1103464381204840456) (lf 15235326147) (lf 15235326147)) (node (lf 25233924184) (lf 828750302432985110) (lf 25233924184) (lf 25233924184)) (lf 918834388870463542)))) (node (node (node (node (lf 1335431) (lf 12483387492) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 8265006130714777223212) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 118756383326216) (lf 117111747289221) (lf 117111747289221)) (node (lf 3195139) (lf 7674728322658879438870) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 123153356161035) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368229) (lf 1053958873117524020) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 1103473178908606496) (lf 5302214727) (lf 5302214727)) (lf 3473717)) (node (node (lf 46732801155093) (lf 981890282084106264) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 123157785378912) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865689) (lf 1103489673596534846) (lf 66526426865689) (lf 66526426865689)) (lf 3473785)) (node (node (lf 119309428007061) (lf 918836589034569756) (lf 119309428007061) (lf 119309428007061)) (node (lf 102816283967642) (lf 116555749556308) (lf 102816283967642) (lf 102816283967642)) (node (lf 195719848296484) (lf 8781325796003048243212) (lf 195719848296484) (lf 195719848296484)) (lf 954857688062918700))) (node (node (node (lf 2483200005) (lf 128655745875979) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 954857686519414828) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613961) (lf 1103486371706159116) (lf 1613961) (lf 1613961)) (node (lf 3195149) (lf 828753601639006240) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 6346382606463792283672) (lf 1695889) (lf 1695889)) (node (lf 1342097980609806346) (lf 128654940962868) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 62128917192781) (lf 1103512761327796256) (lf 62128917192781) (lf 62128917192781)) (lf 3211591)) (node (node (lf 99516071190661) (lf 1053958871238475800) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 918839885153534016) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 1103503968455868496) (lf 122610245001371) (lf 122610245001371)) (lf 102264783036440)) (node (node (lf 120409073885339) (lf 981896879422406684) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 123152819322976) (lf 12819292335) (lf 12819292335)) (node (lf 1062978719843958954) (lf 7231817312605183361044) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 102266662117428))) (node (node (node (lf 581639) (lf 112159515148364) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 12349243412) (lf 129207314800843) (lf 129207314800843)) (node (lf 3277083) (lf 8191120070829955956772) (lf 3277083) (lf 3277083))) (node (node (lf 3288473609) (lf 7822194189957278826520) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 128657491673142) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 128653061914648) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 105560633278528) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070927) (lf 7969669054559328321544) (lf 14967070927) (lf 14967070927)) (lf 774704906874748956)) (node (node (lf 1279038238836817932) (lf 1053965468576776220) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197630113) (lf 16443064362) (lf 141300197630113) (lf 141300197630113)) (node (lf 202317723467824) (lf 882806691967041556) (lf 202317723467824) (lf 202317723467824)) (lf 98965107015732))) (node (node (node (lf 352267) (lf 123159932829707) (lf 352267) (lf 352267)) (node (lf 10773348927598900822020) (lf 8265006135112823734324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323595) (lf 1103469879971020826) (lf 130306155323595) (lf 130306155323595)) (node (lf 3162411) (lf 936853188446388286) (lf 3162411) (lf 3162411))) (node (node (lf 1812127763) (lf 810731503327019032) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 1008918479200059468) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109380) (lf 1103489672657010736) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3506533)) (node (node (lf 18143619751945) (lf 7527082315773431414812) (lf 18143619751945) (lf 18143619751945)) (node (lf 855784546461073558) (lf 1053965471798001740) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179345) (lf 936849886690279432) (lf 123710025179345) (lf 123710025179345)) (lf 128653330538524)) (node (node (lf 6375596059) (lf 810742497637990444) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 87970057289736) (lf 14161633475) (lf 14161633475)) (node (lf 2007277) (lf 7969714098252183502870) (lf 2007277) (lf 2007277)) (lf 128655075401782))))))
set_option maxRecDepth 524288 in
private def p25796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe03f82dd04ba19fa1fbc3f707ea17b238ac1ff0d911c3e1e183190d2318542ab860a807b036401e82e30d211c1e02481e91df11c16783842880e30164038467f85f619fa348c07b0d21109e02f84268e0707d477a46538936194a37dc2ff1dfd01b602c806c80df0164037406b80b201aa149c05d0525025603d8094857b01fc15e41b180fa06c20dac07d0369024603d8090884b017c212442980be10a214bc05d052d059602d816482c3016c0b0416380b6058a0afc05b02bd112e040844a889b0204226409380f6024a15fc07f057d06ce03e81b28def1c7437d46cd8e521b32342c7290d09198639486608c431c5431046e78e2a1b9a33ac7150ce91b263928f3c8c371c9430d46b78e4a1b2235ac6b70d691a8e35b86a28d1b1adc34646698d6e19a232cc6b70cb11bd637b86f48dbf1bdc36f46d38dee1b4a333c6f70ccd1bf638787048da31c3c36846eb8e1e1bf236dc72b0e051ab635686da8dd31c1c37546bb8e0e1ba2337c7070cdd187e393861e8ce71c9c35d46298e4e19ca008c6290021189631280108c47188c00846218c42004230fc61f0021186e30d801080d3037402c80688c8f01743234ed5810e3b52188c08706213b460438ed088c7022423140af810602ba055c08301550d962f8836486cf17c41b344658112119214dc06505350b6604382d885a3021c16842d3810e0b4a16ac08705a90b5e04382d68a0317bc280416f80c605ba054c0830151029e04180a6815b020c05645078bde141a281c5ef0a0513fe2f784fe8a0b17bc28243638be20d8a1b4c5f106d10d862f883609d2f021474b41c9810a07220e3c085038d3cbe0c88f2e9d7317c475c4e9180ca3a427a7c6150c013cae18c8f189e03061411540699e5601a20c6c20900c6063478040718aea01c27a6c595005d1a2638786889df303ac04180a9014e094477c824e9e970bfc07183c7064d19fe33f82be9df3186474d46ed89c6152a355c4e30a911aa62e282f48cf31bb435543a9860a01740fe83a91df219e438a86a88cb71c9432d4f2180f60364171803d012119f60088f210cf93a9601584208c93021c752429580ba0a5205ac64901693d2629d85929e8f03dc25680d09e8b16042894f438d7a18ca7a0c7130d6e1ad41e846c187120dda323c3031df1190e043830b01a1119e044846688d302d432186470e4a1c5431986c11e821092116c08908d101c60388f1304593d06004806c800b0db40024f3f816a190c392863300d93cf632180b49e6701647994f3b8c6e1a4a79cc1791e6f037479ac05900e13cce01b80689dff0f1c19546538ae61322002c059000a1bb433e82930016001c77f400580b218ec32980049e63073c1154645802202d4322861e8d071bb43414f2f82020dd2363c6ad0d8d3cb679383d09e573c4c1144f298c6e190215dc07f05753c9e38d86b09e4b3c8c47e8a9f023a262a791cf230236047c4e94f23927e048c4684f218dda1892317c62f0dbd3c7e76485788e371c7438d464b8c9602d236ec7290db93afe25b85168cff19fc75f83269e3b0a741bb4f1b848a0f92386c0eb0e193c6625780d08c3b03a430e437580c608541ba816e9e2f1c9433f4f158e2a19e2789c66d0c6f1c5431b4f1182f208a2787c0f50b0e095a786c3530d8b3bb42fa463f8e4e18fa347c68f065119de12283e68c4f036417183288c3b020c02280a6884f19dc33e861d0c4e18cc36284269e17191c05a4427884e01b2784c7150d813c1e33e86ed0d890016034800502bd1a4604883270c7e1c9c34846978c4e1a5a213c009084d1c3604181e90e19193e392864e9deb016c01b80dd02f201a405a8ef50c65197e383865e9e0b1c9433b46bd8e4a1af2322c7270c8919ae335822a9e07038c11480b51dea19aa0e5c08503953c06080816e9dff057c034864f0e4a18ca326c7270c993bf60718ef69df7021c77d4eb581123ad277dc31305a9073604281cc9df3097c14941cd8212073277bc3270d1f02d43478ef58e4a190a386c049014d18b6316870c9de702140e646a78bde106427f46318c621a9a317c62f0e413bc6110857886f705ac1bd4eef880a124a776c7190d371ca434d4ee98be23ba2315c71b0c561ac41e44eeb86360f22774c33d06c53b9e132802e9dcb08941e546a58e561a92771c22307953b862f784db0a5a04f4280469d8d3a0f2c31586b08caf18bc32b4edf848a164a76ec39b073a0d2c1694edb8cc63b6638e869c9daf00a401585989dab09ac18a82d29da717843004ed186260b42188c31105a53b3e20880110d721c9430d4ecd8b863b2e22c848a9d931c6c38e86f084c7098c130839e9d8f0e6c1cf808704c20c4c1694ec587620e6a756c3f91d593b0e04484b107f211a2760c5f107160d8275fc7250d1d3af630b86009d7702fc06682508ca31c1c3284eb9867e0d8275bc0c3019200ba132c26304ca17b275ac4b308d106560788209032a093a759c4b901a13ac6080814e84b302e4062825484a7096405d82529d5f032c12a46d7898a1af439286d69d5b022425884628b07160c3004eab8c32180223ec08907e611f425584629d5314842fb4ea78bc61802752c31505a93a8e2fa8ea18b3a3a7e38c86f98e521be274ec5e31d37171c3004e99899e135c0684e97821e072274ac4df09c200ba749c3210bbd3a4613383110535) (q (ReplayFast.packedGroup 6 0x392a14ac427052942d62f385eb04d942ce086810503d542c61a2839a9e0f0c1c14a44c5898a1b6678386d8a15f120c856c3f308c5100627284010bd942ae228855ea15308947e450a7849a13542c850a583da07c40818ef2a14712d42d8840108c910c62ab86150a52162c26d850f086213fa850d0a12146233408f89cea147046c091893aa14323e44c3811d15351cc6398874302461ce23b1d0a10ec6047c3b850a1823a046c3e6509f9ffe1c6284ec4db0bd91b8637086a306ad426e1d99056a12f425c84cc6eb0b393bb67768356a12f1a7c1ab50958bfa3c6a849c20b205142460f681eb009202aa847c459092142361a1813706cd422e2e380a505e93a9600b8ea4a11314dc8025087809a02ba842c26f0b39420e37b870aa00f401c3805081850e0da283fc54d0af541f61d1860ca0f7044c2794d9d811202142a34d97a0f636742368d96a0f711bc2388e1ea0f3092c1f3507789a2164a833c0890106170c83350758a9a172c30850738816166a838c6df09e141be20584f0a0db14cc288506b8a3e41a608f9060a0cf13442475063824641861aa86a310631c8c2fb48198a6a13fa3dfc11b06a91db63b688308eeb020c04287748edb008c00a839107161d043df9061029a1db408d83550d421a8c36f87231d522064831881120cb14a47f750638a3e13ca830c7bf0e82020c042905b048a206475487190d360d5408981eea0bf022404285550a8d1dd612281ec8ecf17a41b347478112021482c47358e6a1d9c39e81230e8d1d9e08e811b0fa11cd639a8767023e1dd282ec3550d461b8282dc083010a07b282cc4dd0a91415e30b860ea0ab021c041833305e9414e14382f68c630dc42fb86310e4541462f88600a09f3f7c279504d8aae163a355c089010a1aaa825c083010a08fc0f650498c5e13ca750cea10be5411e04480850d56205a134c26904d617b2822c5ed04d60e7a821c0f709b1410602e825b0c35128604084a10d913a36277846d16d1395612d827c9ca7394c2b785751ca9394e74685731ca540fe10580d0a07b03cc81dc20d01a13a7e2d08e9f0be940d6216802ea05f018c81a4fa189b63e827bcd02901a202141cf470f872640bc105824f0be2095c38783a304360ab41b38f2f03c60e7c04385570c2a182c7e686011ef216b428c8b511f922ee281cc5db0c5a1c7a817c33f205d40de2e085c308c53de61dd85570c16162c28a84af1ef140d60338514896f12dc3055033806611bc0495031809e054a817c20b07861c3c05e8256a05b07ec07f81b0a0570c341e14f299e5202427a8c0411ea140a6043831301a1409e2e185ba890f121c26c5025821a3bca15dc61f0c69097e12f82baa04718543055021866e171c04e82f484bb0bec12e82dd0575407e2eb832aa03b08441cb8313078511ee047847b1f3a077a80dced90d61406605281f09ec3092c7b050178df2167280ac13b06c5404e143836082af040c0e3415182ae005c0a8501189ba1a9a807c55308c9403626e84fea01703bc26c4f618b26163c1f38f6107c5402607780aaa00f1a8c1a9500589ba1402801c40508f1400619f839e9fff1be42cd4ffd881611e27fdc4dd0a093fe603d807f1f813fde19f83669feb0e341b44ff3837e07ba7f8c07703593fbe26d85009fdb0b241cf4feb8a9a15127f4c24507c53f9e22c85429fcb06fc2a24fe38afa3f8676485f69fbf1b7c39085f69fbb1c642fb4fdb8dde1b742794fd9844a15f27ebc4050b353f560a385049fa7146c27984f1022610140f88493043612ec2be4fd189ba150a7e7c1bf1f9b138c2a24fcb8aae16427e4c5f71f8f3c9c1e54233848608cc0684fc58976086c2c84fc382920d9a7e0c32105c93efe18c85d49f7b048c0ef4fbb843607727dcc6d50d1a0b9a7dbc3a307953ed616485ba9f6715843074fb185920e627d7c08100f63eaa7d6c33307c13e8e7d186629f5712fc23b4fa98636086c1f24fa780fa01ec7d2c22303b93e8e38d85f69f4305242804f9f80fa020403d81d908ee3e7636886649c6b020c07580d09c3701340544df388ce08b41f984929bdb37b40fd8e1a9bdb37cc6f682031c6937ce10081fd040a37ca7b3c0f51ecd386e0ff81fd1c3510a62148f9b9e8601b27ccc1d70121011602280a89f2f0c3c25785d49f2b02142ad855501a200740e4455f8abe3e4e27185429f23083c08481c69f1f171c248453d8a7a3a5a7c6c53b0b193e2e1e381f700d1057e100836d02bd3e2627185510a85043e0e381cb021e150a7c3c63300d93e1605281ec9f0700dc0364f4d8b2e3d327c0c5990bd93dfe2ab858a87f70ff41fd85ec8d8f1b1c2124f7d856236b21efc3df0c013dee26d84fe9deb0bbc77a4f7980ce03427bbc33d06c13dd624d86c89ee7018c10a80d09ee3161412b4f6f8c2a155c3074f6d8d5a13227b5c1910299085e10b816e9ed3170c2df4f678b0a09527b2c6170c193d8e0fe81b0875f0ebc0684f61861a08647a34f5f84323aca7aec14f02ae04141b04f5b8a56136c3534f5987d61092795c21500c63caa759c3191d653c4e2ba8f3504573c4c1154f578ca2188a335c6c90cd53d56014828e9ea704cc141802e9ea313bc0934f3d84ca0a3a783c63700d93bfe2f883929df30f0c18c860a9deb121c055472b8b8a0bca394c2150e4f04040b747258b86180238ec1fb02c1) (ReplayFast.packedGroup 6 0x20403d84cf08ee12ec23c84051f5e0d642e285fd00fa01fc29485930a0e13fc106870d09ba44046d185af1b411bde267887f0dee39cc2e28f9d06b2020403d8da91f3e11e420282130a7a155439681c90816040c28288629f3f1b543468ff921293e767d786d50cd21a347d38ff90ec139ce37b887f099e1e0444585551ce51bde37b88278b8a01f403d807f1116209c0df8c8505da30a237bc87f099e1bdc3da8ff90d161b4c44587339f5e16b237bc87f0dee3fe46d487a9037e1cca37bc4cf0d0e1a2c37b86d31f5e0d642aa87a9110a3b6613b859c9b5301f4040807f192616bc642487f899e20fc2e28ed90d161b4c7d788390b5b15541ac41d988f607642d6887f099e17f4040807b1b523a5e36a868d1d2d36a67d7847706b212ec88f45ad9b5217f4040807f0c1616ac2d68cf89db301ec03f87951b2220ea6d4c4cf0f0220fc6d48e7386b23ebc7ce8fa69b53133c2fe807d010201ec297858b0b1e12ec10d84771f3a077243fcfcf099e11ac43f8359111617f403e808100f601fc73984bb0b223b642d585ad1b5207947184ed98bfa182a739c5fd0c16171403c807d010201ec03f85ab0b5a174c2e88e731b5238c480480ef036e004c068487f899e11ac2fe856d097e222c30585ad010201ec03f85ab0ba239cc8058da883b311ec26785fd03b20d647d786d50d1a21fc74bc7330b8a209a43fc3b10c1d1cce03d807f08fb20746c8879283b311ec26785fd00fa020403d852f0b16163c25d821b01ea08e4122824b08ee1b54334873310fe07640ee878083b3020403d84cf097611dc36a868d0cd211ac03e807f0b8a02b423e811303b21df43b08d9184ee0b9a23ec07d010201ec2808507200a3a5c23e8da28e6711ac23d84ed02a23b642e280ad1b16047c09187329b17020403d807f1b1616bc6c84ed98f023c8c7cf47ad8f5a1ec243fc4cf0bfa01f4040807b00fe21c42e287a110d209dc173868b0cce1b4c23b84bb0b22086c12281dd0ee51eb62e288a286b3133c040807b00fe226c2e287ad113209dc17386870d163b643698479080a102c432887f0a0a044c1ac487f89ba21fa890c5350b1542562aa87a8a0531c6c2fa4eb3848a16423b2c1bf220d1cee16080d08e5b1cb444c44cf899e213c2e188a28e5b155444244cf8e26133c2e285c710a91c4e03f807b04ee0b9c34386cf9db20d4a267c7990b861ed21bbc34506ed11ee23d91230f8d11ee89087d700fa020403d84770d9e1c6c3f385c50f1e133c3ee87130a321fcc290851b0e761f3c2718fef027a13fc0898765080a11ea389c5f90fe5133e29787130fda1f8489087e70b8a1e3c19087c10fae17f403e84cf0f9e102c2aa858f0496091439d8765023a11ea267c7130fda17143c783210f8211ac3eb831b0e5a17f403c807d09ba401427f811300a2101420a847b0eca04d41229095005e164c2c782190b2e135c26790911d6640a429f85c0a2431fb489187c7097e44843ee51238b861f9a890c4bb0fae17f42a8911f8a5e162a88ec53520191c4e3f687e700f601fc2e2878f0e260b9288dc5190be51c4e2e187c70fc2020403d868b0d1a1b4c38985df097e1f7423c840508161f3c29a84ff09ba1f5a88cc3b30c19445e2998514a22b0f6412a5037a06e16ea889c0df05293e2e0bf80351f15444619f839aa21f03bc0564429896a0c542da85d4852b10a414a510d89c61584287510b8ac23f32884c6150c1d440e019910281d3096c1828292808b03a4022510789ba1512882c21302ad112e28d8ea086230fb4236844a84cf099c188510381aa3ca4035510183c63a5a1bac10906e943fe2e1859508ae16e287ec2c905e543ee11e90f98c2e0f8a87bc2eb21eb013405340ff80fa03fc0fd8644a1e7032405c806700c20084009842109b2111a878d09f0be93c1e2d18f06a173032406390b8a1d707940544e47a1d61c82317c62f0bed0f761ee8e46a1df18ac2fc50ed8a7e0722875c6f50af9433637590cc8b0f161c8734f1581f6058233acf270bf100f6171825b05fa00f487583c50c8219d478a8e5505260d441b58392a1d70b8c04850e986420f42873c585205d00161008004a1cb019c658425f8606097a871c03b03aa049a387c3d50e1d43861ed8600a1bf096c149462f8c5e13c286ec54d205d20ce419832110e9210e45d83211085436e2ab902e8d8b1b141aa50b1837e42c2115c22b1e65435e86b85f8a1b31a6c1aa50d78e321b7427b50cd8e3e17ca002c3050009391e06280b92199383e70781791c8d435684f85f8a177019c031852d2175434e22c85b8a1a3171c0528492a19f0db41e550cd8346095a78fcf1f0bf1432e2f58516a1931ee43f882771155431e38c90c58d360d4a861c5ef0c01430613b85a0a17f031405c817104ae371a214c00f000e10a279dc6730c69371e03180611b8d36d631986bd0849361e803859c9b0b019c0308d870b4636126abcf3b06513536032806300c235346ab81831b693536032806102fa05dc6a650bd80ce018c85dc4db0a2542e62e185d4a16f36040bd8d5a9b8f371c85b8d4f00c601840b98d5aa16f018c6e380611ac5371e6e3817902fe36da6e3cdc702ea37da725c7491c9306fc0f5476387620f92398c7630e61384e032806307720d141bf4e1180ce018c0308e111afa05e4724442780c601847098d7f02f2))) (q (q (ReplayFast.packedGroup 6 0xd527aac04f1ea9472e190919aa08b41148a551c9a02e1c227a0cf410bbd471e25c860ea38b10648bb51c38ad210bc28a44d38996134a8e0d1951761401e8038a48a37f46545a85059837e41628dec1bf231146ee2e48600a37307ac0f691b78092054a7ecc4bf1fb1410e82180f7019e0cea8dac4e5085a100a8d9c33f23630e3c80a51af89ca17b28d6d197235701340f751a98642176a76ec3b11db9469e27185eca34b12cc23251a38e3e1bf42d351a1897615342bb519f8a9a183a8cec3910359466e11283d0a333153477a519783d607bc07580aaa32b15847e75193a2162ee28c8c3210c55463e228848aa31b46141cc42cb803e09b416580d0a3170214012914aa31345fc1cd820b03d5416e1cd839d010e4612060c085010e0e7205bc0b70182095c82d51878376452a8c2c34b069a00ba8c1c085010607ba76ec39d010e3b728c0c3b107c5210e42187b8a2ff07ac0f780eb04ad08b61168490a2fb0c841e4517b8ac21d9276ec61707623b741ce9179862a18328bbc13d22eb14e4283517384820f928b8c11320c145be34386b107920f441d1821b073207c415c808b05c945b61d18610a2d70d141dc839aa2d30d141dc8398a2cf048c1aa51658b5a07828b1c5cb0bb511de25f808f08ed420e86090831d2545861378f0ca2bf141427f811322bb1464830515b84ee3a7a8acc1e30391455e0b78516a2ab088c2bc515382263fba8a8c7bf11cd453e11081daa29b44bc528426784ce0e628a5c39f07360c4c16951498446394a8a3c5e9073145161a28784a287046c2d681dea283044c1aa513f811e3e9289ec1130a0944ee29c8500a2731374029804f0a0918ae31585f487430d141d05129863644a2838d0710dfd44de08f84f2a26b102c7ff513380520b4a27bc4f70dfd44c61de860e8db71b6c38b4fb784363eda897c2771d453bae1d18eeaa25b138c28745418a8217b2895c2771e0144a610d83d0a24f088c10f88f6a24b09dc6c35099a1321a7a803c277200e167a891c04b015d447e13b83529ba7044c82746df8a36413a27bc6df09ed370e13783529b27370c6e981d31b25446627581c50a893a2e1aa8e8b0d41445620590f0a2030fe42588464a1fb0e6410881c8a1ef088c10f894e9ddb3bb42fb422d845a12ac2494da39b4626d2468c22311a143b61c3837ca1c7040c0a650c78226368284ec02b0036054a84ac0a5209941760148ef2a0af146c2fc504d9f3a17d2269c4d301a13ee60108fb8a03f1394017501b9e5a17ca7fcc405097643427e9c22f01a13ee6064822c9f3f0ee43094f9d8e321c8436e86f51fa53e6630b860a89eb13d436f86fe9f2b14c42874f678bce143a7a9c3791e4f083c789c10903913c0686385f88d3b1a741aa4ef58762415a76dc7190be93b560918e9784460782745c6df09e91b8637084f29cab048c72a4e73805e0d3472fc4e70bd93976091811f11893956111835520360f42729c3d11ca33c9c2fa4e318a3613da716c33705f1106e20d84929bd3146c8314dd1840e0342465c11f0246232a6d4c519205d368e11089229b43088c0ed4d8b844a23026a0c22316cd33e6091905d09ed334e19a82f88ae715cc2b78575197932e628c8cb90ade15d472984ef1ba132e66698e8b0ae239422b9ccb90ae63502669c4ef1bd215c46e64c978a36147448044c581c21312623c521215130d61458f5298530384789407181c201c2459c0e7203d223e06e8f0090ff084c7ca487781e64452413c5c521f91ede07e90e28f0b17bc84e448781de121a3b9c0371ca91d4e30a904c8df700ec7cc465381ca194a379c0e30df50c4624b83108dab084c876458981da43da1eec58907b91a361068f668b5f03bc77a453d8c2e4462267c33f073111ee109853c86b316cc76a42638b5e121417686d50ea602aa0ecc08100f6098c62382630d1a0764454847b099e020403f85c50f6e09dc415846b00fa0d647188e5d009602bc0df888e86b3098c34681d9115211ec04085c50f6e09dc41582cf0de6334a131c68d00f601fc2d78c350d1a16bc0ec88a908f6133c03d808100fe17143db827705ce1a2c3698479081621dc415807d06b2223c29f8e2d04c61bce025828e86b3020403d84cf00fe1edc173868b0da611dc25d882b0cce11ac37983590ee61ccc447477380fa01ec03f8785015e077402585731cbd119e233846509ba0fcc28247538032006c16980cf08c90a562d182948e8b06fc2a34733837e15142f5839e8def14ac7bd46f38bfa448236ac0bd017e0b4c01684648d1b0764459466989720c5406845ad9db60d520ecc47b03b21a3437b86d10de61b54334854d11161ccc3c085ad0de61534267846b00fa01ec25f857b0436209c3b98c29212203bc64b4733899e01f403d81df0226048c08d88710ea6137428090890a320d64396c4bf0aed1bde4458733099d1a360ec847b099e020403d807f0b8a1bdc3d488850e5a09dc20582e70d1a11e237bc47b03b236a42e286f7099e11ac2fe808100f601fc29f877319f2311c3a280ad1d2e03ac076839707c91cb62e2807b00fe1ea4442886304ee3ee4396468d8d1a1b523b9c4cf037e155474b8faf06b11d162fe847b099e076437b807b010211e47d7835908ee12ec396887f0b8a11ac0a8852f0b2609340568d8b2142102c3b9811b0e8921fe1258f488e5b) (ReplayFast.packedGroup 6 0x1c12435c70b0bbd1e8e3e887a304ee21aa6bbd0b7030a05e470a4d599ab206140bc8e0c9ab335640bd8d76a4db08441cb810e8dcf07d40bc80688cdb19b43738522a4d71aec2914f6b82023daa934c08f11d5499e10981c69cfb01fc17d82dd1ded399e733836d1cf94996078820904ad45fe8bf820903d5498e02381529eaf12a424e857686e7016c02e837282c30dcc0b0805b1ead498622c8548a4bf15542a24643875a133c32183e09aaf037c6ab806c898f125c263436fa40200bc097836282c30dbc1b9820102c1497692c88e30a36237a92dca4114a6147447552598a42147c51c52579d2a13fa92ac4610a85494e2738512a4a30e047bb500b8902402a7c9c5611f25444e17e9112a49f2d5c91c8b44a49b0b34160834a9e7f016479f449f894a3d621f7c49f07de1092447c57103f2223a925c1090da912ae2558481221e02a400d804b104e11920b2c20302c949261f584ef0821467e10d83d7233e15e2923c0df00d93b2622384bb0bea3b242bd5245837e17ac1cd524381ce0f42920c4a704b61c1289dc13d227548fe290922ea47b032406385ab0ba948ee20284bb088d48e628d8f1ea46f08f4916c391035521f643e922980ce018c820c4e32081460629590bca083158428b4f87806e41047c342bb857601b227cc5ef0bda13e41b3508f9f6a0b248a34fb58b8a3ed233ec25b0cfa03a2459c301116540a630b91809ec302947c74eb38c323aca37dc5c3211d035e06b86fa807b035401e4f078c323d82115c0dd04551c162d187051e0d01ae01c806a866f0cdc19780d0846708cc3ff8f9715bd3efe30a8fca9f2f185491447ff8ffe3c663488fbf1edd1ffe25786908ffb3e5c308470ba0521c2a358c0f51e3108ce57482330d622662119c557221218543058319245a2b441d1821b0ffe1ff491b82328d63155c884820b0c2a182c18c922d15a20e8c10d87ff0ffa1ac4483824901a248de257858b0a323f22358cad1039e086c0b8824f079603d4358858b0e36446a916c557245a442291ac60d062a119c1ce810d039148ce126922aa46314dc2804fc79f8e17d2917c11b20c148b61d88acca07b0c3c81e522b876e0ed406852298aaa1642913c07702d6379629981a89b0337946c081751c2938b604c8e2ca44b020c0448490a447021404485489cbf47fc72f52218abe034290fc24503e148762a185490abe084c0684199a30a066290dd183027a02da0ccce95033200ba90cc10703dd485e1038ef2a42b07c40f681032061484e0288152a34b1aac8d2802ea42300bc0dd905aa41f14845b5520d810a021c1cf505da0ba0b42905cef303d936ee0448dbaa41306ec09981ee875f06f41d75207867e0d8a6ffc20f021205ba6e7c2111de536ee1f9802e9aa7357c6e78d5302f236ea6b5c51b1219357e6b58d5f02fe37fa6b5c17302ea35aa8d2c4eb037a481c8d28548a40f150c2a28465037a3ada902c1b90a8906668fd8135037604440f581992311480e099802ea4030d041a1802ea3ff0d1c8ff45098a1217b28ffc349005d47f60a48368a3f73a5401781350a0108be0f881ef045e3bca8fcc0a5091d47de09d8368a3eb041408385eca3e702fc06682569fa708ec7e951f18216144a8f7c09903d947ae11980d1013242921d7c4eb0a890eb61d683aea31706dc1ce4eb58026008403080670842111a6f9c48f1be6113c75a4755a2de0d2c21887550a320d2c2ab8f6f0ea640bc1de83bb047e47ac8bcc02322f11d5628c834b067e462c44486150aae3dfc3aa902f089547b628982170a1d403e0df85488ecb0d2c26e81bf229600b43b2900f0a9147ae30a844b230f162c2c9855b046545be1a5843122dd45c623684c4a2df0d2c8a691d722de0cfc8c39171155145be8c38bb7230e475c8f58b8d22de29228f5d18716a147a68ef8360a2df0c842fb87190e3633248b751e7880a43c28f1c3b91edd476e2e58690a30f3f3c1a550778a5e41da8bdc531047e1d4a8bcc01502a6460a8a6c3b11edd3dfe30a8f7e9f9f15447e7507b847e1c3a664c6dd20f522261de81b707351d561dd8399062a184226ac4d11e91119e1dd91790731112e26a84cd01a10d2e1a5844b22f62ec21a5c889067e0d2c559914d17890d2e444834d069617ac22584670a32140427f813d028e332429084150ea21d548c24cc9917222d420a802e88cf222422591871992119c8b8c8310d460d4c13b8a4888cf17ac0df8fe50a9212cc8b884669993461c5dc8a5904ee112c4448345067e0d2c2f581bf1fca152476e856508ce04f40a38393051e33228c3c889067e476a233c50503de120c2334889889622248bd8baca08b06fc1cd50078a9a18426e9c4170a092226822844b1112465426d915f080a401a444c44b208a2224770919513f623d42908dd2a08b112c2f784db230e4112133c3b904cd461e0df8bb89113112c0a483671d8e06fc8c3918b1112478a8f2c52b1fdd478e14582830be2477c74a83f70a0947862029176a3bf0a0c145802e8897112c8e051dd87f6145a225d195175a46542258a48a3b74654554444ba3aa475c28d844b232a374e8958aa88897475c225826f0a360cfc6e98366a3b315a430551d7a32a2ee28ead1951719474e2a685cb0c251a3e07385d706021a3a8e8d17301a1099e1a2826706ed461e0149186a39f02840f851cd823e)) (q (ReplayFast.packedGroup 6 0x323401a849b22e104962f185430bde32b46598e8d1969035e0e785e322023ab42a28f91104e2f64049c5190bf6164c2f785f10126034c54c8b9b172644bc51c40d38ae215d469f40938a3217ec2c981cf022617c42778123197233fc4fa8ab5064229fa01dc4830841000e0b880770002044c28c81ad007600d403786390d7618d431f86330d7a000c0f881a524fa018c2f182a5055a0ac40498d89041e3e440848f130a86153428680d301ae075c65783ef1965034e28c81130bc217942f785e3080a13bc02a84030a4a148c0178ec904da0b3c1118b46812717fc17c80350bde17c404984ef0a4a26044e7912f12d5024e06980d701aa024a06bcc41188a10cc1f78c428127024c79080d681a7334466683ef0866034a06bccff1a0610ec21983ef08de34da01dc11303e217bc2ff8bfd17e60ab415881d718020be460482e312e225dc4b5800b89de43c2001c0770226146400081ad034a05c401a806f0c6a18fc00180d71b12002c01d82ad05621434069cc43199e3c84680403b806a01bc31a864d01fa04947a886390cde044c0f885190bf6163c069800d086600ec62140d7822607c493e80630a32178c107924b1f220424287842f085a17842f28433054a0ab41588055086a03e4165802e81a734c44478cac80071124000811303e201dc28c81a50bc6108c001924b0a1d000e0b8803500de18d4326863f0002044c0f880770a3206b42fd8d89001603f409280031ea2164c25d80d301aa440c04984750da61bfc38890c113d23a4c4da40d388763102001c0011b1205c401a806f0c6a193403b81130a3206b431f800b01fa04940f8800309de003401d8c41185610ec0f98c29189100ee8818277055a2f6a006d28313d5002e63f8c27055a0ac406b8c8105c6321a001c03500de18d4326812701fa2f5a000c07702e2146408985e30b0a4a04942926b0016144c93e8167032e00046868c0d006a01bc31986350d7a19341f78d110966000c61d87b71912034c9254003896603ac805815f088d0006005926b0226146403b92850b0a13bc0068001000600240038035007600fc60b8c1517e6300421d80eb053e0aac60e82551806302424c81e505fa1c14073842517f2308478486091e1607f4608400d8a32178c0058513032e01dc0068c0c81a73f4c0f785e50bf614fc233822e801b13bc005926b0b0a01dc0b8851900de18cc31a86bd0c7e00342238d2d01ea12b434684d907de073c2358d2f2016310406a8092801b49ac2b485190016178c28981971a1a146403b8585001605c403786330d7a10ec31a863f0cb6178c28981970226489c93e926b250a4a042f785ff02be02f406980eb01e608ec0b181cd084211ac247924b001a312464a81d50125003624c8425001a2f5c5e981d50365193e2f88abb024627aa0e6c3ef07d20fcc21284991a71058e00c805305360ada0afc6330d7a0fbc089825501a2057c68885ef07e642b4210853f2355057e2f285fb02be120c0f7853f08ce07320afc6bd07de3442005c00b09de2f9a094c4331829002e0af803502be086c0b885ef0be201bc31a86390c9a18a435d85250bea1c6439186f90d6a058c5508a7b02522a6c2ce90e9001609f20b1c07702261464935850d0352489c0b8815f00de18e435d85250b0a17d439186b50e2e1a9438c869b0c6a1934319864f04361b8c2a6928517aa03ec0b1867b04023c5233dc21b0bde17fc1b880fb024e073c771825510ee0d4c92780eb04de09dc17c8a1a82bf01dc089851924d614340d49227043605c45fb8435054a0ab415880fb183a300c6008c0901ce19ec32886bb02be1c742928c1117f23f1c80e867f180919ee073825b05fa17bc2f8867b0d2a0a4c1b68c110c1230842eb8b9f154209dc19446e38bde2b5c5cd8b931686148c7e390f10dc61aec1d380410c9e18e478a806f17ed49ae28c807702e2178c2878511032e4a6c6068d1b086a00d40378d130c7215bc935529b89de4a625f3c43317cd4a662198d08a52f03cc17c45858a324a5c2c28f7ea52f14642fd858b0bc610d428752958bc6143a949c2370ab2163a0d3c1a5056a069a948c9e302462e6a947c5e3041a08242884b95972a148449e528d920209dc4ae528b8bde17c455189430236275a4a8c51b0a3e2542944c9d7023e263a39ac1130bde17c48c18734a50f146c28f8954a33b08f48ce52278712489a942c5e302d2144410681a4a50717bc4e7851b13b949f62f2927ca503178c93fc06300ce144a93ed20d208d49ee08f8962a4f3083477a5277841e15a42b080d11e260cd404c82f8a4eb185c82852738c2e0ecc7d6527187620f82882c549220a150a83ec3c90b9641f2866d0cd0b4149be1378ea29cbf397c017503d897240f24fac9f512ca088c4fe474588b21d128e3c56b0c1d38060fd81f303fe38026aec0591ab942de06f80e301ce35a26aec05b00be35727bbc4db02d6144a7b5c4db1fde13fc0288f6a9c1b014427f45418a820e7a36ac5c505920e741cc85e9021a1b542df4dc58206041c2a24dc187063dda14ac4a7052936fe06a806c9b7b471c2ea4d93862a0b626c6c6172456183a6c4cd8918fe075c6134d8983aa074461541d39b2636246c6825b1b7a363c6df81d31b9136f66e581d31b81363e2538e0c9b1b36f40e98dc49b1336346c48d8f1c2b129c12d8e0d87d6) (ReplayFast.packedGroup 6 0xe82117c0c1208d08ae0438085073a1db2114c087010a4002107c28723ed082609881670a5a06a20f9c54924ce150a0eac1d5058a46320eac02f038a416a0e8c4510aa6150a0e6c5c7065e0cdc2258451091d06b61648827032b0bdc07680a883030a1c17941638ac2182a0afc11506a904a62998ff0824f17bc2f88ac324f62ea2092c52f1efd048622985b8821317ec8ec80d081af0ec4823409381c2037c682407584b60d4a001c33723a10006000800309de024a000c00300021cd42778075023e035c28d85570ac2251206bc0930ac22532049c5190bc62f9c28740758a3217c464b80750fe2003455b40758be2147c04988f88007000439a85190bde17c4940800311e62a8c290800d1531000e0908003000217bc03a893b128644bc75188df04de0424486407581ae15b409085192502000439a85fb0bc605dc0c08183024a31c46538c0d087210fc1538075055e4994686850f1a12337c66383e107d649047af8d1c824b0ad45e8412181ae15b400180010bde17fc18d8121030214845d08ba9224a496c1998b4b07a23d0435784bb097e1be45b8859b014a3bba090c00101ae17bc49d894312820c6c89785f511be1c7c39183330c5a1ad448e85df0aea0f4206bc519250200042f780d712722e6c5c9818102420c6c2fa87190e461be435a83d116860ccc76c925c8243146494080d70bde00045cd89391726000c89792590bde2e4c5cd8ea304de2c2c084c5ef104e475206bc51900021cd4006cf6f0d223dfc3a98319251e1ac2005c2450b1d000e00087350a3217bc2f887310006002c006928b0a42042408d80d7139904262f785f10e621cd406b8a98801700042f785f12142002c47984ef0125035e7b78f7f07820efc74c400b8002002c091928b000617bc06b8939024617ec2f781090c1e158449b410987460ecc48e80f19ca23b8a06bc56d0002002c091812117c60ad429186bb0c7201bc5e8400b8bde17c485088c900162352001c0010be217bc850800309de003406b812321e2235206bc00d09de17bc2f880932141034e7b786911efe1d4c1da83b70d61024e2f890f1120100362f8851f023e04744c74003800217bc2f887310e6a146494580d3000623cc0bb85210302060c54c800d0bf617bc2f885e318e2329c60682a7056610e40ca80f119be0f840498a9c81a74a2c2f785f10e621cd428c85fb0bc623240bb85210302060c4e6800d18e2329c60682a7056610e40ca80f119be0f844e880939a1a143c7af85a31a3900362f88393056a2ff4126870f1edd000e5f180010be217bc850928b02360ab4158912f11be3c8c413890c800349f428c8001072201dc0899281035a091c2fd8003019e0cc491583e0800701dc28c8003022600041c881a9035a091c940820901a2178c2b4850e800710d400083910226146403b81a902e24a646068d1309de010403786390d76148c2b7850d1a35000628c811300ee00040d682ad000600d401f8c00800701dc28c81710002044c0d281ad24fa000c15282ad0562024c084812701a6111c2f7804d024a108406b800d0aea34dc60e81cd1e8601ba006c0770a3205c40008113034a06b493e8003054a0ab415880930212049c06984470bde0134092842107d217ec2c985f1001a04a45cd889f113a149c55b8bc10dca046430f82751b0d04a68788b1f232a2eaa006c00d21e2278a069c4330a1a04a46568ccd1a62034c0fc822a824f14642fd85930226069493e80630bde17fc2f8840509de111c28680d3139a2e6c5c98a99250a10bc8978a3916160bcc04c873a81a714642b980d31969042607784350876049c0208108824f30546568ce519fe34b406e82fd052a3e2c6998f2b1a3d04265f484ef01de0fac084846b090210440f986b900de1af41f78c18821304240378bfd18063004604825b1b1e038c6108f2b095e304426c81f7078e15b43368228821318cc31c86bd0d763d6429184950ada1362049c0770226146400081ad00060ac415682a5071206940b88093024e10ec0848caf195a2ff4277804100de18cc31c86bd0d76127c2918ec90a49042607781cf24fa018c2f085e50bc607440af846b099612042018163041e3e4408482cb005e00c40f9806f182a306460b81d507de1af435c41f38c6618d435e867303aa34b41f78d2e83ab13bc924841107da34d20b1cc8d17f2323c02092491e7601ba0afc0ef24fa17fc88780a905b60bcc0188163191a320c640825b02be01bc5fc415f8c6618ec35e869702be0fbc64884291b1e326a0b1c0ef00c6083c7c88f1309560b04910412780ee00040898519035a0e2400182ad0562024c0e781a524fa05c42f785ff088e013494a80d703a2049470d9087084202f416d82f3024e00d403786330c761af434b81cd02bf34046478f4b203a3482093c0630bfe49dc5fc412581ae11ac24181251812307460c8c17216e15d424c86d707dd049601a806f0c661af409283ef1a6e15d424b84c4824b34d469c85750932131206bc04d0bde32bc5fe803500de18cc35e83ef039a00ec6594093839e146408981a524fa018c2ff8433086a143406b846b091612c494281250126049c179809d0e763e42092ccbd195a2ff465a80410ae60492093c1d101a62fe464a8c99006a049624d84c481af073c2f180d70a863c9c09281d101a62fe46488c951932)))) (q (q (ReplayFast.packedGroup 6 0xfac60e4e4f8416471a726c533034938fe552851b152d230e53592271185387625a84628ea7155c30787531c37082c6104d4782f6351a70cc21f0b0a3522707c013003a01840aa81a89c0b0a04144802e9397272c49b812311e937de6fb88c311d937de08d811d14d50c663078f7f06321d4a68ec1230b5a3472551cdf72512047408d8aa29bef250c46a8123120136fe44e89d182261b124b1c9d112c536de28f920e9b6b11042454db1955e261c1118a80934b089410f89a4918736c44d0811f118536c6091811b1219363e06989a902462c3a6bdc4e30ac235ea178c2b71d220bc23f1c7e316b2277c10f89529b132554493822311a535065e38d4113e135ee7e68f910a21358e85185429a7f27a455c8b9f20c62f3269bc50b1f223f32602c1af1fd512de2b484b6828304c40a0802e863303d418c4ac18e4a358a149c3050525035e06b822e801b4a0400640dd83ea037255fc20d1ee1140e29c850280171864005424989ae092255ec4991eb103de07b8704841f0e3c1074ab3870e49ca554c0331b7d2a7e2968f76952307a4602468f877648d2121c4e3243903fe24e868e80b7016c07f4185848641ea038c18500e12a0e2b391309317186485348fd81d643aa468c04f1dcd1f9e0a6815100a240323f1c7e3044208944db47e391a224921e6c40b0a364352183c1431139034e55f806b9582034c5598d7b153e146c5548a73209e17cc08987190e421b7437a84f1080a36242be843f09762a4469b898b023a23f40358533197501ae69f8a8301a62acc5608d7b153e146c2f98abd209e29cc39086f51552044c6c4843f15221c6436e84f1080a15f425d8d371316047447e84c30af21f8c3f3853300d5068618f85cf0bb501ae25d84050be61c8c35a871f0dfa06842238c1f084601ac2d485a50c660c1c2eb870f079906860d08d189b1334fc54180d31566086c1118e49131535ee6bd88fd0a5a3d6c5548d818ac244348808fd09af72b040698ab31a7e2a0c11285210bf21c8437a843f1eb62a426bbc31b0976177a6b1ce9b0695356e1c38c298c2e30a269fcaa9193629ca69cc54d1e3d34de868834a9a6b137489d4503828210742814d33844a14742bc4d31a2d60d141dc8f5281a7155c0694d2fa07217d2069c61501a51fa608e904e81a714bc06947e587463f22069c7e50fd234bc0698a829a5f162c25d8d2f158239446984319895e0c62698cfb70b1d34be55f8611158234b62e5870a9a433dbc18c8690877f0efc3064d1d8246076a689ce4f1c3205e46c14d118ace151c1088612821f151c2a1810f0bce3bd47cf8613203a1702686cd0901a2159c6c64d098aca17447cc4d05a43a117c06885638ac64812681c513020247b2680c2cf04d933fe71f8e0502f235ba667c2b7062f0c5c14d438187660e02614cc290c1d04a609d812899730ec46148ef4995f091c63f4c9b8ac23bd264bc61724e132362e585d7191932462b08c8f89c63f9a646d07f0c25322613b9016990f3964730836d1c051c2e38585d898ff0ce41f34c458236047c4d84c4389ba1164882850498831444287816d206930a630b83e307c240f43064a9d9b2e387249ec0190052053a47dc35f2061071e0e3893d023a048c47d493d927a046c54e4c2781d602b2610cef90c1d307635c84991b6930660f6804903d5012e027804b03dd0fbe7cd83ee982f082c12a80bd0785305614c837a9823041c80f4c0982060722602c0eb009202a2601c5bf05ee12d48574c018b86434a5fec02d05a20b5c18a90fe97f30e3c8fb4bf78b8a0b2417b4bf3897e17625e9c14517a52fa60a28ff697cf48041b34bdb883e14121c2c33d070a04fc1b24bd78bf2061c32b872097ab0a1c6e04381867a49441c08f1d07c12f4e1468ff6849309247c64b958056006c0a649cb972a272c08d8a96972b047408f898292a325445ca49f5811212cc81d49d193e2046c56141839b0227446db81831ab527460be81771a9d26ee495892f0a3624d24c4c6191fd1233e2ca91ae8b2735dc2c9489d8a5a3fba447c4190a0d21de2e282c90b7d21ce37d8417005e165c167876c8f6f052c89c8ff68edb11647b4473b8b86171c1a5471d81de029a103c20720ba481c08191588e23171c8fc470f893608143644319863240fa382c30f06751ba60728f748dcb00e435c46e380b211a212ec03700da18cc78b825c898f00e426346db8b8a0be2149c36d0525153e05a86e90a9d16ce2d985ec8db312741848f0a81d30db407446d781c23cfa35cc0e100d91a567a285168d1b02640f8467f86c23ba4027814e8cf7147c2908b928ce72d5c28d8b448cdb17d436d85a88b2739346b1817d1bed16160be8183030a36c22b9ccd5199a11cc61740dd81ba3c422b8cb4b1376048c543456fa4ba496a2a9c5530ade25ac08f89648adf046c08e89f88aa7237c45f812311ad15167078d7a8a4b2f1428e8ba6898f038436c84c68a471e0c43981230fd114360298420807701342f783f30075131e23684c68963070c88844ab873e08441cc4237846e163a0e3c8cf13a2047c4c4410d821a071a24fc1492305120e09d91828903023c8b2443f897e15f221cc083010e414a208c5350a0108ae1ea822a87db020c04386a88783101437b43a187663dba197c229208d0b2e13782f0855f020c042823d03d908ee04380850772) (q (ReplayFast.packedGroup 6 0x1dc43c387510e62413a3a8c1d30a56069c00e8013029e06ac3b4874f855a3fda2c1c06700c232c43718bfe84fb0a1c7e141d383a622bc13e81a70e9e20dc05c806300c240bc2a68abf217a155c436887d12a208942bc8d5f1fb509f60e9806700c2111c202902f034e1d3c06280b900c6018485e855710da095c4a88d5f21ad074e0e981a7035620dc033806300c21d6445582b11176160c3dc884304f9160e0e981ab055a0ac42c18751205e42f42ab8f5282ef018c03085851aaa05dc6a447518172004c05486db1169160e0d38759106e031405c801d002638c412787870b063d6c0a7458380c601844478d5310f2047470c427d8b0635647a086af09761be47eb844683a7074c0d3874b03a6229c0d585f50e461ad4158858304fa1eba2c1c83700c601841908d5921d109f60d582ad034e031405c90bd10ce147c13e8583049e38c48738eb48b07185444185550b1d09f60d380c50172018c030801d0026095c7a9814f1aa5074e0d5806700c217d438c86f903a609f42c191e7088e0ac415687510bfa20a42f881a7003a004c7fb90bd10ea053c839885909a22b023a8c5f50e32160c37c87511052069c00e80131fee42f443a814f0ee6147c8b74773867e069c00e801310ea053c8398859111a414482286070e891d460c08829059222c22c1c5f50e321be42c190730b3610143a845838bea1c8c35a91e7034e06ac1c9806700c2111c3f58859225e13442c147519ef621d213ec1a70ead074e41b81ab0bea1c6437c81a700ce01842ce859b04de010c20281d307260d446f2831b064a0c8422384bb0e16172c2e6827d104a1cdc3a888270e7d09f62e5883300da18cc31a86bd0c5209f43b9800f084a19b2419c06500c236146b848258a423e6a0e9c837035617d438c86f90b3610142ce87230d6a019c0308de5088e0c8425d83830e16172c2c18e1303a5160e06480b900ce0194031887d09b24a04289902f0bd60dfc30383a31d36069c41b8ee50e6d074e0338061088e069c05c801d002613440e985ef201a38940a686150c162afc41980ab0b0617144124833818a42920e9c013034e00740a980c50172019c03286150c162afc2aa8ef303d61cc405481d30ed1164e74f88a0834f06ac1568833034e33240d5883700c6018400e8013071e214c3b88155034a164c29d822310f9214e0d5838f00c6018429c81a50226214c3f888ab06aa1a7c375859b1126101480648538bea1c6437c869b06aa1f7c2cd8405201a1f52419c1a70356031405c821b0346067412a8833200a48c471284050bd6031400e81c9112620dc7e383a321e20e6c40d4833843633242c9c879106e17d4391880d0d6a0f4418d8833104e21ba0d3c853034e332441b806300c2164c7268539027a069410d8e529c9b1f342fa883700c6018438c87230d361ad41aa83d10226086c72641a79992069c770883390661e7a0d3c1ab071e069c429ccc910f234d444941a7863638c4664883700c617d438c871f0e421a6c31686f520020d547f881130a32214c0d38fe9043608fc4268fc710fa0e8c6468bf2a0031f7c3e691e121e13fc62fa87210dea1c6434d8e3100c60d5408988531fd2219c4268539034e086c11f843f10f93fa6878840522ee3f7e43788271019214e43a88a70a72479c283480990a6209c4044f53a1e638c605285c705f133267f5853319913796033806121e248ec4354cc980ce018c88b854d00c601842ab887d0a3648e42fb821b0e3233240d247499fd23f1a2c9c38f0355096628d8fdf1c6106ae2c98749035646043a141ab9bca06ac12c8749018a02e429988611ea60954089813b0d8a1f320d5c0c50172018c03085391ea606ac09e82549bcb379412cc74910f20184031853903563d4c09e843104b1379629d806100c606ac6f28fe987463dba6f2c83704363f1a430c06300c214cc0d547498b26018c030886102263794914874890c3164c4308feb1fa340bc36f855710f9218628c8533209e1d622c9c59302e2018c030801d002646040a981830a5e42fa34ac5eb0d29164e7e88593245221822c9cfeb1fd2371c089806300c23f342c94feba452224a7f4c0c5017205c412b852f21b53f460b880c50172018c0308fd104ae093c29a814903053f4603180610a56164a7e6c519209d3ede0a485050bd60d8a2a2c06300c215127cdc69110f93e3660085e71fcd20de91488369eff09048f74f77859e0e7a7bac05123553dc62e282c91fda0e742f285e90c0218147da4cb98762030465c4f5fa45630a2657c391195d3d4e030806303513d461378ea09ba302146e84e5f8bf60f9a715cf990785389629a85069c033a542824d9ba35e397a6cbc5ed153b13ac274802e83eb365c54e8d9b08e638920acc15903ea38041018e2a9d1f126424e84971d1d3d2e24e85d709913d1607983d706750c6630a83189e8721dc25a8fb49e7708844d64f2b8b8a165c16385ba8e2b0b243544111838a13ac0884669810e19a21cac07d0e29098e1318600821b08441ca810c9e4f16542cb81409e3b3b348d08fe69e2b0ec41cc45c18b2a11842e04f138c1a40f430742fb80fe0bec7854f118c2e1d8a784c5eb09be13848ef8fc289ef102c27b90729ddf43d42454ee78a72223a76cc53920213b2625f85de82d705ac1c483789d5b136c44e852d153e05041f884fe9d1b) (ReplayFast.packedGroup 6 0x1674433400f8352003c003861900ce018c1c583e704b2080434a836284b3001c30c83e12242182434841a9801e09fc003806700ca01841748447080a0e2c15b826f217a21f487981a904b21d0c43385212199096628d862e8353001c1c5887d00c601840d4922d0226086c12c88671d4236a42a6887d000e3c7c28d886f0b8649d2174c52b00c21464007827f000e0194174838b056e49bc43342e984fe003c43e85f30e321b74003861705fe0f9c10d8f1f0a9a06ac17484f285ff0e2c00342e982260d8a007c27f001e17d438c86dd05d2146429587cd09e210143ef840b0f8a034c76687d485d3019c0308447080a43c43ef42979d461fea007c27f001e0a5c0308067088e17d438c869b05d20c1420c82ff1c620e5613790c485ff001c03280610026007c14782b707220bfc88f879f0a3e1cda174c2e9060b460475a42e980c2019c22384050bea1c6434d86f9000e0194009801f08320ba414782b70722166c17fc30510cd0ba603380651c621c44845826f055a10a42c98e851cd6168c744400f84fe17d438c85190a561a6c37c843d001e219c88f859d0f3e09bc7ef400f8bea1c6414b869b0df2001c03280610026007c00782e921a20a3c15b839105fe0c168e6874a85ff447c3d38ecd0f650ba6426859d223e09bc4048796801f001c89a82e904de0ab464b800e85d3001c0328061056e0e44834874a852f17d438c869b052e17d438c869b0ef6447c3af8ea304de1dfc4138768852f0d4c3df916704de4604003806500c21d0c1c882b684ff098c455827f04de43244168827116909fe1318d870fe1095e12b800684c7001c1c58257992e20b2100c007003a004c30c820120f2053a102c5eb0a25080630c867683eb1cb45f9854d0b963e620e9c00700c614cc430823d1c1d06ae03380632195069e0ae82050c6106262e285ba82ef10f424541758a3e059608e84f6825717bc7a740fb811e0ba2059c0651a9a3772058c5851a8e05da03ac33f1e29015e2f5850080830524282400f9d46206a003c007034e1cfc06281a70172074c2978257000e0bfc00781131c95003e0e98007034e14ac3a18fcd1fd5001e0e9852f000d00267828633248d001e41b8feb03a6146443e82250166010441b887d044a03140d380b904ae074c0308007087a3592003c83710fa089406281a70172095c05882ff039e05d400780070ce218a435e865b0c6a2aa40048dcd1b4a079c8168e288013074c29581a70356019c00e86b9001200dc02b8dcb11f638ea02bc4990849003e058817503a614ac41b887d044a03140d380b904ae06247f5851900ce018402b801d00260d440a9869d20361b7c6e58dcd04020c1485b872f093211a2003c0b102ea074c295883710fa089406281a70172095c0c481ab003a439403a800f000e096c60e8dcd11f638f203ac87d018a069c05c8257106e089402081d30a5602c40ba81ab003a01d407d88fb087a372207dc1d3087a38e203ac0411fd600dc878827e808320dc43e8225018a069c05c8257031202c47f581d30a3206ac0338061003a17e439186b50082359c72b81750dca372c3198f050a5623ec71d825b05260f2a020c1d30a3220dc7f580610bf21c8c35a87210dea195c38c869b10fa089406281a70172095c0c480b105fe073c1f581f51ad2062c07d8041157a1afc36186510a5601d469990cf02c901d632680570e5e04ac03a861e83eb00e41f581d30a3220dc7f585f90e421bd443e8225183a15f20c4c1a7106e031405c806700ca01842c1887d04ae08947218d61031239140fa8e4104bf00e474641f5887a074a0c4c87d1fd6074c28c80b389763f8a058c06500c602c40e981a7018a02e413181f51be902c641b81d3081e0e5405880b304be06247f582ff03a614640d381ab07ba1c8432b8187006a01b43198f05052e0dac1c988210c620cfc1d19045110d0f767f5911b03a50e5612f81891fd6069c06280b900ce018c131858310fa095c6fd91131d523cb441b4263906e103c0e9425f906e074c20781d3034e031405c806300c235540fac52f04ad06260e98837081e3fac0e98519106e17dc39186b50e42195c38f862d05fe073c0d380c50172019c03180570026061c0c4803503ea37ec12b8f0f0b0215b47108e2301c2126c35c84c50c6618d431e846b0c7e1ab426490e9012206846cc839511fa37ba0fac1d3018a069c05c81ab1fd614642fb87210cae06240c380350ea2095c2c08f0f00c610f40fa8e271c3e12941588e0b248e18cc35e8f5883eb03140d380b903563fac0e98519106e17dc39086570312061c01a85a30ea2095c2b6858107ba3c3c39186b50e3e18b417f81cf00c6004c07084990d72131431986350c7a11ac78b863f0d5a132487480910342097c0fa88fd0ee2098c36b4771810201f46f842639fd6074c28c883700c61f946f6425f84be018c3b88c7d1b3e098c704477180c648f42148c6f0c011d460e98063088210f46fe8e8d1bf1160e29781d2881f0894297887c85ff074c0d38837018a02e40338061003a004c127852b0a5e053c43e875104460bfc3ac8879023a35246e58441087a22ac6e68dc90812103c60e42ff83a614bc43e8751106e088c06280b9034e093c28c901b0bee1c6439087230cc21bd435a8fa722aa15f41e5849b01ce0bfc10285828ea3074c2958519034e))) (q (q (ReplayFast.packedGroup 6 0x1afe00392568d7b001c8c64337800e0cda35cc00724551ac600392328d3b001c7834643800e190a1b7c00706dd1a5600391a48cef001c9084671800e3f4a121c0070485066600381988ca3001c6dd43ad800e0eb2326c00723f518c600392008897001c2254629800e47fa2d1c00723d5134e00384d28b27001c8ef458f800e46122c3c00720b5161600390928b07001c7bc4581800e38d22a2c007186913de0038f4681a3001c06844c9800e3a62017c007005d13160038e9484ff09bc13f44a5844643a224cc33f071e404a243c345077205aa234c1831f69109e1c79206884b15547f34421800e18548c3440f8b8e3af21ffc1af22150fd62b0909a87bf147c1cb43dd85b2364c189860c8767001c1d98d5a87b7156c75943d984de2fe21d4c5c7014a0bda1cbd1351fb90df604781de860b476c8d44097812e123a17fc2c9228e21da174c007037e4164230905a852f001c439841f0df50a56922900e81ef001c35880f7194909fe1c78eb884c7098c1cb926084c7170c22c86090b7909667f387450bce092a12bd04f04de044c7fb406389c6018a125c4590eda49b42a34205800e2a7492a802e840315542f385430b62031a0d5c1830bd906a6202909e8307001c7a6417d800e155482f8319018d05562969004819304bc06240c78aaa408a062c00723d102e6003828323be16546cb40b38776174c30640b18aaa18542c740678a3235ea032c5c50c01018e2b0851080c30b14052806107ea0ffc7c74061800e484401783972431008600387331fca0b1454e401fa42e07c200ec41709fd004e54881e9029a054408386a6801f001c0a29202800f003c155801f002646040038155003a00840a9838b1d8217ac21e81831a31008600f91810042004c210806500c6018400f80070162003c0f8848921c101960328063003e1014003800f066605546e387590e6e1ce48ad874a80cb001c007838b02f9018e0308007001e0f5c00f91810042004c21083df21723d92030c01f087a4a0200fc00f0562003c059806701720aac00380b1001e0ccc1e280c700ca018c030801f06d23ae47018e591ada0b440bc8e5b1c6e0f5c0f18e61190e0ea471740b98166003c155820080cf02cc2f8800704de0da4062801f018e003c1998eb905a20554064870707ae086c7608205017206ac2a6887d00ca018422085eb0402060c089925100ce06a412b8e6704960db46b78e6904be399212bc00f000e0ccc0318e0717ae365417087b8849735e473d825f1cfd06a68c0880124721fe2064c007016609bc76081ab00ca018410080630a8a032467f8e151c21032603080c900c6344a064c0070c1243e205cc06104de081422080b3000e080400f80c7001e0ccc75c82d11d8217a405880c9018a02e403380210ada09144c48eb30a8a109c30485550086409481b90911f7211ac74784c5049606a470a8d828497019c0308d7c840b001c059826f1d8217ac93f418380ce018c0c142019d72055439f41838a32144a059c00f000e0ccc0aa81830a3202cc39b874b0e7209dc10040b38306003c1558519002605548c0801d02a602c400383331b8e091443e8205219217cc39086f5016508160318065000e003c0098155230200740a98dc707ae0df46438297100108060aa87591e021ce20c1c01302aa460400e8153001e001c199831b00ce018c0308447030612ec3ab87370e961ce42ef82772391074e30c8ede82fb0aac1b440b1801e0aac00380b10716055400e801306d246040a740b183a6004c00e8155029a02e400780070666029c05887590f0e1fc408d8c23011e216c0be83db07b241dc43e822118a505f606280b900c601840c18dc70a5e0942058d1810162055439c87430e6245747e840b1816248a43ea40b1a302003c0038013003a05540a6806300c21cc48ae818302fa0f6405841d3802600740aa814d001e001c19987b90f1a1cdc3af811b03a605f4297852b10fa1b7c3cf41d38a32147c85e879e83530194031806119fd05f6003806300c2060c1ec8d5282ab001c031806102aa092c298922c82ab001c1c890bb001e055415581d321763ae4406415590fa055403380630a36218488b821b1a710556299800f000e0aac033806302aa0814760415580c6003c1588065000e018491683d706fa200415583332192321a059c617233d003e0078441000e018c03080b3246e02cc0d4800f02aa436c00380c9018a02e4033801d002613648f68617217a4a049148ac11d4e054c779848703dd0556003806500c60ecc87640b38352003c25d806700c6018400e801302aa1e1c3f88201029a1d6408d80b30f7e22bc45d869f0c5a17642d18d511bce05f46dc4201800e0e4412b41558352003c25d8067003a004c10090bd02aa096439885f50e321be436287df0f9a1ce43f5851f0166166c3858e151bcd096600380630722383a100d0bd0352004c00e8155001e12ec003806700ca018c030820107220ab43988d4b1bae37546ec8ddb1b66037c17e817d052a1c2c3ab4201802600740aa806300c2383c0c187311fa21d0a0d4c00f000e0e2c0d486190b0e0f9a0d4c00f019202e40d48f5b09b106a6007826310fa0184003838b00ca0adc13784bb088206a410090dd0aed080643e800700c60184290851b1b521d0c2a6922d043615ea0d4c6ef0de21be438d85f30a36) (ReplayFast.packedGroup 6 0x1bd432b871f0c5a1bf41cb893310a22e1c5c2885516fe068407081131ac9360e49f8ba516de3f645cb4cff8be61c6434d80d306aa0d4c01f839319fd35f62978d1899ff346467f8d6f888a10dc2208c0f1a1e3a3468a427d84fa17cc38c869b01a60d546b6c11323c933fe2f987190df2166c8e08cfe924b17cc39086f50e321be44928b631ada26dc3f48b471ade10142cd8b5c9aef18c42f64d719dae17b26b7c7fb16b21f8c21f8f5b167535b68df8af69127447c593487d90fa279a371c893029d16a65d68bb1079a2dda13ec04104fa10148788b26879f1a4478c84af049e3efa0aecf6f0d2218542ab8f19019a12bc6108fbf030a3ae207fc52f1ad903861128187031615f42bc815d01c2126c37185a90b4a0db407f83ce9adb219c0618f189ad32b04216863085df15ac1774d67856238c239cce91056d010639c80409ab7449c6ad4d659fee2c0a6b1c5cb0aaa45b24f0c9b9044a2782466c8cd21ee368c5ab4d338bd634ca064c33f0191081e1c682068b5717f42d547b987621ee25fcc0e71e95228624f8bf889f713ec45048598e8e2162186c30d1e89300e26f8dd28cfb300c2dd405d80ba19f215dc059057500f6019803c8cff0cf433f46438452190a347c0cb0d1d1cbe271872e87df00e41f74d6189c64412374c1f90dd10a5e3a38296835b17140d6469d8a621a720eac0c103a91af606086bc9abf2b8c8978a08919b26d4466822513b9356e6c589849ab32a4c87489f69a9745444b94cd380a23d7243ec9c5072e274a259c5c7013a334a116c0a300a208b216cc2f905ee0cb416c44658bd60d6c6a5415790fa11940668157096525462f5895124bd355e05080549aab15a43e64d538c2a1d4a6a8c28b00a20da26a6cb5122fa29226a5cdd31a65352639186b50e3e18b4190907d2351351e42d859306d134e62f9871f0c5a176425d859104363f1c4db8925101a2d1a699c34110b62f6c3184d21877a0eec2c14d138c2a15547cb8e1b22110dbe1c7863106dd34364d48b0f101a2452682c38b0bd6138426f80c48823107420a885b098a104267fc5f90e321be42cd8b2699933d942b486b89973091490f810303d900867248ff30436027c2bc854d004132c610d8f10990f43a44b8436f86de00a406247cd8c2e1f3263fc14320c91d7e0f791f30ebd31be2978866988314bc62040c9871e03249034c53851604fc7fa4c418aae3dbc1ea858c986b139c8f885ec8ffb1ff41f244ad895a12bc7154c298a56141a60ec2fd1aad152e557851b15350a36146813f1fed13ae0688f730ad614420e0c4eb0ace07042a54c118a362c325ffc8830ac23082443cb9d177a37a44f34111869a044233dc67b110d0436086821102ae0d8a5fcc1491f6e0d8c5f3c41d082a18c255ecabf05160a0c55e4bd79106138c1d7915682530e3c0944ac18bd60d0c8f64abf86c20da40a28630957b003c31883628ee70d043b94a9d8a724032548c1af1f7527d643e900492a3155408691089283050444e493ba1122ec247ec151184523462c98ff6818f179c2aa8d63018d22ee2e88462916b47d40a748b1868a2c62457c561163122ae08f851f1dd921867c4910110c1229e9438b990a422502450c1072425224e76b91f490b314e48028859201922368889207035e431a443c94f0a3624ea326c4150c9912ce88384b310f9220e271856290fb137488248798bde13742f6445588aa00ba43ac04905f121ce051822c90b7052c42d486f9c1a1402421c4dd108518a62f5862910db10747ea48678aae0c62430c5512259216e09b802e90b310540a043198c2a0c62210c6150a76108494984c890a70ee485840038972000a09ec077027a14e48ce484d8642406a421c5ef22723cf241bc135000d20ce1298ca8870b0a2c1c2482d8c521d2a414c24d18fd2096081814e9043131400e481b844210fa406c51f0fd120261aa80d29003450483247fb8a523dea3fcc4610b711ce624f87388fe3050c84447eb8c323c6a3f2c1230d891f7e1c88fac8fab209c06947699b7a1832103c769040d1f3665787588f8b0c6c41343198632182a39bcdc50fcd11c610f90e888df0cb419a80d0866f02f4757424f817e033412741e38762185c12082311fde078c77a839d0cd218320dbc1b7066d0bbe2b480d085db0ec417782ed1e2207941ce43d78c2e0f5c39b40f981f21ae2236c4710f8a11bc2368daa8f8b3a042398dac88e336bc74384711d051ee682386b8803f007c0f745ab9f2616ac0b147b39b9e471c77945a38ab615741da85a28f5f060c2c785ec8f4f35dc868479f86a60d543cbc26f0f1b044c3c3427d867e09f23c3d019225238c23bfc5d50c251dee6ff917e8ee724f41b3438d876203041c6870a8ee30e443a8420787620e2c1038c97205212c419c82508ed3081c2aa8ef4840f0ec48888075067e0e2c64b902920260cc410340ad81da02b2003c0071c0119a600386688ebf001c6e84759800e3d7a3abc00715391d460038cb88633001c18c474b800e366a3a2c0071e4d1d0e0038eac8e7f001c4684739800e3c2239bc0071e251cce0038e048283001c0a04731800e3482397c0071a091c6e0038d0c8e17001c6144707800e2f9a378c00713e91b960038c108dbf001c62041cd800e0732001c0070005075600381d48213001c08446d7800e39ca361c0071b19)) (q (ReplayFast.packedGroup 6 0x1b1408985f50e321a6c897897322ce419451e4095812a1b14089823f1c922ec48978a4883a3038401080d3012a1b1408985f50e321a6c1a581d113ce459c44e8b9c83a344bc52889731bd2227451e40958bea1c6434d8893142900fe070884116ba00fc5ac81d1168e146c2f98719012a2bda0e8cb5d007e0c1c0704191a4de3fda01fc021144644bc0694021832200fc01085c70be23d3a010c03f0042038412b81d1120e26a459085f50e461ad439086f50e3219841118fa707a23f1c1d383a5161e208c28d857d2472039c24d854e84af2bdc0e8c9d1007d025628d8257202d00fe0698021032203843628801007e02540918b0f01a61b140918f0d04de171c2598b8d1e9e18544a885551506178c88481d108ce160a04ac80113ce171c4e985f50e321be406986c50b3613bc7a7853b17d900fe069828d0bea1c5c35283730e461ad438c86611e1a1b1401f826f0b8e025408a812310e22e745cb82751dc645241d183a706362c3c17c808b01463e940d7858707d2188432e81b4812b26a42fa80d313ce274c4ef86c502323c3413a85230e2e1a941b9803f0a361e042fa87190dba11ac16d817109e2276c204861f0c4201dc31a86410cba1a04365806f012a06cc15e844d180e2fd45fd8c1b058a028c0e28454900336fc069428d81a626dc6df87e5168d06462fa8719051a03844008b8116062ddc80b826f1fee064475c48018bea1c6414680e1120e1be424c859c8b53044c11485a9173a413c3cfc51910cd16a680b826f1d7214ec0ce80b08b3b2c3c8398b268323067c0c88062851b0384010828d0b5217d438c869b01a616741aa85231e1a00fc38b86a506e61be416d81710f3e057c8b38871173a09d42cd8d8f171a101c30a85551506186c31286330d0614ec03b806f057a162c60382c109911e7e43e89e713a613bc2cd45a9851a17d438c869b1002034a2cec9c522ce2dba146c021051a03842fa87190d36034c1aa81130e461ad438f862d0b3a16a48b38b97171a3b8c2b083a30c26172c5d28bf316dd16a643e89df0a36274a2cec5f50e321be429681550a0e10142cd8bb0851b2cec0708b5d051a167463f9115168d167601089b701c2034c362811302462d448448b46851b2cec5ae80e116b20f345a3830701c2034c362811302aa2d42142c11312910086070883d0bea1c64391869b0d6a16a4010879f01a6406411f821b0e421bd438c86f910120a145938b2110ae3fe47ff4285a03208fc10d80a503de0a340dd8ff704de0a1413e84bb10ae16745de48578a3615f2010c02122f60382404cee110ae2e72010c80916fe03847708b6f0a3617d438c869b0b520082404c0e11dc217d438c86f910122ef48398b969013038477088a50a362022452c0e10bea1c6434d85a90e421bd450483cd114a27b2504cee11011215e58790851fed20265c69195161d16a6089813b101100865bf88570bea1c8437a85a900422c0a4f6cb2700422ec241ec0e1107a210642089258a62219a41ec0e11dc22d1c5b1883f107a073c0b88b590a3617cc38f87210c5a1bd44f08b3b0b8e24924f0c4bf17e610fc39685df1eae0c040fc8f02924b02947ce470d810e020c17b415d880a057226acf93220244320cdc4d10c2a13542c5870d03361554492848c93a31264070495fa2aa30146d04949880a3fea492cec3088d241e0a1838f21011d261cf84ab18110576137815c81c3038428c8749120e24fc28d895302fa2522483c74901c214647ad8d8112911d26070851f0a42241c4928b4713a62e5c10f8748924b0384290851908623d6c6c08bac920f0384290851f120e2e5c5878fcf1719241e070851909b63e8428089d101a5239e28d891090a3247428d89208ff723cc28d88f68fc70b1435e47a7843e278232bcb6d097e2e4a257cafb097e2c2a1bece5d188a24721acc9b514420df459c427da1a21944388424f95320e5c54640e181c22b44483824f1332087c57385f90e421bd438c86f915c61fa456d859b080a1fec570843f1eb62b52127c0e115a2241c67f8ae70bf21c8c35a871f0c5a1c6437c8ae30b3a166c137840500822b6c1cb8ad502ba28248748e93044a12ec0928ae082bb1e9c71840e18be61c64391869b0d6a24940ae80e110a2034c13e86911e323dbc257824f07463e5c6a68bb684fb09f42f987230d6a1c6436e87e30cae13cc1ac90e911ce20344b9435992be04744f6427d89b610c42f885f30e461ad439086f50fc60f2c1d18a5521d209f44b9835914a129562f88bc3165a27b41acd155067e133c2a685ed06b2184a428cd4b06aa0c1487481131e4641943f140e182ba2494428828714aa03845c286911ede155c30a85cb074634e25c2cba512be1fa44f640e18fc60b6c07085c71a1a17cc39186b51fee0f441e5831b07460be4888804910492956218815d0fc6094c2958cba90a305742f987190d360e4c069835502263c8c83287e310650c164af87bf13d90576492815d0609195e49f8a3d174a472c5cb43058be61c8c35a871f0c5a195c4288a55060a2f22428c5f30e3e18b48b78b2d060a285232bc34b165a09f650a891523962c820aeccff050e09f4492815d050e0b6c2f987230d6a0384718831b0cae24548cd8b208caf0a1c71882b11d7103862f987210dea360c070895917922ef47ec8b8081c317cc39186b50e42) (ReplayFast.packedGroup 6 0x16c07887a71f9214642908baf03c3442c6ff806280b7016c6c48fc681e3311c7e39191043e25ba02dd19111c603c445f404780ea0e3c129804700b605cc18e8233137228945ad8b3d044214840478fa303c230b408991231fed08ce2fa8ea3213e1c8413786f51fee044c22a823301c2413c1914455867e08a43db908d08050c8e599881b13610c765af88cd16ae2ce42908ea902f312fc7234173966a2d4c5a689b3097e14841108cbb088232da02dc9271242236c46289231206246c2fa84bf011e3a8c38c871f0e2e427c435826f04f209cc33086cd0c5a1a942038323063a3fdc23b8bf306e2044c251805b03bd011e03a838f04a60cfc2e18455073637fc22d8cab18ea05e40b9817b1826318c694861d0886011c41284fd0925116e19f8399059a08a4491891f0bea12c484f840509a63b3222ac075071e17c422a891f08b609bc5a68b4f0a423a8222dc5f108aa3fdc0898b4d0a42413c7ad8b4088ab09643038724889f089410f89e28857101420580411615105e03a8aec84d71d241358411a2960b4c6044403830621e21edd08d0296116c0d542d381960b4c25543d9881613d483943818642329211cc36706860d0411c9183070200bc0398d56871b37fc0f541818b8a06021c0c343068217a48c1814308b20e021c5c9ab1622047448b43818176013400f43658452216c468435d82961afa19dc021117102ae14582870bd60d0c1ae833b232e02ac00f412986ba0a1c05dc343003e04a48cb80ab815602ec779433ba4463e242a88abd07f23e545eb4337837e13a42308548865f17ac19b4317890602da168c08907f22af2146cabd0b2a08e65fe865c840f11842014195832a0bca022c0450e71050e2e18f6905a216e202bc1430a5a015c1b14163882e0d92094c33f0c622ff4320410d819602ec19d40a79bfe1ca41cd40758c2e0e041c5832f00ea0f64086869d014d04364c483b5076e1ae426483da814f17c41c5832f00ea0f64103810d0516029c2c98283082218c41b1870b0eb222d41da83b70ab6058c76b410d87160cbc03a83690e160ed411c40a787160cbc03a802d0056006c208814f0cea0d8a03ac075014e08f409440a780ea0e34629832f06de185c6578077021a0e2c1468287014e0c5c209870b0eb20ed41db84ad089e123218bc0770c2e32bc629836f051a0a1c2f891ba851b185c1c585f11d8211542f585e906661d64215859d237501d61978317021a0a0c14585f100ea00bc31880bd89ce35c203ac38b065e1c2c1db8617062e0a1c0868283017a01d4015842d09ca05bc4578516821b0cbc1c5828d021916c62e891d8851b1c2c1db83b50ea235543e681638ba238aa086c38b065e1c2c3a88617062e0a0c14585c1021a0a3458e85f10ac2058c3ab86ed08c216c46bb428d862e170414646418bd2197431845c1850e0e2c3a8832f0e160a0c768828b076e17c455e802b0b2a233c21684e502de0d7428b86090b810a361c5832f062e0a0c145855904de1d443cb8363051a1b942d485610c821a023cbc31705160e2c19787510e1609bc1db85eb068618c46b4816f085a146428b85610d033a8458b45598be214ac1838d69119d080e1018e3288231044682881888ab37041c5845484733b042f58dc107160f642978d03085e03442c385590472163233ac52f1ad1170632e85c11b9e465a32ec4571ed1190e878867a8abf117c2af46419d4619ea067c883019e090a2cec413089e100a18bc38b06c24944197831700e611146b4431787160d84928832f0682167415b83170e1516761c5925106d20d8419783390bd6167438545d58bd616a22cec7290b3916a628884370a2d16763ac842f0ad2145a2c3c441086a2b022c1c2211345153e48682211341064e28b81930a1d133e1a582cf099d124635c87fc88b717ac26f885b06cd0b5e2e18490819f116c06840bd85a60b5c05e80cb019e190a183c631060d148e044845706dd0b4618a82d089b316ec2de8089030511561b0834107c1109e015801b029d0fa67ae836884a302f4065825087c3333c1f043d98c3220a21b2cd3301890cde2f48402860f216c1b142d581ea1362146c36106c6013c758427f861e175212bccd306d108ce59b840b1685038642885210a3e2d0a010c23300422b840708ae304ae0c1c56d851b0bf21c6413f8acc84af0a340108ae104ae26640698de91eb62b6a146c02115aa2b8457183cd15b603842968d8115bd095e12b8233804208ca12bc02115c203847708adb0a362b8c12b83d91d41095e0108ae101c23b8456d851b04ae2b5433a802115a2034c6af90610f2e3c0212bc02115c203847708adb079a2b8a0e8d19517fd066e5638ac915960f3456240958aaa3f1201fc973024628f2010c0e1012a00fc0108b2717621fc42fa87190b52109a010c0e10042025401f825707d217d438c86f9202e427c58c826f080a1fc44a881d1071e0d9429d819a84af0254070825723662c9a01fc095007e17d439186b50e32198401080e1051a0b544f38bbd04460f2c1d18b27071e223216ac3e90bea1c8c35a8719202e28544d48b2104460f441c782dd195233d419b82d487d317d438c827f84fe405a146c02106962c9c12bc0e1012a17d438c83d9202d07462ce8b02812b17d438c869b0042038406986c50226074404a825713ce459c49d8b9c84af))))) (q (q (q (ReplayFast.packedGroup 6 0x97c28c833d1dd2370414180c5012a009c2cc8784818b019c02080471b820a0c774813702960cf408e87850b2a060c1b28816812b04dc0a585f1005e0fdc1ae4047808e0104033826700820cf40338095002a005c00d80c4812b011c12f8041067a019c1b0828304722c62023c04100ce011c75c83b9053e0dda023c25f00820cf403385f1008e04bc141828b0472233c04a8817157902560208067012a008c33f409580ea010412f8283051608e428c833d00ce17c43a585930bce05b428883790c0e025211cc5190ac2138c35586de825f37040204095812a17d2023c041067a019c2f880471dd204bc4678817018904763a38402820f233c13340e186c201d42f880e1016e02e2078c405015712ec766409596362bc46a48a0e808f0e1419e85f1119e1aac1b7404180ce01d42f88021008e08a419f811d008210c4023833f00ce3ae4141807500420104114828b063a481c3a485f1012a053c08385b30d21025603a804701e20082023c0410c2a01d401080670be2011c0bd80ab114208e404a40e18aaa417c1d78abd005a006c10240aba02a02ac8fb4095812a0c8a023c0750082011c28c8d52808f01d402080670862346429d832301c20252020c06700ea0084023824b00820a3412f851902e644341688f9284bf019c12f428d80ea0c5c146425f9a3211042228437087a34546078d0f04be342a125c0750042011c12580211922394458d8a0f15e2268c2528b14849701d40108047008204a40b9cb1716122bf41e68b148253138c02bc5610b523e44885404180ea0084023806702e6015c0a491fd0082127c1b18d510251015e033805700ea0084023817300ce094c654890f0b062c520b9c74700ea00840338173157a11847c9417380ea0084023819080cf019c218838300ea019c0b98021008e092c28c8021102e0444283840521e22c5a088c4db0be20d6c09b8110849714647d08d7a82e7019c0b9814923c905ce1c180750042092c023838b00ce0e3c0b981918a5635ea0b9c253032205cc48f438b9eb6019a125c43100cd06462fb87230d6a2c6c4d1890f08e2283a033c38300ea00840c8838f00ce18541258239064718544898af51652284c58685f7064220c438c901b0d6a1b7410d8b17079213cc0588f970aaa0e8c0bf844309ae18443828c0a8497092c04a85191ede05f41d18b1b141e46445784095906217dc35a87190dba10ac04a8aed072e2bba04ac5f70e3e18b430a8323012a2832191c5f7072e352450540959d2643a404a8b088497185401085c320a108e628c875284031554100824b2211038607085f716220e2c82440e1804220c42fc86b5213e10140708239121a26842388a0c84731344766832281c32674484880d15dd019e03a838300420e3c0c880670cf620c435a845a80cf038403a8383004206441c7806719221152033c0e100ea0e0c010819100ce324458d406780ea20c435a80e107060e3c010819100ce3a841378239121a283458591cb15dd08e603a8021209e044c3b3823881c301d41c1802103220e3c20b80e1114e4974190886b095e147c473441780ea0e0c0108191071e20c435a841708b7244c57a8b29163e472c509441780ea0e0c1c780210322019c2fb87190dba105c215cb0520de2c4220bc5f70e421bd441886b500ea427c2158af315de0f3420b442b871e116c215840b087e0894486445b94162bfc8e5890a80cf0db422d806710621ad42418af5119a2ca48748a12890711dc2418af315de0f34576448389060e5c4868a0d134a43a2241ca0b133e2bfc485822121d111de5828b23079a2c4222dc36d1922008222acb150a42243a1b6cb090647268c406890e863b155488c82048323011c1148c6e82f7170c7a7411d919e2af2088c14b0355011e1148047023a044455e411d808e06447fb817b023908ce0dd918882f70a2c141833f045201d42f888cf033104760c88ff705160a0c1378075067e011c8d882290be246f41198ea3237a19ec08e83a302f508ce0708ea1169d064619f85f1119e011c19f8229028a04cc0c1835f005e0a94680417b919e19da08ec94721522eaa02dc8cf001d011e19f822900b6011c1d1839b240e040c06281118be20cfc467405b867e011c1d1839b071e01d41cc82cf00b604443a7833f07460e6c6ff825307320b3c0d782290be2044c0bd87a703220474453419190623e8c32c81db030e266c1b68e91194105ee46989551b423e8c28c80631295044619f804707460e6c1cc82cf00b60e3c0888191067e0e8c1cd8dff07320b3c0d782290be2044c08e817b04661464290851f00c62e22119cfa31062413c35a8233139a0a5e10f81da8467368411290e912d505ee0bd851900c6251428d893682f720c482786b511be232425289388223016c1c78075119a1d3c19f82290be2047408981af0cf63e8c41881db0d6a321a02dc075071e1d3c0d78dff00b6044419f82290be20476467885a822303847508fa30bf209bc38c8ff70dba044c279891d1686453c4d8405b919a2d5c4da8923063a14847d181db03ba044c08e808b169e044414b8b44808f01d4023817b00b603c62f8833f045208ca02dc83300b603c43d3417b808e01d419f82290be205ec119c8cf019105ee75c9207067e029c137823304a631cc654817b1d422332119cea31245011e03a838f008e) (q (ReplayFast.packedGroup 6 0x49842a385e70c06300204acafb16222c2c2a7843e80eb243c57e89a310362c6a033c61704360f54803857880c32f044f5822316c1015e2fa8719162e1be4584907315f9010630b80f907c9003e2f8805704520cfc0078bd5070601040838abc808b112c247400f80ae0cfc11480450be201048d88889001e0a1c5e984b3014a38c41d490131fee2fdc904832d08de0b1403080cb05de477475b400f808a010402b800f01fe0d2a007c33f236208a403a85f10b8605ec4678725001e164c2a28232801f08a47fb8be90266003c26782cf0c0a1362020c057067e01142f88041050e12642e38ff700ce3d6c3b984270dc616642f684e30459019e64882c90e91010602b833f045217c4020838f01920d8c46791af08023e4c1354041808201d402b8045012a019c64880b916a9019e19f822900ea17c405e83cf00ce0a0c2c981490199019e19f85f11fee1dcc2138067025102e60208075008a17c40bd8c9104a602e45dd8a4d129a0aac06240b9808217c4022805702f601d41298c911d722eec526894d0562031204acf5b0089019e2718f8080af01140208b1d19222cba022c09500ae011490381331d720a2c141833f2362404c1148abd0be22224083816f0dca233c1fd834b0aae145a022c041165e025402b804517aa404c840820f0b8a051421c809500ae2af41a085e9008235a4216843d00ce2c72022c095017204cc0a2813b00ae010402280e11639011602b80950bd601147c9922308c22af205cc057012a0d8c1b4834106860a2c05c91830ac2081205cc36306d20a2c05d409580ae04bc75c828b04520a0c08e8757240e0cfc2f8814b0bda158405c86e3012a166205cc56105160cfc11485f1223202e20a5c11d00ae04bc75c828b05060cfc11485f1060e05262008f92823b015c0978eb9050608a4903828b067e404c2088113008217c44678307023904be020812f0a6635ec58e412f829201040978b1c829301040c88b1c827f44045eb412f9af6146448c8b0716262cac0b289ac825324f420840cd85a60d2c76380bd0391016e163819480af016c0208057019a04a40f3919282530e0c09480cd00ea0ab4158804100b60be42fe81d11771033602b838f00b603341c184db071e032c295851308661bda094c05b07060104094812f06962cba094c129071e016c02b80cd80820d6c15685f10ee6109c2cc85ed09c62ee2065c7271e5e040410b80cb019a1dfa097c6151ede155c3ff81850b2104a602b835b00b60ac41c7804100ea17c40a484db0bda10c4129852b16ca36041358b3114322464062c44f0701029e3248efb0c19015e1568ff700b60e0c1c7807500ae0d9c053877b163215842ea4057855a3fdc02d83670bd6015c58c40a78c2a3c647b78557019a3be202dc383025e0e3c1ad80c5014e016c271813e818b04bc1ad805b07060e3c03a85f10252051409980c5016e060c8d340c5818a05f2094c12900b504be02d82ad07060e3c1b385eb068604bc2b1816f027f15842d4412f855a3fdc1b385eb00ae016e15282ad0be20114114833f1fee04bc5f481330306340402d412f855a01147fb833f00821d24167812f02260472097cff7067e08a42f883da823b2dec5da83d9172102ee8c180ba822310747fd40c58882344a022cb1d0083010403a8bd50042171421c8287008a04441b09081018a04fc1b785230c8204741758413065e10d4246411d818a044403b811c818b0104022812f050e04441b0807517aa00842e280c507d2095c0518587092503160228041050e04441b083430682420403a8bd50042171421c8d47018a058c22b8db4825f17c4020807517aa00842e28f4f050e12cc21c80a51c620ea419682c7025e003c22b84131ec104be3af81f082230e3c020807517aa00842e28045050e12cc21c82b11c620be40c080a3058e0b0c088812f029e1b9408082ef0b5104be1b387070bd2115c20991b4822342342328419098a13fc0c184f8808b01045ea85f100ea00842e280451e9e0a1c08883610bd210e455f9081028a47f48fb83411d7210b46b4843d00ce05ca08ec07500822f5401082870e720602022c04500820a1c08883610bd217ac840807517aa00842e28439025e04fc1b7811d08de15ac0b4906c825f01d40208bd5050e00842e28439022201141968335025e0d842f58eb90472010414383610682420403a8bd50042171421c814b0ab104be1b085eb025d0116088804100ea2f5401085c5050e0be4022818082230444020807517aa00842e28439050e17c4125835b028a04cc4678183001e17b416390b505420602125c38f02220ac4020828706ce17a45ea85f100ea00842e28f4f08720be40c08099013e0b0c383811d01a215ac2f5877b0b51047622e85d10b710446020807517aa0084143811d0222081e0d6804917ed0446088838f00820a1c3b9811d00ea2f5401085c50872081a087cd11021d081e01085c505620be4024814f0dca04042d4856106d9044608e804100ea2f5401085c50872044208ec11d00820a1c1b385eb1fee0e3c103823980ae05ca103c95106d904de2e281950b7e16ec00d88ba825f18547b7852f0b6213aa08ec041050e0d9c2f5850500ea01041438bd506ce00842e2843917cd03160a5882110b502561fe819280cf1d5c103404789b2021c0c187f9005d01060208067008e) (ReplayFast.packedGroup 6 0x155430a82870a76092411b80f90c1502a641a8aef16820df430a80c70aaa2a0c12480a88167101400780b30a6a006c8068a6c8167003c5358a970fa2035c30a80c715060cd4054c0f91f690256751800d0042025489786c5022638943d18a37141a154c30a8555150614ec124858b01f213241dd8610812b1c7c3168095015214d430a900d155635244fd40a9954227e454b86152322358c8d4409594fa447453d4075a25e28aa006c075012a0e4400687510165003603a800d012a02a40a583910292146c3b88b1703222c320a5c095015201d400683910c2e17cc38f87210c5a1bd40a4814b0762030464b9029195e0c6c198821b046a03442bc854d0c22172c2e885db1791052e5948307160105264ee8b7d149e2c7c0478c97015a30f2059c3f5162d02560068075001e025418e867b0a3217d4362871902261a6c80283230a42251a04ac00f05e202cc1d885f70e3e18b441886a30296185c1a08149012a0b420a4c9c3245e24c2059ca71122648bc4d340a98c2e02a204acfa91d9101d60068075012a0ccc30b8ab3015202cc0a781488167185c059414f829e146c290890d0322243a0a7c5190d8a044c46590f1080a141c58541498c2e0254559807501520ccc28c800f001a052429088ed01670ec441383e504a21da204ac0950ee202cc0a780750a3644bc5068191141d053e04a807501660e443a8800f0a3629ac0c88a6c8167003404a814f072200343a880b2829f003c1c8875114dd02ce8978a10812b003403a800f012a1484059814f225e23720a7c52102c6053a0b2c2ef1de9058e1d8912f11d23d9425f8d2c829f44bc46c40b3801e0254290861711fe2304478873d11ae12fc04780d30b6223b41d88ef50166471c17780cf0762185c1f2814f01ea312a04ac519012a05260ba90f1080a403455240958a3244bc0b2856e80eb0d0c19f83331566185c007832f015217e438c869b00ea0524413899f247e242a03ac343079a185c19f8ab301520cbc199800f001a1be434d859b0be6101439086f5060a025403a90c30b8a058a182c6170762209c1f2830504360b42197c343067e2acc30b800f001a02a419780d30b8a430a1a1c33f06662acc30b800d068602a41b0892f245e2702054c333072201dc1f0801901510d861cb90d520c21014089835d104e254c08d89de86bb2c547fd8b0a86870cfc0068333001e2ad4035882714dd0cfe1a1833f001a0d741c886171d4209dc1b1879b141628ac1b08a3286c70f3475082770be643541b1871f080a325c316831b1d9228fc54e8a4a86c70c1c50b435d801e0e442f9835d21a90d8664b9029195e0cc411a80d101f2043e2b2845f021d0d76202875106b7095c54e8a6c86870cfc1c8800d06861d441ad4343801a0cfc0078a8d001e0e5c54c90d5154a101454e433f867e0d0c1b0835d1d4241ac13b88dc86c30f341aecea104ee0d7491788df0d8a43c408984051ff623821aec96b0d8a43c408984051ff625b21a1c33f001a0d0a1add12b14210d0e750827712de48bc471433f801e003419f83418be61c7c390862d0dea0d04478897f14d2466477843418c2e0d041a188ff11da2fcc39683b120e90d0e77882210a9a10fc77a8a74868326344bd91990e590cbe10b832f06822a243f488f086830f34168822111e50cfe5528c9b14dd0cbe4c083cd12fd05d65468985153205d447b4323929e1efc4ee431d91f214845574307897e0c1a178c94f13ba48bc55740a986660e4415b82f11d2202a417985fd195d0c5e1808efc860f3454175c4411a310b4e8978968827f04fc4df42d19fc210fa166cdb70a4208b212bc25714d500361d0800c825f1a6c644812e854342843628a9b11f2147c827414b92b627a43df8ab881af1f54535400d81ae14640a585571ede45341da83b7208e1324006858d0d6210bc8e18f67186a05ba06bcd7d1ede453462083b5076e411c26440cf86720cc406b80d0804f009c067429f8bde1c9214cc5950cb9007626f801c851b0e443e6428b87223552131c00f1e79004e0248012840b3674102425984c60962143c1cf1bed0a0e0e789ca84bb037c12e426b8e6e4012133c5691f31097e2e28e2d20aa1c6a0c1c0ef2012060c00b8dce84af29a41e68a8d0816427a10bc217152508ce1198bbe835b1b54307413393fa27dc1e689f880370b240d68133040e005c00d8ffb049617a487e8fec849721dc7a1846284731f14764423393d237a45cf41b785920bfc1ce908f096a06da116ca9907be23da114c3a30b96423a10bcab5079a2a82107c40b14d507462988860833306442b08f93228a428c7cf4195853234020b5c34502d5061611e83e682af27d4802900d07e6055a00fc017028e007a0c1c2452121058e0b18ffa8303091465c920a82f7185c8614179859e06620b9c2c305e505a651f916712e9038e18080e303f23bda0b2c6c5022640145214163972a055a0a7c61707620f9475d92790b0102ee05d85f882970e448a690470d39052606989c50f7e24ca0a2c8dd023627da09fca8b245e24b209dc2c90cf904ce0d6804d17ed04be50089750f7e23a2094c4d30925047601280270b31041e16680d081ff09947c0404b8096465a07cc5d30ba20342070cf930ac204fa066c5211ad5032e5cb84bf16dd03265f990750e59031628f8910817708840bc40b988b2))) (q (q (ReplayFast.packedGroup 6 0x52c1d880c1028a1e7c09f414ba25e052609b801101a6419c0a2c6190e4a17942e183b11d8a3c542338ef50c1a084c43f85b508960934022848b0b120f9209bc011208e04dc897879f141e080409fc03f20c104de00880d3040229b2099d12f141d04c680b8a6d022b09dc50740d788b221dc17f85e704b1031e1648fb11e8640841d6402b8056072204ac50304c5023630b805d8b620a32008d26f001b003c02d8011151e00344e1805d16fa37a45b6819916e9003602d8011001a2ce44e1805d16fa48fc0108de916da088c36281131602006c08a8a2e80bb003c02d8011151e270c3628113024641945b6405b801e0044046805b00ba1b14089809502362ec40aa8958812b00444f3405d81a6016e0468095018e004402e801b134e006c00886c502362c5c02d891280bb017400880d7026604c4527923f11ca1b140898155148904ce06b8011001a233411186c5022605545d54131811e4594089811b022b3944874895b02aa2eca06bc011001a25c436280d7022623340aa89d881af394487489e8818f025402e808d002200346d880c713fe39448748ab8818f004400d8a70812b10c4046c095011a004405dc88701a50256046801101a61b1485081d1176102360468095001a004402e80bb0d8a08cc091865710d60c6c1908b0d104e28ea05dcaaf1b62152c1688ab8811b0254008808d130e27744e7851b13b2138c2b085330466143c25f84351a7902560088095011902ce1a28074812b14c404a817d0bea1c6434d8aa722ce2e2a04ac17d13b1023600882a080bb003c006801116ba01740068011011a006c57a405b8b8a006c29684db200a40346b0886f0262016c328408d802200340468a8100ba02542d68359035e442c5a740958a5a044c8028b4e811b00340088a81136a248c046923f16ad0236218805d801e00340088a81136a1f945a24011801e023402e8095002243c4362840502263fec5bb40118022017404a912f01760d14046801b01661b140a283b9018d025605d800d00ba02540468a7912fe2a341118e5101a6006c6ac40c7953e1b045188423052219b205dc05d011a29a457e90f1050a1b1204ac431011b003c02e8095011a034c4e28b6f1bd22dfa046c09500ba0044006808d068a0ee47d880b3017629e45448a8d13ee2a4c28d82231099023604a805d133e02345448a8d04ae415a04ac05d0022478c04a40bba25e1b140918a2881670b4c4bf4095933e29a4046c6c502462bea03acfb11dd6209a02ec00f21e2101437b805c80bf12fc435405d80be0044897805d07720d1436280751f62023203ac0750d89017e02e8011001a43c42058a7b01a62604550809500be478c54c409586360c8441389f8811b044c9138f2280bb0174046801121e2102c203809521e2101436281131c4a3fec751827504f602cc08d8115121e2c54409881522920e2403b861f181e18d406f8f3281671b140898ffb1345025600886c50226230a046c05d011a25ec87884050bea29b438c872109ba40347fd86610dea206428c811312be29ba046c20f21e101d608992270aa5017e11184bf1e810176006801114ce267436281130236489c484401180220254007805d001a44bc010805f0d8a044c8788405011a02cc6f49149063602ec7fd8075104e2bf205dca29104e2bea059c9c7133e25a4413831b1a5e08a4315408d822627045b981231ff62daa02fc00d135e2cdc6f490f10d8a2ccc20281131ff62cd202ec00d004229e45468a9312fe088c2fa8a690e461ad41e890e90636209c4fb4011801a0254007802121e23a8c202840d0816101c00885f50e3e1c5c31686a506e6017489786c504ea044c02f80b3011a02ec7fd896d0036268a046c5f50e461ad439086f50e3e18b438c869b0cc2057c8a482231f4e3b8c31286230c420e9c1d286970cbe06d47d2808d0c4e11cc7858bf3095215ea05dc96b134208e44ea40b3a25e17d438c869b06ba02cc7fd801b148502ce5cc89cd10ca28e40af88270c420c6c697886b0c5613041d386d880bf017c0598ffb15e2006c50e40b396922bbc11c8a1a80bf2d0c579801b143d017600685f50e461ad4010805d00be0d6c05980bb04460f4418d8827018e2a7455590e913f5031e10b90e9026502ee4c18a9d130102ce54c8a9d1549017e12983931ab632a202eca8514fa29fc53d897d201a2a7428c80bb11dd0046006809521e23a8c203840b081a101400780b3018e1b140898011132e046c56c9175120900460898275225e003401085f50e321c7c39186610dfa1ad406b8137022a3e9c771805d0cda169c02f84a70d8e004209bc9931ff6265206bca0715ae006c1ae40c7801e2994531897914be088c1688519201a2982059ca5d13222b3c362811b022645d448140a9811e364204ac0a9001e003404a85f50e321984878840501661b1408985071ff6146429b813e816729e44bf8a8b0aaa441c7fd900d035e044c29b829711e10256054800f001a00842fa90f10e32101434d80b3225e1b1406b8afb137a2da404a86150f7e031c2aa8951035a3d0c49582491a41035e835812309de231c4b486150a7617145f686008167003c3e48c6e8153003c00680210bea43c4391840508161ad404a80b30d8a044c71280a901ae0b24413831b07920e8c17f908f0732428c4a8813681af008458489a11022) (ReplayFast.packedGroup 6 0x11202bc06700ae00fc30b833302e6146406480b10196031457f85211215032e6db89ba8163066405840c583c63c42058c03f0c2e0ccc0b98519019202c4046c0cd011902c601f8617066605cc28c80c90bea1c7c31688a7076208bc8e38f6522e6172c0cd86430bb2102c065408d818a2c2a02bc0b1007e019c28c912f02c61464064856f07220abc046875109aa015a058c03f00ce146406480b1151a146c2908a89027a23c2064c0c900170ccc00540b180ce146430b803f01c20ccc0b9800b02d20b343fd400b848a1dd400587eb01623c442d140e180ce17d438f862d02d200fc28c80c9042e03c41d8834b045e3d9404685cb17e6053a064c2450016074c058855b0aba033c3f58f1103060602033c03f01c60324033817b0b8a05d45814067807e185c071833302e6019c06481a901c20ec4788822f029645cc118819b16ed038601f80e115f605944854173872206120b2c11f15fa3bb413781728193038c033803f019205940bac3331e2208c430b83b122e605ec1768ef51eca19a41658ea082cb00fc0bd85c50bf21c6438f862d0e2e1a940b28c890e421bd436683c5039e2b341b98b2d16421cb47648bf3087e3ebc0be40c98bf21c6438f862d00ce038c89a816506661c8437a8617007e05d41d88f110fbe052c10d819101922e220cdc0f9211d06465cc91990af105d62fc87190e3e18b438b86a5226a059464487210dea0f1401f81cf03360dcc0ba847682e717140b9825e82eb2c2c407819082cb06a401f40e38bf21c640338c890e421bd401f80e3146a05946448a2d0f3606d45054165a29a282a071c067007e038c0bd85c902ca069c1d8822f076205d20d3c5f90e32322439086f50e3e18b450b81f514210596033843101c717e438c913519121c8437a871f0c5a0f1401f81cf147e28143ce87a101c6064451c40e3a26a32248a68a0c80cf038c0bd80670b8a034a033c03f01c605ec2fc87210dea172403387c908622a340b2817b0b5629b2033c03f01c605ec2e485f90e421bd438f862d034e07040e883b1045e05545528ec90636019a0e8c5f9034e1c7c31687210dea038c0bd85c9038207d453741c1807e2ad43f78a7502cb019c19c833102c9069e21880e38bf21c8437a871f0c5a1c6401f83c5034e0b6c19981a9042e093c07187c90382019c06941c1807e17e438c871f0c5a069c0d4824f042e0f1439086f505b629a4071c6cd226a1cb47d78ec917e610fc3e584a901c506a63ba8c6e834f17e439086f50e3e18b438c803f034e085c12781a90f9229a40dac3b10696019c18d8d2f0b963d92033c3b10c2e45cc7888c97046203e403341a9a26a3b2421f8a6b063632c20d3c1a7229a29a20d3c5f90e3244d48a68a6a8333479c37b41918e5a10fc7648bf302fb278425481a7062d052e0df8295208a052c1ce8f7f0bd649343788fe482eb136c37b852b10de105408bc1170ced05a628c816389b6479c27f4155837e0ba40a38f751ff5052e0df814a829f08b4546414b87360d348dc41459e5e0dd40f5412f84c20f72070c0e1163104868978a0c820f170c07c812081e329bc28d8a6a807f003c008803f004203c40a2814b0bea3c34137809d025e041c362811b0246044c8978a371dce2382083c71f0c5a041a097c011007e00840a280f11e1a09bc04e85f50e321a6c3628113225e04bc7738168829717d48978f0d0e321c7c13786f90c5a02744ba896d1fae03ba0a2c14501e200fc010801119221b1408d81230226243c7738b08828b00fc01080111922268a078c03f002200840a280f119222aac2fa87230d6a3a8c137809d14fa27ec8c890e90746088c7b78aa482930d343994107835203be22c85c31d9a1bec91284bb01de17642e58f8d1a2216f42b2810681e3051401f85f50e3e18b4008802112fa260c4c680d712ca3a4c07890f0828b00fc010801112f629b42fa87210dea0804878840514de299c6218ecd044629ac25d8856813b170c1648bf70146027414c80830b1e1af42558d2101f2114c2de413f86364584413413797ee01d4051858e822f0b3c35e403f801e004401f85c702f600fc09b8117027e0ec430b86c50fbe3c8a09fc03f026e045c6c786c4822f185c09f8145002217d408b89a3161237a458a41178e321be430b8459022e1c9420285e30bc216840f98fe718021db413781c1096619a20a2c0110402171c75586c517c6268c1c88282818f171c8338eab0bca17840634137807e034c30b8137027f0ec40d64137802243c42028a6d022f185c2e384590e4a1bec82a85e1013a16fc161871a807f00fc08b8137225e1b1408990f11292292209bc0110c2e0a7a08bc011007e17bc06985c31d7900fe0088137022e44bc09f803f076203048978145011a15ba0a2c5f90e321be42cd8405028a25b48318a36827f04fc08b403f807e1b1209fd12f0d8a259c0918a0c822f04dc00880d3022e27e44fe851b21aa04fc202814513f5045e09b80d3002204fc08b90f1080a051471f4117826e034c09f80110bf21c6436e8ea321e209e41398405028a1f5c4c18a970fa61fa420484f311ea045c1c880770c36303c319806e828b0ec4060861715063bd476686fb0e4a159407785e508ce034209fc01121e210142fa872114da29ac37a8a6f08b23b3437d851b1e3a1c742f38019028504de00881370292)) (q (ReplayFast.packedGroup 6 0x2aaa0d4c1991571040e024810303ce0532012c025010e0054044828f0b8a16fa0d3c09f05e906560078a9917262e5c5858b89224a28e40628b9b030600fa0c9c4b901a10646007815080b711ac02d418f80b207e424d82fb0c6e3cda020c5c505f21cac04f8040830b2ea45b38ac313e239545e34183837e3dc20c0c5fd01324a5c346417d8c2e06b20bdc5c709a6019c13e4177823608848b24175a1d227fa0b9ca7f156a0c844fe416fa34617d20b4c2af0515002e575800b15c90596236885e82c7038c501414f868a48341d9414b828e13120a1c2fd21bd04f62fe84928263015c01040cd8c2e0ec406681ac825f3fb42f48876825b0b0c17b4111a51a23aa085c029002e0a3a084c51b05a1041e54f842d028103c628c895e81cf27bc0918ba681c729040918976816317ac1a3834910de1404058814c81c325dc08d88ea81bf14ac43680b08197051c08840c7a0e2167a062c34507723ec205ec56501a1006622c8ecd0df6050c00c871c81730d1c60a40b7868a0652020c2c70081009e39780270d2901ce04f801e80ab027c1448073083a051c02a40b18c9a1afa053c23f1e9101be00b81bd025a465a022c0a5203201140f6401d80ae008400e8069a0ce31ba033c0a108350076007801c8087115c017401d807e015c03380a50042007422c86fb08761c4200ec069007e015c03380b70042010c28c806f003a1064353888f014e051c1d482c7098901be0378066814f0a0414488370e65010e02b80690085019e7ad805700d2019c021c3930bf21c6480b90f11a32010c6b74069807e01a48e2805700423244037c03f014a015c01085c31d4609bc5fb80a51612413458a4069807e3b84034805700423244037912f1c7d01be51b851b148501a601f8ee1007e029c03482ad1acd01a603b805702e2008401f806901363a8402b85f90e3e18b4010806f21e2101476684bb13e6299c7498a7480df015c010845908d644bc13d827521e21b143c88a0d0f26102408c86210c3e1b2c31a844d00de306a04dc5c301723a9c058406980ee17e438c8f51202e05c401f806900ae17e438f862d0042170c87884050136489405e89fb154a29f454b9191235241341d185cb014243fc08b40bd80ae00842e1803f21e21014912804308d6073c89782750d8a28dc3d487a50226102408c8d570c3e188c31286210c6a197c34186cb00de06cc15e844d17f6301c60d81bb0b6a16dc06340b9837e02e2053c5331a31026e555912f149501a62fc81310e31015e007800a80830ebc102400b80163d6c02b400b807e015c00585c7081e41542f28003008203842e390550c2e103c2f280031da63a74052901903da040c03480e307c901a66e78c010c123f9a001c617076222242338ef500061832020c6170b8e415403483d7008101a6845812f1c61010630b85c7014a40640f6810301960ccc0b9400b807e015c020823d22f20904118861700d23b4c00580f9020e1ee4306400b80d2002c01f834b00ae185c020823d00ce45e404d86170c02090411883b507aa1ee40848d17095a12d40bb4069801600fc02b86170b861cec034809b915e183a034c057007e002c39d85c30bfe010412082310c2e1ee40348267096a029a034c03f008209043dc849500ae002c39d85c31df60c341ea83b50bfe08f48bc82310c2e0f141778267096e12b42e584b50136145c28a85190bf23a8438f862d00d207bc27d848c80d302842448068813705bc08580bc80d309bc28b85e70bd6139c272802f01be09b41538d5d00d2031404d40df81be080c6f540df83f607fc70b40c581ce037c6bf409b9cfa35cc7378e7107de39b2034cd751cf239dc73a85db098d01160819212808301141d89047076e0ed430b803f00ae010419c80cf00d217fc2e1809b018a03c424485af090a04f40f582ef096e064c2f385eb222e063c2848446827b185c05340f187620edc0f881ed025a42ac779409b80d2170c2ff83b7019e0ec430b809b090a058c053cf9302961eca04dc3b1076e0ed40f881ed0206484c09e8ef280d30edc067849506720f4c1d890470c2e0f140e786011da6329c08380a705460acc1558cf319be3034663807f060600dc3818c71013605c403481f90516346a04dc7290719010602283b1076e185c01f805702e603c42ff85c30082121404d803f029e058e8dc90b30179053e6e7814ba04a02f204dc09b0762411c1da824280830ec430b8173208e0edc1da81f103da040c93192131de604f4020847f1f2504f622884ad091903c601f8057008a0ec48238617076e0ed41f3814501e2026c3dc8ea70252182475f41298c2e332430540f183e207b408192130251038e307860d04260c3c27b8ef30a7e123a022c6170089038611e9179048208c4199908b0586034422984cb0e2103360db8714819748540a9801905b1032606884d3231d031e87f9027059e00ba062c139239d02c622c900e80cf15bc89787fb0a3e148454c404587ca0ac41f1400b807e015c12280b1014a171c00581ed00ce15fc10980451be6031c0c040b1807e02c43aa80c50aaa156c2ae80cf03021fac04d87b8818b1dd412286191d66262c26684908163091430c85c31d4e1094033855b0aba033c3f587b91e22026c0c040678eea3acc4c584cd0d85011612280a503da084c2e38775039a14fc84587eb0626) (ReplayFast.packedGroup 6 0x2bb48ca8b34814704c400e8087012a17d439186b50e421bd438b86a5003e1c6434d803f1e1a0d54878826f0e1a02845b4884904ea09ec835851b023206cc204892d02c23e1c2998077183d02862b088830abe11bc0204095812a014c00e803f145646545054095812a014c01f90f1079a101437b8a0d232a28da04ac01d00a628b4878840508160682043c053026217142d5801d145643c4202840b0dee28da042c0cb066e06fc0a1858f073d014e897805280cb17648e985768087170c24584930142010a029c065010e17e438c80530e3e18b43428085001e43c4202809514da29f40518a8b003a45a40b982b91d2635247e084bb0279028e2fc87230d6a003c1cb8a9722ee07348e58172812b003c04380d321e210140298085192202543e18a6714f20cdc1cb8a7b0bde13747fd80cb026a1eba04ac065010e17e438f862d00a6003c0698c910e461ad40d491911d2643a41d184bf0436089453487c91c92074419b8139022d014e03280870bf21c8437a871f0c5a003c02982db130643c4751840504de034c00c800c810f0194007805305b6146c29081d1010e26042f78f5b09b602540064087801e019429081d10a363b845359195152d02162fa800f00ae14f42e58065225e05cc38f862d01a607042ec84bb17e643c42028a6d1d9a29a2032c00f225e0552029c1cf007e44bc751826f001a003c0aa8e5101a63244536814f02e6129453e40199e3a05cc2f380ef003101466328c5b0bae31a2015c919023e2c4a014c6bd00560e7200fc52b09b61bdc00f804d0185007e00f86f6804700b42e285970051007e8f285ef004601942e2841509b6140c770852b1eb601443a28941058e3cac00f860503aa35ea028c085011204bc8234029858e007a011c023082a136c28180290fc63b842958157163100a642c8023082a25040608b188047105426d804d0bde003c02882650052008c07f834f07620cea014c05109b617bc132807708621054770852b009a1ccc0a08167041206941c88029182d01467708f5b001a14ac6c08bb8809b013400a84db0bde01448f280530172041a028c04d002a136c2f78f5b0a564794028813510da1bdc20a8053005e360413491691631014e08e85ec80a3479429584db09fe21bc00781290299013637b8349009a0d1c3288f93002a22c2026c087068e0d1400a80a300a2014c02681f1001a2cba051c4db0b8e028c5ed804f05b1021e1a3833d010e04ac2948743016104ae1a3808702561d0c06f825282570ecc043c747068a205a00ac00f02560d1c1a48015025a021c044802f07f22a7c06f814c810f04ac2f483470692005409685c509b617bc2df8087005e05b427e83f100ca143c2e285e90c0616e20b6c5c5025617a42df8087025a0d1c1a491b5005d010e0448042825b005402886f6802b00542198015086e141a00ac16d0512005200fc5bb1c3a16fa00ac16d09b62f6c0958345002a003458e812b068a05b400a90051a6e410200ac0150b8a430c04f801f22720604096872e82db04ac1a483470b8a0644386816d005d064609583470bd2003c2f78025105a05b620a8c28825714ac7f7852b001e1e142cb8595032205b42e28203040a00bc386812b05520a7490d837b0299081626d8e0c8407003c3c285970b2a0644199816d89b617bc1f681410356051c0b6419189b604d4094852b09fd05b62e283ed172a1cfc43a814c825305b409482030a560642101c53302da04a62199252817f02fc36181290ba60bba0f0c3f503c1052e28384ff216a052a100cc5d0c0103860708a02832708340c941fb88f621bc871850083f3023c0bb40298052005c76b86d683eb136c061c5010866030a0c4c5cb0311030e26d8d02817f02fc06185d1025105e60078392811b24643a0800f03a2244c89788d91d4609bc0bc81f5121602342fc8719033244d4486408d8a32219c0fc808c83eb1d0400e8e31075212cc1d9891706360c2c48482ef03ea146418c8f5b011907d62fc90ef0e3e0e8c31691630c2505e6751826f001a243c648891482af1374353815681b7036c819412d8b8a04b205bc597016d02e61c480b882e706a45614143810e05e209dc5c50275002601b800902850556557815503e62adc87885f51d46101438c826f0df205cc546907303431bdc0ca4173813a034a0aacab701a6055455789fd156a07ec2fa90f11d4629fc0b9840504de35244358aa5001a17f425d8eca82ab2ad40e78ab113fa1f6c3ee85f50e3e1c8c31686b500d62abc0fa8a7f03e606848d491911d2643a42e683a3043607dc0728aa51c9219ac0df904502aa04140b891b8827b022c09e41fb956e07d60e081f281bf136c06f418596ce35040078bbb16622f3c56180d707a206143578395003507ce58f81f503e62c920fac4ed163e2c948f381f5001e29bc830811306b907d6592851903ea003c53781f9a2a61b120facb25163e07ce0f98195003a445457f41f3964a07cc0078a6f1ada044c0ca906b244e24420f9c00f0d8a29ba0f7caa3007e42820f6d05f18dd079e30b83330ec5078e07c846883a7046c4f141d191f2073606988f5039a324447841cd920243c4202840b0dee23ca0e0c14f00ad06f649a926911a906de30085e5073106d655188fc8367089c921857c83531fbc0d48c6f156906a655c80d303522a841e68a931922)))) (q (q (ReplayFast.packedGroup 6 0x41ac51b40a1963a026c507912f162d027e04d809f176a02844a383910ea22c5a050d06b171635b4362409f813e015c8928a4c813f0e1c3a881331639026e0078aad013e026c4fd8aa70172015a04dc00f1566026a04fc00f155a1f6453e809f064227ec55380a1014731bc01340a1801e028c069409f801e034c0078aad10d634bc2e58aa7014227ec04f8a8b003a028e0628a6c813f12fc04f40a18b961a44029409f801e1a440aa409b80ae2a9a040c11f21b101fe03f82e105c633c203fccc305be331203ec5fb07ca3bfa03dc8fb06be3d5203ccf0114e101be013803f0ada3cc2014c1cf036a1aa40478a18802f072c0e48017005100ae4b0895d005624a400781d10c2e01bc04683b1035a044436786630d0e01e414f8aa3212d01e6007811111d600ac49483b111aa074449a81bd015203ec15c831b073a2a44788406f811a00ac494800f03a21d7402581111b0d012e1d88617019a0b24307908f01320e7410980f8805725344ae800f03a201bc49a80791286102c7458113154600ac1e2800f12c2214c0df818302f2044402591ad1cc501e603c9195011901e629588d500de07b44ab800f03a22584802826b03f6044c3f385ad1d2e04140de8fed011901be6488960809b14ac4474049952a263c0478a02802b01bc76d80bd001e012400a8685014601ec03f878f1f821fb2024c01f00f90056342807b00fe012423e8049103a01f403c804d00de005400e40798d360d4c024807d1016026c3c9806f0d9a013403c808100f609bc00680732006457c037409b8d0a01ec03f8d911039012634d8dc3013e012404d806f00fa1a1403d807f001a028402680791ff606fc19b8147026a163c7bb802e813f012404d86cd0d0a020403d807f080a027c6c884790f31027e366808100f611e442740498d36370c03e804d0136027c02484590d0a01ec03f80a08093107c026868500f601fc16b80491ff602864428d910f51027e04d807d0d0a013403c809f098a02dc051806f00f601fc00e8106813f01f434d835502261064282409b81461c8c35a869b009a01e4164809b0532370c09b409b809a1a6c037809b0306370c006409b814601f439186b50d360134862826f00ea17ac2f48355027644f203ec04d0162026c03e8847101e035c431807d8162026c39186b50cc2013403e807b00fe027c05080b3001e1f5c40a8fbd05921ddc052908b0562369a059c26f009a035c862800f0f79028603e8661009a01ec424800f0f8e3ef440581830edd027e026806f013e003442481831015027e04f8885009a01bc05188150166007204fc04d010201ec22c80d7001e1ef407f80a51efa38c204dc68500f601fc061809f01861a14051806f00f601fc04d8d911f82003c0d4409b8f32028403e87a90cc2013403d8fbd0f26026c3b040c38d0a028c03d807f020d02c634280a300f601fc05880c3020f1ec47e088a8818711ac083826f0185041e026806f001a22140c1881c81871a6c00783530fc102c6366806f020e030c0588026813f1e846c8809e81871b34083804d00de027c897880f018a1e82058c1ed10c5013645180b110aa02f438c86cd009a041c438404d81622154040807b0d9a400c06188190099030e26e888a809b228c058885500de028c1e2802100a6226c3da83cd009902c603780a3078a008406180b11135030e03780a3078a0084451800f01a644bc3da80c30f0237a402640c380de228c0518ea304de39443c686c4809b013443840b183da478c40a40a3817a028c05880c2820f020403d8ffc81ff198403e807b01fd030e03788a9038220aa058c0a300de02c402b80c30c2e0b6c3d688a3103a0ec416481b681ff3ef43b540c380de015c451806f00ae1ec407f800f018503fe03780570e32221407f868500fe01ec173826f00de015c366869b001a20744278355037e3ebc08981eb048a226207fc71900f601bc02b869b0cc201f440e835501361df47de811b10d23b643a640c380de015c3f040b98742014a058c0a300f20eca051c0a3016202e205ec5f500dd02c60588805018a20fa058c0a3016202e63ca8713107502c641d806f004200fc402818310710286007878e813f003c3e7406f912a027c42288bd00de1e2403d807f01621eec7e0868b0cce0282058c8b7112a22f4040807b01621994368882f01ae07b442e8fab113d02c644a809f108a01bc3c480a180fa01ec0ef81dd1f4e044c10f889f0eb6422443d8fbd014101be03781ed112901be44a882f00de214c401406f814201bc3dd88b7105e060c44a406f905e0b6c1a5806f01362252037c89506a2076416d834b013e0dac03c807d010201fc0df8c93190a322c22f85b5249a0b3c0bc867100de306402340a3801e1f0204fc09f1129028600787f2813f326c41740738bce138426e84df0046092c039802e8083010416180990ace02f204ac131007e49bc043c2c90b8a209c5fb80750e1a0c6c076809f069a18ac0f183a32315009e00e8131007e025400f8027032a43c4205884b1d4609bc0508b72804f021c04a801f01460f34098801d007e3a8c2fa826f0e3e18b40138b8f232a2c42013c70d00be2fcc18d85cb05f2209c1798f2b013e026458482c3004d028e00e803f001e028c53491951515028e04a8131003a00fc05187f71d4609bc0508ad28147015c00e803f0146) (q (ReplayFast.packedGroup 6 0x6e42f38c210b7203e45388f01011a0d5204dc56100d102361378113030101ce020806919220292034c0410022009c58b40418082214c0014041808217d438f862d001e01a40398b1101362c32034c0410022003c046806914e2014c4f940698022003c0aa80690b864252046c0690082004400785c303e6146c835862f011a101484a80a707120bac76640418022003c054804104de07cc28d80b31e0229a2059c0a9001e0044020826f03e60f3402fcf0d14e10106054801100d2015c00781f30a3602cc2e2870d016e010418d80b500be3a8458040b795fa0f3458b405f8a3617d439186b50e421bd438f862d016a2c145768a69100e2c042ed81b321de0f44362827504f643c420485df093a0c240fb811900bd02d62fa871f0c5a3b241e68b28816707cc2fa871f0c5a02cc58080b1965202c476440b38bea1c6437c805320e6282a058ca1316520c8457a40a9802201a42fa871f0c5a1c6434d800f032a2c244088b1114d62bec1a98ec904de0c6c03980418e56010436d4069815202c442980b317622e3403490f08167004405480b122d20b14926916b03760d14444823b02f502c659380b10bea1c7c316809b165902c659390f1161e102c58140a980220d2c50a8053164d0046008800f18de412c8bc406988162dda008c069001e00440f691e3014f02a45368115162d01a605380690149029e0f68075014e00fc0078aa6814f478c00780b08023029c034800f0022029c06280b183da003413780a99e1a29b2053c0a703da2c62053d1e3002300fc00781ed154e00fc0f68010814b015c0104089809640a203bc01f002d012e02b83b10052185c7d98bb8805300a402b839100560f54115821b0c2e003c05f8f651f663dbc307824101d603d42e5854d163a012c04480a516f6015c053807713e207e452d40a793c612045294077897e436403b40a582e6029c0aa408980ae003c1ea8f6f0056258c0708089014a029e54a8049097e312a052c11b224a27aa044c1d302a900a605280570c2e003c2d88e4f0ea202240f68245049a3dbc218873116f61e2c0678585010600a2044c7510c2e16c4052805705aa02240f08b1c8113015c222843d086e14ac05380bf010602240b240a780ae003c12080eb02a22a8c0da8d4f1bc2377c6f180331d1902961238057017e1d443558b1c81432cac13b8a7680af000c2b086170142029465785ab001e326c84d805703da185c861867b0bea1c6436e808d14e244dc58640a59a123674361407980f2028e60881f28143326c84d8057164d027e0d78d1c81373a8c0ae90f0812b2d140078a7b010e2d2c8978a1b168e0314577408796962d14013883518dd01d68b0800c800f0eac33c800680e72c340908a6a802f185c77a8edd0762326c1a5868f0ad607248998016802b0054374406f802a1c3a02fc0150c89015600a82ba809b005479f4043802a1b22003c0150c95000e00180071775008e0478ed4803b00cc60e4007800e007402b8bb2803b22441d94007800e2c6a008cb8b0fca2762003c011000e003c5558bb3003a03140374007800e00465258bb3112231bc0294007800e2ecc5d78b79079a007c5c74007a3c62ecc5a98e510129000e02180230006026c003804d1d4609bc00884d10249004600f800f009a004402a917918dd01562fa871f0c5a185482580a7084212ec43585d90636172c1df802105861caa026cb4f162e2ec47868e5104de0274043800c800f026c0038bab162e01345ba8bb1027e017a026cb171762458404e40078006026c0138075000e03145788ea31ca21b14878826f022610140268b09079a37a457e8787134501360898817009a00440398504800f2c64013806f00220ee436290f10226101400380550a3614840b5893680ab2ddc1cb8b8c800f45a416283b901820154003406fa2d20b04162916b068a0ee4060800f0b8e01bc69886c521e21014089809f000e300c439409f87123c9203ac1f3018a2eb2001c003162e2acc02b4003a29a000c1d880c10096185c347876880073bd41d886170c1a12e42a680c10006015c025827f1e22007c10d8bab24722e2a011c04300ea008a03bc6ef0e1215ec10d85dd06363c42001c345000501d65dc8897163a012e1d8804b02f9008e021809b17722d5403b826f163a2ed4164882722d2027418d832d00460a6c04f87010df21ad438480750bb617a40c4409f813a2dec16488970b3641cc2028b910a56052c00d407786a642645da406f911206ec0bd40438086293404d91251769010e04f80a10136010c897806f0b962d3c1908d2e80df016c1dc860d0c2a44bc5a78bab064239448cd8487128d016e8978b4f15ba0054190912f11023c3431586c50bea34bc435827106120e9c08987190e46127434286b521d2086c072864b0d060afc7e0808b03ae07c44ec4043948a026c04f8a1d0f56028403780a30f5631bc00a83b9068a17d439086f50e3e18b418f832501363a8c13a827b04de290c52390f1080a292405b805b073606ec02185cd191a0f1c10e82251e7e238403b83891af1010e5f985d9145612ec021405b802a290c2fa87210dea1c7c37e87190d361e9404d896d00b6088c0af8de9191a3b3c1f585a480df43c472886c5080a0f441e48113002a07dc3d28d2f10d60c2424e80e50c9602d433c866f07560dac013806f1c4a) (ReplayFast.packedGroup 6 0x1a5c00e8cef19b60bf412d800906d605e41e283d5004e34ac04d806f01d201446a28c7d0a1600046a1401d807e024c03686350c7e18cc32d85ef0be20074660803100ca315c79081cf02a100c666087350062073c7908c3101d6079464180fd0066097466e4033862a064c67681ff036100c62f785f1154605bc0e3401d807e024c036863b0d2e18cc02c85ef0be20bf400e8031007230bc62a803301d6020c782865b039e079464080fd0076330c18a84290326334466c81ff094100ee3238f6306d6332c1ea817880730bf401f809300b200241b5817924fa0f141ea832705b60b7401c824104622f7c18a866901a212540218be500de07f462681e5193100e62f785ff0be207bc6118c5901d6309c2148eee80630bf4036863b0d2e18d431f80310012009c1b583c502f100c62f785f118aa00c40e78033a1423a8c55140318116024406d803100f1007603686350c7e18cc782803f0bde17c40a881cf003a00f4048807f01b600c62148cd0803b17bc2f8815103d230bc12d800906d605e41ea809a801700fc03a8bd10126026404385f102e6007400582b704de338401881710066013c60e4031807e397c653804d0be205cc2f78094801700742f88173007e01d45e880930132021c2fd85ef00620bf401d83c5070e0e441f2832b00160e8c34986371f0601b401a803906ae1a6435283711e7232746288cad213a054403d80450a1900ee04c8075010e2f4400e80310be205cc2f7803b1dfe0dac0048053009a02565b380951156249a029c2ad193901362f780070bf600ac1128fcb178d00ee01f807517a2024c04c8087003a00c417e81711e6a18ec34b809d065100ce2f8817305fa3cd431d8697065217bc01c803706a61a7c37590c100a500c601f809319d2327c0268035007200cc0188c5719ca30c40b8819f00763cd46758ce70c7a15d424b8f6c809b01b431d863d0d2e1ab4379865319c633b43048cef060212745fc88b3043a0132018c5ef0be200c401a8039006600dc62b8ce5186233040a98151020601ec7c28ea4813717bc2f88151031a07a46128293187d01962f785f11862026c62b401d803a2f4404c8087014a02740098c1d17b9004e2f88065006a00cc01b843d18aa004c617409d813a029e2f78006814b0ab400e40a380663ca4554409d979a17c48928172803b17c40b9803f00ea2f440498099010e0adc1378ce105fa00740b88f350c761a5c194804f9e1a44945e6401d8bf617bc2ff801d0402001c093401d8bde17c4027815302a2042c0f482db003a30ea04dc1e902a1026601f8be0811b17bc3278ba0810f0a945f140698be201a45b0408199b6332c3048cd880f300fc03f8c37185e0b746194075888210d42f1850f00e715840014013833a004a034c277150d019601c80371999017e00a863280b7102c0634055800a3182029c0071799011e0798254807f0ac45f1402781b20b8c19340198022006400383910ea22cba00cc00f01a6001c07389ef178a0064008802b0a4a02041108655030e062c370827704ea09ec52c8ab315d205dc0ad8cf901aa102402a4011802200660038ba68023003c0698007178a2d944f782231a3a0ffc5dc4007801e001c01f80110fca034a008c011004e00fc00c8053000e02942fa87190d361be4007804700d2276c83990f10f0625cc8b59169058209bc4e284050386171c25980c8807f001c01389d3000e02942fa87230d6a015c008800f004e02540ca822307960e8c1e887210dea1c7c37e87190d36011c5d28ba3068a32342d3829100d648fc360893e8033001c0138011001e02ea003c0270022003c02f803f0bea031438c871f0e4218b437a800700a6016c0aa89f9226a43c428d89f70006101400c405b80ca00440038053007e17d438f862d00be0314013805b1bd228fc8788ea30006101413780ef00190196008800700a600fc2fa87210dea1c7c31687190df2017c06283b9004e25ac4b78975079a146c2cd896900ca10140558002800f00fc2fa87230d6a1c7c316805f018a0dac02b80270022003c03a807313ca27744da877913d225c403c91a922fa43a426184bd0b9e07dc0034075811a05ca039c05b1bd202545cf84a51475016e3f28194807f009c008800f00e6015c0088027007e017c007807500b6146c3398b9f139e2a6c8a48f0d064209bc04e8a3a80b7009c01f8075001e015c008805f0bee1c6434d805b013a0a24164826f05321af41d183531b623f1c540405b80ae0044013803f001e17dc39186b50e3e18b438c86dd00ea34fc02f8099010e273c4b884f100b610140774099807e02366d881751501021e0468de9010e43a451d408d9bd2088c0434079936a3a4c4b84075801e015c0138011007e01d454d8173151e36c40844073807e05540ca87e513b9017e013800f00e60034137805e80e73244001405f9d46017a034cf0d01a5011e5398d8f06a9009e0138041a32a000a013c04700820044013807300ae01a42fb871f03e62c0431680b080d3004402080270145011e0208011004e028c02080a50b8a01a404d8d9d0022009c02b800f0bee1c6434d808d008e029c2e9807904de0bdc04c872e80f3009c03c40a78b8a0ebc30985bb09b2179c0d385632055011e2e283af0b6a0b0c1638613008e0f0c108820b1831023605285c51b3a015c00785470a86))) (q (q (ReplayFast.packedGroup 6 0x209c00d82070636005400382b118bd001e0038055005e3b2425f87091e821be411190730031002e2e2800a800701040018025000a007c021804500ae00f401d8223004500ce03980330019010e0019125000100be02781230095000e0078003004b01cc77a4003808601cc001401f8a56136c27f852b09b601cc219850e802f005c23a401d806a023c01c401586360ccc02c4003800a019400e8155044600fc0128049078a007c02980d30006018c2e1817300be018400a83210bce011c7b485b9062a0b3c07c80f7012e00ba024c01d02aa088c032801f009a44fc33386b300cd00960aa83c500ca007c0d780d302e60c84001804d009212fc0128d07221e30e2001c0630005019e874817280cb004c01f40038a8e000a031c459000501860e1800280bf0714001404789d2000a01bc4e30005004e0b9806b0026000a012c10d001e00740248043044602b402390431b49004e2e282c90026209c5fb870d01da060c012819b01f20eec08780d0804b0ef401b4013801e017c0128877002611840a4405f859217a42ca920d073e07143994007800e4a42000c00700010026003800880b7001c0504049800e0122015c00700550166003818480af001c0714055800e15c2029c0070fe901460038af8809f001c5b8404d800e2a52025c0071391011600389768087001c543403f800e29da01ec00714a500ee0038a268073001c5834035800e2862016c0071661009e0038b128043001c4d6401f800e280a00ec007131d006600389d68023147402d400d800e0074003800100222d94006801900ee2cba008c00700222f1400ec1ed17710046006801d078a15b4008401d800e10c45e2801f000e003c069800d13de2964003800104ee447c5dc869f0d42137437586670dea167c2028ffb201a044c078400d800e2cbc8eb8007800e3d6c00e800d0072001c007884300050076003801f006a00ec00e8027006a2c5a00ec01d000e00b406f401d800e34d400e86290a5607d437b401d800e032c26e802123ca001c09a801c806b00140108057000e486c04280028043015c0038f5b004200d41a28765000500ee013881e8073007c003403783860e72009c8770592004a01ac027164d00ce6478002804f06640034017889200562a1800280030054015800f1576005c4f5811b00022d8410f80238b5a076c0d7910b000500560118ee1004614e44f580151706003c00f84db14ae140c04780af000630f47b58062804700145e08001001e2aec5b08ba10046005c4f581230b5a3a5c595808b17961c5418d8e548047009c0078abb024600545c18005178200045b08a570b5a008a00ac8ad124a000c7ad8ba1000200cc03089eb001e2aec04f910a80032cac0008015006a0e4404440019656000402581e6806b00ac5958b830c2e003c55d83b100960f9418d833314ae00d402089ea806b1efc047869f22861a240d782e505720ec41ce4033a32a2caa018c617072243ec0b48caf076e0ed407c8e2a804f27ac00bc0411655005630b8015229a005a000c001081d007600081aa802b0004392401380021502005c0011d79002679d81f2800b07b4001400197c60ad42f18be30012004c0cb906d17c600240098197034606740b8800b007e01d45e880930132021c00a80011a7633ac63c85d71a8600143048d26802b00fc0498c5700a2313c304805480272f4401f8075012600240b88f350c761a5c5f183910132021c0098015003a009c19382fd17b9009e2f7800700d1005603a8beb0132002c2eb807500122f4401f809302e23cd402c8633063e2f641e3801517e22f943048bee803b17c40538b61212e2a1a009cbe3055a01d40048bd117c60e441c4800b0132021c0098bd9014e17bc2f88027003a15c41e38be4804f17bc00380310bde17c400e8571011a0c840138162806317ec7a44027807e17fc17983130bde178c00c82c90786086410a906c803b175c089803f012605c479a86390d7618cc35b81cf03d63e2c00e901d1a5610a469183111a3e10f469385750a4d00762eb801d19de338c66e8609031e33b200ec5d700b20bf400a801d04ba020200eccf719fa182467d401380ea2faa004cbd1002600245ec85ef02fe001c015400997c60ab40098be3001601d45e88099010e2f7400e803f012601642f785f105fa009c0a8805118a231547c180090c660dac00a807d0c12319a013c2fd003a175c01f80930bca17ec2f785ff0be2009c64e8cdb18aa00c41f2807d19960dfc0fb83c7020201c48db81532426019c2b98b391d422cfa018cc9d00b205143048c6d19b2017c79c4027839e0bf402c803f0be23e0c004803d0c6618e431d836b0cde1a5c0bc807d078a051419382dd004e037465f8c2b194610a43048cb3197a1284628810302b1009e6358c7d002a182463d401d807e17bc2f88ce9196a319466a8151006e00240e7836b02f201f41e281450dce31da009cbe317a2026404380750bde17c40098ce9004e31940a8801d039e07a466a803d1891009e04c8075010e004c67482fd17c600fc5e880930bde17c401a806d0c6618ec156865b0d2e3354004836b02f207bc1e283d5039e009c6928c4903ca325407e8f62803b00fc04985ef0be2054403d81cf03d20b6c0518c488027026400585d717c600fc03a8bd10126016404382ad002601b4319863b1e0a) (ReplayFast.packedGroup 2 0xb401c800503e612fc0038035001e0024887912300b6335a004c003000e008400e800d0052185c0029047185a002402e802a8007001c001400b88160f040134007801a000400380390016004e00f8026801700140f9802d097e41cc20586ff006e01cc3698016800f0014020800f0016004c0008d8704de)) (q (ReplayFast.packedGroup 1 0xe40008051005a00140f984bf006a003c01f800b21050026002800303e6001c01a800f208e00e40068009076600c4015800100b6004400940098006) (ReplayFast.packedGroup 0 0xcc0018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25796 : (runProg 6 (evenMask 217) (s25796,get4 s25796 0) p25796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h94 h100 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s25796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4362 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R Z5205 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7199,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4625 u45 45) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z5346 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1954,Z6238,Z1954,Z1954⟩,⟨Z3521,(R Z7742 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z415 65),(R Z4797 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R (R Z5536 u29 29) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u110 110),Z6506,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3783⟩,⟨⟨Z559,Z4942,Z559,Z559⟩,⟨Z1421,(R (R Z5739 u53 53) u114 114),Z1421,Z1421⟩,⟨Z2487,(R Z6844 u28 28),Z2487,Z2487⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4402 u29 29) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,(R Z5241 u114 114),Z771,Z771⟩,⟨(R Z1763 u114 114),Z6026,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z3321,Z7273,Z3321,Z3321⟩⟩,⟨⟨Z291,(R (R Z4674 u114 114) u115 115),Z291,Z291⟩,⟨(R u84 Z1001 84),(R Z5379 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),(R u61 Z6299 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3569⟩,⟨⟨Z457,Z4831,Z457,Z457⟩,⟨Z1197,(R (R Z5568 u29 29) u53 53),Z1197,Z1197⟩,⟨Z2261,Z6574,Z2261,Z2261⟩,Z3863⟩,⟨⟨Z589,(R Z4969 u29 29),Z589,Z589⟩,⟨(R Z1499 u125 125),(R (R Z5777 u114 114) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6920,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4456 u53 53),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z798,(R Z5275 u124 124),Z798,Z798⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6070,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z3375,Z7415,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),Z4735,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1051,(R (R Z5413 u53 53) u124 124),Z1051,Z1051⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,Z3645⟩,⟨⟨Z481,(R Z4865 u120 120),Z481,Z481⟩,⟨(R u121 Z1270 121),(R Z5609 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,Z6690,Z2339,Z2339⟩,(R Z3996 u29 29)⟩,⟨⟨Z638,Z5005,Z638,Z638⟩,⟨(R u127 Z1598 127),(R (R Z5841 u114 114) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2771 u125 125),Z7061,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4558 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),(R Z5319 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,Z6134,Z1914,Z1914⟩,⟨Z3452,(R Z7522 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z341 7),(R Z4776 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R Z5490 u53 53),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R u61 (R Z6411 u28 28) 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3715⟩,⟨⟨(R Z515 u43 43),(R (R Z4899 u53 53) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1336 u94 94),(R (R Z5641 u114 114) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6780,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z4055⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5039 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1654 u94 94),(R u61 Z5911 61),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2951 121),(R Z7130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4378 u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z5218 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,Z5986,Z1720,Z1720⟩,⟨(R u127 Z3257 127),Z7237,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4634 u45 45) u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z902 84),Z5363,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1969,(R Z6254 u28 28),Z1969,Z1969⟩,⟨Z3531,(R Z7765 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z424 65),(R Z4813 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R (R Z5543 u29 29) u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2219 107),(R Z6538 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3827⟩,⟨⟨(R Z571 u28 28),(R Z4947 u115 115),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1428 84),(R Z5761 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2499,Z6888,Z2499,Z2499⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4410 u29 29) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,Z5258,Z779,Z779⟩,⟨(R Z1791 u43 43),(R u61 Z6039 61),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3327,Z7302,Z3327,Z3327⟩⟩,⟨⟨Z295,(R (R Z4683 u114 114) u120 120),Z295,Z295⟩,⟨(R u84 Z1007 84),(R (R Z5393 u45 45) u53 53),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),(R u61 (R Z6311 u28 28) 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3609⟩,⟨⟨Z464,(R Z4836 u124 124),Z464,Z464⟩,⟨(R Z1205 u20 20),(R (R (R Z5574 u29 29) u114 114) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2269 107),(R u61 Z6587 61),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3875⟩,⟨⟨Z596,(R (R Z4975 u29 29) u53 53),Z596,Z596⟩,⟨(R Z1574 u29 29),(R (R Z5786 u120 120) u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6976,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4523 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z802,(R (R Z5288 u45 45) u53 53),Z802,Z802⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),Z4741,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,(R Z5424 u29 29),Z1058,Z1058⟩,⟨(R Z2055 u36 36),(R u61 (R Z6363 u28 28) 61),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3661⟩,⟨⟨Z485,(R (R Z4879 u45 45) u53 53),Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5614 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6733,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4018 u45 45)⟩,⟨⟨Z647,(R Z5010 u124 124),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5857 u53 53) u114 114) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u114 114) u120 120),Z7074,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4272⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4567 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z854 65),(R Z5329 u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,Z6166,Z1923,Z1923⟩,⟨Z3458,(R Z7592 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z361 71),(R Z4781 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5504 u53 53) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6430,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3729⟩,⟨⟨(R u107 Z526 107),Z4926,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1340 u94 94),(R Z5709 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6788,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,(R Z4066 u29 29)⟩,⟨⟨Z689,(R (R Z5044 u114 114) u120 120),Z689,Z689⟩,⟨Z1659,(R u61 Z5927 61),Z1659,Z1659⟩,⟨(R u121 Z2962 121),Z7164,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4300 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4384 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z5228 u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),Z5994,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7250 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z268,(R (R Z4640 u45 45) u120 120),Z268,Z268⟩,⟨Z917,(R Z5369 u53 53),Z917,Z917⟩,⟨(R Z1975 u110 110),Z6270,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3546⟩,⟨⟨Z436,(R Z4819 u29 29),Z436,Z436⟩,⟨(R u71 Z1167 71),(R (R Z5548 u29 29) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z6546 u28 28),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3831⟩,⟨⟨Z575,Z4953,Z575,Z575⟩,⟨(R u84 Z1437 84),(R (R Z5766 u45 45) u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2504 u110 110),Z6895,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R Z4197 u29 29)⟩⟩,⟨⟨⟨Z35,(R (R Z4416 u29 29) u124 124),Z35,Z35⟩,⟨Z787,(R Z5263 u115 115),Z787,Z787⟩,⟨(R u100 Z1845 100),Z6050,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z3339,Z7337,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4710 u53 53) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5398 u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2016 71),(R u61 Z6323 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3616⟩,⟨⟨Z470,(R Z4853 u114 114),Z470,Z470⟩,⟨(R u84 Z1213 84),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2275 107),Z6618,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3974⟩,⟨⟨(R Z621 u45 45),Z4981,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u127 Z1583 127),(R (R (R Z5824 u45 45) u53 53) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2757,Z7038,Z2757,Z2757⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4537 u53 53),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R Z5294 u53 53),Z806,Z806⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨Z3427,Z7463,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),(R Z4747 u53 53),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1070,(R Z5439 u53 53),Z1070,Z1070⟩,⟨(R u100 Z2067 100),Z6378,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3675⟩,⟨⟨Z489,(R Z4884 u115 115),Z489,Z489⟩,⟨Z1288,(R (R Z5628 u45 45) u53 53),Z1288,Z1288⟩,⟨(R u107 Z2428 107),Z6741,(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z4034 u53 53)⟩,⟨⟨Z653,(R Z5016 u115 115),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u61 Z5875 61),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2865 127),Z7079,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4276⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4575 u53 53),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z869,(R (R Z5334 u29 29) u114 114),Z869,Z869⟩,⟨Z1931,(R Z6194 u28 28),Z1931,Z1931⟩,⟨Z3488,(R Z7646 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z365 71),Z4788,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),(R (R Z5513 u29 29) u45 45),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6450,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3760⟩,⟨⟨Z546,(R Z4931 u114 114),Z546,Z546⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5715 u124 124),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2461,Z6814,Z2461,Z2461⟩,Z4082⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5054 u120 120) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R u61 Z5951 61),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7182,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4396 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R (R Z5233 u29 29) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1749 100),Z6006,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z3306 126),(R Z7256 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z287,(R Z4651 u114 114),Z287,Z287⟩,⟨(R u84 Z945 84),Z5375,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z6282,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3563⟩,⟨⟨Z450,(R (R Z4824 u29 29) u124 124),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R u61 (R Z6555 u28 28) 61),Z2242,Z2242⟩,Z3859⟩,⟨⟨Z579,(R Z4962 u53 53),Z579,Z579⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5771 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6910,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4439 u45 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z794,Z5270,Z794,Z794⟩,⟨(R u116 (R u100 Z1854 100) 116),(R u61 Z6059 61),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z3355,Z7403,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4716 u53 53) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5405 u114 114) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6334,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3632⟩,⟨⟨Z477,Z4861,Z477,Z477⟩,⟨(R u84 Z1225 84),(R Z5602 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u100 Z2283 100),Z6654,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3986⟩,⟨⟨Z629,(R Z4988 u120 120),Z629,Z629⟩,⟨(R u127 Z1592 127),(R (R (R Z5833 u45 45) u53 53) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2766 u125 125),Z7046,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4542 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,(R (R Z5308 u53 53) u124 124),Z810,Z810⟩,⟨Z1905,Z6122,Z1905,Z1905⟩,⟨Z3439,(R Z7491 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z337 7),(R Z4770 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1075,(R Z5468 u115 115),Z1075,Z1075⟩,⟨(R Z2080 u120 120),Z6390,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3691⟩,⟨⟨Z493,(R (R Z4890 u53 53) u114 114),Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5634 u53 53),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2434 107),Z6753,(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z674 u46 46),(R (R Z5030 u45 45) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1649,(R u61 Z5895 61),Z1649,Z1649⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7088,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4284 u45 45)⟩⟩,⟨⟨⟨Z194,(R Z4582 u124 124),Z194,Z194⟩,⟨Z883,Z5341,Z883,Z883⟩,⟨(R (R Z1949 u46 46) u54 54),Z6218,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z386,(R Z4793 u114 114),Z386,Z386⟩,⟨(R Z1128 u94 94),(R (R Z5519 u29 29) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2166,(R u61 Z6471 61),Z2166,Z2166⟩,Z3776⟩,⟨⟨Z551,Z4937,Z551,Z551⟩,⟨(R Z1390 u123 123),(R (R Z5729 u45 45) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6839 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4097 u114 114)⟩,⟨⟨(R u7 Z714 7),Z5198,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5966,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7194,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4363 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z5206 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨(R u127 Z3245 127),(R Z7205 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4626 u45 45) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),(R Z5348 u53 53),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1957,Z6242,Z1957,Z1957⟩,⟨Z3524,(R Z7743 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z418 65),Z4800,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R Z5538 u29 29) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6510,Z2186,Z2186⟩,Z3784⟩,⟨⟨Z561,(R Z4944 u45 45),Z561,Z561⟩,⟨(R u84 Z1422 84),(R (R Z5741 u114 114) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2488,(R Z6847 u28 28),Z2488,Z2488⟩,(R Z4108 u53 53)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4405 u29 29) u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,(R Z5243 u53 53),Z774,Z774⟩,⟨Z1765,(R u61 Z6031 61),Z1765,Z1765⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨Z292,(R (R Z4679 u53 53) u114 114),Z292,Z292⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1993 7),Z6302,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3570⟩,⟨⟨Z459,(R Z4832 u114 114),Z459,Z459⟩,⟨Z1198,(R (R Z5569 u29 29) u120 120),Z1198,Z1198⟩,⟨(R (R Z2264 u36 36) u43 43),Z6578,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3864⟩,⟨⟨Z591,(R (R Z4971 u29 29) u45 45),Z591,Z591⟩,⟨Z1553,(R (R Z5779 u53 53) u115 115),Z1553,Z1553⟩,⟨Z2632,Z6926,Z2632,Z2632⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4462 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z799,(R Z5285 u45 45),Z799,Z799⟩,⟨(R u100 Z1862 100),Z6074,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3382,Z7416,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),(R Z4737 u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R (R Z5415 u120 120) u124 124),Z1053,Z1053⟩,⟨Z2050,Z6354,Z2050,Z2050⟩,Z3647⟩,⟨⟨Z482,(R Z4866 u124 124),Z482,Z482⟩,⟨(R u121 Z1271 121),Z5610,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6698,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4010⟩,⟨⟨Z641,(R Z5006 u114 114),Z641,Z641⟩,⟨Z1600,(R (R Z5847 u53 53) u120 120),Z1600,Z1600⟩,⟨(R u126 Z2806 126),Z7067,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4559 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z5320,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R u61 Z6135 61),Z1919,Z1919⟩,⟨Z3454,(R Z7523 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z342 7),Z4777,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5495 u53 53) u114 114),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6414,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3725⟩,⟨⟨(R Z517 u43 43),(R (R Z4901 u120 120) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1337 u94 94),(R (R Z5647 u53 53) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2440 107),(R Z6783 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4058⟩,⟨⟨Z679,(R Z5040 u124 124),Z679,Z679⟩,⟨(R Z1655 u94 94),(R u61 (R Z5915 u28 28) 61),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2952 121),(R Z7132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4297 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4379 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),(R Z5224 u29 29),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R u61 Z5987 61),Z1729,Z1729⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7243,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z247,(R (R Z4635 u45 45) u53 53),Z247,Z247⟩,⟨(R u84 Z904 84),(R Z5365 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1971 u110 110),(R u61 (R Z6255 u28 28) 61),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3533,Z7809,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z427 65),(R Z4815 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5544 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),(R u61 (R Z6539 u28 28) 61),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3828⟩,⟨⟨(R Z572 u28 28),(R Z4948 u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1431 84),(R (R Z5762 u45 45) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2501 u110 110),Z6889,(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4411 u29 29) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,(R Z5260 u45 45),Z780,Z780⟩,⟨(R u100 Z1792 100),Z6042,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z3333,Z7304,Z3333,Z3333⟩⟩,⟨⟨Z296,(R (R Z4686 u114 114) u124 124),Z296,Z296⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5394 u45 45) u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2007 71),(R u61 Z6315 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3611⟩,⟨⟨Z465,Z4849,Z465,Z465⟩,⟨(R Z1207 u20 20),(R (R (R Z5575 u29 29) u114 114) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6598,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3881⟩,⟨⟨Z597,(R (R Z4976 u29 29) u120 120),Z597,Z597⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5817 u45 45) u114 114),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2748,(R Z6993 u28 28),Z2748,Z2748⟩,(R Z4224 u45 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z803,(R (R Z5289 u45 45) u120 120),Z803,Z803⟩,⟨(R Z1893 u45 45),(R u61 Z6083 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3388,(R Z7448 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),Z4744,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,(R (R Z5425 u29 29) u114 114),Z1060,Z1060⟩,⟨(R u100 Z2057 100),Z6366,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3665⟩,⟨⟨Z486,(R (R Z4880 u45 45) u120 120),Z486,Z486⟩,⟨(R u121 Z1279 121),(R Z5615 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u125 125),Z6734,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4026 u114 114)⟩,⟨⟨Z649,(R Z5013 u45 45),Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5858 u53 53) u114 114) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩,Z4273⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4568 u114 114),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z856 65),(R Z5330 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6174,Z1924,Z1924⟩,⟨Z3469,(R Z7593 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z362 71),(R Z4782 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R Z5506 u120 120) u124 124),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6434,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3754⟩,⟨⟨(R u107 Z529 107),Z4927,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1341,Z5710,Z1341,Z1341⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6789,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,(R Z4067 u29 29)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5045 u114 114) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R u61 Z5935 61),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2963 121),(R Z7178 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4302 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4389 u29 29) u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),(R (R Z5229 u29 29) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),(R u61 Z5995 61),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7252 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z269,(R (R Z4642 u45 45) u124 124),Z269,Z269⟩,⟨(R Z938 u20 20),(R Z5370 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1976 u110 110),(R u61 Z6271 61),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3547⟩,⟨⟨Z440,(R (R Z4820 u29 29) u114 114),Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R Z5549 u29 29) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6550 u28 28),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3832⟩,⟨⟨Z576,Z4956,Z576,Z576⟩,⟨(R Z1443 u124 124),(R Z5768 u114 114),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2506 u110 110),Z6900,(R Z2506 u110 110),(R Z2506 u110 110)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4430,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z788,(R Z5264 u53 53),Z788,Z788⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6054,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z3351,(R Z7359 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4711 u53 53) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5399 u53 53),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2018 71),Z6326,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3618⟩,⟨⟨Z472,(R Z4855 u53 53),Z472,Z472⟩,⟨(R u84 Z1219 84),Z5598,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6626,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3975⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4983 u45 45),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨(R u127 Z1586 127),(R (R (R Z5825 u45 45) u114 114) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2758,Z7039,Z2758,Z2758⟩,(R Z4238 u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4538 u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z807,(R Z5296 u124 124),Z807,Z807⟩,⟨Z1900,(R u61 Z6111 61),Z1900,Z1900⟩,⟨Z3428,Z7464,Z3428,Z3428⟩⟩,⟨⟨Z334,(R Z4748 u120 120),Z334,Z334⟩,⟨Z1072,(R Z5456 u45 45),Z1072,Z1072⟩,⟨(R u100 Z2069 100),(R u61 Z6379 61),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3677⟩,⟨⟨Z490,(R Z4885 u53 53),Z490,Z490⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5629 u45 45) u120 120),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6744,Z2429,Z2429⟩,(R Z4035 u53 53)⟩,⟨⟨Z654,(R Z5017 u53 53),Z654,Z654⟩,⟨Z1637,(R u61 Z5879 61),Z1637,Z1637⟩,⟨(R u127 Z2866 127),Z7081,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4281 u45 45)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4576 u53 53),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z871,(R (R Z5336 u29 29) u53 53),Z871,Z871⟩,⟨Z1937,(R u61 (R Z6195 u28 28) 61),Z1937,Z1937⟩,⟨Z3489,Z7673,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z368 71),Z4789,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u94 94),(R Z5514 u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z6454 u28 28),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3761⟩,⟨⟨Z547,(R Z4933 u53 53),Z547,Z547⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5725 u45 45),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2463,(R Z6819 u28 28),Z2463,Z2463⟩,Z4083⟩,⟨⟨(R u7 Z707 7),(R Z5194 u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7185,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4398 u29 29) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z5237,Z758,Z758⟩,⟨(R u100 Z1751 100),(R u61 Z6007 61),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z288,(R Z4659 u53 53),Z288,Z288⟩,⟨(R Z969 u115 115),(R Z5376 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1986 7),Z6290,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3564⟩,⟨⟨Z452,Z4827,Z452,Z452⟩,⟨Z1182,(R (R (R Z5563 u29 29) u45 45) u120 120),Z1182,Z1182⟩,⟨Z2254,(R Z6558 u28 28),Z2254,Z2254⟩,Z3860⟩,⟨⟨Z583,(R Z4963 u120 120),Z583,Z583⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5772 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6911,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4447 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R Z5271 u114 114),Z795,Z795⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6062 u28 28),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4722 u120 120) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1044 u29 29),(R (R Z5406 u114 114) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,(R u61 Z6335 61),Z2030,Z2030⟩,Z3633⟩,⟨⟨Z478,(R Z4862 u114 114),Z478,Z478⟩,⟨(R Z1232 u120 120),(R Z5604 u53 53),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2286 100),Z6674,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3987⟩,⟨⟨Z631,(R Z4989 u124 124),Z631,Z631⟩,⟨(R u127 Z1594 127),(R (R (R Z5835 u45 45) u120 120) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2767 u125 125),Z7049,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4546 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),(R (R Z5310 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1908,Z6126,Z1908,Z1908⟩,⟨Z3441,(R Z7502 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),Z4771,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,(R Z5469 u53 53),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6398,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3696⟩,⟨⟨Z496,(R (R Z4891 u114 114) u120 120),Z496,Z496⟩,⟨Z1317,(R Z5635 u120 120),Z1317,Z1317⟩,⟨(R u127 Z2435 127),(R Z6754 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z4043 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5032 u45 45) u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1650,(R u61 Z5899 61),Z1650,Z1650⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7091,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4285⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4583 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z884,Z5342,Z884,Z884⟩,⟨(R (R Z1950 u46 46) u54 54),Z6222,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3503,(R Z7733 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R Z4794 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R Z5532 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,Z3778⟩,⟨⟨Z553,(R Z4938 u29 29),Z553,Z553⟩,⟨(R Z1391 u123 123),(R (R Z5730 u45 45) u124 124),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6840 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4098 u114 114)⟩,⟨⟨(R u7 Z716 7),(R Z5200 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R u61 Z5967 61),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z3200 126),Z7195,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4346 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4371 u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z5212,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨(R u127 Z3246 127),(R Z7217 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4627 u45 45) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R Z5349 u120 120),Z895,Z895⟩,⟨Z1960,(R u61 Z6247 61),Z1960,Z1960⟩,⟨Z3528,(R Z7750 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z421 65),(R Z4808 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R Z5539 u29 29) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u110 110),Z6514,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3789⟩,⟨⟨Z564,Z4945,Z564,Z564⟩,⟨Z1423,(R (R Z5743 u53 53) u115 115),Z1423,Z1423⟩,⟨Z2489,Z6865,Z2489,Z2489⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4406 u29 29) u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z777,(R Z5244 u120 120),Z777,Z777⟩,⟨(R (R Z1787 u36 36) u43 43),Z6034,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z3325,Z7278,Z3325,Z3325⟩⟩,⟨⟨Z293,(R (R Z4680 u53 53) u114 114),Z293,Z293⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5390 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1995 7),(R u61 Z6307 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3572⟩,⟨⟨Z461,(R Z4834 u53 53),Z461,Z461⟩,⟨Z1202,(R (R Z5570 u29 29) u124 124),Z1202,Z1202⟩,⟨(R (R Z2266 u36 36) u43 43),Z6582,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3866⟩,⟨⟨Z594,(R Z4972 u29 29),Z594,Z594⟩,⟨Z1558,(R (R Z5783 u53 53) u120 120),Z1558,Z1558⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6941,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4463 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z800,(R (R Z5286 u45 45) u114 114),Z800,Z800⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6078,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z3384,Z7418,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),Z4738,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,(R Z5420 u29 29),Z1054,Z1054⟩,⟨(R Z2052 u36 36),Z6358,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3649⟩,⟨⟨Z483,(R Z4876 u45 45),Z483,Z483⟩,⟨(R u121 Z1274 121),(R Z5611 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6706,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4011⟩,⟨⟨Z644,(R Z5008 u53 53),Z644,Z644⟩,⟨Z1606,(R (R Z5848 u53 53) u124 124),Z1606,Z1606⟩,⟨(R u126 Z2807 126),Z7069,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4270⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z847 65),(R Z5324 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,Z6150,Z1920,Z1920⟩,⟨Z3455,(R Z7589 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z343 7),(R Z4778 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5496 u114 114) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6418,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3726⟩,⟨⟨(R Z519 u43 43),Z4921,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1338,(R (R Z5648 u53 53) u124 124),Z1338,Z1338⟩,⟨(R u127 Z2441 127),Z6785,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4059⟩,⟨⟨Z680,(R (R Z5042 u114 114) u115 115),Z680,Z680⟩,⟨(R Z1656 u94 94),(R u61 Z5919 61),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2953 121),(R Z7133 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4298 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4382 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),(R Z5225 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1731,(R Z5990 u28 28),Z1731,Z1731⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7244,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z262,(R (R Z4638 u45 45) u120 120),Z262,Z262⟩,⟨Z907,Z5366,Z907,Z907⟩,⟨(R Z1972 u110 110),Z6262,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3534,Z7812,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z430 65),(R Z4816 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5545 u29 29) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2233 107),(R Z6542 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3829⟩,⟨⟨Z573,(R Z4949 u120 120),Z573,Z573⟩,⟨Z1432,(R (R Z5764 u45 45) u53 53),Z1432,Z1432⟩,⟨(R Z2502 u110 110),Z6893,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4414 u29 29) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z783,Z5261,Z783,Z783⟩,⟨(R u107 (R u100 Z1793 100) 107),(R u61 Z6043 61),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z3335,Z7308,Z3335,Z3335⟩⟩,⟨⟨Z297,(R (R Z4688 u114 114) u124 124),Z297,Z297⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5395 u45 45) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2012 71),Z6318,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3613⟩,⟨⟨Z467,(R Z4851 u45 45),Z467,Z467⟩,⟨(R u84 Z1209 84),(R (R (R Z5581 u29 29) u53 53) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2272 107),Z6602,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3911⟩,⟨⟨Z598,(R (R Z4977 u29 29) u124 124),Z598,Z598⟩,⟨Z1581,(R (R Z5819 u45 45) u53 53),Z1581,Z1581⟩,⟨Z2749,(R Z6995 u28 28),Z2749,Z2749⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4530 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z804,(R (R Z5290 u45 45) u124 124),Z804,Z804⟩,⟨(R (R Z1896 u45 45) u53 53),Z6090,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R Z4745 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,(R (R Z5427 u29 29) u53 53),Z1064,Z1064⟩,⟨Z2058,Z6370,Z2058,Z2058⟩,Z3672⟩,⟨⟨Z487,(R (R Z4881 u45 45) u124 124),Z487,Z487⟩,⟨(R u121 Z1280 121),(R Z5625 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,(R Z4027 u114 114)⟩,⟨⟨Z651,Z5014,Z651,Z651⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2831,Z7077,Z2831,Z2831⟩,Z4274⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4570 u115 115),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z859,(R (R Z5332 u29 29) u45 45),Z859,Z859⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨Z3471,(R Z7644 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z363 71),(R Z4785 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1112,(R Z5510 u29 29),Z1112,Z1112⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,Z3756⟩,⟨⟨(R u107 Z535 107),(R Z4929 u45 45),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1358,(R Z5711 u114 114),Z1358,Z1358⟩,⟨Z2454,(R Z6796 u28 28),Z2454,Z2454⟩,(R Z4068 u29 29)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5051 u53 53) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R u61 Z5939 61),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7179,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4303 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4391 u29 29) u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),(R (R Z5231 u29 29) u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z5998,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7253 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z272,(R (R Z4643 u45 45) u124 124),Z272,Z272⟩,⟨(R Z940 u20 20),(R Z5371 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,Z3548⟩,⟨⟨Z446,(R (R Z4822 u29 29) u53 53),Z446,Z446⟩,⟨(R u71 Z1171 71),(R (R Z5559 u29 29) u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 Z2240 107) u123 123),(R u61 (R Z6551 u28 28) 61),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3854⟩,⟨⟨Z577,(R Z4958 u45 45),Z577,Z577⟩,⟨Z1485,(R Z5769 u115 115),Z1485,Z1485⟩,⟨(R u121 Z2550 121),(R Z6907 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,(R Z5265 u120 120),Z790,Z790⟩,⟨(R u116 (R u100 Z1850 100) 116),(R u61 Z6055 61),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4714 u53 53) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2019 71),Z6330,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3619⟩,⟨⟨Z473,(R Z4857 u124 124),Z473,Z473⟩,⟨(R u84 Z1220 84),(R Z5600 u45 45),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2279 100),Z6630,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3976⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4985 u114 114),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u127 Z1588 127),(R (R (R Z5826 u45 45) u114 114) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2761,Z7040,Z2761,Z2761⟩,(R Z4239 u53 53)⟩⟩,⟨⟨⟨Z87,(R Z4539 u53 53),Z87,Z87⟩,⟨Z808,(R (R Z5299 u53 53) u114 114),Z808,Z808⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨Z3433,Z7465,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z335 7),(R Z4749 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1073,(R Z5460 u53 53),Z1073,Z1073⟩,⟨Z2071,Z6382,Z2071,Z2071⟩,Z3679⟩,⟨⟨Z491,(R Z4886 u120 120),Z491,Z491⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5630 u45 45) u124 124),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),Z6749,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R Z4036 u53 53)⟩,⟨⟨Z657,(R Z5018 u120 120),Z657,Z657⟩,⟨Z1638,(R u61 Z5887 61),Z1638,Z1638⟩,⟨(R (R Z2874 u115 115) u120 120),Z7082,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4578 u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z873,(R (R Z5337 u29 29) u120 120),Z873,Z873⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6199 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3491,(R Z7689 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z369 71),(R Z4791 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u94 94),(R (R Z5515 u29 29) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 (R Z6455 u28 28) 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3762⟩,⟨⟨Z548,(R Z4934 u120 120),Z548,Z548⟩,⟨Z1373,(R (R Z5726 u45 45) u114 114),Z1373,Z1373⟩,⟨Z2472,(R Z6829 u28 28),Z2472,Z2472⟩,Z4084⟩,⟨⟨(R u7 Z710 7),Z5195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R u61 Z5955 61),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7189,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4399 u29 29) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,(R Z5239 u45 45),Z768,Z768⟩,⟨(R u100 Z1753 100),Z6010,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z3318,Z7266,Z3318,Z3318⟩⟩,⟨⟨Z289,(R Z4665 u124 124),Z289,Z289⟩,⟨(R u84 Z997 84),(R Z5377 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3566⟩,⟨⟨Z453,Z4828,Z453,Z453⟩,⟨Z1186,(R (R (R Z5564 u29 29) u45 45) u124 124),Z1186,Z1186⟩,⟨Z2255,(R Z6566 u28 28),Z2255,Z2255⟩,Z3861⟩,⟨⟨Z584,(R Z4966 u29 29),Z584,Z584⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5775 u53 53) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6912,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z4213⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4453 u53 53),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z796,(R Z5273 u53 53),Z796,Z796⟩,⟨(R u116 (R u100 Z1858 100) 116),(R u61 (R Z6063 u28 28) 61),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4723 u120 120) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z5408 u53 53) u115 115),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z2038,Z6338,Z2038,Z2038⟩,Z3642⟩,⟨⟨Z479,(R Z4863 u115 115),Z479,Z479⟩,⟨(R u121 Z1265 121),(R Z5605 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2334,(R u61 Z6675 61),Z2334,Z2334⟩,Z3988⟩,⟨⟨Z632,Z5002,Z632,Z632⟩,⟨(R u127 Z1595 127),(R (R Z5839 u53 53) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2769 u125 125),Z7055,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4259 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4547 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),Z5314,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,(R Z6130 u28 28),Z1909,Z1909⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z339 7),Z4773,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5482 u45 45) u114 114),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6402,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3708⟩,⟨⟨Z499,(R (R Z4892 u114 114) u124 124),Z499,Z499⟩,⟨Z1322,(R (R Z5639 u53 53) u114 114),Z1322,Z1322⟩,⟨(R u127 Z2437 127),Z6757,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z4044 u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5036 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1651,(R u61 Z5903 61),Z1651,Z1651⟩,⟨(R (R Z2902 u54 54) u64 64),Z7103,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4622 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z885 u20 20),(R Z5344 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1951,Z6230,Z1951,Z1951⟩,⟨Z3505,(R Z7734 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z392 1),(R Z4795 u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R (R Z5534 u29 29) u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6490,Z2177,Z2177⟩,Z3780⟩,⟨⟨Z555,Z4939,Z555,Z555⟩,⟨(R Z1392 u123 123),(R Z5732 u114 114),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6841 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4099 u114 114)⟩,⟨⟨(R u7 Z719 7),Z5201,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5970,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z3201 126),Z7197,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4354 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4377 u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z5215,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,(R u61 Z5983 61),Z1718,Z1718⟩,⟨(R u127 Z3247 127),(R Z7228 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4630 u45 45) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z901 84),(R Z5350 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1966,Z6250,Z1966,Z1966⟩,⟨Z3530,(R Z7754 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z422 65),(R Z4809 u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R (R Z5540 u29 29) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u110 110),(R u61 Z6515 61),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3823⟩,⟨⟨(R Z569 u28 28),(R Z4946 u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1425 84),(R (R Z5747 u53 53) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2498,Z6880,Z2498,Z2498⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4407 u29 29) u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z778,(R Z5245 u124 124),Z778,Z778⟩,⟨(R Z1788 u36 36),Z6038,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3326,Z7284,Z3326,Z3326⟩⟩,⟨⟨Z294,(R (R Z4682 u114 114) u120 120),Z294,Z294⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5391 u45 45) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1996 7),(R Z6310 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3579⟩,⟨⟨Z462,(R Z4835 u120 120),Z462,Z462⟩,⟨(R Z1203 u20 20),(R (R (R Z5573 u29 29) u53 53) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6586,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3868⟩,⟨⟨Z595,(R (R Z4973 u29 29) u114 114),Z595,Z595⟩,⟨Z1559,(R (R Z5784 u53 53) u124 124),Z1559,Z1559⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6972 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,(R Z4222 u45 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4515,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,(R (R Z5287 u45 45) u115 115),Z801,Z801⟩,⟨(R u100 Z1866 100),(R u61 Z6079 61),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z3385,(R Z7445 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),Z4740,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R Z5421 u29 29),Z1056,Z1056⟩,⟨(R Z2053 u36 36),(R Z6362 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3651⟩,⟨⟨Z484,(R (R Z4877 u45 45) u114 114),Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5613 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6731,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4012⟩,⟨⟨Z646,(R Z5009 u120 120),Z646,Z646⟩,⟨Z1614,(R (R Z5850 u120 120) u124 124),Z1614,Z1614⟩,⟨(R u126 Z2818 126),(R Z7072 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4566 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),(R Z5327 u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,Z6158,Z1921,Z1921⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z344 7),(R Z4780 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5503 u53 53) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6426,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3727⟩,⟨⟨(R u107 Z523 107),(R Z4923 u29 29),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1339 u94 94),(R (R Z5650 u120 120) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 Z2443 127),Z6786,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4060⟩,⟨⟨Z683,(R (R Z5043 u53 53) u114 114),Z683,Z683⟩,⟨(R Z1658 u94 94),(R u61 Z5923 61),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4299 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4383 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R (R Z5227 u29 29) u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R u61 (R Z5991 u28 28) 61),Z1732,Z1732⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7249 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z267,(R (R Z4639 u45 45) u120 120),Z267,Z267⟩,⟨(R Z915 u114 114),(R Z5367 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1974 u110 110),Z6266,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3545,Z7822,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4818 u29 29) u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5547 u29 29) u53 53),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u107 Z2236 107) u123 123),(R u61 (R Z6543 u28 28) 61),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3830⟩,⟨⟨Z574,(R Z4950 u124 124),Z574,Z574⟩,⟨(R u84 Z1434 84),(R (R Z5765 u45 45) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2503 u110 110),Z6894,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4415 u29 29) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z785,(R Z5262 u114 114),Z785,Z785⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6046,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z3337,(R Z7310 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z298,(R (R Z4702 u115 115) u124 124),Z298,Z298⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5397 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2013 71),Z6322,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3615⟩,⟨⟨Z469,Z4852,Z469,Z469⟩,⟨Z1210,(R (R (R Z5582 u29 29) u53 53) u124 124),Z1210,Z1210⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6606,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3935⟩,⟨⟨Z599,Z4980,Z599,Z599⟩,⟨Z1582,(R (R Z5820 u45 45) u120 120),Z1582,Z1582⟩,⟨Z2755,(R Z6996 u28 28),Z2755,Z2755⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4531 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z805,(R Z5292 u114 114),Z805,Z805⟩,⟨Z1898,Z6102,Z1898,Z1898⟩,⟨Z3422,(R Z7452 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),(R Z4746 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,Z5433,Z1067,Z1067⟩,⟨(R u100 Z2061 100),Z6374,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3674⟩,⟨⟨Z488,(R Z4883 u114 114),Z488,Z488⟩,⟨Z1282,(R (R Z5626 u45 45) u114 114),Z1282,Z1282⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z6738 u28 28),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,(R Z4030 u115 115)⟩,⟨⟨Z652,(R Z5015 u114 114),Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5869 u53 53) u120 120) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2832,Z7078,Z2832,Z2832⟩,Z4275⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4574 u53 53),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z864,(R Z5333 u29 29),Z864,Z864⟩,⟨Z1928,Z6186,Z1928,Z1928⟩,⟨Z3472,(R Z7645 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z364 71),Z4786,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1118,(R Z5511 u29 29),Z1118,Z1118⟩,⟨Z2151,Z6446,Z2151,Z2151⟩,Z3759⟩,⟨⟨Z540,Z4930,Z540,Z540⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5713 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2459,(R Z6808 u28 28),Z2459,Z2459⟩,Z4079⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5052 u53 53) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R u61 Z5943 61),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7181,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4392 u29 29) u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R (R Z5232 u29 29) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z6002,Z1743,Z1743⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7254 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z286,(R (R Z4644 u45 45) u124 124),Z286,Z286⟩,⟨(R Z942 u20 20),(R Z5374 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R u61 Z6275 61),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3550⟩,⟨⟨Z447,(R (R Z4823 u29 29) u120 120),Z447,Z447⟩,⟨(R u71 Z1172 71),(R (R (R Z5560 u29 29) u45 45) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6554 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3858⟩,⟨⟨Z578,(R Z4961 u115 115),Z578,Z578⟩,⟨Z1487,(R Z5770 u53 53),Z1487,Z1487⟩,⟨(R u121 Z2551 121),Z6909,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4438 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z791,(R Z5269 u45 45),Z791,Z791⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6058,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z3353,(R Z7401 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4715 u53 53) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),(R Z5401 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2022 71),(R u61 Z6331 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3620⟩,⟨⟨Z476,(R Z4860 u45 45),Z476,Z476⟩,⟨Z1222,Z5601,Z1222,Z1222⟩,⟨Z2281,Z6634,Z2281,Z2281⟩,Z3982⟩,⟨⟨Z628,(R Z4987 u53 53),Z628,Z628⟩,⟨(R u127 Z1589 127),(R (R (R Z5832 u45 45) u53 53) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2764,(R Z7043 u28 28),Z2764,Z2764⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4540 u53 53),Z88,Z88⟩,⟨Z809,(R (R Z5301 u114 114) u124 124),Z809,Z809⟩,⟨Z1903,Z6118,Z1903,Z1903⟩,⟨Z3437,Z7469,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z336 7),Z4768,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1074,Z5466,Z1074,Z1074⟩,⟨(R u100 Z2074 100),(R u61 Z6383 61),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3689⟩,⟨⟨Z492,(R Z4887 u124 124),Z492,Z492⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5632 u114 114),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6751,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,(R Z4038 u120 120)⟩,⟨⟨Z663,(R Z5019 u124 124),Z663,Z663⟩,⟨Z1640,(R u61 Z5891 61),Z1640,Z1640⟩,⟨Z2888,Z7084,Z2888,Z2888⟩,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4579 u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z882,(R (R Z5338 u29 29) u124 124),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z6214,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3498,(R Z7691 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),Z4792,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u94 94),(R (R Z5517 u29 29) u53 53),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6458,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3763⟩,⟨⟨Z550,(R Z4935 u124 124),Z550,Z550⟩,⟨(R Z1389 u123 123),(R (R Z5728 u45 45) u53 53),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6835,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R Z4091 u45 45)⟩,⟨⟨(R u7 Z713 7),Z5197,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5962,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7192 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4400 u29 29) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,Z5240,Z770,Z770⟩,⟨Z1756,(R u61 Z6015 61),Z1756,Z1756⟩,⟨Z3319,Z7267,Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z4667 u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5378 u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1990 7),Z6298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3568⟩,⟨⟨Z456,(R Z4830 u45 45),Z456,Z456⟩,⟨Z1191,(R (R Z5566 u29 29) u114 114),Z1191,Z1191⟩,⟨Z2258,Z6570,Z2258,Z2258⟩,Z3862⟩,⟨⟨Z588,(R Z4968 u29 29),Z588,Z588⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5776 u114 114) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6916,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4455 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z797,(R Z5274 u120 120),Z797,Z797⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6066,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z3373,(R Z7413 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),Z4734,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5412 u53 53) u120 120),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2044,Z6346,Z2044,Z2044⟩,Z3644⟩,⟨⟨Z480,(R Z4864 u53 53),Z480,Z480⟩,⟨(R u121 Z1268 121),(R Z5606 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z6678,Z2336,Z2336⟩,(R Z3994 u29 29)⟩,⟨⟨Z635,(R Z5004 u45 45),Z635,Z635⟩,⟨(R u127 Z1597 127),(R (R Z5840 u114 114) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2770 u125 125),Z7060,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4260 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R u61 (R Z6131 u28 28) 61),Z1911,Z1911⟩,⟨Z3446,Z7509,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z340 7),Z4774,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5484 u45 45) u53 53),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3713⟩,⟨⟨Z514,(R (R Z4898 u53 53) u120 120),Z514,Z514⟩,⟨Z1328,(R (R Z5640 u114 114) u120 120),Z1328,Z1328⟩,⟨(R u107 Z2438 107),Z6760,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4054⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5038 u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1652,(R u61 Z5907 61),Z1652,Z1652⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7129 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4623 u45 45),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z888 u20 20),Z5345,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1953,Z6234,Z1953,Z1953⟩,⟨Z3517,(R Z7736 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z398 1),(R Z4796 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z5535 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u110 110),Z6502,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3782⟩,⟨⟨Z557,Z4941,Z557,Z557⟩,⟨(R Z1393 u123 123),(R Z5734 u53 53),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2485,(R Z6843 u28 28),Z2485,Z2485⟩,(R Z4106 u53 53)⟩,⟨⟨(R u7 Z720 7),(R Z5202 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R u61 Z5971 61),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z3204 126),Z7198,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4356 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25796 ok25796)
