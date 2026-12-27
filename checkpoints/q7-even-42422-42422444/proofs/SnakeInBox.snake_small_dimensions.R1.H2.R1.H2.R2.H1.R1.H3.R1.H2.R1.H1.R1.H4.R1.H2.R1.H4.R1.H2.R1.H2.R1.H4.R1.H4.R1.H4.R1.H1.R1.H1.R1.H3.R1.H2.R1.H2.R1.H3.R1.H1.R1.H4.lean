import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37093 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 8191210143922015158310) (lf 90117)) (node (lf 14966579351) (lf 1867915) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 15436071014) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 666609715362562060) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1138699) (lf 3309923) (lf 882809985267433534) (lf 1138699)) (node (lf 10847144912192639614982) (lf 119860459044954) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1103486373316771876) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 675621312663830548) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456905) (lf 13691617419) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8265105215404137693238) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 828739306377019400) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 8560009908611962896406) (lf 1728691) (lf 1728691))) (node (node (lf 1515671) (lf 1008916276754251848) (lf 1515671) (lf 1515671)) (node (lf 135802505322647) (lf 1008926176989413466) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672278) (lf 7231871349203642138632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 7231871362397781671968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3522881) (lf 8781695105466144456742) (lf 1138823)) (node (lf 10805813393) (lf 1035922482765021212) (lf 10805813393) (lf 10805813393)) (node (lf 141300197630113) (lf 1103503963624030216) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457250336) (lf 6272586616372495335436) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552868493) (lf 3473785) (lf 1044946171204288582) (lf 112711552868493)) (node (lf 15637815463) (lf 125359359361120) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 1103509463195516966) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 7231871355800711905300) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 6510223439) (lf 666607516339306504) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 101165136658454) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 1671179) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 1035953272848695380) (lf 16711622839) (lf 16711622839)) (node (lf 15101239497) (lf 7453277314084833198088) (lf 15101239497) (lf 15101239497)) (node (lf 3260687) (lf 1044936279357980704) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 7674728336952530599984) (lf 1409392645)) (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1103478675661520916) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 7453232280287582666764) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81605370723245044590002182) (lf 109960223064075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044931881714614408) (lf 8486403092794760036404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 7674701299961603538964) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295408787) (lf 954863185621057590) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 1035953271506518080) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 8191029983444245594120) (lf 5839167571) (lf 5839167571)) (node (lf 17249018089) (lf 1044917583901933590) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386186389) (lf 1008923973335646294) (lf 103914386186389) (lf 103914386186389)) (node (lf 12013887643) (lf 125358687895638) (lf 12013887643) (lf 12013887643)) (node (lf 12765570287405265141786) (lf 8191210127429340741640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 8781587015776552484896) (lf 3277083) (lf 3277083)))) (node (node (node (lf 73735) (lf 3424599) (lf 936856486981271620) (lf 73735)) (node (lf 12148121765) (lf 10470015004) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 1103473178505953306) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099005867797004452) (lf 1071957875780075532) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1187857) (lf 1008892087498440732) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 123157382692916) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849541) (lf 134706147213382) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385142991847472) (lf 8560289130689348747284) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10256777031044682629126) (lf 963875882433953856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 981894678385999944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681647172) (lf 7231844327605877866504) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018049) (lf 882806692369694746) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 119855828156506) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1035953273654001760) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 8191291192222633558024) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 8560226089090658467876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8781532975879558823974) (lf 155659)) (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 1103463281693196296) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245099727) (lf 8559955859918876213260) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 614411) (lf 3441009) (lf 999903577189695550) (lf 614411)) (node (lf 15503515811) (lf 1035944474071318612) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1103496268921569316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 693635711173345300) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027202705) (lf 15302230151) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 7674476113383164837896) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 8781388851895389683734) (lf 2007253) (lf 2007253))) (node (node (lf 1220745) (lf 13422878792) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925142) (lf 15034056800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716439) (lf 8191102041038283653128) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 8781397864592202580000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3227973) (lf 909820588183830570) (lf 1204363)) (node (lf 123705863938193) (lf 8043591149838238384156) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 1103472078054785036) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025212113) (lf 6125039685380314759180) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552966797) (lf 3219847) (lf 1071978764487606342) (lf 112711552966797)) (node (lf 12416589989) (lf 1867948) (lf 12416589989) (lf 12416589989)) (node (lf 12101532526851584983048) (lf 1103503965905731626) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16712016103) (lf 8560036929110215540756) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013756563) (lf 125356405587979) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 9150485886046581620800) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 8559955857719852957704) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781975) (lf 1044936278686892054) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043492070650799079562) (lf 981901273039798283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 126458065109076) (lf 16711622837) (lf 16711622837)) (node (lf 2040021) (lf 855785093397463048) (lf 2040021) (lf 2040021)) (node (lf 3195157) (lf 882793492593016864) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 1071953475719970864) (lf 4630683653)) (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 46734143692867) (lf 134700107087892) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024035) (lf 828755799320117260) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433745) (lf 126452897726475) (lf 1433745) (lf 1433745)) (node (lf 1342097980609806346) (lf 13691682868) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 113813212455107) (lf 134705074077790) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 8191237155624174780436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147990677) (lf 1008906381149601846) (lf 12147990677) (lf 12147990677)) (node (lf 1466515) (lf 126456722931776) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 6125012661583527231496) (lf 14430150867) (lf 14430150867)) (node (lf 2105589) (lf 8560226081394077073430) (lf 2105589) (lf 2105589))) (node (node (lf 103914654638221) (lf 1035945571099918422) (lf 103914654638221) (lf 103914654638221)) (node (lf 103366039781530) (lf 1117010363788755030) (lf 103366039781530) (lf 103366039781530)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7674638258362913259556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3440987) (lf 111063023042630) (lf 1122439)) (node (lf 15369412773) (lf 1116991675178090548) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 1103503964831989786) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 936825693676290060) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 1035913685262712860) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 1117018063994028084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1103512764146368586) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 7231817313704694988822) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 125357211574336) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 15302459464) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681532436) (lf 8191075019440519381000) (lf 186922681532436) (lf 186922681532436)) (node (lf 3187075) (lf 882790194058133530) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 125359358738443) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956063) (lf 126458870415456) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 8781650052977196253192) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 792724798580326438) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 1044926379994955814) (lf 548883)) (node (lf 53330676293649) (lf 16643981323) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744825) (lf 1103473177297993736) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708973726) (lf 6493929530858903093260) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1663115) (lf 3391859) (lf 936856480001867844) (lf 1663115)) (node (lf 127005875298467) (lf 981902378054402134) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1103478676869480486) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 720657308937617428) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812111379) (lf 136350985674872) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 981884782781349942) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 5682263782215928414216) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7674593214670058078230) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515657) (lf 109959619084299) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 15436709990) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255893) (lf 7231889363602151653384) (lf 15101255893) (lf 15101255893)) (node (lf 3178765) (lf 792721500045443104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3260743) (lf 882806693846089776) (lf 1597587)) (node (lf 1335331) (lf 100066027552796) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 1103486371706159116) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 7674566187574735667212) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 253969) (lf 3408255) (lf 8781695136252470034526) (lf 253969)) (node (lf 15637880997) (lf 16644407416) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035269) (lf 1103489672657010736) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 792714902975676436) (lf 16712016073) (lf 16712016073))) (node (node (lf 29139004465171) (lf 12080701492) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 8043744292016778559552) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 6051207670890045292552) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 882787995034877974) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 14227767303) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1026940576169934934) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 936849886690279432) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3211543) (lf 909815090625691680) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 8781695110963702595632) (lf 10000375941)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 1103469879702585366) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 792710504929165324) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 900805692213133323) (lf 1695883) (lf 1695883)) (node (lf 11745452195) (lf 8265105214304626065460) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 1103509464806129726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909361) (lf 999880487445512212) (lf 909361) (lf 909361))) (node (node (lf 14295670933) (lf 12214919222) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856916) (lf 13691846728) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698602707) (lf 7453178234893030866952) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 720660607472500762) (lf 2007229) (lf 2007229))) (node (node (lf 8117288054694580748428) (lf 117656804900950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548461) (lf 9150593986731289870426) (lf 1548461) (lf 1548461)) (node (lf 990912328639266970) (lf 8781532959386884407304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 1044936279626416164) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 130854232637510) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 12215222326) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 134702523744288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 8191291194421656813580) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 10469212171) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 12080627764) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 1103512766159634536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 6125039690877872898070) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 1116998269764829248) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 136352864600136) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 828752500516749320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 1044919782925189146) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 1117015861950873696) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719070564040734) (lf 1117015861346893920) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 5903624713299868942348) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8560226090190170095654) (lf 1138821)) (node (lf 10625756967207516225552) (lf 810742501396086812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557171377) (lf 1103489669972656136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 7453160222693544607756) (lf 1843297) (lf 1843297))) (node (node (lf 1206973497100812292) (lf 3375481) (lf 8191291225207982391364) (lf 1206973497100812292)) (node (lf 11208532105) (lf 125358956707930) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 134701315047462) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 738671707447132180) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 900818886352863243) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 1035953270835429430) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 6493920521460625080328) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 792716002487304214) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 119860458373131) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 117661971955796) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 828759097586614280) (lf 1843415) (lf 1843415)) (node (lf 3326221) (lf 882806692772347936) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3457353) (lf 1044936280431722544) (lf 872488965)) (node (lf 6644080675) (lf 8486403079600620503068) (lf 6644080675) (lf 6644080675)) (node (lf 6644359235) (lf 1103509461450686476) (lf 6644359235) (lf 6644359235)) (node (lf 123709890896033) (lf 7674584201973245181964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 385031) (lf 3539327) (lf 385031) (lf 385031)) (node (lf 15637815433) (lf 1026926280236859444) (lf 15637815433) (lf 15637815433)) (node (lf 14027399305) (lf 1103503966308384816) (lf 14027399305) (lf 14027399305)) (node (lf 7449927759) (lf 936849887495585812) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836931262867980292) (lf 98965107228724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 8486484164185122619456) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 7231799291609604079624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924200) (lf 8781532967083465801750) (lf 25233924200) (lf 25233924200))) (node (node (lf 1279038238836817932) (lf 116557293273172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684976283) (lf 9150593984532266614870) (lf 12684976283) (lf 12684976283)) (node (lf 1558297154224275530) (lf 7231979435594699227144) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 1071944679626948640) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 1044939579503476798) (lf 13221666949)) (node (lf 12148056227) (lf 1117018062383415324) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 909828289194442764) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433759) (lf 954848891969896476) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 8265123228703135580212) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982089117834) (lf 134703730999366) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 860241) (lf 8560199058696801173524) (lf 860241) (lf 860241))) (node (node (lf 7822230220957683957892) (lf 900825487650652224) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8265105225299742343240) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 6272613635771236352008) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 747682205236772890) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8117414157133615890572) (lf 1035947770123173978) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559197) (lf 126458467762266) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 1044909887320539144) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 8781532974780047196196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885118226438) (lf 3440993) (lf 1071971072872398928) (lf 1188989885118226438)) (node (lf 56628540137507) (lf 12886310976) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 1103509462792863776) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 6051207677487115059220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 100067101958198) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 981896881167351862) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 5903588682303826657288) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 7231844335302459260950) (lf 2023635) (lf 2023635))) (node (node (lf 1237141) (lf 954873081225707592) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 14228750420) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 6272640657369000624136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7674584212968361459744) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 126459139121254) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 16644866168) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938719) (lf 6493920523659648335884) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260721) (lf 999900283486847014) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 882796791127900198) (lf 155653)) (node (lf 14966841503) (lf 136354743771256) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 1117019159881777254) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424395685918) (lf 7453151215494289850380) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 106507) (lf 3424615) (lf 7674728344649111994430) (lf 106507)) (node (lf 10847144912193109417990) (lf 1671340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 7674521155976508391444) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14026940553) (lf 116559776374868) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 1026938374999162934) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7231754255613330292744) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 8781370837496880168982) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805747849) (lf 1008916274136809483) (lf 10805747849) (lf 10805747849)) (node (lf 135801968320663) (lf 125358956970074) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 747672309632122888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 747685503771656224) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3547567) (lf 792726997603581994) (lf 1204359)) (node (lf 12953329821) (lf 11544002588) (lf 12953329821) (lf 12953329821)) (node (lf 7121298999747529801888) (lf 1103509461182251016) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1585320401457250336) (lf 828747003226963980) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95118293049477) (lf 3506553) (lf 999913472794427462) (lf 95118293049477)) (node (lf 12416508041) (lf 1035951071141085280) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1103512761730449446) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 747678906701889556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 963869282075574283) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 1035927978309894198) (lf 12953460911) (lf 12953460911)) (node (lf 6510223433) (lf 7453151213295266594824) (lf 6510223433) (lf 6510223433)) (node (lf 16712130791) (lf 909828289865531414) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 136353133158520) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 15302557780) (lf 12953526453) (lf 12953526453)) (node (lf 1843413) (lf 7674638242969750470664) (lf 1843413) (lf 1843413)) (node (lf 3293455) (lf 1071957877122252832) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 8191237171017337569328) (lf 2483134469)) (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 134702523645972) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 7674593209172499939340) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1187979) (lf 13691314187) (lf 1187979) (lf 1187979)) (node (lf 1044936279761125512) (lf 109963242962996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1486230763019452426) (lf 16443179078) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040902830) (lf 8560145015501272629268) (lf 16040902830) (lf 16040902830))) (node (node (lf 117108525670547) (lf 963870384875814966) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 15302393920) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 8559964864919107715080) (lf 6107603027) (lf 6107603027)) (node (lf 17249018041) (lf 1071939182068809750) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 1008923970718318603) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466222563498) (lf 126458199326806) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610379350171) (lf 8560145008904202862600) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490135) (lf 999906881764573252) (lf 188423)) (node (lf 11611185285) (lf 900818893063913524) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 1103478676064174106) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003056068993060733092) (lf 855760899712466956) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1140957193) (lf 125354795655196) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 1008905281033994292) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1103496271471706186) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 8781695095570539806740) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965446) (lf 981890277923356683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 1026943873765343304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 186922681647124) (lf 720650711867850760) (lf 186922681647124) (lf 186922681647124)) (node (lf 17248821441) (lf 101165405093914) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 119855223881739) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211759) (lf 15302656096) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 8560226073697495678984) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 8781587017975575740452) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 909818389160575014) (lf 286731)) (node (lf 35736342732817) (lf 126452897923174) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610245099679) (lf 8781316788803793485836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155211) (lf 3457393) (lf 8560226103384309628990) (lf 1155211)) (node (lf 12282355879) (lf 14228488276) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 1103503965503078436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 8191048004439824875540) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7674638256168252833928) (lf 1409159) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1026940574022451254) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 8190984947447971807240) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 828753600967917590) (lf 2007221) (lf 2007221))) (node (node (lf 1515669) (lf 13422362635) (lf 1515669) (lf 1515669)) (node (lf 9076626847213796245654) (lf 1117015866581385312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 8560036922513145774088) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 765699902281170976) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3162439) (lf 936842186350706730) (lf 1335435)) (node (lf 123708011454621) (lf 1026919681556381724) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 1103473177566429196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321425) (lf 6493974566855176880140) (lf 15101321425) (lf 15101321425))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 8560226109981379395658) (lf 6346382602072256233604)) (node (lf 11879620745) (lf 136354744074360) (lf 11879620745) (lf 11879620745)) (node (lf 12101532530700077023240) (lf 1103509463463952426) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257865) (lf 765693305211404308) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161240211) (lf 125356406300724) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 900825487046672448) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573325) (lf 8781316786604770230280) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 1071957876451164182) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 1008922873824018516) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 136353669906516) (lf 16711622837) (lf 16711622837)) (node (lf 1843401) (lf 882806691161735176) (lf 1843401) (lf 1843401)) (node (lf 3227925) (lf 7674728328156437577760) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 7674755358550294872112) (lf 4630814725)) (node (lf 12013887651) (lf 1026940572277620764) (lf 12013887651) (lf 12013887651)) (node (lf 46734143692805) (lf 1103503964429336596) (lf 46734143692805) (lf 46734143692805)) (node (lf 1594330349826490402) (lf 765688907164893196) (lf 1594330349826490402) (lf 1594330349826490402))) (node (node (lf 1695889) (lf 136348502523915) (lf 1695889) (lf 1695889)) (node (lf 1342097980609806346) (lf 8043735278220454035508) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 120410416455883) (lf 134705745166440) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 8560172037099036901396) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295474325) (lf 1008906378532012043) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 828747002958528520) (lf 14698586323) (lf 14698586323)) (node (lf 2105565) (lf 8781587010278994346006) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 14362402902) (lf 121506840682637) (lf 121506840682637)) (node (lf 104465551409306) (lf 1026943874973302874) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 7674728314962298044424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 8781442902787499622436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3539291) (lf 114361557975110) (lf 1237127)) (node (lf 15369281669) (lf 112162401255478) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 1103472079396962336) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273482279) (lf 1044912086343794700) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731785) (lf 1035913685531148316) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 125356406194228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 1103503968455868496) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 693636810684973078) (lf 679987) (lf 679987))) (node (node (lf 12282224791) (lf 1035933476472012864) (lf 12282224791) (lf 12282224791)) (node (lf 65424633159703) (lf 1117018065336205384) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 8560009900915381501960) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 7674728324857902694426) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672815) (lf 1035951068054077536) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 8781695088973470040072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 1071947978161831974) (lf 548899)) (node (lf 10625612834976808796176) (lf 16644137080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 1103478674856214536) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 828744804203675660) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155085) (lf 3473779) (lf 999906875724578884) (lf 1155085)) (node (lf 8486322024707295297670) (lf 125358688272470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108013067185963174) (lf 7674566191972782178324) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 3422724115) (lf 819754097288069172) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 1026943872557383734) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 5903624711100845686792) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 8191102048734865047574) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302433935496) (lf 116561923440651) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 16644669560) (lf 12416639157) (lf 12416639157)) (node (lf 14430150857) (lf 765686708141637640) (lf 14430150857) (lf 14430150857)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3293511) (lf 101166881488944) (lf 1597603)) (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 6644342851) (lf 134699570216972) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 8191075021639542636556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 15637717129) (lf 1409150) (lf 15637717129) (lf 15637717129)) (node (lf 15638012101) (lf 134701986136112) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425608) (lf 7674638249566820237332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801122323) (lf 12080021515) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 6124994647185017716744) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206716307161192) (lf 7674728322658879438870) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888187405) (lf 14228185172) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 119861129461846) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 999900281473581064) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 936836688792567840) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 104465953243198) (lf 11074117765)) (node (lf 160531180961796) (lf 9150593952646429409308) (lf 160531180961796) (lf 160531180961796)) (node (lf 125907571876035) (lf 1103472078725873686) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 8191147079233580695564) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 900805696709787676) (lf 1302663) (lf 1302663)) (node (lf 783720904639398026) (lf 1026938374864945204) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 134703328313412) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449944145) (lf 1044916484390305812) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108525670533) (lf 12214255627) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 1117004871196672072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 7674539163777948139528) (lf 14430134467) (lf 14430134467)) (node (lf 1810621) (lf 8781370839695903424538) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939732) (lf 117656200593419) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548445) (lf 1035953273251348570) (lf 1548445) (lf 1548445)) (node (lf 999919527894007962) (lf 909801896486158344) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 1071957877390688292) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 936859785516154954) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 100067101884470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 1103489671583268896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 8560226075896518934540) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436088337) (lf 1116978478555529244) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 5460866824533992112136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 6493974572352735019030) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 105562176995392) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 13422805064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7010501413119470108680) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 8560226083593100328986) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 1117015860944044043) (lf 10805829783) (lf 10805829783)) (node (lf 12953575607) (lf 15436906598) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701903) (lf 6051198665889813790732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 101166210400294) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8781587019075087368230) (lf 1204357)) (node (lf 10805829789) (lf 963864888726962204) (lf 10805829789) (lf 10805829789)) (node (lf 106115557105825) (lf 134699301781512) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 7674521151578461880332) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1206980094371930122) (lf 3408249) (lf 8560226106682844512324) (lf 1206980094371930122)) (node (lf 15637733541) (lf 1035947772606201946) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 1103492970520854566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032807) (lf 7674584206371291693076) (lf 8121032807) (lf 8121032807))) (node (node (lf 10134659219) (lf 112162266054667) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 15302311990) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065200842) (lf 828743704423596040) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800631) (lf 7674638250666331865110) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404368998033136959498) (lf 123158993625184) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184567) (lf 1026940576035717204) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711868617) (lf 7010555456314998652936) (lf 16711868617) (lf 16711868617)) (node (lf 3162383) (lf 101165807747104) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 1071957878195994672) (lf 1409359877)) (node (lf 2886000675) (lf 109961632350236) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1103512759985618956) (lf 13624713411) (lf 13624713411)) (node (lf 17248821457) (lf 828753600296828940) (lf 17248821457) (lf 17248821457))) (node (node (lf 385055) (lf 98965106622475) (lf 385055) (lf 385055)) (node (lf 15637880969) (lf 105565196386356) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 1103509463866605616) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927727) (lf 1044936278552674324) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981046450943836164) (lf 864791193073483830) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482931) (lf 119859653066816) (lf 1482931) (lf 1482931)) (node (lf 1008921229322158224) (lf 675614715594063880) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956300009) (lf 909809593067552790) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88521223397525) (lf 116556688949259) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819259563) (lf 1008923972731666518) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224275482) (lf 855758700689211400) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 7674755349754201849888) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1071961177267748926) (lf 13221798021)) (node (lf 15369281699) (lf 125354795581468) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 1103489670912180246) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 936849886958714892) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 963856091224653852) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 1026940573888233524) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 134704133701702) (lf 114912724082885) (lf 114912724082885)) (node (lf 860209) (lf 8191291198819703324692) (lf 860209) (lf 860209))) (node (node (lf 1237015) (lf 900825483422728203) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 117661166649416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8043744303020015894674) (lf 6493974564656153624584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640382) (lf 7674593216869081333786) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 14630838362) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 136354072559706) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1071931485487415304) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 936838887815823396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1044957171689521246) (lf 1122437)) (node (lf 56628540203047) (lf 125357748748360) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 1103473179177041956) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 6124994653782087483412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 105564659515403) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 13691699254) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 6124949611188743929864) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 720658408449245206) (lf 2023603) (lf 2023603))) (node (node (lf 10805764233) (lf 963880280480464968) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 981902380201885782) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 6494001586253917896712) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 8560027928508030550048) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 126459139154022) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 1867902) (lf 12819292319) (lf 12819292319)) (node (lf 69825364451407) (lf 828743704692031500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 1044936279760633894) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 7674728331454972461094) (lf 286725)) (node (lf 1318945) (lf 15301853191) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 16644030584) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658223678075989245982) (lf 7674512144379207122956) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 221195) (lf 3457383) (lf 909831583300108350) (lf 221195)) (node (lf 88859811120685952352403462) (lf 963886880033259604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 134701180829732) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 8559964871516177481748) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 117659288002646) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 630578719320277000) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 738672806958759958) (lf 2040053) (lf 2040053))) (node (node (lf 12416458901) (lf 125357748445256) (lf 12416458901) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 14631403610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038163) (lf 7453232278088559411208) (lf 14967038163) (lf 14967038163)) (node (lf 3178761) (lf 7674593220167616217120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3178821) (lf 101166478835754) (lf 1335431)) (node (lf 15100813469) (lf 1116987276057837596) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545776) (lf 1103463281961631756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556703776) (lf 693631313126834188) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112710479093893) (lf 3539321) (lf 1044949469739221062) (lf 112710479093893)) (node (lf 15637880999) (lf 15033794656) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874249) (lf 1103478677137915946) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608659657) (lf 7674593213570546450452) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 981883680853491723) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 136351656640566) (lf 12953460909) (lf 12953460909)) (node (lf 5436416017) (lf 7674512142180183867400) (lf 5436416017) (lf 5436416017)) (node (lf 16712130775) (lf 936849887629803542) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698143899) (lf 963886877550231636) (lf 14698143899) (lf 14698143899)) (node (lf 12953526453) (lf 1117018066141511764) (lf 12953526453) (lf 12953526453)) (node (lf 16711852233) (lf 8560081958509419560968) (lf 16711852233) (lf 16711852233)) (node (lf 3326223) (lf 855771894828744736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 936845484885590064) (lf 4630618117)) (node (lf 12013838499) (lf 1026938373254332444) (lf 12013838499) (lf 12013838499)) (node (lf 1017928978064244931) (lf 1103486372243030036) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 8191102043237306908684) (lf 1859683) (lf 1859683))) (node (node (lf 1187975) (lf 117656804573195) (lf 1187975) (lf 1187975)) (node (lf 1044936280432230536) (lf 981896881033134132) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1486237360290619402) (lf 134703731900490) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131407076245678) (lf 882786895523250196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136283283) (lf 981884783385329718) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 1117018064799334464) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 8781325793804024987656) (lf 6107619411) (lf 6107619411)) (node (lf 16712016057) (lf 7674755344256643710998) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186381) (lf 125358687969366) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563482) (lf 1035945570495938646) (lf 104466222563482) (lf 104466222563482)) (node (lf 121510733373595) (lf 8781505937789120135176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391773) (lf 747687702794911780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3359067) (lf 1044942878038360132) (lf 319495)) (node (lf 15369347237) (lf 981883686356729908) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 134702523695130) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 7453340366678639755276) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731789) (lf 125354794778635) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 1035953270701211700) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849485) (lf 1103503968053215306) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 1008911878707740736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1008916276150272072) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 7453205256490795139080) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303889002688) (lf 936849887898239002) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2080595991) (lf 125359358738439) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956087) (lf 1117018066946818144) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 8781587002582412951560) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 936839987327451174) (lf 548875)) (node (lf 53328528777233) (lf 16643981319) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421873) (lf 1103469878763061256) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973774) (lf 5903633720499123699724) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1269899) (lf 3482023) (lf 8781587032269226901566) (lf 1269899)) (node (lf 15503581351) (lf 1117009267364134996) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 1103509463061299236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365787996386) (lf 8559982885914686996500) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1204243) (lf 1409035) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 8559919828922833928200) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7231871356900223533078) (lf 2023543) (lf 2023543))) (node (node (lf 1319049) (lf 1117002667811340360) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651826838) (lf 1867980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 8781397851398063046664) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 828759099197227040) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1044928579018211370) (lf 1597579)) (node (lf 15101075617) (lf 98966515908636) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 1103478675124649996) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 828750301761896460) (lf 17248821471) (lf 17248821471))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 8560289163674697580624) (lf 7526974222789667537028)) (node (lf 15637815461) (lf 15302230142) (lf 15637815461) (lf 15637815461)) (node (lf 12101532530700077006856) (lf 134702523875376) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016101) (lf 8191120062033862934548) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 1035926879402246196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 13691781184) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 5682272789415183171592) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 855766397270605846) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 125358553751636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581241) (lf 14228111444) (lf 1581241) (lf 1581241)) (node (lf 2040033) (lf 101164197134344) (lf 2040033) (lf 2040033)) (node (lf 3293461) (lf 8191237162221244547104) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3260753) (lf 8191291214212866113584) (lf 9463472261)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 11953868501719538221060) (lf 1103509461987557396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302667) (lf 819740903148535836) (lf 1302667) (lf 1302667)) (node (lf 11745468587) (lf 116560312827956) (lf 11745468587) (lf 11745468587)) (node (lf 120410282221763) (lf 134706147819630) (lf 120410282221763) (lf 120410282221763)) (node (lf 909417) (lf 909808493555925012) (lf 909417) (lf 909417))) (node (node (lf 12147925125) (lf 125356540485686) (lf 12147925125) (lf 12147925125)) (node (lf 29140480991253) (lf 12885934144) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916739) (lf 7231817306008113594376) (lf 14295916739) (lf 14295916739)) (node (lf 2105533) (lf 8560289131788860375062) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 14362001419) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581245) (lf 8486511200076538052698) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 8191237149027105013768) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 101166076182564) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3162463) (lf 122058139484230) (lf 1368199)) (node (lf 125906229502117) (lf 963870387358842934) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1103473178908606496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616135) (lf 8191264172823892541452) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 10469212167) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 126455917625396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 1103509466014089296) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 8191048005539336503318) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429708439) (lf 12886007872) (lf 14429708439) (lf 14429708439)) (node (lf 11437512784544503578662) (lf 126457259802696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804037) (lf 8781370829800298774536) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 909811792090808346) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 136354475212896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701915) (lf 5534689831825006821388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 8781442903887011250214) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 7674755353052736733222) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1032203) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744817) (lf 134702523547656) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926440472734) (lf 7231799293808627335180) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 9887580933094851559428) (lf 3506547) (lf 1044942872669372484) (lf 9887580933094851559428)) (node (lf 11879637157) (lf 14362706006) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 1103486373450989606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996326) (lf 8191075026037589147668) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5570207763) (lf 864790088797028363) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 8486511180285328752694) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 6051198663690790535176) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 8781397859094644441110) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 117661435486294) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 1671294) (lf 12416639157) (lf 12416639157)) (node (lf 16711868629) (lf 7453250292487068925960) (lf 16711868629) (lf 16711868629)) (node (lf 3244301) (lf 8191147090228696973344) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 936849889374634032) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1103496267310956556) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 8560009903114404757516) (lf 15101305041) (lf 15101305041))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 12416589961) (lf 1026920782678638644) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 1103492971191943216) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 12080734260) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 8265123235300205346880) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 6493929528659879837704) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206716307161192) (lf 8191237156723686408214) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1279039888305635348) (lf 14227767307) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819341483) (lf 9150566962934502342742) (lf 12819341483) (lf 12819341483)) (node (lf 52232909905995) (lf 1044936277747367944) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 999887084515278880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 936853188446388286) (lf 13221601413)) (node (lf 1315079680977813508) (lf 1035953269090598940) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 117111747289283) (lf 1103473178237517846) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 112160656121884) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982156300426) (lf 1103509465208782916) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449944113) (lf 7674755343157132083220) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136348821) (lf 1116992772206690358) (lf 117110136348821) (lf 117110136348821)) (node (lf 169328347742228) (lf 116561655005256) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134419) (lf 6051252706886319079432) (lf 14430134419) (lf 14430134419)) (node (lf 140753864720572) (lf 738675005982015514) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8117414157133615939724) (lf 1008926172358901850) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559221) (lf 15302606938) (lf 12953559221) (lf 12953559221)) (node (lf 15101305051) (lf 936823494653034504) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 7674701308757696561188) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 999913478834339920) (lf 9740205138888510980100)) (node (lf 1368103) (lf 981890283426496576) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 134700912394272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 8560289126291302236172) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436219409) (lf 85770967695388) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 5534653800828964536328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 7896026205551422750854) (lf 105561572507659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 1117002667207360584) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 7674584199774221926408) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 123154363039840) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 1117019166726881382) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701855) (lf 6124985642184786214924) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8560289140584953397286) (lf 1335429)) (node (lf 12953329823) (lf 981879287236476956) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 1103492968507588616) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818512) (lf 8191029985643268849676) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95118293082253) (lf 3424633) (lf 8560289157077627813956) (lf 95118293082253)) (node (lf 12416589991) (lf 14631141466) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 1103496269055787046) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 8191093040436098662420) (lf 7047274569) (lf 7047274569))) (node (node (lf 10403094675) (lf 954862086109429812) (lf 10403094675) (lf 10403094675)) (node (lf 4362477585) (lf 1117018064128245814) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 7010429355525432049672) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671595675) (lf 15302492295) (lf 10671595675) (lf 10671595675)) (node (lf 1515703) (lf 119860995244116) (lf 1515703) (lf 1515703)) (node (lf 1761481) (lf 7231916385199915925512) (lf 1761481) (lf 1761481)) (node (lf 3211535) (lf 936849888300892192) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 855780690921766960) (lf 2483101701)) (node (lf 3422871587) (lf 13691486236) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1103464382010146836) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 7231871351402665394188) (lf 15101206689) (lf 15101206689))) (node (node (lf 647199) (lf 100064618266635) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 7896107282434980642868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15638012041) (lf 1103512762401538096) (lf 15638012041) (lf 15638012041)) (node (lf 8523735119) (lf 1071957876316946452) (lf 8523735119) (lf 8523735119))) (node (node (lf 10537312403) (lf 900819990092513334) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 1026943873228472384) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 7453160220494521352200) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299961) (lf 936831191234428950) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88521223397517) (lf 981902375571374166) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259547) (lf 1035953272982913110) (lf 12819259547) (lf 12819259547)) (node (lf 1558297154224209946) (lf 7453340364479616499720) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 8191291205416773091360) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 107764488126532) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 134700241305622) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 999900281742016524) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695919) (lf 963856087935844363) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 119858847760436) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 134705073340486) (lf 121510062301387) (lf 121510062301387)) (node (lf 663601) (lf 8560226080294565445652) (lf 663601) (lf 663601))) (node (node (lf 47832447049751) (lf 954868683179196480) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 963880279876485192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 828750301493461000) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 765696603746287642) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 14630469643) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 14630764634) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 7674755336560062316552) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 1044925280483328036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187977) (lf 3514795) (lf 1071978769453793374) (lf 1187977)) (node (lf 10846928735012479320070) (lf 13423181896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 1103478676735262756) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 6493929535256949604372) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940557) (lf 109962706608200) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1026937275487518774) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 6272523563778688778248) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7674566193072293806102) (lf 1859795) (lf 1859795))) (node (node (lf 1319063) (lf 981894678989979720) (lf 1319063) (lf 1319063)) (node (lf 105015642841239) (lf 125358688534614) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426780905495) (lf 828753600028393480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 8781388857392947822624) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1867783) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 136354743697528) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418639) (lf 7010429357724455305228) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 8191237165519779430438) (lf 548869)) (node (lf 35736342749213) (lf 15435874315) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 1103458883646619656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195727) (lf 8191020978444014092300) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3285391) (lf 936853181466984510) (lf 352267)) (node (lf 12282290339) (lf 981901278542774356) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 1103492970386636836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 828747003763834900) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14027071633) (lf 123156845821963) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 963870384271835190) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 7453115184498247565320) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7674584207470803320854) (lf 2007269) (lf 2007269))) (node (node (lf 1319061) (lf 1035937874518523976) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651925158) (lf 125359359623264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 7674593206973476683784) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 8191102054232423186464) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3195205) (lf 936849888971980842) (lf 1597575)) (node (lf 106113677893777) (lf 94568470003740) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545760) (lf 1103469879031496716) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321437) (lf 7453178237092054122508) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552835717) (lf 3187075) (lf 1044957166320730182) (lf 112711552835717)) (node (lf 15637733513) (lf 126459139424358) (lf 15637733513) (lf 15637733513)) (node (lf 12101532530700077023300) (lf 134702523826218) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257893) (lf 8191102047635353419796) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 125356406267956) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 109964048269376) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 8191020976244990836744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 999900282413105174) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 963886874261880843) (lf 14698111123) (lf 14698111123)) (node (lf 1515701) (lf 125358553677908) (lf 1515701) (lf 1515701)) (node (lf 1745097) (lf 8781442887394336833544) (lf 1745097) (lf 1745097)) (node (lf 3178773) (lf 7674701306558673305632) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 1044931877553094704) (lf 2483200005)) (node (lf 11476983971) (lf 117658213859356) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103489670777962516) (lf 1613893) (lf 1613893)) (node (lf 6913024067) (lf 8560036924712169029644) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302673) (lf 123154362793995) (lf 1302673) (lf 1302673)) (node (lf 1044936280432214152) (lf 125358017249332) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12175256455500754599946) (lf 134704134553680) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040706222) (lf 7674728321559367811092) (lf 16040706222) (lf 16040706222))) (node (node (lf 10537312389) (lf 981884780365135883) (lf 10537312389) (lf 10537312389)) (node (lf 1466531) (lf 125357211500608) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 5903651732698609958920) (lf 5839151123) (lf 5839151123)) (node (lf 9445854497302812360888) (lf 8191291199919214952470) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88521223348365) (lf 125358688002134) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222497946) (lf 136353804124246) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 882780298453483528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 8781397866791225835556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3391835) (lf 1071964475802632260) (lf 581639)) (node (lf 12148056197) (lf 12081004596) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 134700509741082) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 882782497476739084) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 3288473613) (lf 125354795687964) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 15302295604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301381) (lf 1103509465611436106) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 828747003898052630) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 1008911876090232843) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 1035953272043389000) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 7674566185375712411656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 999900282681540634) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 125359359058016) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956079) (lf 125359358984288) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832738461) (lf 8560289124092278980616) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3162431) (lf 999890383050162214) (lf 286739)) (node (lf 53330676293661) (lf 16644104312) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 1103472077786349576) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265145767599913156766) (lf 6124994649384040972300) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1400971) (lf 3359091) (lf 8781695118660283990078) (lf 1400971)) (node (lf 15503646887) (lf 116559776301140) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 1103512761596231716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 828750302298767380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 1409163) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 5534689829625983565832) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 747680006213517334) (lf 8523817079) (lf 8523817079))) (node (node (lf 1515681) (lf 109960223506504) (lf 1515681) (lf 1515681)) (node (lf 9076653868811560468630) (lf 15302492286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 828755799051681800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 7231916398394055458848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3227975) (lf 8560226092389193351210) (lf 1335443)) (node (lf 8265006124671624773776) (lf 1026920781068025884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 134702523580428) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 720652910891106316) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 8781695128555888640080) (lf 7527046280383705464964)) (node (lf 12416491657) (lf 15436447846) (lf 12416491657) (lf 12416491657)) (node (lf 14027399365) (lf 1103486374122078256) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 7231916391796985692180) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 5903633718300100444168) (lf 114912724066449) (lf 114912724066449)) (node (lf 1117028512710705334) (lf 8191210135125922136086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236557) (lf 1035944471588290644) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 8265123247394833252438) (lf 16711688377) (lf 16711688377)) (node (lf 2040009) (lf 909828288926007304) (lf 2040009) (lf 2040009)) (node (lf 3162391) (lf 8560172043696106668064) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 1026943870812553244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459205866317692932) (lf 1103512760522489876) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15369789635) (lf 828759097855049740) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 900805696441352220) (lf 1433739) (lf 1433739)) (node (lf 11611234467) (lf 8043744285419708792884) (lf 11611234467) (lf 11611234467)) (node (lf 120410416439491) (lf 1103489673596534846) (lf 120410416439491) (lf 120410416439491)) (node (lf 909393) (lf 936830091722801172) (lf 909393) (lf 909393))) (node (node (lf 14295408773) (lf 1035927978913873974) (lf 14295408773) (lf 14295408773)) (node (lf 169328347856932) (lf 954875284611039304) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916691) (lf 693629114103578632) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 828750302701420570) (lf 2007261) (lf 2007261))) (node (node (lf 6936696433977169445004) (lf 1117010364392734806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548469) (lf 123159932829786) (lf 1548469) (lf 1548469)) (node (lf 999920078253801626) (lf 8560172030501967134728) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211553) (lf 936849888569327652) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3277151) (lf 127555697705030) (lf 1122313)) (node (lf 125905692565637) (lf 981884785868357686) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 1103478676466827296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 8781559983183671934988) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 10470088732) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 1103509466953613406) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023669) (lf 8781343815899115896854) (lf 2023669) (lf 2023669))) (node (node (lf 14429905047) (lf 12885426187) (lf 14429905047) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 1035937873914544200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295802005) (lf 6493992579054663139336) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 936833390257684506) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 15033171979) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719620923834398) (lf 15033417824) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690001999) (lf 5682263784414951669772) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8191291208715307974694) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 136348502573176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744801) (lf 1103486371437723656) (lf 141300197744801) (lf 141300197744801)) (node (lf 1004422578034032798) (lf 675616914617319436) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 7674755369545411149892) (lf 9887580933094851559428)) (node (lf 12416508069) (lf 1008926174841929818) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 8560009907512451268628) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 123157516910646) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7231916392896497319958) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404098780955983101962) (lf 117661435084811) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 1026938377012428884) (lf 12953526455) (lf 12953526455)) (node (lf 1761493) (lf 7674611221371986198536) (lf 1761493) (lf 1761493)) (node (lf 3260685) (lf 8560081971703559094304) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3408201) (lf 999900284157935664) (lf 1089541)) (node (lf 3422855203) (lf 1026930676672823324) (lf 3422855203) (lf 3422855203)) (node (lf 5570617411) (lf 1103503963892465676) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 6125057699778824273932) (lf 15101304993) (lf 15101304993))) (node (node (lf 385035) (lf 3506559) (lf 385035) (lf 385035)) (node (lf 15637881009) (lf 100067638165556) (lf 15637881009) (lf 15637881009)) (node (lf 15638077641) (lf 1103496269726875696) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 101165002440724) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801122309) (lf 1116991672695062580) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405347) (lf 1026940574693539904) (lf 3691405347) (lf 3691405347)) (node (lf 941365585509941392) (lf 828744803935240200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233924214) (lf 8560172038198548529174) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279039888305635340) (lf 1117009264881107028) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819341467) (lf 1026943874704867414) (lf 12819341467) (lf 12819341467)) (node (lf 52232909840411) (lf 1071957875511640072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 1044923081460072480) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 999903583229689918) (lf 11074183301)) (node (lf 11611185315) (lf 15302098972) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 1103478675795738646) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 101164465569804) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695879) (lf 112160655245323) (lf 1695879) (lf 1695879)) (node (lf 103915728511147) (lf 963869284760207412) (lf 103915728511147) (lf 103915728511147)) (node (lf 981896882577490058) (lf 1103512763743715396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449747505) (lf 8191264177221939052564) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283269) (lf 100064618856502) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995733) (lf 8043744296414825070664) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 828753601236353050) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414155484147122316) (lf 1008926169741606923) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 125358956331098) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 999873890375745544) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 7674728330355460833316) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989884648439812) (lf 3408225) (lf 1044949475108126800) (lf 1188989884648439812)) (node (lf 30239724199971) (lf 125357211877440) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172896167501956) (lf 1103503965234642976) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 98967590330420) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 5682227753418909384712) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 10805764245) (lf 112163608911944) (lf 10805764245) (lf 10805764245)) (node (lf 135802505339063) (lf 125358554316884) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 8781388844198808289288) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 738678304516898848) (lf 3326211) (lf 3326211))) (node (node (lf 14966595743) (lf 123153758814219) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 126459139047526) (lf 12953575583) (lf 12953575583)) (node (lf 69825364451415) (lf 6272559594774731063308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 936849888703545382) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 8781650069469870669862) (lf 1597573)) (node (lf 15100813471) (lf 125355869569052) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695665) (lf 1103496267042521096) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818464) (lf 8559964867118130970636) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 112710479126669) (lf 3449251) (lf 8781695121958818873412) (lf 112710479126669)) (node (lf 11879637129) (lf 1117012565899018330) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 1103503965637296166) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 828753600833699860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013707411) (lf 954862082686615563) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430800) (lf 125356540411958) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465225) (lf 7231790284410349322248) (lf 5436465225) (lf 5436465225)) (node (lf 7986798647) (lf 882806692101259286) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 15302492171) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 123159530176596) (lf 16711622839) (lf 16711622839)) (node (lf 2040023) (lf 792708305905909768) (lf 2040023) (lf 2040023)) (node (lf 3244303) (lf 999900283084193824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 882802288686039088) (lf 4630585349)) (node (lf 6644097059) (lf 1026937273742688284) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 1103473178103300116) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 747674508655378444) (lf 17248821409) (lf 17248821409))) (node (node (lf 647215) (lf 105562176487435) (lf 647215) (lf 647215)) (node (lf 1044936280432230564) (lf 8265042163909842763828) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044949476249731208) (lf 134702926594110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 855765297758978068) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925139) (lf 112162400952374) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 8486511185782886891584) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 7674521149379438624776) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 999881586957139990) (lf 16712130793) (lf 16712130793))) (node (node (lf 86322065875085) (lf 981902372551442443) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 15302574166) (lf 12819194011) (lf 12819194011)) (node (lf 1558295504352788506) (lf 7674701293364533772296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 8560226086891635212320) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3408215) (lf 909834889216999492) (lf 1105927)) (node (lf 125906229436579) (lf 136349911810076) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342661) (lf 1103509462121775126) (lf 112713432342661) (lf 112713432342661)) (node (lf 1099005867797004484) (lf 1044936278015803404) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 7600842271574581133446) (lf 981870486713761803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 981883683269722164) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 134705744511046) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 8781587009179482718228) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256632915856606773254) (lf 954868679756480523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 8265123239698251857992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 7010483398720960593928) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018081) (lf 792718201510559770) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1117012562812010586) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 8560199052099731406856) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1071946878650204196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646729) (lf 3539297) (lf 1071984267011932264) (lf 1646729)) (node (lf 10847144907794593103878) (lf 1117002670294368328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 134702523777060) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 7231799298206673846292) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10805715081) (lf 109962706092043) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 6493884492663606050824) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 8191075027137100775446) (lf 1859763) (lf 1859763))) (node (node (lf 1237129) (lf 981894675969933323) (lf 1237129) (lf 1237129)) (node (lf 105015642742935) (lf 14362968150) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 7010510420318724866056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 1867787) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 7231790286609372577804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 855775193363628070) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p37093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9e00a91ab0fcd488e087815ea44302340fe921aa43f07cc06f521d82ce04b23d0c3110d9509fe032827e81831e84060521b8212486628880de8fbf1f7c04c52178646037a90ac4010425484e043918ca4230da48b5520f90561e12906c06101121dd48f4520b8f7a20b2904c5730c2d481e001920580c201c2901c785239d46ce8d98218a40310d4263516da2da03028a3c2f9228d45be084916ea3bf20b441fc8a9107d45be047830501bd135604884d4905f01848ef479f818245bc0b0479b81821e6c3cf88a7112e1e1441791dfa3be121a26cc09109b147fe036830701bd47f62508526a3eb079c04291f4a3f714648fd4a33880228ca8fdc3150d8d47e61b49152a3ef14648e051f5822e47ce1b4918ca3e300e404c51efa3221fba8f6c0ed0a06475a8f4c4fb00c210d48f451eb80c247a624d8488a3cf03b4284867123ad479618b86c6a3c70c4436351e18c7a14ea8efc00700e51e963d280c0a3bb1d5c1f851db80c205828ecd1911095475e24e876f80c21dba8eac79b0181474e8a4827e912322ac44886eca39701848e54079a2c601e28e8c0eb239f018403c51cd8316074a8e5c03d00e1472607582f322a5471e33486caa2ef01848b2407580c201d28a9c06122ee21c43f3827d001e00148a9517780c21e343db9176a2db45b41414813910e204a8aac0c122aa08628e2c7b30f7d456600a80c122b21daa3f8c8710fe1470e06e853a9053225c4144835902e20d28e0c30b0d8d1f7e3ef80c08f3b1e74060515b8182456c0cb51bfa35a10228ded193042546ee03080e3012a01cc8dcd1910f2946de08b815ea36b15142f585ba8593021c16451b38f661f428d8c84f102e1e628d7c70f0bda20328bec08b01f60b7c8be51ad913a20728d5c8710ee54516060914500e51dfe3bf8858a35314f430f51a78e1e1cd28d2c8b110cf22ac433489d913e22723d1c7a30181468e431887d116d214e4558852a3430e741c3519fa2660d3a8cec7190be21d7203ac4a3007e01d28cdc8051046229439b488b81f2222a8ccc5130d8d22b645788ad226d1ea63d488a90f0d465e28980de8ef303dc3bc47eb914e1faa8cac23b0cee0a123f1c8970fc5464e3e89191912e1e228c7c1ad042546260329188a31b018c060916f02c9462e8998734a31300ec0385135a26a1cd23c9c8a90f2545f602980aa8597021c032823b22fa0b2c3f087ed91521fb28b6d16d0fc5461e115842aa30b01948be516983ba06bc06080970fbf1e6c45387908ef3022c02680aa8eeb20d406087790f491da63ef87e70ed21dd43c2883322d1460e3cf80c08edf03043cd879f0ed21dbc3c2882f22d345a403a5181912e20ba8bfc7e710e220ca8bec23b04fd45ee21a8579091d45e608b916aa2ef01c4001815e8feb025418f879311521fd28bac09122e7143c06f5171a2de03028b5d16b01811ece44b87b2a2df1ecc8b6c8970f3d45ae3d090e102bd1fee3ba87faa2d3001c244488b8116071c44547af914e1eba8b3c063007a03ac8b2c07122c703048a2d1450f091f0644387c0a2c320ac3e6514fa29e1f7a8afc1e502bd457645387de8f7b22a43de482b914e20aa8adc7bd22b322a43ce48438f82221c42151578f9a08528aad1450f991ed63da88870fc9454e0af807122a31ebc8a7c8a70f09453645487a8a2971dd43f351498fce03043ba87a2a28f08ec13e47f3863e03043f99145914e1e6a445c05101551df63be888aa187430c39950f584d243a2863c70f218d203629186a121e91e063c0880ca1fb0f642f390fca287148c30e51418ac644fe42c87370eff1dfc451513d8e1e44dc3c1c783115944ee0b7838aa273027c27b51378e1e1d7289ac3512267226c3ffc8ab0ffd44c644d8736a2571c2c895477b913a1dec40e840290bb21743c1c78311321cda897c5410ac544b638e84810afd44ae19c835ca253037430a5127825e0d42892c6eb06a1448e3878736a243083c30f511f8c3e150443c911d90aa158a88dc61f10f61dfc40f8404a233150c2dd51178e361d7288ac3d30292444a403c8af100d444e382833b07560d72888c853115621da887c5450b75200640084050ef62072886c8ad115e1ff2885c33106a1215644f885490cb219445787c2a2132144883c8af10c94416457885ca2070f141e3834705a5440644f8800a1ff179c04f822903a943f6113809f03a943ee1ec8754a1f30c3416950f78bc6119427750f58e6643ce30e853d913a227c43c45338a66032c29e465f8e0e197a878c71b07ca0db2877c5410ac143b600d803108dd09161228243079143ae1e283c9011e090c18782d2a1d31c2c1d183d506b5439e1e883c8901f229c40750e587ae1d52871c83121c3221c3da50df879e0cec1ad50dd81a2035c01a50db8a32037a86cc5df09e5435e28890d583ee183a436c8a710d9434e06280d3045d434631990cf8a2214ea320c105065918e641588a7108d18c632086390ea918a631886290ea91846288853b018e184a138c091087609c2306c61101b61832138c4db0a1e134212fc27104be00d2866c5e70ea9432e2ef87548bf717ec2e085070eb14326090812b03a5431e39a90c58eb6430e44c90c1915e22b285fc7130e6d42f609581a8a1771c5439b50b98a9a153c01a50b7848e0c3414950b58bd615142dc4b8b8a462e2a859c481094d) (ReplayFast.packedGroup 6 0x4cb637e865ea6570c3c1fe53298a321b22993c0fd0a714c96356865e88ef02a4176446d88da007c23b532381fa02ba990c05509c64c7e21d846ea63b1bfc332531b8bda187a98cc33b079117062fb85c0a62f214c2b053158a9615c2989c3a506c54c460d181d6a61f05bc986c72d0b1d4c2e3968388a61317c430f530787aa09a41b1530586620f941b753038dfa198432f805b087a11ba980c3d506b94bfe2328664a5fb1cb40b78388a5f708ac21352f987c20f1297bc5db25e54bd643b861ca5e7068c2e652f18ca200d22dec5ed0b794bbe2a1911d10d14bb643b887910a622742b186e30e6d4bae0a98570a5d319443278034a5cf158c2b0812f088e076427b82050a3a1892972c7070ea94b8e1e88754a5c31c4c39b92dfa35a101296ec15506c14b6e09a81b8a5b30c9421252d7810a020c10781b6a5ab46d4969d2cf10d14b461028426a59f227439b52cd8a8616fa965c065106646048a592c9a306002c13f52c78112141c41e52c5811603e406f52c38cf622064388880a583015405652bf83ca07a40f38f2ea57b10d424e92a8a57707dc0839218a573018c2bc889321c6059295bc04100c60394959888d256b1ebc3c852b38366025a1f6c2f508020fb2958c03f01da128c03952af85ea10043d1881507d94ab62f081d8a55700fc24b92a989124a9e9078072a54b17542ef81a9003602b2951c04d01594a86185929f8a261b12304c6090aa2172a94ec0cb01921b1a038c40103c201c294dc1eb06d2057a94cc2f90476074494bc7850fd60b2294ac0e9008a0262949c7e704fd07260e48754a52300f4039528f807206bc04b528d85c21d52945c5e50ea94a26184832ca2b7021c17d915aa50f177c2775285893a19c403b914f04fd46de1b491b70f6a09f2941c369021e451c3da815e8843479c237441b8842106c3aa52818a2249fe25c853aa4fb10341964ddf856e377a93dc5eb042949e611991cb24ef453c13e52758dee1d1a8bfd17f050149ce19c835aa4e313fc41e526f80d607fc06f441988321d52936c039094249ae0399269a372025a8abc7af22ad499e170832ca4c30ff41e99260a43f01ac90f524d81c64932932c5e30ea9498e1fe926186820f2292fc3f701bd497618482032435496e10190da8fb708d416487db04a549662178486a4af085404b87930f9d49568f38472a4a700e40d78070a4a3146492150db862e436a8bfd17f09191eae3d58794a49f464c10a524d80724812925c34f0ffe206c201524982c21dc68708770871b03e41c652478af20592922c83d22ad490e18b86c8a48318ac29d523f8356056291ec161238a066291dd19100e548e632e82c4a46f18fc3aa5235885e1222919c8470a4d48c60238252a45f1974239522390c61bb2906c7af22bd480604b91fda3a61e528fad191239d47c600291d2a3df454490251eda3de01ca8f5c8210809479e21f843d0e05476e902915122bd475618b83fc8fdf1fbc8e9d19124091f6e3ed87eea39321cc30e47f581ce010c3fa438d8c6214ea1c2c3850df60e328ddc283232b45fc24447f581061fd23efc0830fbd45ee03291d2a2db01948b6516981ca45a28b3c08923d922be17991e69157140c906476980ce1da2454c1df22cd229e07791fc913f0224900489785fe47d244ac0672329224e282917a911f020c8dd488d83be488a443c1df23b522160ef91c8910713f48f5487d810647c2165c2f9059501de030807680e701840394197810a065a13ec06504f902660418098833302140cc419b810a066a245c06709151226033848889870224261448780ce121a247c067091d1236033848c85030194140428580ca0a12141c06505050596031816482c3018c0b0416380c6058a0afc06302bd131604484c4812f020c04b409b8106026a263c089098d21ee44f888290c3227c430480b913e202a3e2c8ab0f891db644b876c8fb7225c3ed47ab912e1eaa41ec8a723a91d9e45387669047229c41e482190462082402c82310091f2e41187ca90e721f443d486390fa218a42cc87d10b120ee43e883a8f9321f43e44871911a221241cc88d10711dde4578776902f205c439484f902e213a325c8710c951f7643887dc90df221c43747d3910e1f4a3b5c8a90ed5209e45488268fb322a43ec46ed912a1bb2440c8930dd91dde44786ec8c97220432540158eee00523b9c77300291dc63b880148edb1db400a476b8ed600523b3c767002901c6075806100e1451e0329146a2bf045c031915ea45b07749165113879e444a87cc08f21f1434608390d089a3024426840af811602ba330c7070cc10d7e385835e86c31c2c1b044d38122134a26bc09109ad0a4e036829285a7023c169417580d605d2056c08b015902ae04580aa8ccf1c1c33346638e0e198a332c7070cc915c6384857086bb1c2c1ae43638e160d8a1adc70b06b51d1e3828746a17b023485e41a9811a06a286fc70b21bd42de03690b680e346f4038522d810a04440d68196a45713a429b51898eca1d523c4c789112e1fdc18f41d181da46220e7c1d10ea6073a914c2f501e2100418f51b783ce01941b491b6a1af18cc86b48118f662042913c6130c2a15442e85225820e14da40ac871102910a63a587530849108e214874d0845211640b8844a3571e443ddc8a70f7545268a48284812b020c07380430129)) (q (ReplayFast.packedGroup 6 0x3ed42c48585077a1c0aa2fc70f0eb145c61b482ff22e151762b98614a8b702a427b545980d601a40c9545784664ffaa2ad1a90e71514e0f29386a8a3034c01190cd035150e62a1856110a2441c91685baa80f1ecc0b1440b81aa034c20583fca80b501467c81b11a8d50160d981ad19ed1eae04b87ab0275379e03480830112230c68084e31b5d23a64748de70e8a50142d4849100d2009c00b94391b5a501ca1a5439892201a401380170936124ca1c544fa86a36b2a26d35b00e5512e0348dad093236d2a24c0691a52126469052a9802600149544d4380d601a46a184991a7550fe0348d6b0932358a6f3c8e9280a379c06b80d30b3e1852a02d40501ae035406983b3284e0ff42d7898f289625641f2859f0c2a415aa18c205032550761e9941ca80b0ebc3b088e9287e1d1c39194051bce5124a18906ca89716bc49e543180da50c47fc54498b5e261aa23c03f288b01cca21c44f104e1e1aa1fc6ad287d51062a0912ca87f23a44f386b10a462612a1ec979026a233aa1dc0d701a61852a1cd4071b5550dea1b849b09423b12a1bc0691a42124c68f54358936128482e54338f0a20ac24354318ce241ea853c72707364f126f3c0691bce429c2528dd69bcf126c24c8de6a85f472c3c2827b107950b6198924aa55710bc955540581ae034c3928614a8030f94800501f850a1ed40b2498193024074807866d203d26064c090a70cde42a24c0c6710cee42c2474c8e90e8a035c06985af0b3e1854a0048e98766167c2d485af284e26044749405129d23a64c0942701a6035c2cf86150b5e035483688e907fa415c4b5942d0e3e1204a17542d931e0f944ac496b92d60f94505498181ae035403687230d8e1a52474c0d301ae167c30a906d0b5216bc3b093c50df61c34391942d285e260424089eb135e18741e68877084e214c1118187225e23a41d58135125926063b085a90b5e25e44c0861d079a21dc21388530446061c89788cf075604d448b542f81a6035c30a806d13a227044e4861d10ea43043ac86770cda4072a16c3e1285e50c424089d1285a2702a18ca0b285a27aaa17c98f130250b6386942b8eba50a68e488b6a84f01b40358727284b0d041c5542387ca445ca10c403283f208445c534387be4d0aa0ec5db2837068c0e95419821e1e7a3d4c13b0f524812a0bc5db0ea950561a0838ea82709b4a08d31d06b5503e036806b06720e2aa06c3e306d9501649e8949128650144a0540b80da50263268692a80f1ab423954058a8244b4a01c61d220a21d2a00d0750b8b035c062853a89bb035c01384dd0b8a1342417c78b1062126c41743ed83c20fb29ffc2f322f51da63b4827ea7fb1bf4380824ea7f70b4c9fcc34127db0f441e251ab81d207a40d885b7012e46ac9f653f784664fd6180827ea477149c91d884aa7e73e0c24d8f84a7e3032c06486c8a7df138c21d84d0a7db04440d88198a7d702ac05790cd87a643329f4c5b703354f9e04380851b2e4f961df8d52a3bb07bc18191dca7c7079408b8164a7c3110c38153df85f20a129eec30705b2091c16946098bb2132c304523d83ca045c0d6923ca5bf4b7c39c53db90aa20729a2c397084d21961e69344836f21940db53d9879a1d529ebc7110e654f4e3968702a1cb1d8c87253af82de1cb49e946e38dc61b949d753d58bc2190a9a5c39526954f4e2a8858ea7a307d49af53cf875e4f129dec64d27794c7e330865f00b64c7a2dcc5ed0b710ba61ef80a905d14f36229846300694f2e1f28404a79335f47f884971fe54f1e39193c58ec21d1a9e1c08b011e09b417553c184c20d8a9dfd1050b014ef6352865ea7770f541ad53b9812202342ed85cea4a707749295159886a45629d2c0d10186024404593a4a76f1dc444653b5845a10aa376c6ed10b215829d9c5e709e53a1e7478e87035e37ea8cdd19b06a14ec62a18562a753024404685d72751200e4018859225d4ebe2b193ad86a24eae402885aa753152c2e853a78116023c17552bd8cfe1c0a3c0c5032579192e325877286df1c541b787370f0222929d2c53b09e54e8e2f685baa74300e403991b910f94e7e1118426a73b022c04685e1044a07529cdc77f0ac54cee1eb933aa73345440af539780aa02ba126c24b049a1c0a9cac74d0e920d1c381824d07914e4e04382f10f454c8e99183df01594e462818435091e477c263538f8c5e18529c6c06504661d9a9c5c507086a19dc24753898cee12329c3c1170f3d4e16044850510794e0e17f81ef23054e0607380f119f14dfe38b875aa6fb07d406f537b820a4de60fb80dea6ef22b444c53758aa24bca9b9c77d11414dc696f90baa6df4a9c243536da34a16ea9b5c10701f238129b4c4fd09364a9c24653678b6e131a9b2c75f0ea94d8e0f28117032d4d86410886aa6bf023c18780dea6bb043c08b8deea6b71dac3c35359807648123cfc0630f3d4d5e11d82c8a6ab016c01a53538ca61cac381535185e208d4164534f8a1619b4244534d83f2048c0ba517183be45c40b1534b86720f741ae534981f602ba9a3d10110394d161f9834107854d0e2f380a903b10eae1d5835ca5a30f84968533d8a824cf29a0c5f1233a187c99fc873116d4cf68ce856310aa22ca99dc32508554ce6130835aa66f05441d2835ca66b1d843aa53338aa21732998c7c510ed4cbe32f84470ac1) (q (ReplayFast.packedGroup 6 0xbc46bc49ab8e2a1a7e8c5910a8d2b009c00b87090e0e11ca21cc69f087201a434a89ab0c56279a4d5c695087201a44d589e7831636ca4d5c4390d3e1a544d589e701aa0314036806b00d218bc313862d1d56062c2d18d7d1a6e30546ae875528ca352c08b8ee105f20bfc1798d8f1b52366416b927c9dc3124c0348dab0922379c0368d7d1b6a48bc6b8823301e601ac69b81df09fa1e7c240917a9d5710e434a806929093a6e0d183410789279e0348499290926ae74d86958d3e10e434a84970942111c755862b13cd1a5634f84390d2a1244036806b00be009c00b89ab0c5618bc313862d1dc203ac0c585a31ea211cc383875528ca09548358f251eca3fdc24e8085022e41dc9178fcf007a08cc8e587850f5e1d9c23c888684ab005c24880eb00da01ac011849b094a3c848378ff303be48bc7e6803d0466472c3c3878b0fb21f4c12a8215069648fa7a8d43520c13b860c58ed79f3a126c7cd4d119f52126c7d549ab9356062c0c38f9e935726ac4f3c18b20d926ae248849b135618d431d85a313cd27ae15b904293cf279c0c5906293cf03ac013801708e611bc38384e90eaa062ca328f670aca39724d5c18b20e91fde830862b20c51a7e34a88e913e21fdc4f389eb09021a7c38889c10e66226c4298d11092e165c4d54d118872062c34a88e913e2279c4f5869f0e221ccc44d88530fee10e424880690b8a36c42498dab0ade26ae2b489aa93cf10e434a87f71a221a9c4f34d119a2223a44f8806903161a846da4d118922035c062849b093a34440c5853b20ed34462488027002e3b5c2b78d109daf126c24880d7018a14ec755c18b28e13a7674587388fef3a6c21c87f70922035c062818b286a14eca384e9b887201a40c58dac8fef1a5421c87f70ade23a40138017092211cc463806d00d601a402f818b0b62061c6d68ff31e4215cc7cd80ef094a077c837922f1f9a472c3c286a70f5e27ac0b1851f285d1fde21c946d0fed3a4e44d87ff22151fde0c5906a88731a54749899b0d2a10e43fb8ecf1d6e3a4ca1b8e9b08ca279a74dc0691a421294769874501de50dc0358e8100da3a8c2488027002e16c491784730cae147c7554e93887201a469087f71d9e129476980ef286e01b475184910b4648bca3d8e989d17226c42985689a3b50dc2488027002e311e2d1846e8fef10e4768862b28d910e624880d7018a10e424d849d0fee3b749208ee08fef10e42488c470b8a126c3fb8eb8988f124421c8497093601b4623862b1d4a3b1c3178e9301d6168c917947b1d3534463538472988f311c76d8ec90c7a18d431d8e9501d6346426d8d111dae3a2c281843528a216cc2e584c70ad62104917919123963a7268cc0d7018a14da688c0eb09d2381c2b2c1af1ea110e62b280690922035c062859908725124a4844398d2a01a469385650b32231c2b9806d1a2e01ac6878c091a36124402f8027002e10dc2e28d25286e13f42cb818f08e616142c48d130cae1c0c0ef80f322e24e1c68e83bd1a2110de034806d1a2e0bcc15b8d18847f08fc11e877686d719dc18091832302123c0088439086e46341b583670e661ddc44c456580d2346c2b289c9831e344a2b2c06900da345c693806b1a1e302468d849100be009c00b81df290e189c315862d0b5a168c6929437289213f424c849301e611cc91786571a2a1d5411989c91a5619dc18085650d2e1cac2058d1d06d222f48a449c980d201ac3158d25286e168c2489449004e005c23980f30926126427e85ad1a1e272424086a70ac9272635a806900da345c0358d0f00be23144e79171218e27422b2ca09135e27242bb857d0aca524e3bf8732a90f01a4a1d8d268d2b124406b80c500d218642918695290e524629d8d24a91f20c48c090e1230600240b054878c32521aa46c4951b9535d61588d74a90f1a5424880d7018a14eca43548b8c9a198241dc83b11455226479820f12e1521e0348523290b062c6d85169810a45a2a3fc83f0fc1519e17f91f88d2b1a540c594668d2b148c24880d7018a51fc34a849d290714ec76e54818ffe0d5234ac5230922035c06294808d231a5437b8690a8ff148c24880d7018a51fca40c53b1d9d51fea338523092217143fbc7f71d830ac474d47f7a8fa01b4752803d05e63b041ff80ed063e474c3fb4ec180da3a9417980ed046601ac74180d3031e3a4c0ef8885239647e41b287851d8245748ea827f0cee3b7aa3ec2b71d6551ee01e9479a39608cca3bc7870fb2094a623c027002e1c243838473188d51ce01c9164a8cf148c24880d7018a519c29d8eb8a8cf061ca33849111d216c42b79472a8eb51d4251849720dd51d682e849d20c951ce24885230b8a51c6835946f892e4182a33c523092201b40358027002e15cc2cb9467092e1274a368cc720ea3fdc7928f9d20c241dc2c4858501d6077c239922f0cae3f3c38191cb0f0a1ebc4438163022e0da47b283bd20a951b624885c4a45f009c00b922ea8d700342475469839a02aaa33c5c520d55196011801703820f3c0ac4f51807248023d5c1b30f5538967128f51036238ba712c1b3035a3892a31c77f21dd51863d7815ea51b13b49465359a45a3baa755c7070ae65184755878523964d6474c4eab80be1ebc0b081630012043c08b8369107a3a2475f82f9077e3aaaa30c18f03d607940ef8fa51ea2) (ReplayFast.packedGroup 6 0x95424880d7018a180c4e494710a7601b47f8857903da142402f863d1f3216642d680eb118a4e1c4e7836b0e72348e9b986e0939310e42488255092e126c24e860300da062c7508ecb1392166415b93871d5d345615b904093931714763460380d63c7c0c58e7e8acb18f47cc441f8562199212ac49101ae031401380170aca107c237856f04aa272424d849d0c063b724e4c0690922009c00b846f0ade035c06294491a4a180e2d1853484ab12440138017083e11bc2b7856504aa10e406b80c500d601a42d18597031e14d43018d0f1a2647f4692460380da01ac24d8e831d4a4e1ca3e441f84aa062c20f447f80d601a40f181ed1a5d10de03680691b0e03cc6ab441f88721594284825509221a54036805f1392107c2ef847f0af210dc301849d1dba3aa426d84e90c7a18ec76c8e091d2e1d5404480e328f645c474683b71d85180e0f6850901ae0354036806900be349468b86031a52136c274863d0ce2348c6798d13112603948c0918306021b1c69544378872159412a89c9083e11fc2bc86190a12111c24880690d321d1473b8d250c0612b4274863d107233cc68988a101ca1ce44e784370b2248bc68a4e7784aa10e42b289c9083e11fc2bc81ed0a1201b415b8d1d1cee13a42718ea51d663b0476a4e7780da017c7028df51bf2136c7018089240d347607180391ecd11fe034806b1a1e3a0c24e84e90c7a3a146f68e7703c611fc15b8e7c88ff01ac0348d0f01c600e424e8e8500da39ec02f847f056239e220fc9c90aca124421c806b083e15e42e28e82883f272421c85650a120954248806d00d6347424e8e990b8a3a0c75281ed083e38142718ed5056e3acc760c08900be481a20fc4910b8a3b04a3e4419883e1062760c0e3007201b4752805f08fe3b0274cc0d7018a520a68ec06901ae0314a4849c988721594284825500d601a424d84991a1e34a42bc8d1d139201a4301865d1a2a149421b46038106022467984e31a4510de034806d1a2e08cc21b806b1a1e07b402f87a5102e180c8bd80d701aa01a433486b70d9234aa68ec5650936095424c80691a5210dc3a2843900d6343c2bc81ed00da345c28484910a4a1acc33482b1259634542478233001a45ea4e4c61b1391159612a84390aca3c8c7678d1d0c36063c7484d1d80d234842528ed31d621d140358e8103da13fc077806d1d46124402f8d1d26ee460c8c887e31d9a1acc33482b104fe08cc74c4ecd8cba519268ec0691a4212947698eb109fe01ac7408491004e005c0c78e911d9a11c468e865d118e22a474c4ecd80d63a040348d211d6207b407785e900be1764a178e0109c63b342e593850a961e149179465a3963a62a17c06b1d0201a46908eb103da13fc077805f00721f7a9f7c23304f93ac60368ea305e60adc758537781ae020c0448e0127de3b32791c18b04a93a7635b86789d1f01ac37e86f70b1d276635b83e526fd159612a8439092251b40c586350d2a18ec3aa863d004e005c7488565188d2756069802307a606a22b2c0691a4201ac74081ed09b613a47668e0101121414a3d8e8900d23484075806b1d0201b475180d5018a017c1e683d1076e0cb475f8eb106d24aba12ac4910d2a035c0628027002e275412a8e8f08de13a44ec8eb71cae14ec0348dad01c618f431d8f9b0eaa51942b28f6293b309542488027002e3a3c23784db13aa01a434a84390bd201ac4ec8d1b1a6e36bc2bc85c50c761d54a3285991a96173c2db89bc93b310e412a84911d1e035c062806b093a276479485791d3a14ea4ecd377093a09542488027002e3a3c23784db08e6275434a84390bd201ac2e2863b1d3a1d54240857928ca3c8c77385cf0b6e1a9c4ec4e9d888e16642d689a51d3a273a9bbc255092201a406b80c500d614ec31e81929d1f095424880d7018a15bc9bb91e11d1d4dde03580692861095603482550ade346c75b849b1d7109560348439092201b4035805f04aa14249bb8eb91b623c947fb849d03da15e483b922f030e3f3c7ce803d01d648143c2882b0f5e058c4438009002250bc247537788720954284849113aa01a42f4806d00d6126c24c944b1a3635f469b8de7030e07b42bc8d5d01e6186ca4386430e82017c2cc9171139e4ddc4e8548780d2061c6ae806b1a6e15e40f68de700da35f4284869500be2704a43875528ca167c6a5917113e2045c1b58161218e1ee440b8602a90f01a40358d3700da35f402f874113e20dac8b890c713e9095621c8eb720d6061c7cd861b00d236b412a8f9a93ab124434a8439004e005c3a5856d08de177c27385d909c25144a4a94871d6e41ac8348f630b6e061c4ea861b1f3552560348027002e15b4237874b0d2a1764a2884e109ce177c6d88d1b1b5e352c2db818713aa186c6ae54878922009c00b856d08de1d2c34a85d928a213842f384e70ea610e42f4806b0046126c24e8eb91e4a41cc7b2907702b215e42db922f06b626f4a42c7010df6163a3bfc77f0ac151ee0758564a8d30354069876307f94e1e284805f03da15e4462920781da0bcc41e879f0f0a481a9bbc36b218d49f68858942a47f336c2508cd2a3fb186c2bc89c0a30b08ec8bd504385f246127b3d1fd10f93d460f591f89dc34ddc8d34eab8bbe11ba23fc2f3046611fa6bcc0c5002e51a223fc7df013211fc3ca87e304fd279e036806905e6)))) (q (q (ReplayFast.packedGroup 6 0x1864075803b092201ac250899b240a1e2c3e9821503be0774775499b804e005c4ea857b0b8e399c86c8c4690bb18a43a9874d1076190c2f4825503660f4c2d185990b5a236446d88f30a821c4c42e857e907718a41b5825501d600ec6c98d831076024c0d9899b1a9e148c7b792050f0a367e3dd936291c3148c470483b8c52364c6c1836b04aa03ac01d806b240a1e143c587bb0fa6367c41d8f3d1ede39fe0d6936290770dac12a80eb007648143c287bb00d6148c9ac80eb0076031400b81df107639da6cfc6291b26360c1b5825501d6266c7128e6903be148c10a4d8386d603ac036857b1336077c6c18e691c7e129473582b71ca20edc17991f91cc5364e12a812f28b1360e12a81b30af6266c0ef836b01d600ec0368d4f0a4640341dc83b72056421c17c91f89a9f077c0758e76933709540358f3d1c2e148c4cd457b818a005c0e2857a933706cc1e988e08c5301ac4cd81df03ba07847758f2d076e266c0ef806b03c63cfc62e862928d9266e24880d7018a266c29d4d258076474a633d1b903a1266e1b5825501d600ec633899a9a0b18d473e4c67a3a61f424cdc61906d60954075806d00d608540d9899b1c7e389470b8c67076e0ee473192831c95319e06981ab004609544cd8e25035217540d98c331cf9266e0d681ab01a603140118017015a177c4cd8c670352031400b80ad09be177c68286f30c56172a682c0c5002e02b42ef8e7c98cf319c73e436b80d2095406a80c5183636b41b5818f1ac6360c6a78dd50c6a349407280f11a0a367c73e841924cd349631a861900d2306c6928e7c9a9f1864034806b1a76077c08781610f661f443dc88171836034c062802301e6085469281ab036606b46828d4f03524a942d987550c5a375c27f85fe9b0701a40358d3b04aa36b41b5818f1ac6077c08781610f661f4424885c51baa03cc2918215035606cc68280f300d201ac69d81df021e0584870806d1b06031402f8017015639fc6c982d90a46147c6cf88c705e6030273fc06900d634ec0ef810f02c21ec43f6806d1b060be49ab4d29836634a26e9c0c5002e0b6c0554d8f810e08ec3b54d79808234a607280968817009c00b85dd1d550dae034840b1baa0dac6d682550922035c06980c5004e008c00b85a3031e35e469486270baa177c2f08dd7035211bc26880ad1a9e371c6e98d05009246aa6bcc25500d236b41b5840b031e37546b180f300d634ec0ef8619021e01b46c1805f1b1e08543e887b3111a4a6c1b28d789b1f0dac034806b1a76077c2058dd500da360c6d68255018a005c0d581b31a0a02ac36e8d9f05b2364c1ce92831af351a46dd4d2984aa01a41b586191ac6102c6ea80f31a4a306c3aa4d2580d201ac69d81df021e01b46c18d25042a1f443e787b30f7a4a6c6dd83b7245a353a692c069036634144cdc0c5002e20ee0d5857b87a202aa2bac1b324ad102e1b580691b5a15d431a863b0b5a01a46ec86a100d201b46c1806b1a76306c1ce89550eaa0da42058dba8aeb0dac34c80690a3a36b424884ab1072228439c80690e8a18ec06280d70a6e177c60d875507a224421b5c49101ae031429d836a8953197c20fc6fd0ae10dae0348dad076601a46ea82551b5a01ac69d818f1ac612a430d88c709fe15d42bd80f303be15cc0368d83025e12442d889f106d6111c24f8d130e66226411f899b0bc615c437e841f0d6619a415b93ff1b3d12a6034857304aa04bc24880d701a6375c47485230c1e16c44f8854b0bae1c4c2b8844706d71a84399883b0951095624880d7018a0dac29d82549a4319c417980f12596123c006801327fd0d662f185490ae109561ac825500d234846d68dab092636c2690c25506b234a268fc0691ac2359c2498d629a2701a46898dc71baa127c6ec4d139a2e373c2498de29a07124c6c349c99a12124c68144399b3a124c6d1436b86b20954034836b087227246b181851a41272603489c91a3e06146b049c980d2272431e818b1a25272624980691a4a06146b3443986d60d6412a80691b5a36ac6ae84930c7a36c21b5c36b06b2095421c806903c6272460a8d1b1b5a36ac2848493085e36c431a8e7f1b1e340473e8d79039a0f6c7424d8f8f3201a402f808301ca01143d282ff05f236a46c78097035e0efc6a54e7f80d236b40358d370af2142406b80d5106a123c33486770d9236da4e4c35900d227240c58d209cfb18ec3aa49c984aa0d644e486351a5139ee03580691a72124c69f4d17893252324e4c25506b2345c21c89c90eaa18ec694c18b1a4b01a4a1b8d249a2f01a4687c18b1811272603580691a2e27240c58d0e9a2f01a424a8d16939301a44e482b11a5127262bc85e9139134a60c58d289a2f062c68f49c987a22414747866512110dae1ac806d00d235f40c58d1686b301b41b583591fe6062c7514359939200fc251836b087239ec73e86190c6a18f431d8e7f03c63a0475b8cc30eaa3a0c742835921bd3a1601180170b460562741c0eb1d053a06740818b1da53a0e0d58e769d0303ac31d86350c32062c624875507a239dc0d580c5002e02ac700806b1d023ac40758e7723f206bc75f83b71d1139fe748818b1f3539f6a368e7b939212841b5906b03163b3a73cc369110939de92792049a571e1490249c984aa0dac82e818b1d89180e326865e86d7127424d84970872) (ReplayFast.packedGroup 6 0x397a1b5c7850f5e1e1c103849b04aa01b4035836b1b261fdc7928ff7021e4a6c82a89651a9e18bc3d490749a9f0954103849b00d63c9408784910d2a45343c9803b004e005c6c1846f0aba15b46a7813a9b0713842718e5b012e353e0d590d3082e4f624b2c255040e126c0358f25021e01b47fb8787229a1e1401d849100be009c00b9073011210d49c68d8f1f9e409c917865d0aba15b4238813b0356374c27947f79a9e364a3d4c1ed0c6f15e40b0436b8f0a1ebc103849b092e095403590611e3e043c1b5863d0fee3e642bc888686d7081c24b849b28da4182103c49101ae03141b582071b0618dca1a87a88c6f0dac6c182070922035c062863720de12943d4d1e120d518de12a8d8306d6081c01d84911a4a41ac0778d2b1b060dac12a806b1e42043c24882071a4a41ac07787a90c5e41b40f684ff1c5e18fc31b8cc3018a005c3dd8755076e0f4c1e88f6301564d8c0d88e568f530dac6c1849104aa081c0358f211a4a41ac077810f00da3fcc02f896520da07b427f8e2f0f5240cc17981d10f0a20f40438085204a0efc7b147a99b060dac12a806b1e42043c248803b040e349483580ef12ca41b40f684ff1c5e034c0628413045e06ac71f81610ae6392c2ae87a89c97009c00b84730d5a16c271fc36b1b06124412a803b040e01ac7908d2520d603bc08787b121c245343c5813b239615749178fcc9c5f01ac790806d1fe6017c1c2905305fe0da445e916a92cb360c248820700d63c84692906b0d3201b47f985e911d2148c4f88e2f12ca0f841b4838512912596819820520a6104c4b28407235a1ce2717cd830922081c03680d701a601a418c82bd245e165c9c7499b818a009c00b80ad08de06ac4cd438d8d2a035c0628017071a13a49914e2583da057a70bc2f301da3d426c1c18f040d353e2488d2581ae03148f047ef8fde128425190a48fdf424425290948c53128c669420786d609541038f9b0c523e443f78d8305c2353c6928c750922035c06284a51f66341429a4d83818a005c0578d4f9a9e349615b8fb68fdf00ec71780e30fde34943ca80969a4b38bc0718d248fdf38bc071806b1df601b47c1803b1c4a1fbc7d2885d83d6519a3f7c3bf1f1601b47c1823b05f2038c3f782c88c53095403582071df6043c0368f831f360dac0e882f30f0a1fac3d7929b1f4a18a442e8e25077e4d5c7c5485d84aa0dac1038f9b0c5206ac0368f8303a21e1c3ec803b018a005c056885d1f6e353e25284a31f6613a47d4485d80da3e0c6a782b11eed18a60358efb021e01b47c181d10f0a1e1c3ec914d0f2603b401d8491027615743148fb310ba3ea425184491f6e025c71782b11eee4e3404488c309be3ec242ec027002e11bc27480971c5d18a60368f830922147425084a51a223edc9178d4f1eed17be1e981d2840f09541b5803b092201b40358629040e21742f780bb03be07847908f0f1e7a3c6425084a50a4607447988f410f0a1e1c3a2915d229a1f646c1855d0276003c089827d06de168c4f84d8380d601b4787922f1e0a353e11982528bdf0dac12a80eb00761244036806b1a9e41ac8068f3d208a043c2f781d09a9f0dac12a80eb0076148c73b499b8aba04ea42ec20706d603ac12a803b00d62174291899b1b063c824cdc85d0a460dac252820704aa03ac01d8d8300d60adc7a0485d840e18a41b5825520d601ac79e81df021e03ac01d8491240a17be73b87850f0e18643d7914d110e04ec2b9855d076616c2171c1df021e03ac01d805f0f0a1e1c3c587af107a45343e98887027608542b9855d0c3217bc47485b0840f18a41b5825501d60314036806b002e06ac0d981ad040e403479e8e691ede077c05582e322fa0b647ed902b239608cc17c929685c701ac79e806d201a41146a781d123f21e1484387eb077e4d5c815420784aa06cc0d5836b01d60314036806b00be005c25084a510ba0b8c7908f0f1c2e3cc47a080ad09c60adc79d8f191a9e022427d81d10f0a1e3441e87fb040e0c7a171c1ab04aa0dac25084a510ba06cc17180c500da005c4cd8ff31c7e400c80880ad01560adc2718fe92016022427d8e4b1ba60efc7e28fff05ea22a2725c2b705620b924cdc1df04aa06ac1b584a1094a21740d980eb1336395c73582b71ca2353c8fc8e63077e4a647254e83804e005c2ec8e678ada11ba4cdc0d3004606a4171862906d601a412a812f018a01ac00b80ad0156266c8be82d9032612942508e831d12138c15b8e671fba40b40448e809d13129425082b721293a0e27f84fb1cce138c2e390929ccf0adc850499b9cce353c0628017015a034c01181a90bb2077c25080eb09c6171c91f903f21261d54442861b09fe47e41b2899b210251a44634e679a9e077c0758e670a3e266a733c087011240a41df91f92109353e17982ff05f240f41df90229337077c075803b00be459242ec1ad035603ac062806d00d6017c00b8e251eb23d8c7758f691ee202b40ef84e31eda0adc04484fb1ebe20ee0e882f322c50b8e314836b04aa1244062806d00d6005c3a687531076190c42e8d4f035606b473384a1133638947ac8f69015a02ac27182dd05c63db47ae8f55011213ec7758e8185f222a2733ce690af63dba6a7c629107618641b5825501d600ec0358d4f1e7a360e0ef8e769a9f0dac12a883b0c521d4c3a6864310ba)) (q (ReplayFast.packedGroup 6 0x10643aa83d106590b8e38390e4846f0dac0c7820704aa124424b849d05c608dc268838d1f5e16d415b8f8e8b6b01b41c68f81021e035c06281d10f0a1ebc3d492411f59134611b825500760dac0c7806d09a238a40718f6689a308dc103825500760dac08784d1093a063c02f82b71c6a038c4a482a91ef5134611b82e306d6063c103825509a2038c0768e2a89a312440c7810f01ae031426881d10f0a1ebc3d485b5248238ca3d6c0d7018a009c00b8c470a6916d60e887870f2600ec04c44d1893a00ec087805f1c563e5c4a482b11ee908de1718207093a125c12a836b0922035c062805f046e344429d81df01d600ec08786190c5616d42ba84d10f5239d415b8e528b6b03ac1c691ef0f5227ac84e423781d60b8c103849d092e095401d810f092201b42e2862b0b4616642d6823709a21ea41c6900689a303ac8f742378c5618640ef8255021e081c03682371c7a401c0d991570f5108de315861903be09540878207092201b402f8027002e11bc26d84d10f5a48bc2ba8e411c8a38dc28184350af21ea44e787b10f721ce441f876b106a226c2638239046e224c2da871111211eb60878e47203a34a495a87a889a3020c0448e4086cf0d9c09d42e3840e095401d836b031e13444f880eb05c61eb4902849b092e01b4802803b021e124406b80d30f0a1e1c3d78823229a1ea4443899b202e15cc23c847d09c6183c80a85b3098d1eb60758497093600ec02f8d111b061eb49028d150f5a017c6888491093600ec08787850f0e1ebc8a68887133611e427182b720963f24044938c8f5b03ac24e849b092e00ec087849100be426c7f0920504661e143c387ad0f5e138c44390ab08f202243b54d8380be344424d849d05620aa48274d1183be03ac08781d105e61e148c887af22ba221c240847d25910b8e24d849d1a220b8c1588e7285c7127424d806d05c60ac480c42e384a203ac01d849105c53446075849d093600ec087806d00be360c688901912923f826c1c0eb0936035c0698e3923961e143d787a9110e51747384d118e8a03ac248803b021e06cc90287850f0e1ebc8a68887027615cc1b3c55d0b610b8e90281b30106077c075803b021e017c3c287870f160b8c3d7914d0fa60bcc17f888d0272084c1b3924a9293020c4a449f18922125c24d849d0076043c036805f1a223e147df89f11c62020c07182b11ef225261198949239611e49ad49f193e20ac47bc49f180da3e1401d805f04661eb427182b71f763e4c044843526b607424a4c2330106038c8e587850f5e45749c6816108f602ec13f44d18936125c0c7849101ae034c0138023129217542ef840b0bc2189c0d484d11f5642647b590970af216dc91e49498b4618642488497093612740c7894913e2360c15b909a9b07124424d849d018a01b400b82b720323efc6c181ab036639cc99080ab055242ac16c8fe10112140c740902e9b07077c075803b1ced26be4d28481135d353e4908481125927c601d806d1f26413c8208feb01d648bca3c8fc892930eb40768619093a126c01d818f021e01b490287850f5e1ea44a490191f7e33b4856929b03be39dc3168755211606b41db8f729293063c15880ed007648143c2915d0f5e043c248806d13e21a544a449f18936125c8028fab1fae0bcc4f84949821e03b401d92050f0a1ebc3d487870f26457430c849b00da25249f9901703be39dc694862d035a390c3aa857b1eb52526076849b05e64a6c6a7894906ca221493c8f789a9f126c7d38fd513e3221c119848104fd252606a80d307f91fde2ad87028acb0e744aa441b88121894439881e86d7081c12a806b00d20dac69b810f0fee36c424984fd289636ac4a481ed0af227c46cc85650836353c034836b092209540358d37021e1fdc6d8820709fa124c6d5894903da15e44f88d991b061ec48a687931b26512c0368d7d00be374c9178d7104661dac21a8daf09c6340407480989ba701a40358d37021e01b46be80d3018a157409d81ab0b4608bc2098597070a36a41b48942883701a41b5849104aa01ac69b810f0fee36c410384fd092636ac4a481ed0af227c46cc8d830f6245346c9944b182a009c00b846f08e215742b6865d083635c4023813b0356168c8694d4f86d601a410387f71b62124c6f38daa93e301a40358d3700da35f417980f51bce1e7a4a4cd9306d601a410387f71b621264036806b1b6618bc29188e913e2374c4a4838507c2353a6e9c8e913e201a40358d3700da35f41b48d4e9b07364c1b58069040e1fdc6d8849904aa01ac69b810f00da35f494d87a91b6618bc29188e913e2353e77089f48acb011c1568d7084ef0104041810f03be34a407287950f221ecc3b6883d04ee057a1c6c0d7018a48aa1b5c2070922035c062849b093a0dac07180eb071a51d483b8e5f1f4213a431e8534871b0dac07580ed01c6081c24d84970922159481a90311c9e0e347c6456586d603ac0718207092e124406b80c51a9e14dc29d8d8309d215926c1c63d1c59353e2488207093651c41b580e31cb6259412a806b1e4a043c0758ed700da3fdc663803b01aa03141568fcf04661eb420d832d01520b8491b90d28f5b266c3d687dd8fba094a4b2c027002e13b4733436b84aa00ec9028207093a126c12a803b0922035c06287870f260daca3a90771b2618f429a84e90132) (q (ReplayFast.packedGroup 6 0x18546b44635840e09541b5823706ce0dc420c852313d910660c7806d00d2017c31a84191b0e1f7c6b344198c6a124434a8447031e1064020810f00da01a433f8d571b0a03946948503086a1eac3ca87910f661eec41187a92872131a33fc093092201a402f87df1ab635949c082f30a0610d446381ed0cfd231e02f87df0082024c041810f00d245ac2c283690f26363c6af80971ab20efca0247df8082020c08781df01ca23246944635831e043c24880d701a601b4034805f0c6a0e346838cf919f60224281843503be1f7c67f80f105e620542c285730af220fc68584c7118718ac2d9860e8fbf124434a84188c6b12440c7810f00da01a46ee8d871ace3424281843503be18d46d187df02c21ee441a848f0ce20adc6f147df80d215cc2bc8de12876259434a87ad8c5a230c3aa4635892225940ef80691bba140c044806d1b0e1a54087805f01e20bcc40a899b22d615cc2bc836506d237846df943b0c3251a410a81ad0eaa0edc6a9437191aa12441b38371046e0dac0c78255021e081c036806900be138c31a87df0f5a231c6c38d6703be06cc0728d7911931e543c987b30b0a058405f847904ed231e12a8041046e0dac0c780e9056e50fc0ef85230ae91eb611b836b040e01a43d647df80d2020c3d6cd0909320adc686463586ce138c2488371046e081c0348027002e18d40418d090932148c68688c70b46166423988c509021a9c464463586ce138c270849106e208dc1b5818f040e095409780d300d2008c31a8d671ab633e427e80f50f5a07b40f28d691a8e171c4ea81d903511eb6020806900da355c179805f0fbd18d61b384e309220dc411b836b031e0954087820701a601b4034805f0046077c26e8d0919f633fc27e80f30a460bcc40a899b0af2085468581ab280a16d62e381a889bb077c11b8255021e081c036806900be01040d980e51af215d43c985230b0a361c1798da286e3136c3d64367846e0dac12a82070b6a0d9c31a837128d910e62c785b086e3063c1b884dd021e18643158949085e012421c88d493931c1c682443983be01a426f8439016a14242ba8d0a887301b4034805f087235ec13b8cfe8873077c087806d00d203c42ba8cfb0872342a4a4c1df00da01a46c08d9d1b9a0bcc07885790a121e7a46ac0d7004e134a26ec10f092203140368069002e30346ab8d5b05e613742e2862b1ad207b428485790f3e4e0426f932289bb035c06284dc8cff35a431585c48c6b081c11b836706e216d41b5818f04aa043c036806900be18d433f8503086a23546c08d611b3a36e417981df01e2484246ac10f00da01a402f8049092a23546ab8d6b1abe4a6c3d8876b04660ac46aa48d5892a0124087806d00d2017c46a8d9b1af6369494d87b10ed608cc1588d6e91ab077c24a8049021e04bc24880d701a60314036806900be03c446a8d8b1afe1d1420082f5102a266c2b985790432084c6c48619036614d42d8860f19f613ac98a48d581e2077c087806900be0bcc8c1916b0eda0da41198dc3056235ca33fc49100da01a402f8d651b0a36846de81df01e20bcc200899b043218642e24635840e08dc1b383710b6a0dac0c78255021e01b4034805f0c6a35946c28dc91b42077c217804901e20bcc2c287bd1b1e36541df8e7f1aa118d61b5823704aa18d433f88c38ea21d34062801707a24faa33fc18f0cfd20560ef80f10f3d19fe3a984f5076e04bc0349405039e235231ac20706d608dc1b383710b6a063c12a8503021e01b4034946d0c5634146108c0d1822304c21cc1ed0af203c4179879e86e310e41b880890922035c06280691186137c60e84dd9a0a14ea21cc371010a0224041849101ae03140348c0719ee341c26e8e7d0a750dc60428083010e01a41b88cf7077233f21b8c0850112031403480170af64c8c26f8d5086cf08dc103806906e20d9c0418085139215ec6a984931a990d9e10382370c6a01a42da843905e60dac0c78d1f01e2077c6898255021e017c4cd85850cfe0dac0c782371a3e01a42da8207087203c40ef84fd0a460d9c10c467f80d2017c6e5842f00921dac1198d748b0b1ec44a4879c86e3081c11b863500d216d421c82f306d6063c68f80f103be0954087805f0b0a0dc4291821913360eb445f43718c6a0bcc0c78d1f01e2043c1b8929b06d20fb63db881507d90dc60348dcb009210bc689818f1a3e18d46df83ad03be043c034805f117e266c10c82130c3219fc1b88d971b1e1e722c2c069046e16d410384391a260dac0c78d1f07fe10041b384fd0a12307c6df8de106e218b4313875486cf01a411b85b5040e10e41b5818f1a3e100431a82f301e2077c12a805f06ce124c2918db90b0a08540d68d4d077e364411d87f185921fc49c9458583be043c034805f1336021c0428d91077e35321b3c18f1a3e100431a82f301e2344c3a281df021e1244034805f1b9636fc21780490b0a266c3ce8d8f1b2e19fc10a861906cd19fe03481ad27c9161603493e686cf043c3cf883d0ae61e9c1b3437180d2307c06b80d501a6142c2848de51bc24ca48ea86830cfe0dc430a85850e05266e3e887cd0f6620f44a4c47d02c116d611b836b040e16d415b8d128c6b01b40348d031b0116d603482b70b6a106624880d7018a14ec31a863b083116d661184951831134606a80c5075a0cb220cc0d5018a) (ReplayFast.packedGroup 6 0x361e13286609b0b09941764d83802a233a6c0c01512f106d610781b49aff1aac3484d79841e189499881b49aeb04740ac4d7383e208ba6b7c32705d9359660883691815357e89285629ab703bc91d4d5981ca495a6abc1e722b5355607892b29aa71c5c74e482f81de20ba6a8c0652705353e07793689a9b07b495c4d4985fe46da455c0ef1155235628e88d49077022c41d40998086026268bc49d1a2d07a60f493e89a8f142c9c44d4381d2025a69fc1f7271d17062a285c09a7b03a4936489f8a06227a44ac2fd1129224e03388929a7300e44474cfd8bb633f267ac5d719e91b0627d86c08af707f42bd4d3583fa16d211bc0fb046d34a60208d289a63179ca2d4d2f87aa4cda696c3e5222d348e10191d49a3f03f49914d198bb64dd268ac3a3260d2236031888c9a27038c43e4c5b8676316a688c3db278534360a4934a9a1733e468380ae9a131354269844125e5341e00e801f1a070b4c06e84d299ff19dc3b44cfd8346173a67dc1a30b9a1c041e44cf98192032c169803309a533de28c831101bd33d60d187ac98cf0d041c34c5b879e0f0a623c79b000200349b74c038dfe1a4a5fac0ed0ed12dae691873296cf1c041c54a0fa2a201ca4f8c33b079e0f124f5c42f0915279e28b87a08ed34aa43b449d58a32080c30949c184764f7a4d7c05702b1266e190827292cb1a6c5f949498e3a1c4c38c8c0291c31a743508bf491ab126c3f748c98d6e2db2463c3c905aa43aa421cb6b0d362d9a41dc06901ee436a0b1c7b502c51f7e11982ff04f91f5e07b92a28f5b152c2e647838caa00d2361c70f21861d62360c431098d1a561fe83cd079119fe12390f88c6b038c90045858096127c227457b8a2a171c309456d87b6504a26ec1ff07f90e36120829286d71b0406e86c284ab47140cd423785b2081e02a80aa83a319dc9fa401580d601a400a836b040e08dc0e88255031e34ba12ac49101ae031429d849b00d6063c77e41d1846e01ac00a836b040e0954248806d071a00ec24d849d03a217147888f491c360adc6948c671e3507462b6849101ae031429d80eb093a126c03580d701a601b402f84dd1e223d2427182b71e8a3c6c0448503086a0bcc0e88785104620f426381e30b66184c7a3456d892203ac24e849b007601ac06b80c500da009c00b853509ba3c447a484710cba15b223fc5e703b10e36034801500d608dc1b5946d1a7e350c15b86dd1a6908de00a836b040e0954248823708fe125c1c68d0500d61a5462d438d8c5618f4035838d0af607740f081e31dda0edc797457b80d63bfc0f481ef1dca0edc77b438d893a125c01d862b0c7a01ac248806d00be15ec77c8ef11e023bfc1c682b70a123834779808301c60bcc8b2457b893a125c315849100da01ac02f80eb0b0a346431a8f351e1a3cdc70a8509056e15ec78b8ee905e6074404291628c6b01ac036805f071a136c70f8e0f1c3a386415b8509011220ec708458581d600ec30c81b31ced11fe11b862b0c7a01ac0348015040e09542488c0b1a5e350423f8d050c6a161467a46358a1201ac03480c5002e0e34991857b1a72137c696842f1a7a04440d685b7098e210c0cc458580d601a400a82370c7a18ac6a0847f1a5e186412a8575808203942ba423780d6005403485851a7e0dac10384dd04aa350c248806b00d2168c2cc922f1a6208dc15b8d34846f01a4035806d1a6608cc02382f30cfe457411b86348cff01a4035806d1a6608cc02387d704a518d602f915d04fe19a424089af118a1d9c1d381331a9d16162488207002a1374035836b04aa01b401d849b093a3d24788818f1dfa03ac2d1922f0adb51e478344dd80d639ec24b849b1e6511ee2f18570886f1bcc377858e8833150c2b0440b8a7e163a1b8c7830eb10d9e3f0827c846f11ec13f401584aa0dac103849100d2009c00b818f046e0d9c34a83710832005404984370e96102c2b68e8308de51442f3940511c110de12a820706d6063c11b837106ce106400a84370126020c28e8491056e18d426e85848c6b009c00b84f308dd161612a820706d608dc1b383710832168c2cb867e886f1264036806900be50fc3ef8d8a802b081c12a836b046e0d9c1b88419093213f428e818f00da01a400a84371b0a33ec6c585230112161415b8d7a8b0b01a4036818f1aae077c087858502c21e7c3d982f513ce1f446bf8215035a0efc6a4458589222594034806d0d2a035c06985730af236243d68614802b0954103836b046e0d9c1b884190922063c087806900be18d42d185851aca50fc00a8089086a48bc15b84811aaa356c023823305e64a4a2c2c3670c6a0954103836b046e0dc420c85ad0b32186424c84fd021e231c23c85790aee232436e8255040e0dac11b836706e2106407981df093213f4087805f11aa02242c2899b22d620fc10c821506d2131c0d6840326c216ea46ac0691bbe3682464c20704aa043c1b5823706ce0dc420c84fd093218d42cc85ad0922168c46385770afa102c34a844705fe0bcc1038499141e1ccc44d88a510a620842018561120643944ae48c781e6077c30c805f118a273c0b087b322e21e7c3e882f304321eae3bd8738802b124427e810f01ae0354034805f1aca50fc0448435245e35540238233002a20d49c5848f238e35b233fc52306d6063c11b820700d2035c06989c10af2))))) (q (q (q (ReplayFast.packedGroup 6 0x17c454a85510e061c947338ab09a0735e421d84410982340c22e8f51154a38a65458ab314fa2a7429185ed1d7e38a2681c4d70bb6340c67d4d7995062a9471e8d79088217645458ab31c822ac46838a23026a29e41078e471e2229c49d78a949c832a2c7998a229c7b35e422084c115662a2c51181351c8135e66bc8e318bb633ec7a88d029af311046bc8a83154a0f4c38385e70eaa2a2c7188761156138c655987650c06130454e8e3d155d374e5ce8f07175135e62208aa515162a747468ab288832aa42208b4d88ca2a0a220c4410bae152c2b8812f19ea17347188fa5032a3a446028a610b4a374c6bc8d0716993a467188fa515621694301859514fa0dac5578a950d6e3a427d2c5a917d938c65528ab30e1e169c53e8597101a17c454a444188822aa471884651f1b10ec26b4f078bda38e2718ca9d15622acc30185a50b2a0dac5578a7d1c622a52776c86110d111062208aa89c571a845b444419c563bb426a84d701b600c4220844308760f34332865f04a21a643538fa70bca06a4875832f233e30068d387350e223002776c5e308ca0f347768571025e3e9476ac5e308ca15c401386ff0ca2110c7c584d9023a036c2878ed503513bb623283cd004e0244260853f0df21bf4380854d0cca197c26c90eb0d32037406d850f0a2e065485e8de11f1a0f0c85c83e104821a5c39c889b1dda219c2df4e2b9c56135426b80dd01b600cc0188441088610ec1698fa70ea617947834fa58cca3e9432f4e2b8bc6119471584d90882110c7d3c5710cca197c0978fa584a21a647cbcee906a938ae23285e30a1e13dc26480cb004e1c240488f970ae204bc0288e2b27d602ac0a181bf272a00d27cbc4650bc6143c27b802701221bf4332805304b642e2787c33108ca4bfc32f82510d323c3a76bc5ed1dad3e4e1f2919c977317dc2f68bb89f1f19fc1e14f8d8bc6029423384f69dab178c0488ed5006a10ec27b81bf0ae13e2e1e483c5061e0b4a707c20f1c1d3e0e2fb8bb69f0346a439b4f7b8ca2096c3304e2b8dee1c3497f873704a238aa7bcc0f128ad3dde10793ca9eeb44dc0ca92f89ee71c141a087270e0537866f082d28ef71dec39a4f71a1e6469a7b7c3e528593d1618c8f449edb179c89c427780ca09da6f0c6511bc13a362608e8c9ed70cc444891309e6f0a3c79b4e41953a39045524f698dde1bc43464f0783523c1c1e34f67a75a15a27afc72707360e1a7aec4810e6e228443886788e3f0cc438f87769eb7199c330846925e1387e107840890b321cc43188590e3215042f88e1e9ea30f4c2ec84cb034633ec2e686fd0e0243ac1e28665061e138c16981d51ea200949e84f598dfe43aa7aac72b0715398e2a08e6322153cc6326872b1e613c1678290ba9ea3027c11081d49e9319fc7a3c39718cd3d1610284089e830e7c3a34d0b86620d3a67dc5db07a633ea684c44127c1341e1e68de69a07340c6838d0b0cfe024468483d30346075406e80db099e43742e681d72206092c37c8177030a088c1c583fc9e7b145c06f4f3b879a0d041f983c49e6f1cac6334f35825e399a681c02f0062340a799c1351ccd3cc614786929ccf1b8c7334e4787ca391a77cc1350dc63be2791c6f70cbd3c7e16387d705d93c662ac81a70b993c5e09a8567a24a159a788c5f1223d39ae7358af09e1f467c8d348b9a3d622e2786c26505c93c1e0d492629e0b0cc48cf4f01888204ac86e84d89df7143c29d4ddd87ae377277cce2b0e6d3bde0a180349de3067c0eb4eed97ba39dc5ec4eeb95de2bc473b8aec9dd344cc39c4ee589b2143c27b4edd8282487276cc0db07f914f630f853d0e653b5e2f88bb09dab178c23392ea9d9f1c3c9674ecd87ae379a765c5230c493b1e00a898e9d8b00544c64959802a2562761c3e526e1262600a89889d8315c409781b49d7f219c97a4e318d6e38c2759c0a907be3a4c39c481ba62e206a758c33106a53abe22e8d308a5f14bc06f4e9987be02a46c24027804e3a62755c70526c93aa62a980349d4b46fc39b4ea38e360f943ad4ea18436037a74ec28f0d213a6606b84d89d2f110c26c4e938bce226c451885310e64b9a748c4810be242a2746c70f25a638a2744c69b1b3b38e46ce88b29d031a6c9eb4e7f88ba362a73ec6a10e6539ee22e93bc9cef1adc34d90c69ceb0e24739c1f91ce3048c0d44e6b87ca2ada734c80d1585399e39b8d5f91361ffc4298d5e9cc74eac2b14e53888e1992728d109225d393e083853a9c97467c39c4e479002442a722c6a30c9a38d2721c6ad1b1539069778e288c071a8c3014e3f8e8a35726c2c3251b0938c62fb8e309c7b17b471491a51c731c5c35b87589c6f0fec1c44e358e461a32719c6b7169138c624090a89c5f1adc5d44e2ba902226a714c5430b71385609a8e149c3f15842bf84930c3938762aa87029c37150c96691090ac1386641084029c2338445f64e15841e442c9a384089c2317b45ed4e0f881246b439a4dcd8a8237326e4c5411b91383689f856886530ca41764de78e0a4cd26f0c2430cc9377e42c88a3234d377619282ec9ba7148c5b94dcd826a37226e5c6a70cc1372638991409b87117c27b4dbda7b644ba6d2ce9321753686234826f0cc9367644e91a69b371adc9bf4d9788d213da6cac6710d85364e13286649b230e641c24d8f802a245a6c5c2650ccd) (ReplayFast.packedGroup 6 0x215432f8447083138ce1e4932b07892c86590871b1a5a38cc3ac4b219c722c827a4c6ad279d3bae0c791cc9ba70d042ad43479fba0d1c6e94ebf81a603541fe8ebe9db71ab401342458bce0f4c6f0845d08d24e941224e8f860a0f0a745c51509a538c60d185db1c62173a6e9d31f260617421a3c55b1bc20d1c1a493cc9b2f1ca43494d1985121a4a681c39d227533d61218fac96230e6497e4adf8e561a4a567c715227e1062456d0f30e6d182e00e803308dd156e7ee90eb0cc1009e0138a828993150c9d1444584d6199a20bc6510c9e3f5a1fbc45707ed09161e98fdd0cbe198422b82451fad104622b866487ef1a9ca058cf50cc1009e1e9855b1fba009c22e8fa6804f391c2ad90fd0bce009c76d83d3274a0fdc68c85510c12182c2f485d10a7613345868ebf07ea105c06f81d509c62ac40118025115a3b1a1fbc5e71c8e4e942ad8f3b1db6027c1e9877f08221a643538adf07ee111c22b8ebf082e074c0978ab1169a3a2c39943f78bce4e943bf841121fa0f4c7ee8665159e43ac15882ad0e023f241fb822308450fde1fa83f701be13242224adf95be2ac2208c3d31fba3b6c32f866108ae43ac75f8fc9082210547a84adf8d321a9c56f4b0d8bce02946cb455b8bce391c013808d0346067c3bf8b110ab6198432f845708ba096c86e8fd709b201ac062853b09e60eb47a4477f8bce007c05284691dc9156e34c81a31c8e009c04f8b110efe156c22386a71a062ac456f8b4d0e66226c429841915392b7e5a68733113243045cf8dd31565156e0d1808d0bce199435782b1055a096c56784231fae06f456f855a8eff009c5888699011a391c76d809f07c20efc1de8411082a3a3c22384570cba1a9c7ff82751dd60fcc1f081a31fd62ac45a687331132201c3bf8fe90a862c327ffc24f057a01a47eb4feb97562d3439988992182068c5cf8dd317591dfe3bf87389fd30cc438a836c9d1f391c1fa802716221a640ce81a3011a179c33282510d5e1a9c12d8acf1fae154c747844509be179c1e98edb1c8e105c0ec812f07c23bac7cb8ab09d1f179c7b684ef0992037a588c19f033a068c04686510c9e43747478fd6961b2c3473b8b109fbb1bfc3288f8a9d7f0f4c1e283c700420d1c75f4fbf825e081423f4f5180d201b41624f49811a06fc0de819300d233d2013c3d3004e068c04f8f511e22179c30a8f491f7d3c460668f109f7f144426584ee9ea33d4467e4fa58a2a1852013c09f004e3d2622e85b0804302340108fda9def3f241e14ebf9fd23f5a723c7651db538f6046802b1f1533d612d8fd695bf041c7b64acf818a2b7a2adccf51ffe13da013cedb013e2b3c3b28ebf0bce3b942ad8e7b04463d243978e3d1c8e01a4035802709de0eb41e98193096e06fc32f86ff1f153afe3278fa69c7b179c772855b011602947238fd699eb179c1e984f509de06f429d80dd22052d3638787150e222c8a56fc0d7004e14ec2774ad78ca2096c332455b87a61bf4380855b0cca067c8754acf8b62027e5a6809e85a33b6c5414227a36a17ac75f409f85a217941e9809f0a964ea467a81a30ae217a42e88f110286054c0aa85150c2a16542c48e4715063e2c2668fc9127222b449b409f844e027c54145498a922b7c2f58ad68a9317c42f68ace813f179476d8e3d1f4a43dc27a8153013e169429d874101ae3efc32f4227950617947ee85490ae2164c76d8765044e3bdc32f92ff05a205543538fea844f222c11384f509ee3b947ffc4c90a753bde2f285490ae2054c7df80211ded3fae15682b108460f847754ef78bca15242b88153028619443278ef721ba034c747c6131d1d3fa606a82d29fbb3f745414fe18d422b0a7eecedb0eca17941e9814b044615c423f81d30dfa4bfc32f82b31e924d3415881929e930e647a44fdb878a0f1c0478fc89faf0f4c7e48035033e3e2a7eac0cb0c1d3f261a3834900693f16046808b03ad3efe2f2864f1dee022c7724fbb829615c2772cee509e93ec628784d89f5b0c141694fa78d5e197a168cab305a2152c2f281a30ba233d428a8fad0ae20f4c9d48f110c2a1624723812f0b2a2ac47c5832f1f4d22b67c586ff099a197c01a869901aa469c881889907c222b27d6c4651f5710ec2694fa78e1e466a723c707068e194438142d195662d34168444180c645e2168caa505a22ac454e85e50e0e0f4c3aa8fa502a6243c2f688e91dee4c92168caa5088217941e987070e621d543b28e471506179416884f49e1f17c4a14945e93b71cac147864d0d4e1a3a168c0a50116276c1688ef71e1e2c3a723c5e507a617b43878737113622643ff886721821d741f08e470b7606541e287010dfe3e9a723c53f0dd6391a7acd4210eb53d1e1f98f469def179437e86510c9e3bdc2b84de18cbe3d6433342d18116179479d8865037e37842b882d121713e962b8874126593d2679d886507e606f46f08305084511061e98091088214542bd86131e230364101910288830d2c2204edb8e0e433271ec5e507a61c1c2328e3d0eaa1d0432f4ed5825e466a748c5f10d853a3623093bc9c8f449c2b84e3d8dfa3b52714c4b70a7535e60ca85be9a070fcc432872d1e91242e35493c688832aa45418d031af210ec383844101221304270845d09b611a45528a8b156638a478c81591216288c53e8035026a148c1a386511db6)) (q (ReplayFast.packedGroup 6 0x22dc429886710e644bc264861f025e04d40ca820511e6268c0c983d90bce3baa933c70d0eba1d641b4867712aa1cac5044ec993da16947418a1706b23b5406b80d30c2a273c4db854111960ffc38686f900d2017c01180170b62489c25992830eba1d64693926710ed349e181861d0c3e140407981e1018220f43e98785042606ac09a81591a4e47e476452839162499e429912f026a4bdc479522780d2499c45888b710a621cc2b092270c39499e386806d00d61d743ac83e10d6a1a446c8872e9d070d6447487610e7e16bc4fa86ef1d064f6284dc49721353a0e37b8e830bb2197c4ce49f593da27d42f885ed137916961ac89ed002a263447485a524c725ec2f8898e931b00542d3898c9dab285c2f889ce8d93250c2f8895686b31b241ac87250b263b121acc72d0d92498c00a870d0b2624f4198926725063b541ac52838d9200542c98976a4db17b44be5267802a164c4bb801508ca2612931c5931b1d1b2639286c91bc9498609a85689bcb167476246c98d9216746c746c98e5a00543648d6d8b3a24f2364c7290d9200542ce89868d930cc4364859d1b011b264f6872901ae0354364870d0e6e2264860889b0ffe00542b983ff018a01ac0348351026a16744c788cf0a761adc73b8e39044607bc2f98de51ada442292fc5e91dc1495e3958393281d493e036924b9fe649062bc8ff8a47f01b403586ff0dee0e2a91ec3f31b2148ee6be86771b5948de2eb8754a45f4e6c399508b8c9a01b4845522b883e1992913c4470a3a12fa126c311049a4fea3f3c2330fce1f7a6c2c3d71b0935560208d54905f13f4417504f8152413a7eec6ab1fb920ee101883a8133039c04c503f8bb640fa908c3cf1f8145ae031916aa40f0784957520180c6523a8cac677232a07428fec1df221147e6250803f00e547be3f2878b240a001413f51eb905e126c87088870022000c9b751d3810a514a8e6c3db2671471632f8f7b279946fe02c846ea36f041c8cb432986164dea04ec09d065146c6045809109e946b604680910ba146ae2c690a8a34b059c1c551a38df21bec096402187a6023404780cd019e4984010513f9f9200d409e819f0aaa44fa8cfc0f7015d45e632784590cbd45c633386610c9e11ba8b1c18f031a0b0a8adc7bd0f0d1a2e345870284570f6411592aca1e73f248794fc58bca052c7e250f38bca42e487980349773194412e86608343068409e81d6976b2ee45da8bd0a2af183428d5141806a067c7ed513f82d204b25e2c3412131154e3968552929325245e2513b8a3a42ca89cc6130b1d44ce22c854d0ae138763948e1ca263023404783c8a24f1d340ec4fb981223ee2892c5110c29447e37c8692a07f068481f51198aa24f4a88ad2270b9d350e0228d429f830cec1ae4fb9887600d26f2cf4b0c363c0a6b6c7b321c21f446f28fc11f7220bc6b64de58c36084c0758de4a213043c0b0480190020d3a303c0c70c0d3e967d285d0a2071c6c98250ff8af2514a87ec33927a5410626684ee9b47368c82084972089412e2ed85590342412c87cce8b0ba1412e2ed904b0b9a134c0d090dca1e7050c1e990eb833e04b40be81d2a1b71cac2c68702a18b0c1c34750c3807601ca85ec38b215b049c38150ab893212946d650a98e5a3872850c33d067e00d22c6c3432141161e2c685870e0542861a28034a08f144429a4f1d9e3a15e48234dd38e1e374a1b8c70f06e142760329206a06f3fe46d990371e4e22147cf4bb58be22ed24fac9f513c217ac4e850998e5a44ea84bc0a92765424e98785b0988f019c623480b901622ca848c11f02421c0a845c6a30e461a4a750c2211d4142160ea818703ad413e2f384f4a097176c2e5503f8ab217325e2c711178940f61ef80a904ca0baa817c3f524bd40b606480c707f940ae12882bca0530a1c1c550238ec608ac1e983f32689406618483fca0073fa41ad4e3d87ca100a67ec71920061d62298c3f907f614c2303c0cb0c2d14c61e98e3d004e068c7c590ff004a037c265860719f914ae298852b01bd40561f28eeca0231ca438187838ca61e0a68cc6551a31402e2fb8f74a00b11542b85003a34616027ffc5431eeb226c44c886721823dd42dd4ecfa33a3b3c4594feba77e22627f4c25904ce00d27eec72b051e194c3494fd7862e0c4c3484d038e5a340a7d3d1b10a4d3e3e41187908fe30bc43f84f6b8e2a3daa723c5451c8e16ea7a8c3e11dd93c461a08f8f18cd3bb638c85450bee4db43ae447f814a11fa76dc3491f15242e1d7890a804f009c5544ebf9a5a44346854e479dda1602297c5150c1d14a6294852e85a30b4488c4e318bd6187a40dc5411035378606586149ba7431439b4b218e264b521fbc51509a9027e1348662804f027c013833b21ea0fda2a9c5530e052a9626084ee87ef027c7238a82813f027c88a8a6685a321a442a8418813f0d2c013809f0ec20b421a3c5f11c71091602a81d6813f009c04f83d31db60fdc2ed81a31c6217a478888e9048a2a9471987010ba202441a34aa583460f4c6e9455b87661d1a20bc2970d250fde76d8aa5004e105c54180270e4619342f3877f1cf6197c9d283f6882f105c541809f0efe156c0ca8a8b15662a742f684c9234a2c822adc3d31bc2091422b8ebe882f2a0c1e983410ab606543bf8e3d013e2a2c5598a9d0bda13244748869082e) (q (ReplayFast.packedGroup 6 0x1b4035806900be285c76a88cb126e3b1438c85a7136e0ddc42f83ad03be25c410886750aca0d941f28ebf28460ff4a1582f32112120c6e0467592e201b403486751b123a9c1b2803b00e604cc9cc485f8a821c64036806b00d2160467e8d411e263cfc42f850b0cee03ac42992ab21dd0dde6b48e951f0e3ed477f803b02660dda3b8c0d701a618544f6806b00d2064c10284851daa24dc397875d931a26da397ca170e32232c036806b00be150430f887710f221d44298861218243bc89785810afe4674024875d0a8e0f844b88377070a19d2242c9ed202e23a21bbc5770e3217c430f887710ea214c860823f21de4674217877125350d664798ff882333794397903711d227b43868a17023244dc4db85410afe218c43088b710f24a4c3ac41198e5e40dc4748ec50b4e379481b88e90e5e0d644e580d70ae6034c30a81190cea1cac504848506ca01b40358f13142e24dc46589ed00d226dc1bb83e107ce0fa41c2818f03163e1c7538211026645aa1bbd341267a4004102812f06ee064a33aca1701aa034c036895507fa500208cc0d71bca15cc0698615206e23a43978a1706b2272c49b88cb13da1c3406a806b00d244dc4db811912aa0ff41f294231d7e3704797934128560bcc241c4fd115104662a088cb0e1a017c1b2872b1412120c33b86750eb233f445888b710a62244439912f02320ccc30f8137276d44de397903711d226326f2c72f206e23a46f250378e5e27b481b8de50e4a405a6f2cde5139d40de81b872f13da15cc76a503793da15cc80bc0151eeb16bc93149cb93da25c447487251ee91cbe1ac89cb0e5e27b48b08f7592c217c44b949cb93961cbc4f6801513ea44dc2ce926c939727b400a872f0bd21be44e5820f202e35b42ce8f74a02f27b439785f11396083c47a86f90bd24bda7bad2f7119d35b697b88da93971c344f68737114a208420488a310e6251636e86248e5f0d6406b80d3139615cc397861512da0d943868737114a2084036806b00d225142028403040a0c6481b8377200237044428f2e928b01b403583e1117f0e741c2472f81ae272c2b980d30c2a27b43868737114621cc45f9121002a1bec37c872f127a255c46685a7128215041e992f71eea2512397c8bf0e5e27b43868737114621cc4e588992182226c429801500d234b44c785a7137243bc30e84470a3a1aac25f4623914a208445188730422188c07a84088a8f043c2a385808e5f1cc44e585730e5d25a6357894c92bb0c6415e48bf939627b41ac870d12b222fc2d3895c917f256439b88a310e6226c429806921de1874223851d097e1abc4b44777917e2264882889b10a601b4034805f0b4e2574897854121de04cc2c0857f085e0da43bb8d8893970d644e590171ada45862ce89589adb272c1ac90170e1a1cdc44c90c1002a35b469691378b3a263a80bc70d0e6e22648608961128634b44e849cb8e5a272a763c96107ca250a741c3d307891326285823323290d668b0835923263a0c4f684c90e1a3b1c91391370e6e226c42983ad01ae034c30a806d00d63c9c7fc8369227a405a89bc957128244dc4a14ec7a4ce169c06b80d30c2a27b4398870d00da01ac0348ec7002a1cdc1b8913d12fa226c44c88a306060f842a28b2110ce44144398de9257e42d42c0857f0c3a1cbc49e866906d222ac6c45161a2c24a5c2d38ec6a52f464c26489ed0e1a1cdc1b888a310e64a4e367861ca2c3035c1ac80d30c2a464c74189ed09924a4c913873100da1cbc8b08d8106e21ad434886a513594586398872f00da44dc00a837112f61ad434886a5138944de398872f0cd20ffc38687370a82226c44c88a310a64304882887310b244bc877913728be15fc30e861f026a10bc0f0850b22c14a4e94989b8a2c303cc109916109114a4e37c92f71e6623d280bd01713a137a6036806b1b21375e0348dd70cee37a2941c1352215046608c810f0ac5499e00a85a712f5464e4f68359002a498c8c989f50bd23a0c264870d0df24bdc46d92270d920cc4807919aa44f01b4035923ca32713244f690bf1136214c1ac801524c617c44fa85e91d061be497b88f5244e44bc8c95227826a464e2d389b8a03b169c80bc06b00d226e4897812f026a064c11188f4a01f04d42d389a4a00f15042bf477791362264451885310e643bc30f803f01d601cc3c28767066e19243bb4f4d8d5e249a741c4c913da0d6449080d701a6185449c85f11d0601b4807806b1e7e44f483683690732244a741c9ed06b2248449c85f101ae034c30a84c90e6201b403580691d0636247898f4d203a1b0c285806d00d63c4c0348d891242363c92784b709660e6480b90070e5e03bc33492aa9e9b24842bb87310d32127448b8921127217c42d3922712393a0e386806d1b2a24b4395891313be15dc74186990d223b2635a83709d0701ac7a686ab1b1d365633b8d9493bf44f41b48feb217d23ce03583691e4d13261ac89ed099224dc49088e90be224e23aec06b00d204bc09a8193044623ca2dcc0eb0426464c03945a5a3f23622264c3590b4a3a0c4e789b70a8227b446583ff0e1a035c069806d00d2017c01180170c2a285c76a8ec913be16c42489227096e12cc941875d0eb20c0c693887710f2214c4338861225e13242dc85810afe04dc0f2850324ce362480b80ef22894a0e03580691162) (ReplayFast.packedGroup 6 0x33c061832ca46f2804047808d0d32243c6c386ff21cd489e37f8662a43312d433350499fda19c48244c038df6300a905c1af042947e61eb92d8878f023c04683d1078d479631590cea377023c04683cf263146ce449920b03d1107e2f18465083e4bfa7edc14b26853bde1e88fdb059e3bda7edc035034e3f6a19ac65104ba4bfa098c33502620d428d5c7070de21bbc38286b305421a5a8d4cc2322e633b28cfc2d90ef1465624d8c84a3271c1c382828f0d65462e34b86b2957b148c55e51738936337a572c69b15c945862e390d4a2ab03bc0768cb68d1f47fc3475149846608f41a7428184660a028a2c7152316342a69dc4df01fa34ea89bc30105e632f2895c23321130bcc13f504798460ac460a5037a41e01da817c4e308e9407627492c0a02f1c1c382870b15d204d452c500f83d64422800c0ef23f139c67388e329f6b1c1c382870917493e5638387090d362e827c3c74f0de603448d6860e9e533fec794836920b13dd61d792d89e9f1c241ef928a9e8f1aac1614f4181da472a79fd1ab00690ca628c83289e5f1c9c7a04f1380fe0b0277fc33306a1085e30d82169de7018407682f101811fd620082f50fe93b76019802b004a00741e98ef69dab1e248e54ed18a960d040d38edc9d931c2491b4ec78bda517a75fc5d50bc206a2745c04d233d362628c91e49adb3a2c6b68d889d4f17942b84393872649ca74ac08f062246da745c1b31b11379682986711fdd377e17f82829baf19c417f91ba99ff142c67f4dcb81c601ca6e0c1e101e61e926cad41f2795362671681ad1c4535b60d88f4e8ff31f4c3fc4d69822e05826a3c1df0b7135062d981a89a77143c29b4d3385ea4552693c6710ed133f621a850309112fd606380db0a6d283e09381749413143c7d549f580b600d422c893893c31ef43e749df83be46cc0af49cb810e0bc43f949bd835e010c04b49b99fe60da4829498da2fa0b6412749738c9a1a8c3304971a59612244b5c00d12c3004c8bd495d8c9a372a2f9c6bd0be61d624acc3cd0b9a174428a843b205e3f6a49dc15106c524e602d827287530ea413488f506b61d3493a866091eb1bfc330435da14200d409f835c91e717a42e548e98a82377c2b144438dfa17342e884431d1522064408678916b21c445a48c587aa2312465c90b075e1ab485390b7057d0e461c8912a918b0e4493948bd80b63ee245dc4df264d21d6a31912290c719dc337906e90bf0bcc5fa4837859a009a0e5c1f1011a041c8b941c9839607223d6c06122891dde01d8111035a03ac0cc915b00e51dc60818069040648623aec08f061a037a397c503086a121a364c11103ba066233ac1231a69188e0f692468b4b12e4081862b208d15967ca8f910af23bca241c5d70f590dde429883686b303b4039423fa35242fa02fc23f13da035c069861506ee120c49c90bf113243048ce85f106e20c0c6c788bb114621cc882889b10a61c4c036806900be169c48e8541225e43bc7c0861d0b0215fc2a381df01e613f48c1916b2322277c2d2423f89060ddc06b80d30c2a04644f6823f06b215940c5818f073a1b2431189568acb27b41ce80150d92255c49e894f06e21ad42b246239d920054036806b00d217c41b886231e263e1c6c485f51d4d188e03586771bae3ed479f8ed10beb03ac446803b141d0d6608c8377090608fc4f690bf1132430400a80d701a618541ac85f1233a3e4c1b886b50e260eb44ac877712d615960368d7e86b304641bb8483047e00544c7818b0b4e063c4dc89ed217e226c429912f026a23d409b90ef0a82226488280150e2650744fa89e10afe3e04590842f245a1efc414844e847f27b485f88992182226c429801501ae034c30a823f0aca0d642fa4565847e27b485f889b10a6005406b80d30c2a15942fad01d131d159685f889921820054036806b0be246741b8906d1ff20f8435a8d95070a253c6bf893c847f27b485f88990e26035c069861500da01ac02f85650bea1b2445e895712760dc489e8f2720da3fe431183030a160fa42bb8d95047e45222fac9ed217e2264860889b0ffe1c4c036806b00d20cc41ac89731a16466c128812f032608144ae8ea486b301b42f8835923391596036806b2849121612886990585120e1bb81191242120c097848513a201b4891889b0ffe3d1c93e448382320ddc4908483090b27444b09123114a208400a897b118a27b406b80d30c2a01b4035806900be169c4d28f331cce04cc09b84850aca17d42f98675080a374c201821105ee1e7c8c19181232201cc6998d471a7519d6036806b07c250547634565a2462264860806d00d634b489e894307c20e3c3808d6c890b27444f69123114621cc4fa929306e1120e1bb8921002a25ec46289d113da035c069861500d2017c011801707fe12142d38483134a26f48918371227a226c451885310e610642238d26890b00544bd89d101ae034c30a89f509071c3c2d389a5090a120c29f86fd0e6e226c429932f1389121638786990e66226c42984830a7e158c80788db0bb6088c1ec941a8907399c8078d6c86ef0ddc24289ce86ef035c0698615023227b4036806b06ee062c24188e9126e1594a1289548acb062c097875d142e1cbc99e885f06d2493a241c9ed202e3b521bbc0d701a618544f68771002a0ddc7ba88e886ef00540c780d501a6)))) (q (q (ReplayFast.packedGroup 6 0x4d2e031806526b237b29a3c2fb1bed4cb60f580630c6e1e14004883d05fe0bd49e78df4a64f19a44418e00a5eb00f496ac2951be549e628083032305465e1859196a4031fa48ae88350f0a12240038076939710044e551d3a402121a8bfd14b1381225e42785268c6f03bc079932683e738049c68df5112e37b40ff8dfd05fe18dc70281f31be203cc8bf8cf3093613f43b486771c16036c06c91c6a2ff225c9a34e298926496244bc6371c0a13f49c68df503b6225c6f880f31c5215e4703820303fa37f46f7935d05fe0da4042916a9c5318dc70288971be203cc27e8e291bfa07ec6f791d3271a37d41798df90c6e381444b8df109fa03cc8f5917e9c5318dc70288971be213f407991eb19e64e346fa82ff050a19c49a548978c6e381427e938d1bea06340f881f703ea33cc6f78e071bfa03bc2bc88968c6f38a46fc863722ff4cb46794e29a71a18dc6798e2925ea0c640c882be9c5318dc6ebd2d519e518de7008dd71bfa07ec6f7808503ea37c407582031c0e07fc6f6935d0c6e38249c68df503b614242bc87a9213a43846fc878b23964f426ebc6371c124e246eb8ded03e637c407586371c12076c06d80c7080245fc10c86191c5145fe6eb8ded03e637c407581f91bde02141008e07271a37d417f806503b61f349ef883c9baf4e346fa836905fe18dc704917f277e37c40758e7924f2375a9e8c2ad1be545fe3db914b271a37d41b486371c12076ca3387df01da375e6f982ad1bf118de9c68df527a218dc0758df103e637b40fb8e0703ea37f470083690ce212742bc8dd7002645fa31bd3d1271a37d40ed8e010ce212744b882ff1bfa18dc8a891cea7a302d49e88e0727bf142470053d1a71a37d40ed8201040637b4a338dfca71b4e349e753c381e203b4993d3271be14e366fd82a319e64f7c3c687fb27c237f49c68ded03e648a46f8538d9bf60a8c9f093d11c0e4e343d793c31be207c49ae87a91c014f869c687af1c0218de0ed81ff03f6080c6f6935d0c6e381a9c6c785271a4f7e9ef8e0905420a6c6fc8f411be54f7e9e780ed239e127470053bf83e607c49df8deca7a3080c0fb93d0a7b70a946fa53d38af212328f0c4b723c14e369c68cf2a7a34f0c6f853cfa74637e29e5d2e71c114f0e9d193bca77f457c6f753bd9bf24ede6798dfd08020bd407592ef1daa37ca9d6d1cb1be54e8e14e8dfaa73b45ec695c83d000a34aa9bac0ef0f594dbe17e8e0b05e237e49b79374871b127405f80b305de01b491b8435273a19a485b8293071a37dc0178df305e200f46fc80730f0a20ac2438573274237b42bc937524b6381a9d0c1ff02e94e760598781007a4dca9cdc15f03be063c6f8539589f610c42615393854237e29c7c29f0dae37e29c6c2a31bf54e266fc901f856e37ea2c2c4310b090a160f5806306d2407c8c1918d0fc6003c142501f8012002c80f538385de0c1c1848df51bfa08ec1b49381850a1ed49f1537f9bda0dfc6fe536f8d0a382406580c70192030c9bf8cf302064dbc70286df1bf14dfe11a8e010d0a3824070803d093a51dc03953778c320862856c37f02ea0494856514fa29e01ca9bac1091c0a4dd470081051be2040467981df010e01840848e0501c2126c8f585792522381c3c29191107a4d9417e8dfd24a2382a9bac4fd1c01103e2078d22a66b15cc2bc9334a64b07b40f18ded1be205ec99e8cf2a1530c4c612802f02524c9438190a90e520a4a992c02f06261a249928292a6e737ec14b8df2a6e34bd46f94833906220cc870914b02c2003c13f536f80d2040406f536d893618ac702536983c20bd441e5365810e0bec8c14283a29e0a0a9b0c2f305f237e48b78df6a6b7144c3158614a6ab479c9aa43799bf60de46f6535986fe37d29abc49926974b54704534782fe37b29a2c4890ce2382299ed32b1bf203d401e80730f0a20ac9758e0b0a32145c7038e030e5e15e499cc17d1bd94cde07f936b19e64cac01e932ea66b05d46f647718a121dc47035331801e09f2997c0ef00e54cb615a8dfaa657126c993c18d19e54c961ba8dfaa30b021c8c253239bee4c7e1df8deea633076c0f181df1c0e37b4288862b0b16185298bc28322da45740008d2aa5f34c1497c5307832237ea982c0f50602126c67f4a099bfe136c50447718a0613f47018e0501221dc2981c4db1bfd4be667992f5855e37ea979d1cf19e508a69288dfd03ce07ac6f78ded0cea08a42bd52f1a5b237b2977c2971bf54bae6fc92eb0da63822975c2f701ea126c67f8df525cf0a946fd52d9830237ea96ac2bb1bf54af633b842f0a16123a341c68325793a1e6b68e86a5a70e3416352c98b1a4c2a95fc42f269d4ae66788cdf0cee328295ac0e327414ace0288158a05f01543838709205d49ee02c8158a05f10ec81747c183ca43843e087d302c249ec0cc4d4984663522957d2af0cde19c467052af994619b464c52a98f3e4804952c011090d065e08b87910f76065a951c49b0926373a94cc01d006611ca949c3d325254a5e14782c4a5274e74013528b84d225726cac5e308ca46c2696cd951a5949f6048808b09e5445606880cd0122023488a52758116023c3a682eaa4e70f34898526d8df61bfc34652678d3212743f752638e9a44c28acc50322b1493e9d2845d2361491e1a09130a1cf023c046834121cd3cc634c8f30819f) (q (ReplayFast.packedGroup 6 0xa8c700810d25b237b431187b9106a1db46fa81ed0af202dc14e87711bf2121c9e1800d23190a8e3b68df525b237b40f68e010af202dc1b293a31bf237ec9e182a3052e1dc46798df3007a01cc3c793710f5a20d4334946a8ee30a941518e09093a33ca3b6c7711be21ef46fc8e010eda382c33b92d91bda02dc6fd881101d6230a408c1ed0af2066a3b8c76d1c161ef46fc8e0125b237b40868771061237f41b491dd1022188a3b8ce010eda382c33b92d91bda07b42bc81271bde02dc01187710c6e38140e58e031066224a3b6c7bd1bf24b646f681ed1c0215e405b810d06161db43cf868b824e37bc018868a91870ad467948958cee066a3ded3c30ee34b646f681ed1c0215e40938def016e00c40cd86771c160934345c0891c06145c0d384d8849b4b646f680b703da38042bc823b821a1e7a0cdd2cb12d6123a093ce0125b237b403180b7010a07940938df521fe37e46a693c30cd2066c70385790a121e9441a868a8337230c6fe802921fe37e444a802303e64f0c8d180df0476382c0938df525b206547008ded0062006c0cd84fd0ee24dac6798df1110a0d948f18d2a833700a487f8df9112a008c0f993c32346037c96c8ded03ca02140ca8063016e0434018801b0f3a1ef47e4819b025a16cc12648c3a1fe37e40938df525b237b41b488c2a1ff08ec70581271bea4b646f681e5010a380405b810d004600a40f9830b0eda468c06f81091c0a13f46fd90ff22d6381c1b28369081e37f28d1c23b1c164b646f681e5010a380403180b709f2145c28c85130f4a380c7038e05106a475a6a6c23b1c164b646f681e5010a380403180b71bf24f0c8d187a5106a353428b85190a26380c7038e0523af10d42bc8689090d35360f9823b1c1637e444a8029004635328d1cdf9112a08ec7058023005207cc27c8d4da7e2037a695cfc90d29231e9288e06918722549e181271bea4f4470092d91bda008c01481f309f213f406f8e0502064dac6798e791be122569e1823b1c16049c6fa92d91bda079470080b7021a00c406e8317062237f46fb8369268a4f440cd85030b661364701423b824e37d496c8ded03ca380405b86770a16231c11d8df9278635341b493bf1bf908ee46380dd1c02049c6fa867725b237b40f2810d03e60c141848df71bfa08ec9c1836926b215cc44a8d4d1c0e1f8431b87bd1c0a230c0cd48c79c02049c6fa867725b237b40868023005207cc46380e10c6e037c70285110a1e381c8d98e02918f380428581271bea4b646f681e5010a018c05b87a32296468c6fc88c703a234ac67951a3a5b237b40938df51bf6380428581e5016e021403187a3229619dc15493f71be53536700850b25b237b40f280b7010a049c6fa867722d90f2e70092d91bda0434011802903e6038431b80df1c0a14442878e071a9a380a093ce0125b237b40868023005200bc0f981270796038431b93c31c0a37e418391ff232e486c149850f1c16381c1b282a11c0638243368d4c8797065409383cb25b237b40f280851c0202dc8d18e0b1bf60a941518e0919e619b48eb51a3810a4b646f681e5016e018c0ca812707960304870810d005e0c54149836502bd0f2e70092d9004600a401781f309f2142c2848e0b1c0e0c5414980df068a04b42ac824d8aaa181a093c19525b2049c97391a2824f0f2c7028195277a0c4c9e592d91bda0794700810d004600a40f986850a26382406f812702061e143d7824c87974e8c6fc8195277a0c4c9e592d91bda07940428e01016e0f2c70586850dbe38229f0c3ff1a454f2e96c93c30eda37e415091a2a77b4ef49e553d1a5b237b404281e5021a02dc8b553bd832a380496c8023005207cc34c91a3062a4f4427c84fd01be38149b5810902064ef46f853d1a5b2065434c91a3062a1db433492d91bda07940428e01016e37ec15191d719e5468e8d1926d0d1a1bf409653bf86120c3c6fc8df72786461292ed2d91bda008c01481f324ba04246fe91ff06d237d29c6c3bf1bed4dc605b90b71bee021c3d6535780e6001413e5347a74637d29a2c7bf0fc608ec4b0c36904f9231e9e1867728ae4dc23b7d32b19fe33ca3b6c023005207cc070863701be144c70246cb82fa37c2345c961091d0f2e285938f19e64bac24d82a10ede19b47044383853637ca126c1f30f52058470385730c2a18bc31593a30215049e702810319e612748e740b7816e049c70582f7279d07a61268164824f02dc177810d005e0f2c28985190a2e38147008e071c0607a414983650d12049c6f685790c460936871872e824f00bc05b82ef03d20a4c6128123024e0e0c1bf8dfd049a4d1a344c49b26ae33ca0f4c3cb1c02145c70184350a32381c2898e05016e02fc08680310036008c0148c250cd21a147048499091220b43de8fc903d2185c0958dee879700a41778023016e00c400d8c251f920f2c36286178d121a2a1e5c03105de04340f981270ab204ac2aa8ded09b237bc70186cb0cd238048d986171c0d0ed69f6867f079502de1778df50602382c3638df50602382c28b8e031c0210d428c8e0700464d8470282f91bee0bcc6fc82ff1bfa02fc05c80b7021a00c400d80291f920efc1da8def03d21efc8c088c71be608cc3b6803d19e60ae49ab9344a6c30c0470581f30a264d829c4c27f270345743c291caa6b30c042bc86772701) (ReplayFast.packedGroup 6 0x8cc17993c327110a166fd8e0927b638241388df91bf60aec1588cf31be60bcc1428df10a2612dc29d862b1c0e4f7c0c08ded1cf222a46fe82a3810e02149914285820e144c8f04271a03e382212ac0eb1be209360c78dfa84771274418883521c21e3c3d4800300ed08a667980eb1be24f0c6fc86371c0a038406e830b060e0c147058df51bee19bc82187e9106a38041148435085e380c6ff84db0c7a12bc29a422b8fd608ec1158df68477141c9c9808f01124f0c11d90b706fe4d2c6f6883d03ca4c7a11dc31300da20ac04481f3184a19a434086871c02019c21a848f107a12242b990ad1bda224c0ef8e071be24cac95d8e0484574e4c9a88382845312749a7416583c64e12095c4010431049e0849196816b37c467980b5017a02fc095806d024e37d46fc8dfb02ca37f4207836522a5059605a80bd00da0576a338df4825704ac0f9815d0616486a095c0910255049e05a80bd016e07cc0368df51c02221473c8503002a0d946fe8e03239e348c3c583ff024e1f4c9ae8def043218640b2415d9be233cc6fc815d1bea4edc6f88cf30c5608a42bd812a845307cc9ae81651bdd057605a80bd017e07cc4428e7906ca37f469183ff02ba4d746f781650c32086492887d30cd247ba0b2c0bd09f218544ea85730b660954443415d816e049c095ce030a063802093c57b045634d205bc0311c02049c6f780b709f21424281830d1c0d02de0938def25b237b405b810d004600a40f9824d1c0e05740b2823b1c161a2c28c80df025638149b592211be220546fc412b82ca0934703823b1c161a2c151815d25b237b405b810d025637c40ef879e825705941268e07054638040c6932b19e604ac41a878f239d04ae700812b1bea4cac01480230476382c1268e07065237e40c68cf310be19a496c8ded016e018c0ae816505461a2c3cd81f30a32037c39782291c0508ee0b2824d1c0e008c0938def047637e49108e051c0204ac6fa86770546057496c8ded016e066c0ef8df1031a1dba11dce01025637d433b824d1c0e0594151815d25b237b405b80230052066c0ef8df1031a4aec67993051c0905960ae812b1bea380496c8ded016e08ec0b283cb1c1619dc1428dfd06120c3c6fc8df70dae410c70287e9106a4e2c95e8e0304e237fa0b2c0dd02ba04ac6fa824d1c0e380496c8ded021a02c431b93c31c0a37e492e830b060a05947058df70f6e19dc8bf43cb82ba04ac6fa92d91bda02dc0868317062237f46fb81eb06d2484a11dc15d025637d41268e07024e37bc96c8ded016e04342e38e03011208ec1e58e0b062e37f40f591f28797049c6f7824d1c0e171c70185b302ba04ac6fa8e010cee4e4211dc0dd02ba093470392d91bda04340588637278638146fc925d02ca1ec441f83ca82bb04ac6fa824d1c0e38040f9857302ba18dc9e182a31c0a37e406e862b24ba0c2c182860f1c1637dc33b89c128fe0f2a0aece0125b237b42b9812b1bea093470381271bde043401180290476077c0ae8df1031a18bc4088cf30f7a382c7018677086a181c95d8e05110620c4870939b1bf5181e06e8d3e847708ec96c8ded025637d43038dfd1c02018c05b918323221dc40958df5024e37bc05b918527191dc63388481239e375c70446079c024b646f6812b1bea018c05b83690c0e382c345918323221f8c3b88671090238243ef93570eda37ca3b8c0b7025645b46fa476d856633ca303c12b1bea380405b867722da08ee1268e07024e37bc01880891c06145411d430d9c0608ee2e384d882570934703812b061a37dc04380b7060e37e49e192d91bda018c1898dfd03d61e9442283cb107a1f3406e810d03e608ec6f884010f3e07ac2b993770c1d0f2e0938def1c0216cc2e3889f1c0508ee095830d1bee021c05b83071bf24f0c96c8ded00c60c4c6fe81eb0f4a211406e824d1c0e049c6f78e01047615cc31787bd21aa380c2d9889e847704ac1838df927864b646f683131bfa07ac1868df7010e08ea095c24d1c0e049c6f7812b02524b646f680b7021a008c014802f03e63094151876d0796382c30b868b0a320a4c06f8365231a07ac6fe90a9034e181a1e5c3cb271e33cc70093a325d51db61e5824d1c0e0a8c0938def025604a496c8ded016e04340178c250eda33cc0c68df103be4e3c70586170d160a4c1b2916a8edb380496c8ded0ae60f2c1268e070546049c6f780b7021a00bc3b8876d03be37c431781a70c19204628c8d3e8f7b14548b047719c02126c1268e07024e37bc0f980890002380c03985150b8e1e3c307884f0c32149a3b6c06322d61e948bb8365106a001c149866911050f2e1268e070546049c6f78e0125b237b403180b7004600a40f98e05257614446f880df03be040c67983cb0ae618ac30785b30b8e380c04484350c471e7441f84c68797093470381271bde380496c8ded016e04343cf8c470112125c7018dff0b8e09c2151c023005207cc070863701be1444702424d8eda37d412693c3279d09360938def05460efc6fb8087049908ee05b823a85471db46fa8e01004600a40f982a30c46038431b93c31c0a37e48cb83071c160f2c33682a11c11188e6fe87711c02043496c8ded0546188c3dc88350f661db46fa81ed0af2049c6f7812900c602dc017918d26ca00346fb848f061a19a434582931c164c2c3ab89d28ee3))) (q (ReplayFast.packedGroup 6 0x4b646f68dfd03d605740cd92d91bda37f40f5930719e6018400380e1001220f43c2800b1bfe07a401b803d1be602de1208007019203149838cf3016e0a4c3348fb91c060a6c70091671c1107a696c8ded1bfa07ac9838cf300c2001c070800922c9002e9838cf3007e07a2004cdfd25b237b4000800b001237cc0f4878522ba25849778df483d3001c0709307240a33ca004d2d91bda37f400380091be207a46fa83690fbe45743c281f283d3001c6fe819b001237c49b5930719e6021c6fb800d0002038485b8dfb054a382425280730f0a20ac9934009a60e33cc0428def0112380c004800125b237b40f5800701c202dc2008071239606ac3c2878b1a6a203c3d787d31c0e221c10c85f107dd066e96c8ded1bfa07ac00380e1018a4c1c67980b706ca066c6fa81e9010e02240048df71c06091c1148dff117a08ac6f942718c5e1ef2115c15f22a2472a114c1e9001200041b292d91bda07ac00380e1260e33cc1148df902123814250939900e508a60f4800906ca4b646f681eb000e08a49b58df107da057a114c36525b237b4a30930719e61e1480041e986ca4b646f681eb000e03849838cf300c220f43c2822903d240046ff4229800e03849838cf300c238149b581091be2481c6fc41e9a5b237b40f5930719e6018400380e1107a1e1406280c3016e309428e93a3021637ec1b9837b03d237cc0f9d3371c0107a6120935483374b646f68dfd03d6001c070930728ce33ca03cd15d04f9001e7008007017a4b64115400783d237d403c8e0503364c1c679822905e6001c9e1876909224c646f8817d1bda07b48688e06800f07a46fa80791c0a066c11482f3260e33cc9e180b703e608ac003857302ea0d9498b419b8cee09c2003c22b00d6066c28185091c06001c703419b80f2381411481e91bea0bcc9e1819b112a09c633882851c15001e03c8e050a224c1c67981f322ea001c248849726da4c0c29a400780f2381411481e91bea0bcc9838cf3278633fc7058285062219c46fb90430fd2457441a87850916001c1ac422b80f2381411481e91bea0bcc9838cf3278637b46fd822b0cd209c470582850eda1424703818f016909c69838cf3045207a46fa8ded00f2381417993c319fe142c44a84910af24794703422b845207a46fa82f3260e33cc9e180610456382c33b850b140e4e72115cded00f2381411481e91bea0bcc9838cf3050a144c338849d140e217c8b388af1c06381c05a863313ce37dc821915d0f0a4ac46ff84af09b614d203cc22903d237d4179930719e64f0c0f993050c0e126c27e8e0b0ed219a41158df7011e0c4406f806b1bda09c4186807884e307ac1828dfc845707a46fa930719e608a417984fd2786126c3b48669260a382c303822b1bfa0c5c13883051bda49bc0468def03ba1b2a182c1ed118d0a062e181a884e307a46fa808709fa4c1c679849b04520bcc9e1807980c201e2115c1e91bea021c27e930719e6126c11482f32786018403c81eb25e107a60f483151c1608a497386d51c1107a603681f303d238148ba8e031c0207a4702806d04524c1c67981f30456381c28880df246e38241428e0b050212441384281a46e0a147058e090a2208a49838cf30a764db4138c305070508ae0f48e0504524c1c679822b093a38241428e0b0d020bdc9e1930719e60184963878505364eb2115c503011207a4702806d04524f0c9838cf304e238241428e0b05ee08ac3d6803d070508ae9838cf303de37f4115920284e308a49838cf303e648dc06f85131c1619b417b868122cd07a60368229260e33cc0f992e71c1248dc25280df04e2380436b8e0b0a0e146428b82931c0e380c1b283cb06f215e40f4872f000620d43c7825484e338247008669260e33cc252822927861b5c70585170d1508a61148df884ab126c9974229845209c211dc233007a51dc9974229a68e08a43388e0084534c1c679822900d601b46f682551bea380424e823b0502253c1b48dfd1bf60aa46f98233007a01cc3c2882b22ba0ca413f8e0b017e103c9e98e06850308a49838cf31c0212740368df504aa0d941408df3055237ea11dd30719e608a4700849d00da37d403582550d32300c11d83650e560e2c1548df305030a0401e914e847737ec114863700da1a64348930719e6380424e806b1bda103c703850904764f4a31bd30719e601b46fa806b04aa37b442e8dfc84534d1c31b8e0b246e4c1c67981f306021d7406f82291c02142c3b6475d86024c1c67984f90eba38043b6c49d0ed11d76983825519e518de91b930719e607cc093830b1c0a037c31b84a50a2e3804345ce0323d220d43c7930725e51a2617b91828d0f13f424992348c0f38046fa86871be6181c36b8e0a8d0f0bcc033863709f202dc0f992f91c16145c28c8e031c0e022421a86890d0225c43d1883d230619c48a5878523023824243933506ca4d5c3b6468183c607b499c8df08c0f0bcc18c85171c0614647038689011218dc27c930719e600f499e87ad03c637c2283c3191c161464703823100ce18dc27c8241048e37cc6fb93250fe10f2e0f681ef26fd0ca68ae882b03a2004c9a74305807a0bdc9e18cff00e637d43c2806d0fd607cc17b935119fe37dc3ae8df4850b38241388df91bf60a141528df50562040c6798df30192144c8e38304861b279c0448e02860b) (q (ReplayFast.packedGroup 6 0x2bc438783468c7f1b5c204460b94123f82292ce7d1d022b0c5048aec868f082c2928ae115e224bc49983471586182c5778ecf217e0dc444c88a30d7a1adc35f910510e6169c566854110ea3e0430e857f1b8220d4343460b868e17f62d78ac2868f082c2928ae115e220345778591068e22dc42c85a915990d1e55d8af104162b841a3919d15da0f8473583a11e6d16461058ae10a460ec42c888b7068e2bb49e386a315cd164610591c915c114b61078d2c8a4b2b54578820b15c22b9c2928aef0a5a1a646ce8aed0d4a39a2296c52515de2bc42968aed05463672296c7290c9a50248fd868c8a4b2bc42928aed1c7222dc439820b15c2166c8a18ac28a4b1c9432686a3281247ec71a42918522093a105c20b1805111635784448a3f3fac399420b95e22af44ea820b0bd21b0c35b8aed1dc21ad455d8e6b13b62b9a225c64d25fd082e1058ac8889311741f3c6af1b15082e6128ae714ce082c13283e707d31abc30543e795ce299c0f98aed0db21b3c578875f15de1c3c3b18abb0c3224bc4998ac30b22147c2928acd1cfa39dc361889b11420f841f48e6b07ce214c43388710f3a1e941a0883f102e4fb40ca844b0bfe106496684490985112e0f98aed21de1204223844a84172b9c6128af10ebe2bbc1058e7b0a5a2bb41b582a30d6e1abc857420b94ce2b9c6128af10ebe2bbc387874d15863f842c88acd041639f451688a101521df40f9826515da0bb435b83190dc116463af8aef1fc22b0c5338ae715e21c3c0f9826515da4bfc35b86451eba164456a444b83e6099457686650c8a354a105cac3184a1d7c5778af10e1e39f444c91051136214c7f08763157624bc499863b0c7e166456a854121de23a4223844b025e3534457820b1ace01bc24b90a30b061fbc2fe815b03260adc15291651b460bcc8064d6795861d7c5778af10e1e39f445088391fc2299c57384ab090207cc5764d4d9f7a3ecc2bc84971dfa05fc6b34d2b8d6e242c5764abd957a0a8a679c7072195311e2ef92e2941339ec57349d593aa2822612c9d514ce4b8c3838ae6980716b45774bf195da2af657381f314cd282657382e314cd279e289819a93ab177c564450784b6141a4e0c3d7064a3c324b8c6a3214d25ae44390b70785253e35b8bfe91c3020c03080e328e5231e289853a91871f8445ac793013122be0f181e11dc119ee35b8d9b116a19ea44ac6ad214d224e15e888786260a4a442c3f306824bf2297c0670a5d217e25a846c909f0cac2154843896e14ca419c5410e2648ba408c4fd23d5203e0ef821489e311a413780a709e20f440d282eb22de0bb2305c45d0ccd00ce01780330c163d6c23947f580b24952278c4f70bb2136427847f18ec64f623f5c5090af2123a3f3c2ff26e91f7e24b87888f7b14149b347b784aa13f4a19479b83aa01440e94789a54e1cba3bac08922b11dc606180cd045d04860908ea88edf1e8492183c28edb4ba413686648ebb04740d446cb81f21a2e02880ac8d134c741b04681957a2b4231bcbb517e1181e47088428b8701fc35582c68a5f4afc28587748a0f4ba4331448b87e63cec0918397071111168e28f7b25d24f34222440f9a16443475143ef82d60d0471b43ed87b642841b043dda1ea1abc91343cb88ce11ea1cac3d526250e461ea88c500ae0e421c6c3df03a50e1e1478d7e87070ce41ca909886f70f6c130839286f3024403683151e790dce048851526f10ca60fe852e86231be43808388861b1d8c1ec92fa860b1d848538f5f05421092151c69b15d90a162a2900a84ff0f7496e424d8bca3eea123c2030c2908a637f86f7070d07ce132895c83d313fc0f7883c83370c5c9be415d81e21a22085c1b30fe902fe08783690fcd02ee1b4888d0f6a377a05bc74b224d02d60799270801701547dc4009a7ba001e004800b1bea001c6fe82f5279d001e0058df5274602d41b2800b1bea4c1c679824d001202fc00380e11bf2042c17b82f11c1637dc7008285216e0e343348e032556282205ad2d91bda4c1c679824d0012001c07080b51bf2042c17b82f105ea382c6fb8dfd1c020a1424e91cf077e1e149068dee816b002c6fa800925b237b400380b51bee4dbc96a40b5816a37f40058df525b237b49838cf3000e03841df8def25ea476a05ac007021238140058df525b237b49838cf3001202fc05d80e125ea48143c2932d28c1002e6fd8009000e03149b08e0505e637e415b86d91c1100260048e0125b237b4003930709fa142c2848e0526d6382c05a8e06801302dc0f487850fd64b646f681e51bde00240ae8df50546002c6fc83bf1bee4d449b940b7801205746fa82a3001637e496c8ded000e03849838cf300c2459401b8003007e00f48b58dff1be60d9405b415d800e03840ae8df903e60ffc3c4800701c24c1c679920503d200040cd41f382ba37e400492d91bda001c9838cf30546066c0f281ed03be37bc7038df126d607a43c2915d1c024c147058d2306ca451c9c641e9800e4b646f681df1be24dac070930719e6473c9958e00833705746fc92d91bda001c070930719e6018441e918322ca42743c287e3000a473c13f84811c01057600482a300174b646f68007020a37c40ef81091c0a03849838cf300c220f43c291cf09363802004d2d91bda001c070930719e637f40f5815d279e001c070930719e6) (ReplayFast.packedGroup 6 0x38326fdc69929251ac6a1386b0937301b403589b88d6337ec35686b11bff00544c246b18d6237ee2d780d501a60ff44b680151bf526e64dc8f2c9bf701b449e898f130a0f948458dfb1bca261a6fec06d178937ee036806b1e51091602c82449bf30f043814de39266168c697c59700bd24ce1d68d2f072a46ec6a6833f126624247f449438e261c544a149339a5e1c043f58b8c91ab23546f1909b2149235646a89331bb137de1d28d4c895311942f184a88cc71bdc3314ad9868a2bb2120c65104821982568d2870fad15262a48ad115b137d672f81b31f4137ce3a48751085537c6a45847286a7498409a83529bdb03d46f6400da55200348e94def810602247134441810a11026f6c0f31f2134ae30d8d2a9bcf0f441e149d58e2627526efd0b90ae1154e2a98f3e8ab31c0c2abc5590aad375e11285e10719155e2ab80349b9707d41174dc1935e49ec3324da38d5a3cba6cec4ed2581362e364915b16cd35fe11981629ad341342bc90449acf359c78181dd1ddd359e0f281df1ea5354e03987a30076001a6a6c3db278134b60d385590259058e0f5836902c624d267bc08f19ed34ae27d80f302ca48ca612c0ed00c20bdc285916495eb2bd458a848116012b8e06380db0a752b4657185f715a1300e7c18be696bb17b42f58b5c97e31c24932437f86fe221a5efd07f10c63fea228c4510d852d9e01d80eb240922e624b88b896c3021c178918296bf042429d494f929e301245cd259007e40da13fc7010a9a153c7f4827e89e722e46cd420789e6081c2774b5781523b92578c34524392bbe9d593b095db05bc570c39d26152b76326866495ab191433242e781160b9a566c031003e0562564c17102592b0e12b826300692af6078831f0ff2086255dd0ed24f52ade075885c945b1ab46c342fb85fe0bec7f24353a7560d4a504c625222249824f3ca5704162fe47998ba293b704949d049d58e2a1c3c58349bd976a2f7a4b8c0d11f9125860a0814f006918260ee8608820f041c4f3448b868a122a1eec26907b91dde0ee87769293080c9ad493585fe2582499c499254524c61eb8f74925f021c77948e981ca26f245dc0ed239d1b3e01786ce813b0f6404e48af8dfa447a437c109118d1fbe27e8e288fd7178c80247a79f2a3ed23d2c0cd1f0d1e8e01c8dca8efb143c45d475b8a2e478a364c1ad0d91008601680208d4b1cc435246cb838e1b2a1d4c6ad07511c9607e901c8df30f4c8a046e7868a42f2367c01b2095008600c80208d87176482046b98e1643f2352c70f129117262e48f008d1b2d5c5b085f116bd1a1e96982c48c1703e496043298b8e0ca2304c0e5241518162cb93208a4b07946b4427b80ca14943f5827b22c9149641a878f240914863d987e326624a6a266c06303d61e8a238c0550876138c238428183f64d7a0e1c1fd023a070c1404347892a4afa151c6f916cd09e6a27906a84172fc4104c4cd1576082c570860b040a0a8c1048347042209e21a3c20b15c2133455d834715de14943058ac9041e28b49eb88a10efa0c6c35d86e115ce14742918a671d5e2b0a151c20b15c2133455d834715de0a8c56685250c162b241078a2d27ae228c43988a110e21c4429086b90c3a299c28483df015219e43738e928a7f15047494279925e24cc060886f068e082c15182790b6214941a38aef04162b842668abb05462b349eb8ac30a46299c45188730c4a083c51683df11361c4440685e90ae62264860885315924d0c054812f1d264ec429f930f0c0a276455b4279868e2bbc292820b15c213341518acd27ae226c429859d15aa09e489785eb025e2b74304860b84162b842668abb068e2bbc29293d7114621cc31287110dba3a92304c4cd1576082c5708205041e5074516441b841e106a292c347157a2bba151c34715de14941518fe11d1a2b9a292c5250b2e2b52292cac9068e2bbc389873311361f1445188730c1228b42928aed068e2bbc39988a310e6082c570860b0c4a299c1028fda8c17082c57085230d0e2b0a304c20b15c2133455d820f2242189471885e90a462b742418ac91586152c2eb819508b63b02292c20b15c2149429186088a4b2b241a38aef0e261ccc45088390a4a42cc304c5a7158514961a38aef0e26082c570873314ce226c4338447209e130485a8add0a9609321a3cae714ce1494578820b15c207cc576836b0d3a1adc38b859f15aa17c41a386ad216116462f8942a8aa317c47c9933f224113361058ae1099a2b5457885f10b222bbc56485510d8617f63678f708b23133456a8af104162b842f885910bf9154630582a28a4b1a9456144f18bce0f646f344cd95e213c435b8aed0e522b242928add0aa2176430485cb099a299c498893515ce1c1c32687031b423f22304c4f10d6e2bb42f486088a4b082c57085ed0a491826346834715de1c6c55b897115cd14961058ae10a4a2bbc387880d0b3a2b0a292cd2b09e3167c5778ac90e1e1a341058ae1126224d4292889921823b1c3ad8a6715ba0f842a885d90c124ccc2e584cd15ce13c477b468795ce39ec5644279959a2b542a0871304162b84497893315761cdc7c0889b1132228c10782110412214c403910510e644bc87785810afe151c30e8049085e04e427e87a710561ebc3b3883d0d0e223413c833728191a9657386af14ce39fc564468d8bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5439b889b0ffe0cc41a78251037a01b40348729875a0af2203ca03041201a435784bf08ba268a104c2090b4606f41d682090b2e101c104805f037a0e541348de2880f3b143948015025e01b403482c5057a1a641288407127a42ec44d87ff1d62206c6c74729841214f60a8805e84133b14358853d025e082400a806d00d225e44bd82c50e2637ec89742098b323b14358853d00da01a41048729057a206e13489848e533b14358853d041201b41c187290e1e1c544ab47299d8a1ac429e82090e52098448147299d8a1ac429e820921be27b409780690d4239f4205889b0e52214c2b4844711aa09a4359440b80d61a84406922f0bd2102a104c6b1037a008c00b81590446108c1f0801500da01a44c782c51cee0822358c3ad037914f676281bd00da01ac034881b13da064c2d88205044600544bc88cf058a1a64203893d0e2a1ccc29e889b0bd21ffc35893012506245a203c1bd00da01ac6c8840707c2497c4c7481b9d8a06f403680690ef600544bc88cf057a206c1288ef9122d20760de806b00d208b40c9481b837a1d8c1ea93b48ef71d8c1ec91868e4344f44c746b9802a06f40979459040a088c7c0943d0bd2363c358930081a7035c0698613080d1ac603594848b0301b403586f50dde0e2a130c1bd00da01a419282608acb175c98a44d187a63a6a242d15d0f0a0d6222dc4fd090d09ee22d8ea68413261435386af130d06f60de839d131208242d389b284231a6c4fc420980da01a41048211063209ec16086af063224244ce847787be11da13dc1bd074e094413d88f704ca249a13dc4851e0a09ea242c1bd076612143578a02890b08440de83b3063201b44888f1304ca280a11fc59d00bd08460de83a7041206f41d9818b031e08444d19343122108460de827b090a08242d5818f13da1504390896d00d242fc44d889910a644142b0844709a212fc34c82b70aca16042bf823f085e084400a896d00da01a43bd8369288e35ea268c1bd13da42fc44d87ff031e062c13d872101ae0314036806b002e009428e84b70a7222b49a184d11e263c7412882731a1639ec34d892c890b08240de859d0316063c482934313290826104896d090a09ec85d88a5104216ac4f68e1f11dd159603585e90aca186c6b48f1a841306f41d3831904f61214036806904120b041288f050415082635586af04123ccc4714209841224b2242c1bd07661212058c0b100e512160de83a70d7224da13dc1bd04f616bc2d3818b12aa250424288cd127e4d0c47c4485837a3ccc1d3891284f7063c0de426184c20af20dec1bd12da1ac440e89ed103609ec4d28713217e228c439848511b2083c4bb9120890b01ac03484850326052402f4485840a061c2429211123912164d290bf114a208403680690696102408c8319090a25048158f0484f7167413d481b8b4e09ea358c1bd04f61ac42d389b6837b09ec2d586b1037a206c49b897d0d6227b44b681bd118209ec035806921a652242ce8193080a273c0978dbc918301b403583e1070a25541f28a16837b06f44f6881d8b5609ea0dec96d103609ec0358069037a0814107859d032620740978dc8837b01ac03681bd070a0f8430c881b04f625b42ce88c11a1a503c38689771f0123069708920837b186440d827b037a236c2ce8921128623044bb897d829248424bbc96d00da01ac03490d31dea3e6c7bf8d5d270e3a9246dc1bd12da206c13d8205041e167440ec06b00d2248446d8149032506f60358069217e150444d88530ac604bca188541217e226c429856321de012409788a310e615cc30c881b01a6031403580691182189440e90010f0e45340c9822f035634f409c810f0222384c0de8ee6890b01b40358069070a0e2c1f0832f1002121496f48c192863e0240ec06b00d234dc2bc8dac903709ec35cc59d069616ac02f440780da01ac151930c84f71ac44b684070d72516440e815128b204bc7628015118201b403580691b0225dc4f692ed0292360c10791211dea3e6c7bf8d5d1036189428481ed085e00fc49e80ef04f525de6c08ec528b204bc00a85991b9225ea40ec6b928b204bc3588ec51b1e20747338d80903b25b435c86b11d8a168c4f69459002a01ac0a585971b0625ec107823f1dea15e47cd481b80da01ac1c2923f07c20054036840525be207434c889d15be1cdc38889868d7301ac03686b9070a0f84102896d0d623b1400a8dfd12ed1ae610286b11d8a00544b6893d002a3b0c4c7440792da1ac420386b900d601b41c283e1054625f46c0820512da00544dc90d30b32101440d897a9373081411289ed212617a488d497d92da1ac420386b9040a01ac036838507c23b1400a859712ef4b844bd46b99d8a516435c8d810b4615bc0a589ed1f32083c6c146b9825e1ae47338d8e8d7348fc035806d0546005435c897b10ea263a203c015130a1ac4762893d0e2a034c0628737114621cc7008205030e101c2d1859713da08bc4bd8e310bca25f42a5857108ca25da203ce01040a1ac47628015127a1c5439b889b10a6360420390ef12f5101e3588ec5002a24f438a896d0e6e229441088a310e60354069806d00d216644f683fd131e0f946e98625137236a47f79305080d38063588ec5002a24f438a873711361ffca2c812f2216363c70081511b013806a2c812f0d623b1400a893d0e2a) (ReplayFast.packedGroup 6 0x20dc06f4a178b6e362a505c1172365280e5d18f3314ad25f637e897d11b127e60d38eda86930d2469645c3875a170a4fac3df21d52716350869b138a2db24f6c1351ecd153e2a7825e927709a449d49d1a4ce345c6e3849f1ba9273e8558db1093a41aa4e4cbd70bd62f024e2ce2b03e61a8453e4803826a200a4dcd0e1221126de0c3818b084d26ce065832c934b014c02b81d886eb0b1c1ba82c0933b0f9c5414371933a1a6c5c889a50d360dc44d6c449155d269634d86a116d9268e2f0876321f5155e2ab85ca933b3cc41b84995851e50221c9c2690725263e34d8aae931309ac12d8034828b193c3288144930f032406e8538930b4a74463497d82863a9a4bdc07f073a0b1a4bcc16b070925de91b86990cce198423588d892e3115c32f496da46e1a642e2c66708ae17124b4c5eb17d512a691b869922f21194254865f0ca2240a4b2c0cb01b608ba4b0c5d50ea925666018bca92af05dc1c248db818e378226bc709080e236a22fc44721dd0fee1fc83fb01bd055e26b845f014e3b920a2c1570289255630a81fd0ba1253610180de91f3167430348ad8a320c2c06f470f86820fcc73a8f3a828b051401a46b5868a46921b8c6a106e216ac5b4437186e22f8a325c143006910ce02390bf1136214c3898541026643bc44884330472192a201c14300290dc635a840307e6134434d895117ee2f4c38785ed06e21b4c4564403873a1ad434d88f916821a6c4a683e108062fda4a6c34109a23a0c97e8bd3032a2c845de4403a24622944108dd30daa100a47cc6a116d23cdc1f0828f178a1cac1a0838b02ce48dc34c8fdd00fe0b0c4828aad1d9e2a4a35ac6b5129a23e24a8c3f3072e3cda4a6c69b17c20e74147872b1fba0d041c592370d3201fc0b382c3120a2a824a1c0a709ed1ad64a186a1146e1a6c52a839d1e6e0f8452d83870d6a374a4a1c94307e60e5c79b896492871b6436d841b1685250636c86cd1e1d23e63508b6284b30e8c9088121867643a412c82670e16048409f88f8927f0eb42df42618bce098249ed10b041524de34685ed0bee2d62499c3df125b02a42f381d4924f04d489a45bf8ec64ed2115c5e704550e3e739838e836f06dc2df492182a224ca48ec321064e037a48bc0ef0f01244612889109227342c8858251025e24469a18f4508ed08261ef8208919f0cac4674015802a377a484c01519ed156600a85588aaf00542ab4553802a154a13fc01504fd241600a8ac2920700544b048fd802a25c2083c015020d0a0600a828087db00541f6476d802a1db21b9c01506e500ce00a8032824300540904783802a1e0a47cc015202123de00a91748017005400548bd802a22f2093c015024d066e00a819a91df005496448e3802a3bda46dc01521b5236600a92e8919f005490b48cd802a27d2460c0151d2921e600a91b6903b00544ac41cb802a072a1aec01506b9111600a84448df3005437c481b802a44fa3bdc0151d411c8600a90f28d7300547dc46b1802a4282295c0150a55163600a858c8a5300542944631802a3f222e2c0151eb5160600a93cc8a7b00549bd4507802a4b1220ac0152575103600a925a8817005490d425f802a097a06fc01501bd00d600a8034880f005485c43dd86760e9c8e6430d9c6221e438992ce84c3005405493431a62413c0e581d6847f05249a1422b87be02a482781d7098235e2108c3d7064a35340c3842a841302a417541bd874e437a08cc3d3282d035e1e9931081ab005480140d3875a108a062c0150a0d01b601f80eb289901ae00a8cfb25ee0b3c2ab405f81da08aa00ac0150b5a167c02f80150b5e37fc1d4801480d310bc2264017885e132200ac0c5002a005c10481bd064a0ab403480d30a7a240a034c209002e0ab40de8325018a0054034869900d6226c42981bd00da04bc069c39500bd031600b869900d20054358806b0412207409785ab0b46360444d8853037a0c94036d12f120901ae8d387330e26274200ac59d041206f400a832511f9005e00b8069841206f41928910802f005c035859d037a0e942d3806d00d20b0c13480c5025e034c92b80d701aa226a06bc9430e6d034e13480d301aa226c8d393d71415035642989ad225e2712069c269042103160de83a507aa3f02035c1bd002e0e9400a806d00d2206c1614025874a0f54011c763045a109a00bc1bd004a08fc35880170ec620741168e8527aa0c342f483e101a9005e697823f0d6208240de806b00d2008c00b85b1018a37a42c080d30826103420a8193282e056206ac0150e4103166c080c51cce04644f6891712261c5420540c593da1ac406b80d500da1b1c3488b4d0d710096012823f0189009610481bd00da01a400b802507b208fc3588261064a0b0c4e4827284c3082406b8b5e847f16ac11f4209841206f403680691199082610484b704c21ac41ee80c59a4a1ac406b80c500d601a40c98e850a750f760de80d7018a1dec29d4261841209840de83d507461d8c215870b0c61098610483dd096e1712104c4070412098425983dd837a01b403483a3058909862038209037a0e9413083dd1211101e10481bd080e0eb403680691e9a0b12203c209080e06f4036806b247a2304036806912d20b04132894c918306f4460839712a123060368069002e009416282bd0d5e09ca203c8c1080d23361d682c49183)) (q (ReplayFast.packedGroup 6 0x128c830430d91922dca136cb4b07522d0a11fce3f1ad506f62ed92e482a73654232897c8293107c6ca84650bc644cc7728053002a0cd405580cb01fa136487b41458a962d6421d85d0827f046457d813f0292054c538413f82320544518813f0416168c7998afe827f04640de8149047e051457f809f0e72226c4298a7107b604fc1b0423f829206f408c8af302a228c458b820f013e082c7998aff0b2e11940a08b0504a20c347cb898f161d054608c8151037a09b411f8a7084db04640a885a315fe06f4112820b14e23cd49a141bd82322bea0a8c11914e2052408c8afb07a22f4c08c8afb162e0544582859715fe2bcc04f820b0e723acc73388a50dd604bc41089111c95054608c8b17013e1c4c3998afb029229c41ef80a902a214fc57f4153874e05320a0cd95083e4bfc0a0814f11b105361ed83611a2209b42b6835b029a1ac20a8c4650bc6052c8278d31226615947d84149963604660a481bd0292046438a809f04160cc40a88153228a44d4128812f083e288c09a8a8a82a3082c08c81510292054c53c8715013e1cd445288211132201c860889b10ce0cc489a812f228a094420f85e1044a4a4c1e9941d03a611fc0ca819f11b2199454e8ab31516111c2a192cd07ca3a8c8818e3d10ea17ec0998089080a0bdc40a415382322a0a0a8c153037a05220a2cd9502a205120a9c1190292082c38a809f0e6a0cc489a812f11361ffc6858251004e288c7998a8b083e2a0a0a4caa902330f740a481190e2a027c10583310822054c3448735226a226445290c110420c7409a8bad1d461b4471e431d91e21c5404f8735114a208444c88072182226c3ff833114c227641f28ea31c7a440c87884050d7e1af418e81df229245ea344c14904160464208815306621c5404f86891469054e1988715013e44d40a98f048823082c19881190e2a027c5a191350822295c09a8ba28823295c2d18715013e1cd4451887308222f8a344c927165d05261ee81190d121c5404f873511361ffc0a4820a8d13168c59681190e2a027c39a88a310e628f45c48411841e25147074149947a4a0c5bc41198e2a027c2088735113622943ff882102920464489820b2686063c90841198232166408c84110e2a027c39a889b0ffe05246eb819503462e145bf90151729046638a809f0e6a226c42987310d3e165c5c68b790d12082c8a28251159e04645c246898b2e2de41ef826d178a1a245c24149825e052449e469f88221c5404f8735113243045c48b951f262dfa208c715013e1044112869f16591046596841116851a7e11f869f26852b5620f8465066a09bc00a4acf8a862b3c7b5844715a92f4e0a4836088230f442f392e507db1cc43b2422ba7621064097822a86c309b41b083ed0dfe104209fc12f029a04fa1f6c26d1a220d841f686ff1b411a269d88419025e111c3444bc587a21c1c2ed918882331c1c3b28118847f089411f476d89ee06f613481bc8a9f2364729413f827e15a4223876c88f711942b2414588ca05141cd854f08f52ef678c803496c70f8422f46b188ae1ac25acc54b21f2120a34fc20b025e1a7a361c4570d85054e128812f083d050e0a9814311b12c8669886b9212d1ede21787b69407148c5c349fd892e36d24edd0b705790c1e18382928c971794332922b15ae193c0a9864a828b4bfc6ca8145083d09668dd825880d74ee40354033805600ca10bc0f3042d2046075881088670f5421940d78bb6035a498c76112611b3e01886ce92e3193c4b847eb810a37ba1bec37d13b50e6e2a687ea860b0e6c18247e7807a1f9a05fc065017d20768d6881c8eeb019c3ba47c1822e1f020cbc1e7032d271624e8d268f6f126c3db47df807e1f7a019c01d006526b60789368816b078c05a493b894a45ca490c0ed1da9238e1808cfe842f078c10b476d9a221db222fc3c711c510ce1d1893b1241106e429845e84ff0f7413f4395814235ba1afc05908e909fe9458aa881ab0e9c35880d48457111c115427b829617941c6415580de0b0a04fc9c50d321a6c1af809f06e22c6a04fc395013e106c4d687150e6e228c36c8b8d15522b9c5f188730c4a0f7c0548fbf1b49027e04f9237138a10cc0aa839504fe09ec5c649ad938a168421946cd87a60762219c6cd072a2e8c1ca869b138a2b9c4ff89fd06623c146d284330b3a2efa366c4f7072b1a6c4e2869906bf0d7c73d948b04ca2a0a1afc9ad17210d761928a82813f027c1ca40d586ba00bc06a409f8d3248dc4e2809f08350cfe3a682e4813f09a404f83a706be04fc222409f8dfe0cf419f8581013d164e16f9348872b13dc20d426784ce05341ca44f787ba2aa220dc41b0b56271220dca030d36106c4e286cd0b2613dc5c846cd8b2627147468a028b272714501859317c61b643668bbf1e1e2fea501c20b0d362d6459089c51cf6280a590c69b16422e425accba91e662972590cb8d15bf07cc54144f788c21a642f184f7097e11243bc498f825e159220dcadf138a2c8473d841b131d2c8620d8a8295bf106c5544ac387ae0c9449f441b8836271456183e70e4a3612561c9e70b4e271220dc9c5158616844e28adf0892147436d8be31686106c52b4adf95be2b0e4e28ac30892279a56fc9c5171a11841f34ac3938a2e3425783e693cf1cc44f34aa183f6475251bc19f006927c64f88c5b033a) (q (ReplayFast.packedGroup 6 0x17603d805c805b0ae4159847680330064016847323610176053814f08ce01722f0c3f318cd0b9e04782e68baf47648e7447f88e609b423f40a58bce02946e145c3a3be33f2201c25704c6100c48245579b6a347472f451f8be2147a069c3250aae034a2dfc19f027a074a2c8c0f501da36c2069c32501a5155e1df82e88a5f040c7b64521828e11fa231c3ad00fe0c941eb82e50b86276a230c3e10f55114e1f0844586822bb2221c37111890da614783688883028c5c6436980fe3d1a130c3df04c100ae00e802a85ff0da417f42458caa0912036c06100d9055e00f8156818b125429740bf808e02fa015c02b01890f9e0f2844086bb1c642c842ff85fe1482175d2d1263506f61ec941681472b7c010409d8dee1ad446c406b8d72155a010c5bf00422a0c1ef806b08c23f14325406b950600841f385bf00d62a0c8738021088a00bc2318453088e027c40d80a280431cc4010809d0b7e1d9454183df037a1abc5ca40218b460082051c0a30e7107661e98341033e04f40b390c90259028e44d885306b9008604e85bf00422a0c2f0806b044a0bac33286510c9e0764051813d00690bae2cc86a5013e1cd444d8853088e0d72051c66707a6028c3cd82eb05da0efc15b844283b30f4c1c681d9033e028c46c45bf8b7e175c230899c8baf182c04e85bf0e0e2e5454187310eca1abc2eb92e28d5f2e245a891af170905162eb81a70289182e2d185bf8eda027c5bc820b0dc628f2235ce730789050e37e81431d4d0d765bc90ef16fd027604e806b06ba11aa2c0c6b714c111ae357839724320b1a04ec35d0139110e3328667054208a2148c19302de16c2122c3430521027604e8443048a2a0a221c09d00d62a0c1eb82ed07e60e5c21484230c161b2c915409d813a1cc422185b088b30bd44904443871e01aa1e4c2c722e2013c333438f86820fcc588409d80d6110c04e806b0e0e199c33286ff0dee19443b183cd07e6122c1e48917071e0a94212409d80d60274221c3d9088502763b1806b013a2a0a221c3990b7d0f261a083cd0fe23cec1e48ebe813b0e5c1eb82ed0c1610aa035cafb0b022a0c035809c848b3d3c93a864b08b211ac0a882cf1381054631885e5080e00d42b789f4813b1c5404f8735113243040f98b89170a2e447838b9480d72a0c39481510b02176c04e83df034601ac2218665048a0514237843d10391606394895702a101ae2ed86cf222a068c221866508c6114c2c0806b08be18c4167820307ea1a524abc70713451b8e09a86e31abe1cca4a2c44722751ca609f8a831bba27040f983250fae42dc394493d9dd24a0a49bc2f508022af2493c4b30b6110e60c08438871f0e3c9f649178ec6258228fc7130a3d164e0638fd488f7014c2c9414988f60522489c5e716ad244629590d891ab342427a48c9803a02aa12ac03d04a91fde8f387f6918b1a6c58c43c981b20b4c1e4489387860ff41e4c3c303f60f22445c10925123a3c19643cf8e160f3c68248759e723d0c24b8d44909f3dec1834815948a120452a4807896a0c1a35ec9651c9d1ac677d84f48c6f05d40c944f781ba3b62219ce2f17590f563548e34875300f448b43a3a33212fa1c9c4f7058d0c1e163830705850e465c58b5284d309a45fe43839a0a09e21bdc0dd13650d8e06c80c706590ce64a7907c84d31a6c5fb426792ae108a12ccfa50b9904864ac8ed7139103565da8637137a17ac5e4402581aa00940c48d1481ab2aa401281891bed009606a859900490356012859f01aa0dec06a83d507262aa206ac1212376096413383d501aa1af41d183d506c6205440383230d6609a212cc25900490486012859f024200943968339072214cc1ea870b07260dec1c186b3086610841d44383804a0a3c1c1431d9e4a41541b48ff6824304842cf802482430d740904269a7760b0c19e8292824314cc1d18433024209a468a8b6908da1acc18e42698746205413486b30d0e0b1418986b0902b0e8c9dd82bd067a221c358c1870845048621985330746048468a868988da09e45b44121a3760484012466f9a0a14ca2b6c66f0ada125c25090868cdf420c6dc849b210100c601884728bbb17942f3846c8adb36ec2498dbe804b10cc01244f78d0a0af213fc27f1af913662ee90e487570eac337867120e10eae7f9866d1ff90ea63448a7a874b03bc8e7427f9fe6126c7fb426d80b211ca108c0e301d638b20a6d0571e4e0da47fc4025804a05341088ac309b22ac20a6c3a507aa15b49e281890df60eaa012c14d074609b401286bd118a43a4161833d04fe221a136c5b1075213da0a6c3a307aa09b48dd826701aa0844561814d100e2a0a0a6c6b1029909b61ff834b04d21ac413644d9874a0f5426c83a50e620f5415585bf0b61201e22b94108d7b09a427b46b18e6209fc35942d585aa33d2346c9370d1a2d745b24007807600e4003469f81d60862344c9d111a917ee44984248adb0f5415984d983120d8a18ec31d09b2129424f8daa89b336d4250906487b7273c1ed435b9116213c055427984f20d6ca378db0882308cc461908887bb15e483843db9b6a41dc24d906e874f1a8c9e34211842216c21b0c12f22250d6ea1a84931b5509b6136820a866b41c47fe867120fd09b6136814d874a084419a8ab1029a2e4a19acbf904230ea41d2876104222aa218ed0771b62) (ReplayFast.packedGroup 6 0x156c0964163813e04fc1ce809d053e155a096c76d04ca276c0f9836b0b8a361c37b86ff0dfa1124016894f0b62058c0b4816d023a068477186d91dbd017e1eb832502e500a613281f300521bdc328805f07ae361419293a7014e236424583ad151a06342fd405f84ca05040f986ad00be00a432b86510dee1bfc37e8449005a1c1c1e892e319e60e542ec85b1025a058e1ce88c4825b0dac4a7857307a225ac096816d1ae605c489c84f702f60aec2b9858f219e060c0b18d8d1f12406c78a88112025060e6bb8f7d1fbe3f8c4088f0882c708cc0c1816310ea351411d8f4a830715b4846823b1b8905ee7e98ffd1e5635fc82d417183fa163a0b6c3d127da38cc101858e825b05b4738405f84ca0f449d380290ca21bdc37f86fd03e6017c6c28325014e2364096848b075a17ea02fc70702f60f443aa8265274e0e5467980290cae1bdc37f86fd089200b40f9813f03060b9417680a709d623640968ad9027e05c4086836506d60fec4b283bf0aaa062c02f82790619017e7958d671b6e3f4c02f903a83070adc150909882f709940a084490d5a1c1c62385b0825b0aec15386b5027e47e454689c1077e060c0bd812c80531c1c132866500520f440b941a18d5e082a0b9c75509da0bb2014c2650cca115c97f8da10d5a1db40168707064a0c8415c82b7064e0684110802901a2036c0b9822f124e0f443aa84e70c62161c0c9851b0b121e6a0b9c70712220b84865402984420a8415b826505721db497f802d03e605cc48e8029274e37043a9927d249e022c046863d16ba3a1c475417383e6099433284570522088415082b705720c9497f8da10d5a1c1c270892707a21d542768173027e2d745ff4173819a05ca270c70721960b84148822105420adc15c83250d5a07cc5ae8bff12f204fa148c22105420adc132866505720c9497f86ad089207cc383829109c204fc5ff83d10eaa13b45ae44e1840607d40ff83e105420adc15c83190d320a8c84985df0c8613a45ae8bff0f562d22148c29104ca24741e893a6852308840d082a1056e099433284571b421c1c47e829109c20e2c39683d125c633cc2ec84e722ad138619284f68523068415082b705720c9435684f71b4209943328457064a23f406d80d1064e0c8497f84490eda00b438383810dce370486e898d122208bc148422183e60daa0d0c70704ca199427092e2805b40f4110802d26860f7c496811d011a1c1c0d0826f08ae413c1e08d08834300b49a183df125a047404688c10efe23640d048c187be00b40d1892c844340f41ef802d125a02349a1811d0dee368413281a18cca115c09ec2cf006900b60168b0d030e09941ef85e70152075c10482cf033e2c82016cb65005a02a42f383df04ca1ab49d3813c805b2d9411280a90bce0f7c92782210342060c0eb802d033e2652110c2250bce088405483df030a075c2f3924f01520994224820908ee0e1c1df82b708d22ee437c41a1844a179c9278b6504423a640548b6f0342230423b82a108920e1c394909913392dbe11285e7249e02a41ef813d932a04f477848c19d3204fc11285e7249e2d9410d80a90342082423b82a103e62ffc4608b5d96ba36dc68e8e6096bb48ec68e8b5c834302a42f383df0cba09bc0d0891296cb115c3278d9296bb395c33b8e3a814b14a40528b2096b314a484b4b5781d649121eed07d07ba3caa4a0c65d08d917f62f889410bf92d4e3b6820a8f7b00e407187bd1f1e025a5a1c51112992cb637e86ff02592c5e2b5847295d71db45754b118a1619dc90081d10026001481b848895f703ac8de91d089932bec15c829f05560eac7e88ffb099241fa57dcdb70cda19dc6da82a11af92bce2d9860c95db00d42c6902894d31acc3038eba87470e8c534493187c224c24d9c7231365202e38d836d1016445a388c735234e1c445b7426f84de097401a4adf821e3892003c0072409271628489c4959f19dc28593fe9593019c044850323052af617993ee947b36bc6d985b71a9509ce51e84950946358a121c2430eda09ca546c3ad2675271607682f31389229e27d88a694f31ebc41585790a124a943d44a55807e01cc80080eb1f0928f67d4849d1ac100c600d8030946b01840338dac944b1434285906c944707ac3d643e987d200824fac02113b711943334339883e008206ac36b0c1a035419c49d1805e006c13949cf9fe614247fc49c986e2431a4dec60d06d60c34346907c93671a8c3a34245859e0912309c5150c2526762d887651e9d26565dc803504de17122fec5fd1d2125864b0931a8e1f361405387070e5a122c46c834122321c3a462c59f17da167c442844903e60f443b292e50bb2263c6028bff1c2223124c7c52316e125f66988395070d258688893b08cf71c5c33d4555868a15524acc07b006a25c422b82b30cc91d7e3af8da292af050405148ef8be2231630e933f1c71207642c88b68287195c0a1481b8e4e1a8c4ca45538cbe198402d85528f3742446e0472988ae11a42c646b18d6e2fea357ca5f026a2eaa1d1ca8d026a28921c3c6b10a650c161a083f3079a0c121b4c325155505ce0b988ee829f01fc3b6872b029e1abc1b486ab064634641c3893907451b2e291835c88ff10ec23f46af8d564a5a32ac28f1ea9192e0d691b48aab1554564460b859e3b720a7c72b051e1ad47ee890506d1)))) (q (q (ReplayFast.packedGroup 6 0x3fe20d0c3951fee04a47fc84ff0002038430d81e304aa3fbc1258f0b034204a492542918af23fca12ac1291ff2078c1ca8ff70c36038410a821782523fe40f183951fee186c27f87cd10da18043ab929d1ff906661ca8ff702523fe427f80010916038407b80fb01f235f47f38f7f00c2186c0cc824b1fde108c20082f5042e1f3431881e90b56259a125c1e306fa15cc0d0c5ff102e1f5410a4199872a3fdc0948ff901f23dfc30d80f701c23c2c40787d123221942094c00109160e547fb80e10a7a141c7bf855904963fc40d08d7d14aa00fc3c287870f161eec3c987d302523d5c12a8d430b72085471d861901f6164c7f385b3080206647f781170685095612a8e3b049617ec7f8412984963fc424583950a0e06846be8a550f0a208c36280011fee031c09481a91a6a1a0a12ac24b1fe2122c1ca8507034235f452a878510461b147bf80011fee031c0d782911eae3fd409481a90b661b020d0c5071efe03dc71d81a103660952362c1ab04963fc41ca8ff70d8a35f469e85fb1c751b160d581a184963fc4000853d0a0e3dfc2ac83951fee038408080f71fce38ec6a187970fa61b5c7fe8d890341092e125807d1af916d67f38f7f1fde108c519455983c2077c7f7834386fa3c2a148c1b30521092e2838f7f06863c2c0ef806f00c200041ca8ff701c23fcc27e855901f63f9c2da919116c23f9412586c5011202147fa8f570252002a362c00100de141c7bf8ff30ab203ec7f3806106863c2c0ef83951fee13f407085b523222d847f286c507763fba362c06f0a0e3dfc7f9855901f63f9c1ca8ff709fa01844d687850ca10d0e03780610a0e3dfc29e800109160e547fb80e1018e0df409281751fde0d0c0bc8e9f007601cc7f9878509fa156407d800b1fce3fd404489ac8a0f032c06480c70a0d1a0e2d986c11fe914f61ca8ff70a7a13f47f946519afa16d624591d08a7b15cc00083951fee14f42c58ff31e1616d46be882f21c214941de8f568b6b3fcc24580e10196032408080ff1fce3dfc0ef800d05ee1b1c7fe456b83561db40ac453d9fde030c06580c90ad63dfc29e8fe705ea16d471d80ff1afa00e4041848b01c2162c5118f0a8ad73fbc2b9848b01c207842b58d7d02023f9c17a858b1fe60034785456b872a15ac7fb45b5872a3fdc07b80f91afa3dfc2b5c6511fe513ee27d8ff485230a4474f43fb8eba3d5a000c00102023f9c1ca8ff71fe61b5c7fe86df07f63fea12ac1891d3d00062b58e3b072a3fdc7f980010916032c06480c31afa15647bf853d1fce16d412a86c50d063fc2362c48b085e1e8c01c944284ab3f9c7e1825523720262341c4b30cba2da22acce3b1afa00e41ca8ff709fa122c07081650ca21e54420884b0a4e18642c985b301c2031c6948097113e15622b5c48b01ee03e46be8f7f23a215ac3c246518ae6162c4088f0a8ad720ac00080f701f217ec7f88f7f01f63f9c6be83951fee3fcc27e80670916324c36b86df1ffa3fec25986311fde4944334868323d215ac9908ff48c630f8420089ad0846256a2fdc0fb1fce03dc6be83951fee3fcc27e80e10196032495586690dae1b147fe40018b1e00022dac3951fee1b7c7fd458f9ff2031c06480cb072a3fdc30d8f7f0a0f141c71d80ff1afa122c95a45898e5e17ac263456d8b6a2102000cff91fe6000471d856d1efe03fc2c3456d8106019c1ca8ff709fe122c070856d016a48ca2b6c3951fee13fc2b68d7d02023f9c17a82f11fde3f942c488490f2603841df858f0135162624583951fee03842934165891616d2000cff31ff20e547fb80fb1fce00040b282dd8dae3ff20b2c0f71afa0e547fb8ff909160b740b28ff085bb13fc01f8d5a82cb3fd407c8f7f03c603ec7f380f71afa0e547fb80cb019205947f282f1238e22aa0b2c0551fea03e47bf80fb1fce03dc1ca8ff702ca095416d9239048509566be82551f8505960f1806701c21e143c581650fa60c6c10c4001872a3fdc27f848b01c2000444b878e80030e547fb84ff0916038429380f91efe03dc6be83951fee122c070884b2302000407d8fe701ee35f41ca8ff701960bdc1788ffd1fca16242698cf9085a0b7444186690edd162607b8d7d072a3fdc27185888b6b46443d1458f835e3d5a2c4d0011fe10006030884b108e464405a800100e5161e6be856d80720e547fb84ff0916356a2acce9f05223fd2245c3951fee038413f8ff3020203dc07f806709fa12647f38e3b1efe3fec041848b0f260fec7fe82f70aab1e7428dc1df09c10fee0808fe700ce0e547fb84fd01fe3dfc07b8e3b0106122c3c889ad1fde0fec6c48ff889c305fc78543fb81fe3dfc0f183fa891702641598fc287f703dc71d808301fe3dfc0808fe7072a3fdc27e806701c206240bf8e9f1e1606cc0878d550f2a1e443cb87b3135a1f4c44687a91fde084c1b293e11ff10e5607e81031c7635f4926810301fa38ec07087870f2621f46be4291835606bc7ab811d0b6909063c3822f8f2634a2110c1e303c2077c7fc8fef1e16162c4a441a1a42a3fba0c1ca7902f705e47854173877e3f920b8c58b1e1505b6626875480bf1a8c02f416986d641fa0b1c265014504b64b889890b89017e39387050c06193423487290e06156412088ae80530f4413280290cce1c1c3aa84ed02e6139c9d38cf300be11a46c386f702c6) (ReplayFast.packedGroup 6 0x10ec7fa843f246e00042d686190da61b7c7fe8fe706160aac06f821f1efe03cc330849909fa181c33485270c7233f2094c04f1ff63fdc36986df1ffa3f9c1558df106d504760228e9f040207dc0fe8f0b1efe3d5c0d6880e823706346be4117a0024764453406984be0562022c045031235f430c8ff300d23fdc13f84fd01de149c11c884a80d3045c7f9804500d2062408d8ff10ade090c1e78aba8237011431e8f7f0c563fe40c48d7d01d63fcc24b803f00e6060c3c241178b560112034c0691c760734022811700d238ec0e38f7f037e3d5c0ee81ab008a18647fb80f3042a1f448c881891afa09fc8e840ff89c613ec2934069835606246be80691efe03fc7fb827f038503fe07f8f570382011408bcc931a0903fe0348f7f031235f402286190c121f448c887b30f4609fc022862b1ff205e47858ff3022e1ea2034c189035601140dd8f5700d205dc78540698c7a367c6be878504fe1e8a022c11b0922059416d8ff1066e01a40d580ff09be38ec022888f025103fe0b280ff066d01a619b8165000201a426f868a80d3046c034807f1af901a608d8165096e38ec034811d1eae046c24887a30f0e1e4c07182db1fe2011404b81af049501a603481550eda26ba19bc17902ca046c25b8f0b1fea0b6c7f881891afa3fcc28188b91fe6018c2b98579066e3fe219dc511246e018c00080eb03be01d43c287bb107a0bbc06f81fd26c63d5a19bc16502363fcc28182db1fe206246be803f1ff6022424883370f0a20ac67e8669075625247f781871efe26b49508fe6866f01dc6be42db82ca12bc08d416190561ebc243801102c1070e079803924d5066607985d682cb3fcc0c38f7f02f23c2c0ef81891afa01847fb80f30236167424884fd102215e47fc816509663fec91b81c31eae021411c879523060cdc7f382db03310cde000815d05ea3ff42068fee85b7062408d816509663fec2d782c305be11ec22e8255813e2aaa11cd1f51af9070e7fd8d7d0236124419481fd1fea47d40bdd23700022b2417780df0137146404d416582f23c2c0c38f7f1fee06246be88110af23fe427e80f3023616740008ff1097e00fc800842f25561a643c2878723221ebc3c992951c7605947ab81bf03860ca4277868a82cb20442bb857d03be01840798085022e457c3b583370c922244961880924f20db208dc24b031235f4075811b1fe200fc7f993c9085e511208fc42f089d046e0008165219e08e408f845702ca139c26d806902f605e47858001031235f42d8811b1fe60164223812f19263fe42bc8b5b093a3fec32e86a30e821cfc32b87550a76144c86e8ffd086609543fb824f0772173a12ac701065e0cf42e58f670a91047e7f9823902ca136c7fa843509d238ec273806902f605e478581891afa16c408d8059192609b408f8ff90af22d6c24e8ffb0e821cfc3aa91e706ae05640d581c10f7a3d5a08fc11f02cb01a40bd81871efe05e478581df031235f47f98ff704fe20442bc8ff916d23fcc7fb80eb0b62095432e86a31f864a443c28787232220ac3c981651fea4c841948e3b11d23d5a0b2cac919fa1aec0b24239831235f4034817b030e3dfc07581791e1616c47f9806700b2111c0978c93237e10b421d8ff50112140c2998ff704fe20442bc857d0aee3fe45a7856910a2441c12a89410e7e3f0c210803d25220cbc3c287870dda208c11c876b022e16ec26342559ff61b7c3698fe723ee3ff20bdcff30ae606246be817b030e05e47bf8f0b102214cc7fb417b9fe635f40bd82431fed092e0c38f7e848735f42748e3b09b63fd42818435249a085e3c281a19046130a0bdc5731fe6061c7bf881102f5047e00090ce8237046c785811d1eae047c2b985250f621e4c03490ed1fe6061c0c48f7f1afa03ac4088ff709d206669478e3a823f01a4018811f1fe6324c2d881891afa066484886570cb60b0a0ccc73f1ff61274186816586d63ff208fc11f00d2324c3268e1d21221c8c2d84129831235f207fc0010a1e14e207cc5110a7101a60c38f7f0aba06242b78d7d1fe24f24075803f00e63fcc3c3882700d103de0be8f0a81371b4c7fe4001813638ec07b8d7d01f63f9c0948ff90a0e3dfc1ca8ff70916038407c80011fc903e603081e309fe2d848c891d08003026c71d80f71afa018407d8fe702523fe42838f7f03c60e547fb861b09fe000437f86fb0e0203846498df907763d5c7f78085080234ca063c2db0485026e0948ff90a0e3dfc1ca8ff70c3613fc24580e10a4e21243c9809b01fe3a7c2838f7f01f2031c0d581af07f503fe1ca8ff702523fe42838f7f0c3613fc24580e1008206cc7d3809681f316cc0cc81651eae03e471d81af03623dfc74f80ff020a068402b82bc834300042d9819902ca3d5c07c8e3b03623a7c08f8129090615aa07cc129000216cc0b284831eae06640d580f91efe06b474f811f06764aca0b2c3951fee04a47fc84ff00020ef47f783c103de3f940b28e3b01ee03ec07c8d7d1fce3dfc497861b08021f4c34f416580020ef47f783c11fca04a47fc81ef072a3fdc27f80e103423f9c0808d7d00c205949b241a180020f047f28087077a3fbc17d81291ff207bc1ca8ff701c206846be80ff1efe186c10b812a83430e547fb81291ff213fc245803926e906660cc81290b1d06660d08f7f01fe066471d81290b0e)) (q (ReplayFast.packedGroup 6 0x3a7c02484350a06019c0448001022206b40208e3b0dbe1b4c0088fe71ffa3f0c185840d0b0a3fbc4128d570ece3f94118801f85b20b4a008c6df05563f9a006c9550c19002e0068e3b00223dfc0228e9f03660104287800b1fe2012400f81651afa4f24447400d9fe600447bf809309be3fdc0228e9f00163fc40068f57010a077407380e9017a02b4048800105de037c1018fef05f60bd47f382d911920b4a074c0450022003404984e50bdd039e24984fd085e019c0798049107a2094227400d817a02b404984df1fee002c7f8849309fa00447bf80f309ca02440008c9303fa037c17780e7038a1d5431683290ae6162c78581df0019039e0568001012202f40fe80df05de171c04984df1fee002c7f8849309fa00447bf80f30cea3c2c0ef9209001902f604984df1fee002c7f8849309fa00447bf80f31ff2186c293884b0332460405e8d7c815b024c26f8ff700163fc424984fd00223dfc07980451d3e14542658ff901ce078c30d82150a4e06ac0d688471eae29e47398f0a812700447bf800b1fe2011474f800101263fdc07980e901b613e428a85171fe63fe40738ffd03c6186c10a81ab035a1f5c0568f571afa006c80092ab03521e142d9886d0d6e1802074c0931fee00447bf800b1fe2011474f80e901ee15cc2c58ff31e1613f42499259023b438c8fe40f79fe603a4008804501ee35f43eb8e8b023a189c1c685c707ed047607b8d7d1d161f5c0748011008a0ca41c685db09a903de0498ff700163fc407480111efe011474f90010f0a1eec07b86190652046e9168f5681ef024c7fb800b1fe240043c587d309fa019c07480111efe03cc04880451d3e000408e80df05de03dc7ab85c709a903de04281dd035a2d5a074c0111efe024c7fb80f300163fc47fc84ff03c6186c073821503561f5c6be84a10332149a073cff300163fc43e89191200235f48c08ff9017b05543f740938022007c7bf40118002004471d80930a1e137c0e640939fee3fcc07b84fd012602f40058ff1031a35f480087850f5e4644077806100021ea47fc862f06520dcc7ab82ef010a07948c140bd808a3a7c08780f68127002c7f880930f0a400408d40938ae6002c7f8882b0fde3fca008c18d0022024c6be80e31afa15cc0058ff1008a3a7c7f993c91aa61e1441587af24b202f44e7910902e10046005818d279201140058e9f00223d5c0d8818d1afa3fc4024888e8023020c0058ff1008a3a7c0be8f0b021e09c47fc81ed0022072c1778ff3139e1ea42bc87b90f3e20d407180e724b235f47f3849505723fea008c17d1e1609c47fc80451d3e043c0058ff11fee3fcc24984fd001f1ea42bc87b9106a4962005c0451d3e002c71d80111fe6003c7fb804101d206cc0d88f7f1eae06346be827f1aa61e140be8f0b14f209c47fc400f8a1e12bc0f4400b8876138c02a800f0016169c23a400b801e12cc00084e3272e2ee4005811f00aa000427180ad0a2a40fc7c6411f89c63eaa010c5172381003e02a800109c602b49cb843b08de3d3c0078ff70a1e18ec29a400f8002138c9cb8055015a10ec23784710aba011474f80211afa00ec0d58ff30122126c07780730f0e45343ec813b021a003c13782531f85008602a800109c64e5c21d84b5031a11bc2388f7f0b4616a40f98265003e00841c88ff68083047c6be80451d3e010413f888e823f047c7fb80451d3e06347bf817f1e163fcc27e819b1fea070c00881a08387077c2ba41a181223fdc07486190c363fe428a83291eae065e03180451d3e0104000809722d2065c177894d1fdd066e27e80e9008210d404b81a10f21047e7fb8ff1023e05862498ff2823f3fdc7f880451d3e01047f98d430f2a20a408f40118ae60244000808302c2124425a84af09663fcc6be8a351fee3fec07787a309fa1e144158487091a00441d5822f0a2e3c2c2c58ff903863dfc0cd921e82c305847fb850f03d3136c00f92251efd05860f48d7d0b2e05820f4c1f7038607a47bf41c3808a3a7c0d981c283d315cc7f981f701d2011474f804100e613f43c2882b090e004411780f68337066c17781e91fdd08be41790e10122011474f80011022403c3d48f7f1fde3fe41b9840d06123ff410fc6d71fcd05869908e3b03ee3fcc27e8573008a3a7c0c6817f1efe3c2c69481df02c21e420fbc51d0ae6011474f849104fe18140c68e3b1efe05fc6948f0b0f2a1ecc8fe41cd8c7a14e20e3c0451d3e147478581df037634a42ba87911046089c44f8ff283833c2c7f985a5248106ee0228e9f030747f411787b082cb12e40228e9f0002137c0b28e3b0f2e03940d987d3030614ea0d7d1fd1e15007e2878001003e35f425c8536803f143c0228e9f000203ac0bb878b0fa606bc0d581b31c7602b400f84d2835f143c000853903071864315821503c63fe20bbc04516ce3a7a0b2c0451d3e137c094cd291c75041e0789214811f0004047840d1ff2011474f81070a263dfc14080f103c63d5c0d685b7042a2784364409b9fee026c15c8fe701ea0acc0278ff309fa18645ad81551ff204a40b281770cd21a9c239842d0a4e18e424441778c3249447f787a11fce03d47e184fd1fca08d429382f510921fb416441659fce0b747fb41299fce3fdc28c82dc81373fdc7f98ffb09322d6c094815501363fe20aac57909c104a67fb8ffb0252) (q (ReplayFast.packedGroup 6 0x11474f80010fa2085410c81ab035a0c6c0558d9d1eae3f9c16c82df024639cc03593fd0b95026e00f80411c7601d47f880111fee186c07981e3008a3a7c04d8fe7015a1ec43d987d90fa208540d5823722fa3f947e18235246102b60228e9f021e02b4008409b808a3a7c0878011003e3fdc30d80f303c60c6c10c87d11fe61ecc3d4407580ea007c0208e3b00223fdc30d800b1fea14140f180451d3e10c408b8d7d02c21db4024844701e6149c425884d10521f4c2268215026a06ac5688abe80eb3fcc248809b00ea3fc204dc00b1fea10d4008801f1fee186c0798505022e149c6be884b015e460422d40758922007c0208e3b00223fdc30d80f303c6000425a82390fa2212c03a8214811f01840748f0a803f007c04d801103c6002c7fa80451d3e3fcc0478ac9017a1ecc05940bd803e011474f809b1fe2012400881e300163fd40478ac923024644039872f015e35f205ccf8f098d02ce9e4817f02aa06ba047c09b1fe2002c7fa80110a0a011474f80eb01e235f47f3817f05723c2c7fd810f092a003a00fc08f1afa007c7f980af82aa0042047c09b1fe200447f980b305de002c7fa8505255619a494f80ae803f02cc0228e9f01363fc4024800b1fea007c6be8ff327921e2200fc4e101720bbc0058ff501363fc421880451d3e012400881e30112043c8fe9249017a35f40dd8e3b003e023c7f3401f84620aac7e18235003e3f92047c00b1fea000417a82f105ee3fbc7f28ffd011e144c30c927e817b43843c581768137039c78580451d3e004414891fd0f661f4404d80ff0166203c30c80bd092206ec71d84e90a6503fe00880e71e160a440228e9f021e02f4248800b1fea14140f1808919261e7c07280eb1c7635f402684e91a3e19ba073c00b1fea004428281e30112011474f817f1afa00ec07580e71eae07e48bb808d00020bbc06f85131ffa0c0c17e81731fdd039e6be80451d3e002c7fa8a17002102f604d80bd01ce03a60bf8d7c81cf002c7fa80110a0a078c0228e9f007603ac03987850f1620ac41187d3042a3fcc21a8588817b00440228e9f1e1602f46be803b01d601cc3c28a791fe502f605e84af00163fd40e38e3b09d207045ad85990a6502f6008800b1fea011474f81110b6e1ddc3648d7d0f7e1ecc0bf8f0b015b1ea47f9409b808a3a7c0d581b30e4a38ea03ac1ab01fe4b02008cff91fe601d40088ff7008209fc24c8e3b0a363fec15c8fe701363fbc41d82dc8137148c49b40119ff20044049c00123c901d67fc8011008a3a7c00080ad013635f401d80eb00e61e1c3c980750a2218ac29a84e9025101d60228e9f1ff2026c6be803b01d601cc3c287bb1fe6010471d80931e16077c03a80bc81273fe405680411c760154045801101262d6c7f9800b1fea140c21a80451d3e026c6be803b01d601cc3c2882b09121c7403380890002324c10080bd03ba15640f08f571fde048c9a6840d07023ff48f38673006a08c43b38113022a488c2a340bd8116002c7fa8503086a20ac24480670112000441e82ef01be1464057c6bb1ff9026e056809300223fcc0228e9f00de02f47fb809b015e06b47ab81fd00163fd430686150b66146444f80e70b85026e2d1809a815f02f40208e3b1fee03cc00880ad0a3601bc049800b1fea3fcc21a8205015e3d5c0fe80e90a323ff436b8fe7057213247fd8cfd230205ea074c08b01e6002c7fa84350a06019c04480010c1e037c2d982ef0c4502be045800102fe013c022819501d24b04057838d04f6177487685b111b228b2074cff7008a3a7c785810f000201bc0058ff50a06019c27680e9040e046c073883b1fde16d46ab919f1fc9046e51c80f783e62da2074c195008a17ba073c00b1fea10d47fe84c9043d01060228e9f0366010205ec001015a05fc785801100163fd47f98503040a011474f85110c5614d42748e3b01ca06cc0e38197032a073c46940ad8022002c7fa8ff3086a140c7f880bd0912039c07480ad01d603c47f3886f099102b6074851100163fd47f98503086a3fc405687cf0f621e1c0228e9f0092019c044800100e635f428d879d05de05fc785810f02be03dc04580df168607f47f78f5707c6463a07bc00101d214440228e9f1fe201240058ff51fe6140c21a801101ce02b43c380731afa05fc78585351c7613d40d981c70bce234c0cb40e980163fd47f98503086a3fc40568787017a1224033820501123fdc52a80f31afa155433482ef0d764ca47fe40e79fe2002c7fa8ff30a06011474f86190c563fdc07981170a4e35f4424884d0f261f4c6948e3b15a206ac0bf880f1e1502f60058ff51fe610d441680ad904e011474f8049089d024e7f9800b1fea01140568e9e80233fcc0058ff5008a3a7c24880930b560044056c5730b161cbc08e8f0a812712440058ff51fe610d42818067008a3a7c00084af096a12cc7fb8d7d1ff603cc01d8073246e08e43c287bf105612241d5840d1fde07849b28fe5121201d60fe811a8023002c7fa8ff30a06019c04480451d3e00047f880110a2212e425b8d7d1ff603ac9558075246e0eac3c28221107a0bbc06f81fd04023d5c78581ad067500467f8800b1fea3fdc00884bd1afa40043c2882315e61b02008cff11fee3fcc7fd84bf00223d5c0fe923700021b7c3698fe7115a3ff2008d23700163fd47fb80f3008a) (ReplayFast.packedGroup 6 0x21ac3e581bd0036269c96d81ad219a237200dc3b10ec2167c2d481bb079a219c43b8085003626ec1758eec803717ac2a287610b3e16bc2d481bb10d60f343e5886910c2021404480831c364b6c22381c1140e44b446889911ea2006a0e0c7050c062394866899e837b06ec43488611246246448f85eb288224a44d98a068377021404492cd216a269a0d8c1af13e6275c4fb8305129606c42cf89c283631c6c04280890a8a17dc2e0886910aa21842d785a90afe260c5cf848121de281c223860313d106be508876d0ec21c140d78d07037a176446b41af879a1d846838ec90bb2246c4c98085010604d496d87c710aa44bc0d6c59f132d06a605483871a61068608483868337226c3ff819986aa082a0cbc397261505ee819905308023e6a0bbcbf9172600b4558417398861d520b8c0c9238505a63258e30828b148c477411584e6045209dcaef2215041e0f08106824710f458b40e387a616fa069c70909b102764ae83e880f33654091402b805e00aa028c05106b5016601e9176803f46ec4f8401b876204ea009caf716d2006c009805916e2007c53e81f308ca111c1b887111136214c3ff8b551e2e28ea02cc01b003e00b453e404d87a644c451b8f8a803f29f413280a316e1004e5b48af700b2193400d830d06d601e433380d300260a9c1528db720ce3f4c076804b00e61e1c413844f085e41c2009cb690026038c15d801f1fa62af44618e610116013404e40e39aee37446c68abd00961f84413844f085e376a009c0ed002640247e3804b00e61e1c413844f085e404a009c2f301c63f6401f801306b1038e01e84851579034e34c8b690c9a034c15b82bb054a3f2c6d38fed01c6222444e871116e1038e11d86e081a71a6437b903b054208a42f083e101a61c446e988a51c322caa069cb75165203a45ff40798c9a0dac186801b04ca196403c80d320fe40ec1b88295066a2ffa069c2a9052e41441b8904917fd01e61b5830d01a60abc14b8a7f06e21c4484f8deb2042226c01f835905e61ffc3c2914900f1034e83f837114fd01665b486650cbe1a9c15682b105360acc186836b000236dc81d9067007e0d6417980138f0a1e1c8ae882704fa004c227401b873e206c356875f061a05a40b88667003616544bb89db028a26f200dc0d31b461ab40b886610dfa199c1cf83410e9a44c440d830d02d20dac3a587270ebe0d2c02c801b21da00b40718d750b3e0fbc12c89bc81c7368c35681710cce1d7c1cf83410e9a44c440d830d06d605a433080590b3e059c1a489bc80b3111c7e988d912da00dc02a8059009e398475e8db7069a038c4f68b4e81a7368c35681710cc2199c1cf83410e9a44c440d830d02d23dec39383050ebe0d2c0138f1107f205cc06988d924f625b402783c9058619041bf819281a7034c2cf89bc82e70c340b4859512ee034c4de417184ca29f20b2c3710e71058e128812f12ba0ce2014c2650052028a0b0c39723f1055658a8beb07ca2cfa09ec32513820994465407590a6219c03a413b8ec24e7a094c32505ce0f5c1ff83051e7621944a883f3072e0b341b584250852108c6ee876303e204a4442813b0882027c35280a70e6a04f444d84490a5201fc4bd886702c20554228845e82ab06540aa84b3154905867e9903b20b611646db415588664b345ea413d872e22142d8413b86d6253c7e9903b20b60bd44908db700fe16c2094c36b0b4e04a422085330722253c83c412982821acc0c682c68247178c56a411f873a332a08ec4b70d65046e611811999be125c66a40e381c649a46a941159f6e3ebc24b8d6a82274bfc05140ff890241c207cc02f1f5903a638b8f5881cf193c33240d3805e27e205ec3ab17bd02ce3aa86f5078502c61e882ed067e029c09e40af903a3e4a056c02d02c502ae383802d004e268c09f83410a621342049cba3155202ac3b680ad06e2024c5df876d04162aa4055876d015a04bc6e68a5706e21c4c39a83df015214fc9a1822517c502b655a8afd160637346e48a2f217e04bc1ef80a90a7e4d0c1128b128127399c04940ab82322aa43b6808f13cd026e09a8a4e812720cc569408f87ae088c2f380a901a6075203ac543045501ae5728ae8809303b49a8803d23d901161f28f588083177c2204011803e218c19a400f9bca4162005c0c906161a3a000c0111efe05f400f8f0b1fe6002c7fa80451d3e35f401d8001001e0104397400f808a3a7c785810f00163fd47f984350a06124413f80931ff21ea43d8883f098500060078d7d1e163fcc0088f7f0ae615e47fc80010922434413f4001808a3a7c01d800b1fea3fcc21a850300023fdc077821700e500067f980111efe002c7fa90d7000216cc274889f0ada38ea007c0451d3e35f401d8f0b021e002c7fa8ff30a0600447bf8ff12792003c0248ff90ae601ac7fb90d70b66227c420919100ed01ae0058ff520021e144119394800300447bf862f000203e2024c04924b20106418883521c21e3c0589108803f00440c68f7e80230044031808e8023004400f8ff701e6002c7fa850503c602240228e9f008234ac8c18ff300d609fc78580af2831010604d8f0b008201ae00f8ff300d605fc13f406b80163fd421a91912302007c7fb80f3008a3a7c22d80af218635f2020c01f008238ec03a8ff100aa022c0088ff70c3603cc0f185e90016))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a028c0db00161d3c37886ef0de619a43498f69052a049c28c83790b96010c6108cef19ba322c67583a919c901161d6832b064a0c8c1ff800b0e9e1d443a486f3119e076c10e8427048e49bc0fd81930b9a010c63b8c2118d22bec92981ab00a230da021c7070241002e005829d0542332c0218c15198612742ce80128017010c0fc86f10dde08ac009800b01a2036c12f8693056e055a005c00b0dea1d440229131119d011637881f90456004c021800b075a16645718156808709c40fc400b8dea1d44059888b00160adc66381f900161aac00982b9056e011460a400b81660d8c06781f90cd215cc378826f00160cb408080fb1b2e0a7414a8cc7182a30bc63f8cc30086353a005c6f10dde0374005426f86c6033c37886ef0212049c862832c816702cc1378273040607fc21b427386420ff2059c0b303f21bc437782b7053a1a4a059c1f90e9e1d443a480b305b230bc1388d1d182909c637886ef053e0ae4349426f83f21bd41478d0284bf1bc437781270d2d09761b5894f199907e60fc87050e0e0ae415b82ad0d6615cc63f8c15007a12dc2598cc3198e1edc66041f98e0e1c140fc83690b321c1438388f90e0a1c240fc83190e0e1c2c6658ba315d22f945a2839d163a385452c870502ed092e0c08c5e849308cc93b929083f3027c1b58cf10e0e2fcc38386b082af305407bccc7008b126c661401396d2004c07b80450eda055c56040f7808a206c0fc404583f201144858b2716e62bdc02281f901ee29ec4b98251048a1db45314245881e1b447b740f781ee01165b6801394fa004c12281f880272d4c009804514fa09243ff81f916a22da457b8a3b1c864a0c2328b54849322c40098b7315ee27645934045808a004e1b2876d0026082a022cb730e2e29f43348af70eda082c0fc830d008a2c9c122c13d16d10116207804504a20c6423b8b50842f077c00441f996e2085c53e8b5316d22d440fc8157027d058e8a281631355085e53e8b6916e21db41228af702ca226c3ff8b51005a28ec11c8b550b2e01e4097819904a2085a122c76d0416027c8a289ab16a20944097802d083e28ec11c8b54833f07b42bc819e84871db411ccf330415017e02f8a66846f1db453241af8c92191c3ee81ae84631c7c3fe8d0a8287294c0a18bd0845f2a7420c8a8a84571aac6cb4229a3ce2352110c251158e3c1458d421f813e110412891451635086e1058f0514e1086611981ac83eb07d480c40cd819a034430a4217828216c20a1c1350275044e4fa81430225085612e824483f3177c17141f783720d9a0f8c6f10e0e462a004c009249107a60048ace80b3002402c406d801201b20f2c009184907760048f7883ab002426641cf80121f9a062c0090189073600489ac82bb00240ae40b5801202d205fc009017d072e0049176838f00243d641c38012515a0e0c009213906f600493fe837700246a841b980121daa060c009018106de004883c836300248c141af80121dca0d6c00922f50686004916c833f00248c6419d801222a20c2c0090fe5055e1b2801282a741944fe906e828f0a4c85b82490d2904a627b824681af200c94140a597363ccc525409d949a3ccc5ce408994de28744d581350b4e2a1a043c2650139021613289568107028c3bf81530225020604f8bf880bf3c14535401fa0f619c48364009803e002439c809f0011007e4ff890d16a6226c3e280850106007c47892db037204bc4da80791341007e01689a08037099409440098012006c00f88fa8037284400f80a50036241c96b87cb10fe083c2d78ecb11fd007e00f801b00be02940408087173d02064eb8a11010a022404192cd10d61f2c96d81b906c2082a00fc01f11e2002402f8a11010a0224041808113c625d410781b70a8615144dd859513a502063b6805f010a022404092d70f86441c2de89dc8103017c5088009010a0224041891512c616f443587cb0101017e02f8a14814b007c47840878b522842040d2db0b52257a02fc9a1001225bc50885d9003e0f44755808700be23c44f7820f25ae1f0c3e587c9218221fc40f87590c7e188202fc7170e36281c508808112a6017c4ff40878bb2284400f83d11d5623c44f7820f25ae17c43e589cd10fe166c765898a803f28442d6802701ae06b44d08147010e184c00f4087833a086c499401f835a26841ef85e7003e24cc0eb808501060614711401f93421c1486681ad0106021c00f83bf0e86392200fc60b033e06b406b89a1028e00b42f380a50192037441b801f04120ba445e899b02ae06a2052c19f035a035c4d08705219a020405281a11a622c84027859f0766020c3a08e5d07b61a320d0c081033e02940a385e70e0a433426d850f11ee14bc13081a108ee0ba402b83c112263a5c2e48d091ee61c8c39d873d0d0d051e04080890106021c9d98e4d0fd60b340ce83bf23322d647328e6f0c2239b43ab8a1481af06b41ef8081010a020c04385db0346035c3f581d51c420b3c16681af0d9e1dec0a384cf21b906be2ed83df03460754265877a835b02a44d040098012006e2d68a10801306bc0d88a110eda006c49285a9135216bc4bf859f137e0ec43b087050106021c4f1860d0be221644cc88b7233a0f841e68305219a109421389b7128e237c0be814d026a0024756401b8b5216bc1d8859f0ec21c1404280830376) (ReplayFast.packedGroup 6 0x2c02187070e1211b427482ed155101ae021800b0e0e1c2463e8c8d190212dc17a8013190a125c641846d09b613a46438c290a0601ac629817d11c20784635406b801631f417a81eb11c10116021806b00da308c646803d19a218f463c8cdf008a01da035c06b00860344299898709224a7c421807281a3010c00587070ea21c1406d82ed09d2034400986b302350346035836b0086124425b80738016308c65d8c8d19a233bc67880ed007a0bd40f7850d038d01ae37a8751226217a4021800b00d600fc0368cd5184632ec6468cd101da0bd406890d10c66124403987850f0e464441588230f26026461c877d19ce337c56487df19fa227c0f581e70e3a391a068c06d1846010c668806b007e01dc63c40b9801632ec9148cd080ef002c65d80ed00a201cc3c687fb245101b63838705023900fe01f8c190096303a035c7070e0a01ac25886b280d7010c0058c23197632346688cdf01da00f402290d1082a18cc248898700e613a43c388b518710116611803d001632ec17a874f0e0e1d443a4870918f20784022850319ce40bc21d84db18720d7c085816c808b308c0058cbb01da072a021c043052e1bbc15886f10d261c140228bff06d64abc95c40458086011414b86ef05621bc402d869300ee111c00587070e12027c1b58cdf19ce308c65d8ca119e244dc281843501da19dc219876909223004236889b09d2214c61c84190172344a022c7070de21bbc0688699022e01140358693088501ae0688045022e094438286990e0e1bc4377870b0d263c14035404580860e7408b80450202034434c806d09221c1c37886ef0e0a1c2c0c0818f0d2601ac3d381350232041c6b241198e0e1c1458e4117852e010a022c043052e010c0c080d100da011434c84910016324464b8c1118aa325445d87851056046464c8a79068e327c9288ca2808b0404068869900da1bc437781170d26002c62b82f3181600ec248870518ba19c49428bff008a08f41b741198de21bbc349411781a21a6437886ef0d260404068806d0922010c12887070e0a1c2c03587a7031e16742d5811717fe2f0c1348ecf17c1045e338866b1836334c63a855f046217d2080c043052e040408841078016041c62b8c6f156e3242083c0ed11761e2c3e9810718a2217463641118016062c0c08c09188230fc6228e17187904060218d0f0086040414b806d0922002c0889251031631246208c3f189e03b447141118086034414b800b031631246208c3f138a312a080c0d100861a6408840d180da1244021874f0ea21d240688101031605b41258cdf0222045c14b8ca0822f002c65d80ed21861e1453c8cef0f5e043c588929b19e2494466841118de21bbc20b41018562010a068c0430562308a036c04300260ac403640778e0e1c2421d84db08e9010e0218c15198201dc14d8ccb19861274257801280ef010c6608c1500161c2416284b101a22502022c2f305060d62021c00b00860b1460a8cc3092e12dc00940438536005e0058cad0db6332a005c017008a1a6400587070de21bbc3828042802f005c03b4045802e011203bc29f053a305200bc077056e330c03b82b70016004c24d8cc70016004c24b8077056e005c8d5812717ea034668e80c3998213a4617407780de002c00987070e1201442368077235202ce2748d1d187101de3838709001611b400984a5093a336c2748d1d186501460378051023100fe01f803d190501b608d805180a218a460d4051892a127460c40458202308c15a8cca80871a4c303401780161c24383874f00322404068800b0e121c1c3a78019246e030c0098751274e14dc15682ab2351002e00587510dea44c2005c0510542005c02180510922002c3a887490e0a1c24036807f056e109c2d58045124e12dc60a8c71000233046618cc71622333492885171992331430d811680db1aac028401780a20ab4150807f056e010c248800b0e0a1c242d58927096e01dc059801718e2000460a8c7f197e330c66381e109fa073a00bc00b18e2000460a8c7f1982330c6638233085e005c27e88b900da33340868d2302ea033e664857918b102ce3a786ef0dea1d443a4836523420e2c6388001182a31fc6608cc302f203ac1198249085e05cc17c806d194e04441df8c6480ef02cc03b820103fa000463f8c65197e352462c40b380fe12440ff80b280ef033c66440438086014424882b700fe1aac15082ad182a000463f8233007a01dc3c2915d023e32fc49a817d18b1047e0fa836527de0dac1808ccc808708b410e86ef08261074028849100161d3c37a86f3197e12f460a82a1055a46840008c7f046600f403b878522ba24d462c934d04b218340218cc882030adc15c8c1481f71d3c3a88749184631e461c8ccb1a72062c0d9816c80a3014407d813f013e047a07dc7070e0a2fe206dc7071551033e38386f50ea20f140d281208167080c0fd874f0de6173438287090e1630546388c591992319466380eb23a2186c3c2878b04162e7c3d787c122be14940d58dcd0285014603f849100a216ac02240518b560eb4665807f0e0e1c14028814f06e22ffc661866d06d63332028c0db06560c94191800b0e9e1c1c3798051016623dc20585cb02423322059cc150922331c1d2878501b6332c66184bf016600bc0ba8c590da629e46668519199102ce383870b1272)) (q (ReplayFast.packedGroup 6 0x11403882c10d5600fc0299155239e1e1c3ec878500c20124021803d04a608cc36e8c9c80870c6c6358c8908021b5c05a804280e301ac01f804905621b6c36e8cec80d700fc02486dd198d014e024803f0dba307a028c049008a00fc00587070dde1c142488051183e304407a82f300a6306403582c1057a303c35982330cd2422420887e10fd21f8c8a58c07107e20d48178c1b03e2307427e84351592227c24785f9184236240c08c1703aa302a035c051007e307c60d8499208d014e01f8051183e124c60d4051807e014c2488cdb093a33b402882b1198d01463838705007e33b43598669008a32740059155009201446444053808a126c64c849b00a624ec1588cc280a701242488045007e002c383870505821acc059866900164554028d3812255012601f800b196e304c02480510016062c6564051807e002c65b8c1322aa014c616806b0f0e1e4c0288cac80a7002c620805300e21c1c3828709202e2e92038c03f001632dc6098045192245540058cad035600ec0358787229a1d3c3a8818118ae21740878caf0272063c7758c6f077e17d46a38ca5285a0be43ed40538016304c01f8cb722aa01ac3c2915d008a324438380710d320b04029869b2086031c6524071801632b465d82b1047631f2035d1cf0016012624d8cb2808b002c01f8045009201ac6768081052e1d4403b807105c9020601f8049198d01ae1528cc6809301ac022804900e30e7485b404980d60a9400580450ea20124172807100ef1c1c382825480e3002c65d86d706d633c2035c00b0dba32b2024c045052e0a6c665809f0e0a0972022c04500e200fc04a800b007e012403580450cd21d446768cdf23520204665829700ed012601f8091051201ac02287070e1602548d480811272323433f80491955025635582a5012902ce8ca8c88812b03dc0094091808a01c2040d1a9097e004a03bc2ed191a40bc01e835919ce483c8f4406b808a00fc0058cbb196e304c659849b0d56004a022c00b008a00fc36c8cb680a3002c0c5818f188234a463740458cd2011436f803f0d32336c24e8013097e002c8aa8051007a4a443c0878719c61e4c8178099186901466448297198d011601f86df183d010e6478c8124a2322a01fc03f0e0a1c1c040403f8086002c0228051092212bc25b803f19aa308c65d8cdf06b21e14415806b0ae627ac92c86690a12142c677925119e101ae0288491096e308c02184af007e002c65d83590f0a20ac0768cdf008a01ac31589490f4a33c44718ca1062610545a180fd01f501ae25b8cdf095e3354217849119de1424243857918be0604665405180d6004c022804300161c1c382870900ee1acc1ba82c1110e00cc0284077812201dc2f4806b00e6010c0058669012a02cc63f8c71195a333401e80eb03c60bdc51281ca816701cc00582a5030202cc63e8c6f197a324462b850d226e0672059c06101da02cc6358c8f18f6078c286815d23e206f2059c0b30a1a14146518ce9082234ec61d40b381da02cc6368c5103da070a059c0ed03c6070c6518c5505ee067204ac00b1976323463c82c719e2060417b850d033a317a048c077008a01ac021800b0a26490c1c980910a26490c2f486ef0e0a1c24379868508720e740c08513248619a418b807300161bd43a8893f07fa224c1df81db0eb602540598c8518ea326466c850503b902ce07685090166314c0e18c54816714242bc81c11936282c6304095801632cc62b8c63141632d2048c0130e0e1c2402880b308d901de022806b0086024403b80450086002c38387050192037418783130a760b0431586b3193e32a433482ca8123010c005837523260e7415e407780e6002c383870500ee02446778c8b19721acc1528669193e44ac8ae87851e81024610183ad07f901de0058df3199201b610183fc80d701cc022804318463034035862b184201b40f187070e0a308c35986690086303c0058c13182210440ee8c070a0a34ec60e406b981a1c1c38286b30cd2303c0058c130e1216c42b9806b1816077c03682bd1822062c8958c0913721f92035c00b030205bc6f982bd06261372022c06b184612dc022807382fa01ca022c06b184612dc0218c0f182e002c60980450cd230340f08071182210440ee8c0709f203f469d853b183a18ac2828c2080e3308c036c2a5182901ae022866900161bc4377806b00da124425784b70d26337c7b48cd519760c5421780ed25221e143c6882b0ff6122467e850919ce33bc0488415017231e2036c06d00d6010c00582c7031e002c65d8cd105ea31e4200892080db01ac0228669008601b4038807300ee18643158193054a044404a80ed1e821e143c5915d0fa644ac64f8c6d192a07bc0954095801632bc6378c910176315a03bc0730e0a1c242d881930ae60a940888077219e10da03bc03d0016038407e92050f0a1e1c3d7915d0f2601dc657900f18ad01de8958099185501ce382870921a218f421b85b080e3061c005801303160e4c0388497198501c60058073196601c46694073801601cc6578c6f197a315c2858303033901ce0308f410f0a01c46678c7319ae142c0e640718e0e1c24385846d006213a493d81ab1e821e1c3c9803d012a30c40388c2680db004c035803d008a010c005818102fa0e4c0368cc3092e333c6588cd718e607840f2406d8ea2) (q (ReplayFast.packedGroup 6 0x425c23f8d30819f507400840c988ce054200bc165002d031e831905f0b6e3d82062cb2d11b1002e00582288187002c1c140b980164a3205ac00b122d02ce00587f0815f002c3fa40a58016185a04ec00b0391025600592548123002c210408980164242040c00b219901de00592e280e7002c682407180164d4a035c00b0ea9017e005870280a7099400b4051804a014c02881490b2e1db400b8251025e2754254819b0e65014e012801704a21db4132805e80a300940568a83004a005c128876d005a086a00bc0250146005c0168027001604fc05185e70fe1005e01289570026009404f895d002e30044518873113243042198b4d027e0ffc5d48aff175a290c4d88e891cee0f840f783eb075a0f340118b9f0a4617cc3128b6b041a061200bc02512ba2d3404f80130e66228c4398899218204fc1ff876d04161b8c5188a6114ba23b42c08e771c720f840f783eb075a0f340118a510a4617cc312801716d501262ec8010804b009409f40458016268a012caa9004a01141108440808b009402889e700922f8c2f1801300d601148d78010808b178c035804500a62c6a035c01300a2011458f8a5b0e2a0cc439b919b1e0a226c451812f04a2219c43985971bba2f040b480110a96159423888f31019014e2a591231132430444d87ff221604bc1cd859707962efc5b1919c80a3023c5c7809f009214cc0098049064a280c0d583ff04460eb42118f9d206a0f840788ee1218e078c35f82130ff20c7a024c763008a00fc10f4045804a2b9a00cc7270e8d00460088049008a00642d68b34803301142cf8051002600440248b3100a6006459c4053802201245ea81f314e900460298011008a179c7668a9c80cf09e40094053808a2e0c09e8a8080a316bc0224049809216a40224049808a01240288bdd002216bc2d6801300a6019c5c0802d152d019e1f286ca80a701142cf804900222a440168b7a80932f740288045173601245e585af0b3e004c0578bb080a30144029801114de00b457c40618d3a004a029cb0b00a30114028875f17a901465ea8051002200b45c24051808a0144022859f008a2a5c5ee8a91028a0182024c5ad008b2f6c0088a9d015a2f5200bc0f10309004600b8bdb0b5a004200bca4d002e090c5ce40178b46004600b8a97002e01140248bcb07661ab41e8826503e60dac5dc88f5179a0c1c4b58010802f1db41058bdd00a62934024801700ce2cec198820f07ca3ddc400881904a243044b98ea30d6e2f62033c0530092293400b8b370a5a167c0904053808a2c3a024c017008a04fc5ed4045949a005c59d8bcf008a2f745ea804900ce0f845ed834127da39cc393805280cf002c873820f06821014279881921822f6c5ec919d042a1a8c3268553176501261078a9f00920f84279806190362a6a024c727068201241cf874d08d60e22029c39f071101462d780128093368c54c4045979e1db41058bdd0bfa01145d94017802e2a7201fc00b188d005e00b803f0ec60fcc0b0403f979e005c1a083f31e7639cc0cb803f17b62f742fe8bb2808b165c04e403f860a005e00b8bdb007e1db40228a2904722b2a022c09d007f011401f809f009201e40978b5313562c3a024c44104a21db4562914515f10116022804900261a8411b8a6f143a24f45434049813e022411b4045807e1db404f8a6f02c6299201fc76d15b62f740528597176217f42d18bca802f16b45ea8bdd0b5e004c00b859f07620e9c09e8a91028a2a6a00cc14517b9005e2d4859f0eda082c5248b09173e035c5d7400b801605fc01f400b802e00fc0288049008a00647b4800b0e0e1c143038cf119761b5c6764049820618ac94040178092005c01f80530e0e1c1425d86b30cd200fc159801900160aec1538c7f199a31646648cad0002063428681ed03ba31c2029c03f0e0e1c140298061097a1acc15d82a7056619a400c800b18fe333462c8cc9198e32b400082f70a1a07b407a821880c300640058cdf19661b54670405380a210dc01f8053096a064400c800b199a31646648cc71996330465682f703da03d40624053807e1d3c3a487050e1216c40c6864280a3006401f86ef0e0a12f415381f080330064024c191007d006601f807f0031011603f803e8033006401f8045199601246618cc70e0a004c01f870900ce16c40bf857318b201442498cc080a300fc3a787070ea21d24384804f08e610b40c482b3054e06340b98c7f000231c40238233021e085a024c103118d011600c8705002600fc3a787070ea21d243848cc3092a12646608cc7031216c40c6817f10be05cc2b98c7118b2060c06140198032331c0228013009212646614049808a002c6568019198e03d401f87070e0a332c35982a7056619a40008c7f19860bcc11984fd035a06340bf8c7103be3162022c03f008a12f46654045801632b400c86df198d006601f84b90a2600fc081800b195a1c1c382853700320acc3598c7f19860a9c3348001082244ac61780c30fd234ec2178835198a140c315817f019e123a00cc7090e0e1d3c01f81030a2614dc00c86190de21bbc3a887490e0a332c303804501861a4c18a80df031201cc0ed81730aea31c2022cccb002612546614043837e2b3201fc06b031e012436e804500a200fc021800b00a645548e7878d0ff6012464e82f3063d010e02880130016) (ReplayFast.packedGroup 6 0x24a028c04d07a20d042d983e1078a0654739809f15c2014204fc0230bee39448874015802a0e8a049c01517fd023e00a86ae811b00544a74087802a297a042c0151695020e00a8baa80f300545924071802a284a02ec0151419014600a8bc6804700546024017802a005c0088053175601443b6820b0276008a029c015008200fc5fc82650281014600a8b93002a1db41058041009a2fe2011c015164a00541f9801700820f5c1cc838f0046254406a404d802a00b409780790d5d005e00a804107ae02d45f68a1317262fe42ec84491b0a09944e081f3075a263c05080a7002e0b3c4a7836b20f2433c5de4041802a2ac201fc015172500a600a8bf8804b00540bb401ba69a0df49d081ff01f21a5200bc45701cd005600b804d00a20054012801712ae006a012c01b002e119456b816511361ffc3b6825104d6036c0978198802b0054541401b9552005600a844104ca2e3200ac01504c6095c132801701f60dc42d38731004a101c1a080290036065401f856f00e100a600b80fb068200942d1839d002a0994128816511361ffc2d3859700261db41058bb706aa0d3c389812f0dd21bac199839b01c224145f081670ca9006e01480250036005413280170b4603ec2cb825102ca228c439889b10ce1ffc3e28041025e0e6c4828ed1002204840b49121166500a601280170b460054132825101f6059444d88670ffe00a42cb876d1456293c5228355236a04bc008839b1da22412020c01b0eda0d540da8ab8807f00541318257002e009420380fb07362bc44824025802e168c07d839d002a0994128816511361ffc014801b0eda023404588e712560d543b88d6c802b005c2f1802501f60594450883906e2169c2cb801300a600fc02e8014807f46c44e3927d128a27ea00ac01701f6014c0128015050e020c06d803f053e0a840204083802e03ec1ce83710b4e004c398856f010500fe00b80fb002a0a1c012839d0b4e014c0b288a110720dc4009873101b6111c35982c7207201bc36e84ac802b005c07d839d00a600942d38731002a1acc15f4015802e03ec1ce85a70052165c029803f004a0dc400987310d66005483791630ade02e440a8df514d1020e0c480dc80a7005c01280fb02ca226c3ff837100361db41478a0100a60cbc041858d07360e74097817903120af41a883850632118455c408380ba005a029c01700ba005c07d85a70bc600fc147872b073a168c7aa86b5274a05e40bf878307360af426b824f05ae2fc2020c01701f60dc42d3801300520e741ed87250aad00fe01f801b07d9005600b80fb06e2169c00985e3073a01740a9818902fe15c400a8287054500a60208029002e014c22a8467009a2804554872104ae0322039c6b117e5014e01f80530052005c2f2804d004e0f7c054897c80a700fc01480170bca46c401384030a9a0932020c0170052020c135825b08ca052c06d4029971a02b4541401b802e00a400d80ad008201442d08026803700a41e680170eda01340289247072e006c1f988651e7619fc4ab838504b60b540b38e73119a099c2b2404d8b4e005a014caa9002e034c0148aa9064a005c0b28597072e0fcc451842310e608145fd8be326122efa020d023004d00fe2d18016805303ec00b4025810a005e0208731004a02b4132802900a6028c93a839d002e1c3c2cc8764802f0104012804d013e2d4c37180ad1cce291c020802503e61a9413280870052005c44d8853009a2d4c0098053073a1d34398854121de111c6c98645112216c4039834d1f9e124c7e64025809a010407b83df004a059444d8103025e00fc2f380a900ea075c03fc1a3002100fe026802502ca226c429808f0b3a00fc8778b7c807f2e3c012803f011e0134081812f01260e7403f819317c6056c2af859d06e2147c5be4093804a023c2ce803f02ca228c4398205171e03d45c3408f807e03dc398808f018216c2047c04d01ee009401f8103025e05940208341283a00445f180ed171d00fe07b85ab044a010401f8b8c804b04fc01280f700821db4047822108c501365d680411746014c0f9804d08662722026c3e1009a01045d18053073a07cc009836b088a10cc5d480ff1731013602080870b3a024c5bb404196a601040138e408083010409f80b315050106559809f234e226c3ff8aa916a60104128825b04d60d3c37583411566027c8d3889b10a62a2c5548a83121e177c2d5839d0026041c2b083d3044a013422381d90c9e256406140419566027c8d3889b10a62aa40518041121e041c1e980ab044a148411781d90a9d041e7208b528207399c5a94053810e014a080ca45026a2e5a059c5df016503ee2d3805081ef295c1218ba281eb4c245be40ed87be17b41428fff1746165c5be40838106028c22593a9022503860b28899220a2284438837106ca120489686790cfa160c180827d0f6a2b7a064c5e3019211da038c1891206004c038818b01bb1acc0a940c987a2082416780c91a6201cc08481a88193115406440db8bc646c400a40d78b960042068c3410ca90306060859d0049030611280c1040a088c0b288a510422cf42298404818308141118165114a2084451887306e20d94312945509fe03445028b470812101407a80c081a308140b288a310e60dc4a2a85e926364ebc00840c185ea07bc060881307e100fe1ef803f0c76)))) (q (q (ReplayFast.packedGroup 6 0x5c1d780170b5e03a40098ba3002e04f407c80e900262e7c2cf801c8027005c2cf8013005604f454a4013802e00ac7a486f70d5a006c0098205015a005c015813d0d5a004c0c380f9020e00540208aa2815b17c430f88770836197a015c0170036004c102859f01f200ac5a980e9015a2edc5be81010186258407640ad802e006c009820501f2041c0568be1016224c49a040ad803603fc08e401b802e167c07c801b01aa2f04069844717ce2e3c056810301d9034e87780d310ad03560838bf681a720e4069807117cd006e00b859f020e03ec223813d0d5a004c0c380f9003600545f58bbb008301840348ed28037005c00982050b3e2d4c0388a090035004e00b8013088e01043b0933b0b3e02b407d80c3952602c608380ff154d02b607d8aac803b2a3c074801d1509004e00b80e90ec24cec009859f150a005c020801301d21d8499d8a8f003b03a408380ff1511004e00b80410ec24cec2cf8013003700ac0388a1b020e00ac06a8a208027005c02080130ec24cec2cf811916a649841a98853066221dc038861d14da17c45394013802e01043b0933b0b3e041c015801d00361a643568a21002643bc522401390ae20e4522806900e2004a00dc2510236006a00ec251023602b400dc01b003902b600b8b5324c2216c40292830082167c08c81070d5a2c0c03880d51631007608c81070056064c00e83068083005c2cf811901d203e4083802b16a600545cf8a51023a1ab47a4870d015a046c058856910a24414020819302b6030c1a98251060e00cc08a40c3823203e40838b530dd60cc45808af50b05010600b801501d203e45cf859f023a1ab4056811b016215a4428910502323d2437d92730e1a00ac1ff8a51020e2d4c3b68acd003a0c1c0618251008203cc1a9810d0dd60cc45808af513be160a058c447011902b600b811d0d5a0464083802b015a02c400e830704a2047c22380fa823f005c01580f914a203a45cf80150b3e04640838b530ad20d4c42b833110722c040698b14823b03e45f140b18326006e00b81190ec24cec9e286fb0b3e4d341e683c507ea006c21540ad802e167c00b80f9015a1ab45f140ad802e01bc3b0933b015a03e40748b9f002a15a42b184470a8204745db40ad81f2041c42b88391546018405680b1088e01a407d8bb6823b005c79193c48237046c00b876126764f1437b83cd08560aac3308aa88237005c3b082b9079a10aa08cc305002d026e04d8b9e802b00540158b5301d22e7c09a8a5080bf028c75c402f80be004200ec76d01d2007401781588057088c01541178e2e1c645e141138d5a005a015c113022203e4299801707b21d84215802b02220aac15680f48057005c1ec876108560c9408983d900563a2c0c492ad004d045600b8663278900ae00b811101d2242c08a86ad112a0c1c019802a822b044408980f90a6603a4344411389e2005a088c5af002d041e4858016820701c42f5871d00d2500c80340ff80e223ba07dc0171e921ab479140f98b5a005a051cd1b01263ada047c59f002d0236047808d010a02846e3408f811e373c0518dd8811f023c0499094818f419c83c80a320e1017e02f80c681ef433c03340f5816636b4043c0b3010e41ba076c0491d9903a62d4801681cf005c39186a3281103865e18b150be22c8a06ecae30d7a18da02fca3d013e017a06dc6a9002d036606c912881ab43bc1bb80d380d2018400940c980fe28f4049805fa0da3d8c2db906880b701e432e805b0e4e017c37f85a90129017e1a080790cba016c393812300bd01e61d085ad00f236d4837809f0166419429984e90aad01e61d08079016636b41d08087811a41aa03cc5ad0742021c6d6853300f241742748d1d1cad021e2d685330742167c57191250106021c6d58db309d2136c6808daf019203545e180d30af2227c69b884502f205f43cc8d1b1a52357206ac66d0ce236dc0008315253d034e5e185f712d103264c28e9c816702cc04380a11b6102ce0598db4808b011475a40b9a0c236c404f906a8017179c05482cf078e0f4c49989a50782002c37c407f817241ca028c07f00a20042022cd1b013e3ada00ac5ad0b4601143b68ac30029030e0618093014235aa061cd63011a3eda060c5dd0d9902e683a85b71ec902d681684f70a7502ce04990768027129c00940b18956004a056c4ad002502ae23c8012814f11f400940a38926004a050c4990025027e24b80128127126c009408f8942004a046c4a50025021e24e8012810b127c0094083892a004a03cc4a3002501c6291801280d3120400940118b9e004202ec5d10021015e2e9801080a7069c00840518bb60042026c509033d012e18981468013018c004404180ae01a201fc7451f3500a608a8012802f014c00b4025920a2474058402387ca0d7200bc041009a004400b8023007e1d942ec80768047009401f804d002217540288071068200a401183e127f2379c0d282cd0a561b0c22f84691285008e043805106ca020c00b80850046017404f910110aa21ec3b6820b011e04c42b3835106aa3bfc22386e90dca0944025866715ba1a64049808d0cf619e407482f3085e07da028c051010501360208083009a014603c8017010a008c1f28029004a027c043910125062d4a026c083007e00a40128b530a860134028911d013f008c4598d9b03e6) (q (ReplayFast.packedGroup 6 0x199c02780f90dee00cc3a5804111ea03a4048924f018a236403e84470046009c0ca82070982005470d8052802b2e7c07f80148083002c4ae81131ef6201c3334025816e014a011c023004900d601e86868047010401a800b004625741288113015619343a5806301f21db40479409051a0a6402880050a662b8c92780b500ee01860448879032501463408071048a2c02020c0350016008c4ae825103e61db473d820b048a29aa01ac023001607cc55940238046023c5e1402381f2008c0478b0717760444005811301f2018403880051ef605c401f82931e51008e04781110046002c08980f90d6e0184038800502e200fc94f908f07ca2c12011c00b022603e458086b700c20f9482c80c320fd002e07c800b00a20444047802317862edc0238b030d6e01c41f2800502e200fc94f905a804703e402880750016023c08b81110eda00d4011820b17c215040348b130662279406b80610d6e04dc099840f035e2202011c03501fe2c640388022806b010407f803480eb014407480f9173e002c0478111172e03fc5d0405180a2023c5e0405181d22c7c5d38aeb01f20444028806917de398c09a806100e2001452d853320de00ac040405180162fda012c08f008d002e0888b8d01d20474038802501f2018c06d80330e964e9408e874d000a2b8c0b8803f155202a406e8195011e4494005832710de06a447b926d00a202bc11380c1172e0814312807510ed002e03180db08ee0ba4131800b00c6061c43c826124da025201ec1090079009608e802500e203e408e800501622b8c0479125014e021c77a8f9b1f3e15e45494087841e287a012c0f900c6036c019811d01d600140478171233200fc3a680db010e49b437e8653078a06540128227177d0096571874b274a02ec02980cb004903ae038811c81bb02a484240d581aa2fba06bcb131cc62eda06ac6b717d1034e0399070815b01c405640c38116490a02dc07100b502fe06c932881772b8c892853b0a1e035a05bc0b9221d005e34c80b70126005a05cc5eb0bee2fba00ac015148102d6089812c8027004c06e403f802602d200bc03f002d02de11f801680f301e400b40198032005a059c013025102c600986bc815b004c0aa40ab9366005a053c01314ed022e00984f6810f0f5400b40838026259203fcda3002d01de722801680db1c9c00b40638e46005a02dc013167d011e0098b328083004c59e403d80260cb201ac013168100ce3a3801680571d0400b402980260dea008c3b3002d002600a8a3e800b005c2d7801700120014008805b0171004600b802b000a1c9c0bf9424800b00ac0008009005200f4020817f031206341598f251d723e740028669017641543488fd70d8d001600b8013008205fc792818d1f3a077c00482b320ee00a481a8033005600042d6859f006a41cc83585030ce2348400880048083005c014802b001216a43b68db1058a1d04356806712824a6449c80771a3a13b472d402980120aac1568028807b004c27c9035007a13dc82a403d806600ac00082f300ca00f40db81b10f0a0bfc792817f02f205f46d88eb916ce3e7201ec1eb03c23c940be8f9c80671644078818d1f390016015800105e606f40d08005063a072c0bf8db08057002414c8db100430a6414d8086802315e409490748013005c009801104ea002416186a91f9e36c401e82bd004241cc11985ad20d610d40198f9d02fa061c082802b1e4a3ae46e580bf20a90026009802120e63f3c008823300ca05fc0c4818d1e4a3ae47ce81df008e043c020906b086a02fc0dc800920aa1ec42bc8309111a41d41b2806c808305fc79281891d72043c7e78047031a3e740ef802120e60044119903505e603c43ba906a806736c483580eb240a1e148ae81d1008100868358fcf002208cc13a8021006a00cc81a82bd02fe06347928f9d03be03c40f4804186d641e201ac0170b3e41ac83b80b3010619c40bf8189031a396c5e18f251d723e7405380ab04ed00ce00b86ad057236c403384711a3a396a010c0170d520afc01086908023005c7e7859f0eda000401a817f0312063414f82a71e4a3ae47ce903520ee077c02380110e46156c3a680330106396c05b82ed021606cc95b8a19144e356450d83310be2202a019c035054e004483b829f206a010400b801320e60a9c391855b0e960a3c4b9818d1f3a03c40bf8f2503be018c03d85a902460254835926d0a0600cc55083c120aa272c8134033802e16b42cf805d15e601fa008c017006a0a7c81a818d1f3a03c40bf8f2503be062475c810f00c60a9c83b803306ca3cbc145888d0e961ec43d987931aaa396c041907320d6140c564815d16c20bd483c902720aa4ca41df80108107005c2d4932100834184041906a8067005c0788fcf008e41dc2d490b7204e41ac11a82f101061dd4830907300664c844438e5b0216415201ac0171f9e16a46d8802905421ab481a8f410f0a1e1c411879320d6019c01892990132396c045805508e200d4839842d0a06130a015c017031a36c40d5802b0e82027431a8e5a80570634014c0871b610076075803b04824812008c07f0021006e00b80290d321d1401f823f013e3e6200ac015003603e45d68013173e2cbc2a88afe8037005c2d68bad0026005c5978b9f041e0e7c00a85af01fe4d041f08f37175100560478b988027) (ReplayFast.packedGroup 5 0xd1400a807b053e0a9c57680190e96003421d80c70dae004a00ac00906ca36dc6ae8da91a6e352c28080f306060f9a000c36b001201b4000801502fe0a64a1240158012044403c8db7022601ca000c00902220d9400a801f00f235c46d98db700560a84286800100ca08cc180827d0fc6008c0be8d5d03c606c407980e5000a3404299817109d600f4170806a804700240369424803f0024036817f053e509200ac0151b6e40ec0bf8189031a3cac75e8fa3021e03c40048f2b20fa0d9483883dd009a0c6c0234015801e01ca009d039010a40c2007c00900da03a4088811300fe01e447a874b0e9a05fc03d8189031a199c330838922e2111c93185c5018a06541df80e300a60b943bc800f01aa10cc16885ed1565003e00483651e563af47d192b71cc1002e06480568013002c0bf80f9002a003c005808f02f205f49a6800907be074c2f38b8c8013002c047934d02f204440078009000a004c01f812527d9002604780e9022200543b680710012082c5db809b1cc62c4a00ac00b02fe003c132895d0226213a007c0f9001e044c554400f811e002c0bf8111001e00540148b5f01e900560058175024a283c00a82c5003e029403b401f801605d41628125269a012c1da40158222002c3b680e902fe003c0ba89d1006202340028171007a0b1a007cae301e9002e08880150016044c07c800f00c602ac32680e70e960a3414c801f0a662b8c4b8924f00ee01844c4401f8016044c007801501ce0a6407a400f80160054011811301f200941558299031a009c0b88005005a000400f84ff001d009e012800b002a063414c82ab04ca008c0898001004e001400f84ff005a003e0198069001e3c846f682ff037500ce00a8251004615cc07c800b02261db402d820b015a0384a1686df20b100b600f85e9002a009414c8251004615cc07c800b02261db41f0808b248602f41ee805b0416038436b942c803f008c2b9800b022603e400f80b320f60284836401f80160054012818d05320aac0118573022603e400f80bf017a016c056817b0142416200fc015004a0a64000800b022603e482b801f0159009e94f80bd155d0096005811301ea002c00a8265022603e40b88034802b002c08986610dee00cc3a5866712ba3dec183804f0dfa0104011857306d623d407c80e9031201f4048924f018a065400a851d15c605c401f912501760a4c05c8227029a260458a401581f20104002801500e22fba00ac00b12ba044c7bd830703121984333804f01f21bdc019874b008223d40748091249e03140ca88d9088e008c013802d002a43bc42891070049009e005895d02263dec18381890cc2))) (q (ReplayFast.packedGroup 4 0x1e4015806d0a6605c45719125253e001c68e800d1a7613ac017806b06820edc1c4400d9caa027c72b4007822214cc27484db1a3a384c72b800915c6449472e81ed06ca00342bc94071081000e0048111000205ac0bc817d000614cc0b89125253e003c27484db0422001c3c2882300263474006c00d1cb210d426140139d6e3e6c00e8e56801f000c004811102e24a7c299816b224a05f40bc8167000201bc03c81130056006c0228b670f0a1e1c41187931a52034c037809f1caa34ec275905f005e01ac44f81c51a81003627c8a250a7603f47304003800201bc088806700020444002809302fa05e4004806f00f2044c074806d002e028c00e80131cad0006004806d01d204440008af311b602fc8678005001a145400780791b5a03dc6d78113113e210442287b30f32000c0bc817d1a3635746948d01002701541a08094800704440048079022600ac03680030106509404e829b054234046b880991b31000e00483651a6e457c6a5811101d21db46ae819301e6077c1368acd02be06ac0df8003012e3402007c0010222002403680bf001a145446d90cf15e603a40bf807b031206341a080cf07160a7c14c82a7001e006404a874b0e9a13bc78f8a82801b0444004806d11b6433c00280cd01b2037c69f824702d607f41888389117e) (q (ReplayFast.packedGroup 3 0x22000c08f0222000400380050126000c1b5907080070024088800100de01e408980e90006001c006803108da4a6400280930eda002c5798049001e00dc01d803908e6048c35c805f1cae010c02e400f80020024088806f00f2044c0018007001a002c57980050a02024c79080ef06ca48148ed87851ec6208c2bd84c520d1002e0028501001204440498f2101de03a41b2906d03da003c00591db03963d8c17e83bf2049002e0189299000a024c037876d006e00ec01c847302461ae40518e570086002a007c0050a0203bc0888093001222fc8298021060601647e6400d822201bc033400780060024088800100de) (ReplayFast.packedGroup 0 0x4407c80090002000c08880db00f1000e000817f01a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37093 : (runProg 6 (evenMask 217) (s37093,get4 s37093 0) p37093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37093 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z7602,(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R (R Z5865 u53 53) u117 117) u127 127),Z1614,Z1614⟩,⟨Z2425,(R Z6894 u99 99),Z2425,Z2425⟩⟩,⟨⟨Z194,Z3773,(R Z7769 u99 99),Z194⟩,⟨(R Z941 u20 20),(R (R Z5260 u22 22) u38 38),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z6366,Z1773,Z1773⟩,⟨Z2643,(R Z7046 u99 99),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4212 u22 22) u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5474,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6721 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7200,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4486,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1386,(R Z5725 u38 38),Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,Z7415,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,Z7632,(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R Z4932 u22 22),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1652,Z6018,Z1652,Z1652⟩,⟨(R (R Z2478 u46 46) u64 64),Z6920,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3862,(R Z7821 u99 99),Z289⟩,⟨(R u84 Z1003 84),(R (R Z5292 u22 22) u50 50),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1831,Z6442,Z1831,Z1831⟩,⟨(R u56 Z2683 56),Z7099,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4278,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R (R Z5499 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u56 Z2038 56),(R Z6741 u99 99),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3034 57),(R (R Z7250 u28 28) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,(R (R (R Z4539 u38 38) u53 53) u117 117),Z632,Z632⟩,⟨(R u76 Z1430 76),(R Z5774 u50 50),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2279 108),Z6833,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3386,(R Z7451 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7707,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,Z6965,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z317 7),Z3927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1019 84),Z5358,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7140,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4330,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5638 u50 50),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2086 57),Z6761,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3114 108),(R Z7276 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z684,Z4594,Z684,Z684⟩,⟨(R u93 Z1490 93),(R (R Z5806 u50 50) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2321 u61 61),Z6853,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z7482,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R Z7743 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R Z5053 u53 53) u117 117) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1752,Z6242,Z1752,Z1752⟩,⟨(R Z2608 u118 118),(R Z7000 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,⟨Z1116,(R (R Z5399 u53 53) u117 117),Z1116,Z1116⟩,⟨Z1955,(R Z6650 u99 99),Z1955,Z1955⟩,⟨(R (R u56 Z2903 56) u64 64),Z7170,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4434,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,(R Z5686 u127 127),Z1339,Z1339⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6785,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),(R Z7354 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4646 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5838 u50 50),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6875,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z7559,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7611,(R u1 Z12 1)⟩,⟨Z768,Z4702,Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z6899,Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7779 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R Z5272 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨Z2652,(R Z7061 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4230 u22 22) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7214,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z4498 u53 53) u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1390,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1390,Z1390⟩,⟨(R u108 Z2221 108),Z6815,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3353,Z7422,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7667 u99 99),(R u65 Z28 65)⟩,⟨Z799,Z4944,Z799,Z799⟩,⟨Z1657,Z6046,Z1657,Z1657⟩,⟨Z2482,Z6933,Z2482,Z2482⟩⟩,⟨⟨Z293,Z3868,(R Z7831 u99 99),Z293⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1842 u44 44),Z6482,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u84 Z2701 84),Z7105,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5596,Z1222,Z1222⟩,⟨Z2057,Z6746,Z2057,Z2057⟩,⟨(R u121 Z3058 121),(R Z7255 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z647,Z4559,Z647,Z647⟩,⟨(R u84 Z1435 84),(R (R Z5779 u53 53) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6839 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3413,(R Z7461 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7717 u99 99),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1714,(R Z6142 u99 99),Z1714,Z1714⟩,⟨(R u57 Z2522 57),(R Z6972 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3955,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5369 u38 38) u53 53) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z1898,(R Z6558 u28 28),Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),Z7149,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4342,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5643 u53 53) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2112 121),Z6766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3200 126),Z7285,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z692,Z4602,Z692,Z692⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5816 u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2339,Z6857,Z2339,Z2339⟩,⟨Z3456,Z7517,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R (R Z7748 u28 28) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R Z5206 u22 22),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,Z6282,Z1757,Z1757⟩,⟨Z2613,(R Z7017 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z4102,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),(R Z5406 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1963,Z6670,Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z7180,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4446 u50 50),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1358,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6790,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R Z7370 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R Z4651 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1563,(R (R Z5843 u53 53) u117 117),Z1563,Z1563⟩,⟨Z2401,Z6882,Z2401,Z2401⟩,⟨Z3506,(R Z7581 u99 99),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R Z7616 u99 99),(R u1 Z16 1)⟩,⟨Z778,(R (R Z4715 u53 53) u117 117),Z778,Z778⟩,⟨Z1639,Z5978,Z1639,Z1639⟩,⟨(R Z2450 u127 127),Z6906,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R Z7798 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5277 u22 22),Z958,Z958⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R Z2662 u99 99),(R Z7075 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4246 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5487 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7222,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4511 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1421,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1421,Z1421⟩,⟨(R u108 Z2269 108),Z6821,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3372,(R Z7437 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7689 u28 28),(R u65 Z32 65)⟩,⟨Z811,(R (R Z4962 u53 53) u117 117),Z811,Z811⟩,⟨(R u1 Z1666 1),Z6066,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6941,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7852,(R u7 Z304 7)⟩,⟨(R u84 Z1011 84),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1856,Z6502,Z1856,Z1856⟩,⟨(R u84 Z2712 84),(R Z7121 u99 99),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z446,(R (R Z4298 u53 53) u117 117),Z446,Z446⟩,⟨(R u57 Z1239 57),Z5617,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z6750,Z2071,Z2071⟩,⟨Z3071,(R Z7265 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z657,(R (R Z4573 u53 53) u117 117),Z657,Z657⟩,⟨(R u76 Z1439 76),(R Z5790 u50 50),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2289 108),(R Z6843 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3424,(R Z7468 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,Z7732,(R u65 Z66 65)⟩,⟨Z864,(R (R Z5038 u53 53) u117 117),Z864,Z864⟩,⟨Z1739,Z6174,Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z6985 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4075,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1060 93),Z5383,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1919,Z6594,Z1919,Z1919⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7155 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4354 u53 53) u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5659 u38 38) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6773,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),(R Z7300 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z700,(R Z4618 u127 127),Z700,Z700⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5821,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2346 u125 125),Z6862,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,(R Z7529 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3756,(R (R Z7753 u28 28) u99 99),(R (R Z162 u12 12) u20 20)⟩,⟨Z910,(R (R (R Z5218 u22 22) u53 53) u117 117),Z910,Z910⟩,⟨Z1761,(R Z6310 u28 28),Z1761,Z1761⟩,⟨Z2623,Z7028,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4107 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),Z6710,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2951 121),Z7189,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,Z4462,Z535,Z535⟩,⟨Z1368,(R (R Z5703 u53 53) u117 117),Z1368,Z1368⟩,⟨Z2187,(R Z6796 u28 28),Z2187,Z2187⟩,⟨Z3323,(R Z7381 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),Z4666,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u29 29),(R Z5852 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2407,Z6886,Z2407,Z2407⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7625,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),(R Z4921 u22 22),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1643,Z5998,Z1643,Z1643⟩,⟨Z2454,Z6911,Z2454,Z2454⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3858,Z7809,(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z999 84),(R (R Z5286 u22 22) u50 50),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1824,(R Z6422 u99 99),Z1824,Z1824⟩,⟨Z2666,(R Z7088 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z402 1),Z4267,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R Z5494 u50 50),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6737,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),(R Z7241 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z621,(R Z4523 u38 38),Z621,Z621⟩,⟨(R u76 Z1426 76),(R (R Z5757 u53 53) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6829 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3380,(R Z7445 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R Z7695 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z821 1),Z4997,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1675 1),Z6094,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2495,Z6954,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z312 7),Z3886,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1015 84),(R Z5346 u50 50),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1862 108),Z6522,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2831 56),(R Z7132 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4310 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5627,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u120 120),Z6756,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7271,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4586 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),Z5800,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6848,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7473 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R Z7739 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5045 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,⟨Z2590,(R Z6995 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z330 71),Z4082,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z5390,Z1105,Z1105⟩,⟨(R Z1923 u117 117),(R Z6630 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7161,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨Z1331,Z5673,Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z6781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7325 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z704,Z4630,Z704,Z704⟩,⟨(R u126 Z1542 126),(R (R Z5828 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),(R Z6867 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7545,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3760,(R Z7762 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z932,(R (R (R Z5243 u22 22) u53 53) u117 117),Z932,Z932⟩,⟨Z1767,Z6342,Z1767,Z1767⟩,⟨Z2634,Z7039,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),(R Z4194 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5456 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6716,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z7194,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4474,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1375,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1375,Z1375⟩,⟨Z2207,Z6806,Z2207,Z2207⟩,⟨Z3328,Z7406,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),(R Z4674 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1590 93),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2414,Z6890,Z2414,Z2414⟩,⟨Z3548,(R Z7594 u28 28),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R Z7605 u99 99),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4686 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5868 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2426,Z6895,Z2426,Z2426⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3787,Z7771,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨Z2644,Z7048,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z367 71),(R Z4214 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R Z5475 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7201,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z583 76),Z4487,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1387,(R (R Z5726 u38 38) u50 50),Z1387,Z1387⟩,⟨(R Z2213 u44 44),(R Z6811 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,(R Z7416 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7636 u99 99),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1653,Z6022,Z1653,Z1653⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6922 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z290,Z3863,(R Z7824 u99 99),Z290⟩,⟨(R u84 Z1004 84),(R Z5293 u22 22),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1834,Z6446,Z1834,Z1834⟩,⟨Z2694,(R Z7100 u99 99),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z4279,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),(R Z5502 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u56 Z2047 56),Z6742,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3046 121),(R Z7251 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4546 u38 38),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1431 84),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6834,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3388,(R Z7452 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7709,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R Z5017 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z6130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z6966,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z318 71),(R Z3931 u38 38),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1020 84),(R (R Z5359 u53 53) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z6542 u28 28) u99 99),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7143,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z473,Z4334,Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u108 Z3116 108),(R Z7277 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z685,Z4595,Z685,Z685⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5807 u53 53) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2325,Z6854,Z2325,Z2325⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R Z7745 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5196 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z6250,Z1754,Z1754⟩,⟨Z2610,(R Z7002 u99 99),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z335 7),(R Z4098 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5402 u127 127),Z1119,Z1119⟩,⟨Z1957,Z6654,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7172,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4439,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,(R Z5687 u50 50),Z1340,Z1340⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6786 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4647 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1558,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2391 126),Z6876,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z7560,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R Z7612 u99 99),(R u1 Z13 1)⟩,⟨Z772,(R Z4706 u127 127),Z772,Z772⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨Z2440,Z6900,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7789,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1789,Z6390,Z1789,Z1789⟩,⟨Z2657,Z7065,Z2657,Z2657⟩⟩,⟨⟨Z386,(R (R (R Z4238 u22 22) u53 53) u117 117),Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5482 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6728,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4499 u53 53) u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1391,(R Z5736 u38 38),Z1391,Z1391⟩,⟨(R u108 Z2222 108),Z6816,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3355,(R Z7427 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z7668 u99 99),(R u65 Z29 65)⟩,⟨Z800,(R Z4946 u50 50),Z800,Z800⟩,⟨Z1658,Z6050,Z1658,Z1658⟩,⟨(R u108 Z2485 108),Z6935,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z294,Z3875,Z7835,Z294⟩,⟨(R u84 Z1008 84),(R (R Z5301 u22 22) u50 50),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1843 u44 44),Z6486,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u84 Z2702 84),(R Z7111 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5597 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2058,Z6747,Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,Z4562,Z652,Z652⟩,⟨(R u76 Z1436 76),(R (R Z5784 u53 53) u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6840 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3415,Z7463,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,Z7718,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z5030 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1727,Z6158,Z1727,Z1727⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z6975 u99 99),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩⟩,⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5374,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1899,(R Z6562 u28 28),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),Z7150,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4343,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,(R (R Z5648 u53 53) u117 117),Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z6769 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3202 126),Z7286,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,(R (R Z4606 u53 53) u117 117),Z693,Z693⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5817 u50 50),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),Z6858,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3458,Z7521,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5211 u22 22) u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,Z6294,Z1758,Z1758⟩,⟨Z2617,(R Z7020 u99 99),Z2617,Z2617⟩⟩,⟨⟨(R u7 Z339 7),Z4104,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),(R (R Z5407 u50 50) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1965,Z6678,Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R Z7181 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4450,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1361,(R Z5696 u50 50),Z1361,Z1361⟩,⟨(R u108 Z2164 108),Z6791,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3319,Z7372,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1571,(R Z5846 u127 127),Z1571,Z1571⟩,⟨Z2402,Z6883,Z2402,Z2402⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R Z7617 u99 99),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R (R Z4716 u53 53) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,Z5986,Z1640,Z1640⟩,⟨(R Z2451 u127 127),(R Z6907 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z247,Z3839,(R Z7800 u99 99),Z247⟩,⟨Z969,(R (R Z5279 u22 22) u50 50),Z969,Z969⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R Z2663 u99 99),Z7077,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u1 Z395 1),Z4254,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R Z5488 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6733,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7224,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4515 u38 38),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1422 84),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2270 108),(R Z6822 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3373,Z7439,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R (R Z7690 u28 28) u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1669 1),(R Z6074 u99 99),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,Z6943,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1012 84),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z1858 108),(R Z6506 u99 99),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2713 u120 120),Z7123,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z450,(R (R Z4299 u53 53) u117 117),Z450,Z450⟩,⟨(R u57 Z1244 57),(R (R Z5621 u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),Z6751,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7267,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4574 u53 53) u117 117),Z663,Z663⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5792 u53 53) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2295,(R Z6845 u28 28),Z2295,Z2295⟩,⟨Z3425,(R Z7469 u99 99),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R (R Z7734 u28 28) u99 99),(R u65 Z67 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5040,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1741,Z6178,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6989,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4076,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1072 u117 117),(R Z5384 u50 50),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6602 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2884 56),(R Z7156 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z484,(R (R Z4355 u53 53) u117 117),Z484,Z484⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5661 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2123 121),Z6774,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3209 126),Z7306,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z701,(R Z4619 u127 127),Z701,Z701⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5823 u50 50),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2347 u125 125),(R Z6863 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,(R Z7530 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3757,(R Z7754 u28 28),(R Z163 u12 12)⟩,⟨Z915,(R (R Z5221 u22 22) u127 127),Z915,Z915⟩,⟨Z1762,Z6318,Z1762,Z1762⟩,⟨Z2625,Z7029,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z343 7),Z4114,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R (R Z5439 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),Z6713,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2952 121),Z7191,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,(R Z4466 u127 127),Z538,Z538⟩,⟨Z1369,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1369,Z1369⟩,⟨Z2189,Z6797,Z2189,Z2189⟩,⟨Z3325,Z7390,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),Z4667,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1580 93),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2409,Z6887,Z2409,Z2409⟩,⟨Z3545,(R (R Z7590 u28 28) u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7626,(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4928 u22 22),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1646,(R Z6002 u99 99),Z1646,Z1646⟩,⟨Z2463,Z6912,Z2463,Z2463⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3859,Z7810,(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1000 84),(R Z5287 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R u56 Z2671 56),Z7090,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4271 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2024 u99 99),(R Z6738 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3031 57),Z7243,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4526 u38 38),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1427,(R Z5762 u50 50),Z1427,Z1427⟩,⟨(R u108 Z2276 108),Z6830,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3382,(R (R Z7446 u28 28) u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z4998 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6098,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2497 108),(R Z6961 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3911,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1016 84),(R (R Z5348 u53 53) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,Z6526,Z1863,Z1863⟩,⟨(R u56 Z2832 56),(R Z7135 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z462 u12 12),Z4318,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5628 u53 53) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2081 u120 120),(R Z6757 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3102,(R Z7272 u99 99),Z3102,Z3102⟩⟩,⟨⟨Z679,(R Z4587 u127 127),Z679,Z679⟩,⟨(R u93 Z1484 93),(R Z5801 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6849 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z7474,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7740 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R Z5046 u50 50) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,⟨Z2596,(R Z6996 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z4086,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,(R Z5391 u50 50),Z1108,Z1108⟩,⟨Z1951,(R Z6634 u99 99),Z1951,Z1951⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7164,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z493,Z4423,Z493,Z493⟩,⟨Z1336,(R (R Z5676 u53 53) u117 117),Z1336,Z1336⟩,⟨Z2131,Z6782,Z2131,Z2131⟩,⟨(R (R Z3233 u61 61) u64 64),Z7327,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4634 u53 53) u117 117),Z705,Z705⟩,⟨(R u126 Z1544 126),(R (R Z5833 u53 53) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),(R Z6868 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R Z7547 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3762,(R Z7766 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z935,(R (R Z5252 u22 22) u50 50),Z935,Z935⟩,⟨Z1768,Z6350,Z1768,Z1768⟩,⟨Z2635,Z7040,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),(R Z4203 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z7195 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4478,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1376,(R Z5717 u38 38),Z1376,Z1376⟩,⟨Z2208,Z6807,Z2208,Z2208⟩,⟨Z3333,Z7409,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R Z4676 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1591 93),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2415,(R Z6891 u28 28),Z2415,Z2415⟩,⟨Z3550,(R Z7595 u28 28),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7607,(R u1 Z6 1)⟩,⟨Z758,(R (R Z4689 u50 50) u127 127),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5871 u53 53) u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z6896,Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R Z7776 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5268 u22 22),Z943,Z943⟩,⟨Z1782,(R Z6374 u99 99),Z1782,Z1782⟩,⟨Z2646,Z7051,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),(R Z4218 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5477 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6724 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7208 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4490 u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1388,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1388,Z1388⟩,⟨(R u108 Z2216 108),Z6812,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3351,Z7418,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7645 u28 28) u99 99),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R Z4935 u22 22),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1654,Z6030,Z1654,Z1654⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6925 u99 99),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3864,(R Z7825 u99 99),Z291⟩,⟨(R u84 Z1005 84),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1837,Z6450,Z1837,Z1837⟩,⟨Z2695,Z7102,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z4283,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R (R Z5504 u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u56 Z2049 56),Z6743,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z3047 121),(R Z7252 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4554,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u76 Z1432 76),(R Z5777 u50 50),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2282 108),Z6837,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3390,(R Z7454 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7713 u99 99),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z5023 u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u99 99),Z6134,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,Z6968,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1021 84),(R Z5365 u38 38),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6546 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7145 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z476,Z4338,Z476,Z476⟩,⟨(R u121 Z1277 121),(R Z5641 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6763,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3117 108),Z7278,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z686,(R Z4598 u50 50),Z686,Z686⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5810 u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2330,Z6855,Z2330,Z2330⟩,⟨Z3452,(R Z7494 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R Z7746 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z5200 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,(R Z6254 u28 28),Z1755,Z1755⟩,⟨(R Z2611 u118 118),Z7003,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4099 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),(R Z5403 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1959,Z6662,Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z7173,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4442,Z519,Z519⟩,⟨Z1341,(R Z5692 u127 127),Z1341,Z1341⟩,⟨(R (R Z2160 u44 44) u58 58),Z6787,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7357 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4649 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1560,(R Z5841 u50 50),Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z6877,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R Z7613 u99 99),(R u1 Z14 1)⟩,⟨Z773,(R (R Z4713 u53 53) u117 117),Z773,Z773⟩,⟨Z1634,Z5970,Z1634,Z1634⟩,⟨(R Z2448 u127 127),Z6902,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7790,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),(R Z5275 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,Z6394,Z1790,Z1790⟩,⟨(R Z2660 u99 99),Z7066,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z387,(R (R (R Z4239 u22 22) u53 53) u117 117),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6729,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7219,Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4506,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1392,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1392,Z1392⟩,⟨(R u108 Z2225 108),Z6817,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,(R Z7434 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z7671 u99 99),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),(R (R Z4948 u53 53) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u108 Z2486 108),(R Z6936 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z295,Z3880,Z7846,Z295⟩,⟨(R u84 Z1009 84),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1844 u44 44),(R Z6494 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2707 84),Z7115,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨(R Z1232 u120 120),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2067,Z6748,Z2067,Z2067⟩,⟨(R u121 Z3060 121),(R Z7258 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R Z4566 u50 50),Z653,Z653⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R (R Z5785 u53 53) u117 117) u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6841 u28 28) u99 99),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3418,Z7465,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,Z7724,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z5032 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u38 38),Z6162,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4062,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1051 93),(R (R Z5378 u53 53) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1902,(R Z6566 u28 28),Z1902,Z1902⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7152 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4346 u50 50),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1296,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1296,Z1296⟩,⟨(R u121 Z2117 121),Z6771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3203 126),Z7290,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,(R (R Z4607 u53 53) u117 117),Z695,Z695⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5818,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2344 u125 125),Z6860,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,(R (R Z7524 u28 28) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R (R Z7751 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5213 u22 22),Z908,Z908⟩,⟨Z1759,Z6298,Z1759,Z1759⟩,⟨Z2619,Z7024,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4105 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),(R (R Z5408 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,Z6682,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7185,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4454 u53 53) u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1363 u28 28),(R (R Z5698 u53 53) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2173 108),Z6792,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3321,(R Z7377 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4658 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),(R (R Z5848 u53 53) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2404,Z6884,Z2404,Z2404⟩,⟨Z3519,Z7587,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z7618,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R (R (R Z4719 u53 53) u117 117) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1641,(R Z5990 u28 28),Z1641,Z1641⟩,⟨(R Z2452 u127 127),Z6909,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3840,(R Z7801 u99 99),(R Z268 u22 22)⟩,⟨(R u84 Z997 84),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,Z6414,Z1821,Z1821⟩,⟨(R Z2664 u99 99),Z7079,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u1 Z396 1),Z4263,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),Z5489,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z6734,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7226,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4518 u38 38),Z599,Z599⟩,⟨(R u76 Z1423 76),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2271 108),Z6823,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3375,Z7441,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7692 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z4987 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6082,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2491 108),Z6944,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),(R Z5321 u50 50),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1859 108),Z6510,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z459,(R (R Z4300 u53 53) u117 117),Z459,Z459⟩,⟨(R u57 Z1245 57),Z5625,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,Z6753,Z2078,Z2078⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7269,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4575 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1475 93),Z5794,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2306,(R Z6846 u28 28),Z2306,Z2306⟩,⟨Z3427,(R Z7471 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R Z7736 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5042 u50 50),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1743,Z6182,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4078 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5386 u53 53) u117 117),Z1103,Z1103⟩,⟨(R Z1921 u117 117),Z6622,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2885 56),Z7158,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z485,Z4362,Z485,Z485⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5668 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7313 u99 99),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z702,Z4622,Z702,Z702⟩,⟨(R u126 Z1539 126),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2377 126),(R Z6864 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,Z7534,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,(R Z7760 u28 28),(R Z164 u20 20)⟩,⟨Z917,(R Z5239 u22 22),Z917,Z917⟩,⟨Z1763,(R Z6322 u99 99),Z1763,Z1763⟩,⟨Z2629,Z7034,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z344 7),(R Z4118 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z6714,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z545,(R Z4467 u127 127),Z545,Z545⟩,⟨Z1372,(R Z5707 u127 127),Z1372,Z1372⟩,⟨Z2202,Z6801,Z2202,Z2202⟩,⟨Z3326,Z7400,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R Z4670 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1581 93),(R Z5855 u50 50),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2411,Z6888,Z2411,Z2411⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7630,(R u65 Z22 65)⟩,⟨(R u76 Z790 76),(R Z4929 u22 22),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,Z6006,Z1649,Z1649⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6914,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z287,Z3860,Z7815,Z287⟩,⟨(R u84 Z1001 84),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z6430,Z1828,Z1828⟩,⟨(R u56 Z2672 56),Z7092,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4274,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1202 56),(R Z5497 u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2030,Z6739,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z7246,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4530 u38 38) u50 50),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5764 u53 53) u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6831,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3384,(R Z7448 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7698 u99 99),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6102,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),Z6963,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3915,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z5354,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1864 108),Z6530,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2833 56),(R Z7136 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u76 Z467 76),Z4322,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5632 u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z6758,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3104,(R Z7273 u99 99),Z3104,Z3104⟩⟩,⟨⟨Z680,Z4590,Z680,Z680⟩,⟨(R u93 Z1485 93),(R Z5802 u50 50),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6850,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z7480,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R (R Z7741 u28 28) u99 99),Z87⟩,⟨Z897,(R (R Z5047 u53 53) u117 117),Z897,Z897⟩,⟨Z1750,(R Z6206 u99 99),Z1750,Z1750⟩,⟨Z2602,(R Z6998 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z332 71),Z4087,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,(R (R Z5393 u53 53) u117 117),Z1110,Z1110⟩,⟨Z1952,(R Z6642 u99 99),Z1952,Z1952⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7165,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z512,Z4430,Z512,Z512⟩,⟨Z1337,(R Z5679 u127 127),Z1337,Z1337⟩,⟨Z2136,(R Z6783 u28 28),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7336 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4635 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),Z6869,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z7550 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3763,(R Z7767 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z938 u20 20),(R (R (R Z5254 u22 22) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z6358,Z1770,Z1770⟩,⟨Z2637,Z7042,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z364 71),(R Z4206 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5467 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6719,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7197,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4482,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1379,(R (R Z5719 u38 38) u50 50),Z1379,Z1379⟩,⟨Z2209,(R Z6808 u28 28),Z2209,Z2209⟩,⟨Z3335,Z7410,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4677 u50 50) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R (R Z5862 u50 50) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2418,Z6892,Z2418,Z2418⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,Z7609,(R u1 Z7 1)⟩,⟨Z761,(R (R Z4695 u53 53) u117 117),Z761,Z761⟩,⟨(R (R Z1631 u28 28) u64 64),Z5954,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2429,Z6898,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R Z7777 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z5269 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,Z6378,Z1787,Z1787⟩,⟨Z2648,(R Z7058 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z369 71),(R Z4227 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5480 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6725,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7210,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4494,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1389,(R (R Z5732 u38 38) u50 50),Z1389,Z1389⟩,⟨(R u108 Z2219 108),Z6813,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3352,Z7420,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7647 u28 28),(R u65 Z27 65)⟩,⟨Z798,(R (R Z4936 u22 22) u127 127),Z798,Z798⟩,⟨Z1655,Z6042,Z1655,Z1655⟩,⟨(R u108 Z2481 108),Z6926,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z292,Z3866,(R Z7830 u99 99),Z292⟩,⟨(R u84 Z1006 84),(R (R Z5298 u22 22) u50 50),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1839 u44 44),(R Z6454 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2696 84),Z7104,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4290 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R (R Z5594 u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2052 u38 38),Z6745,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3048 121),(R Z7254 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4555,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5778 u50 50) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6838,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3412,Z7456,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R Z7716 u99 99),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z5025 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u57 Z2521 57),Z6969,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1022 84),(R (R Z5367 u38 38) u50 50),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1897 u53 53),(R Z6550 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7147,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4339,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5642 u50 50) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2099 57),Z6764,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3119,Z7284,Z3119,Z3119⟩⟩,⟨⟨Z689,(R Z4600 u50 50),Z689,Z689⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5812 u53 53) u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,(R Z6856 u99 99),Z2336,Z2336⟩,⟨Z3454,Z7500,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R Z6266 u99 99),Z1756,Z1756⟩,⟨(R Z2612 u118 118),(R Z7009 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4100 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5404 u50 50) u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1961,Z6666,Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z7178 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4443,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,(R Z5693 u50 50),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),Z6788,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z7359 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),(R Z4650 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1562,(R (R Z5842 u50 50) u127 127),Z1562,Z1562⟩,⟨(R u126 Z2394 126),Z6881,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3606,(R Z7615 u99 99),(R u1 Z15 1)⟩,⟨Z774,(R (R Z4714 u53 53) u117 117),Z774,Z774⟩,⟨Z1637,Z5974,Z1637,Z1637⟩,⟨Z2449,Z6904,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7796,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5276 u22 22) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,Z6398,Z1791,Z1791⟩,⟨Z2661,(R Z7072 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5484 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6731,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z7220 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4510 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1393,(R (R (R Z5742 u38 38) u50 50) u127 127),Z1393,Z1393⟩,⟨(R Z2241 u99 99),(R Z6819 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3359,Z7436,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7680,(R u65 Z31 65)⟩,⟨Z808,(R Z4960 u50 50),Z808,Z808⟩,⟨(R u1 Z1663 1),(R Z6062 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2487 108),(R Z6939 u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z296,Z3881,Z7848,Z296⟩,⟨(R u84 Z1010 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1855 108),Z6498,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2708 84),Z7120,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z440,(R (R Z4297 u53 53) u117 117),Z440,Z440⟩,⟨Z1235,(R (R Z5613 u53 53) u117 117),Z1235,Z1235⟩,⟨Z2069,Z6749,Z2069,Z2069⟩,⟨(R Z3069 u127 127),Z7262,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z654,Z4570,Z654,Z654⟩,⟨(R u84 Z1438 84),Z5789,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6842 u28 28),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3422,Z7466,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,Z7725,(R u65 Z65 65)⟩,⟨Z859,(R Z5036 u50 50),Z859,Z859⟩,⟨(R (R Z1735 u38 38) u50 50),Z6166,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z2541 121),(R Z6982 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4074,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1054 93),Z5382,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1908,Z6570,Z1908,Z1908⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7153 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u76 Z481 76),Z4350,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5653 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z6772 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),(R Z7297 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z699,Z4614,Z699,Z699⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5819 u53 53) u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2345 u125 125),Z6861,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3470,(R Z7526 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3754,(R (R Z7752 u28 28) u99 99),Z141⟩,⟨Z909,(R Z5214 u22 22),Z909,Z909⟩,⟨Z1760,Z6306,Z1760,Z1760⟩,⟨Z2620,Z7026,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4106 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R (R Z5413 u53 53) u117 117),Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z6702,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2949 121),Z7187,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4455 u53 53) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1364 u28 28),(R Z5701 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2177 108),Z6795,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,(R Z7378 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4659 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u29 29),(R (R (R Z5849 u53 53) u117 117) u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2406,Z6885,Z2406,Z2406⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7624,(R u65 Z19 65)⟩,⟨Z782,(R Z4730 u127 127),Z782,Z782⟩,⟨Z1642,Z5994,Z1642,Z1642⟩,⟨(R Z2453 u127 127),(R Z6910 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,Z7803,(R Z269 u38 38)⟩,⟨(R u84 Z998 84),(R Z5285 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R Z2665 u99 99),Z7080,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5490 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7240,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4519 u38 38),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),(R Z5755 u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6824,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3376,Z7442,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3653,(R Z7694 u28 28),Z35⟩,⟨(R u1 Z819 1),(R Z4996 u50 50),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1674 1),Z6090,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2493 108),Z6946,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3885,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1014 84),(R (R Z5323 u53 53) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 Z1861 108),Z6514,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2830 56),(R (R Z7130 u28 28) u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z460,Z4306,Z460,Z460⟩,⟨(R u57 Z1250 57),(R Z5626 u50 50),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2079 u120 120),(R Z6754 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7270,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4582,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),(R Z5796 u50 50),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2310,(R Z6847 u28 28),Z2310,Z2310⟩,⟨Z3428,(R Z7472 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7738 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨Z2589,(R (R Z6994 u28 28) u99 99),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z329 71),(R Z4079 u38 38),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1104,(R Z5389 u127 127),Z1104,Z1104⟩,⟨(R Z1922 u117 117),Z6626,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2888 56),Z7160,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z486,(R Z4366 u127 127),Z486,Z486⟩,⟨Z1320,Z5672,Z1320,Z1320⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z7322 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z703,Z4623,Z703,Z703⟩,⟨(R u126 Z1541 126),(R (R Z5827 u50 50) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z6866 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,Z7541,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3759,(R Z7761 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z928,(R (R Z5241 u22 22) u50 50),Z928,Z928⟩,⟨Z1764,Z6338,Z1764,Z1764⟩,⟨Z2632,Z7038,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),(R Z4190 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5450 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),Z6715,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4470 u38 38),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1374,(R (R Z5711 u38 38) u50 50),Z1374,Z1374⟩,⟨Z2204,Z6805,Z2204,Z2204⟩,⟨Z3327,(R Z7404 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z740 71),(R Z4671 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1582 93),(R (R Z5856 u50 50) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2413,Z6889,Z2413,Z2413⟩,⟨Z3547,(R Z7592 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7631,(R u65 Z23 65)⟩,⟨(R u76 Z791 76),(R (R Z4931 u22 22) u50 50),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1650,Z6010,Z1650,Z1650⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6915,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3861,Z7817,Z288⟩,⟨(R u84 Z1002 84),(R Z5290 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,Z6438,Z1830,Z1830⟩,⟨Z2674,(R Z7097 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z421 65),Z4275,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5498 u50 50) u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u56 Z2036 56),Z6740,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3033 57),(R Z7249 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4531 u38 38) u50 50),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1429 84),(R (R Z5770 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6832 u99 99),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3385,(R Z7450 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R Z7705 u99 99),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R Z5015 u50 50),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z6118,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),(R Z6964 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3923,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1018 84),Z5356,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1867 u99 99),(R Z6534 u28 28),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2834 56),(R Z7138 u99 99),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4326 u38 38),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),Z5633,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,⟨(R u108 Z3105 108),(R Z7275 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z683,Z4591,Z683,Z683⟩,⟨(R u93 Z1487 93),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6851,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z7481,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7742 u28 28),Z88⟩,⟨Z899,(R (R Z5052 u53 53) u117 117),Z899,Z899⟩,⟨Z1751,Z6226,Z1751,Z1751⟩,⟨(R Z2607 u118 118),(R Z6999 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z4091,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5396 u127 127),Z1114,Z1114⟩,⟨Z1954,(R Z6646 u99 99),Z1954,Z1954⟩,⟨(R u56 Z2897 56),Z7166,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4431,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,Z5680,Z1338,Z1338⟩,⟨Z2145,Z6784,Z2145,Z2145⟩,⟨(R u126 Z3302 126),(R Z7346 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5837 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2388 126),Z6872,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7551 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3764,(R Z7768 u28 28),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z940 u20 20),(R Z5256 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,(R Z6362 u28 28),Z1771,Z1771⟩,⟨Z2640,Z7045,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z365 71),(R Z4207 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5469 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6720,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z7199,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4483,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1384,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1384,Z1384⟩,⟨(R Z2210 u44 44),Z6809,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,(R Z7413 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5864 u53 53) u117 117),Z1606,Z1606⟩,⟨Z2423,Z6893,Z2423,Z2423⟩,⟨Z3564,(R Z7598 u99 99),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37093 ok37093)
