import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742494416699403) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 117659287601196) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457260597442) (lf 139652607492186) (lf 126457260597442) (lf 126457260597442)) (node (lf 2007267) (lf 7231916392896497319958) (lf 2007267) (lf 2007267))) (node (node (lf 139271) (lf 1144031961552699403) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 8412697181293080428596) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 16443015204) (lf 14430134419) (lf 14430134419)) (node (lf 1153061708850118878) (lf 7453250307880231714852) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1253401) (lf 9150485864056349065240) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 8486367067296275890234) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756520526) (lf 7010555456314998652936) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178789) (lf 12752191550) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 900805692481929244) (lf 1826977) (lf 1826977)) (node (lf 69823216672815) (lf 9150593972437638709312) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 12349177868) (lf 131407143297191) (lf 131407143297191)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 837768490630152203) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 8412724198492798189612) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 8412697199984778100822) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147479) (lf 7231844337501482516506) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 85772107743256) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161333678096) (lf 7379562420672666271798) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976631495) (lf 134704133767248) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 7453367401470543560740) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 8412697165899917639704) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526455) (lf 126456320278586) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 891787498916200456) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 114361960628286) (lf 3391789) (lf 3391789))) (node (node (lf 10625756950164750401552) (lf 131951865233436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 175926223028272) (lf 125357748158536) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857723052202) (lf 7305604288900155785236) (lf 130857723052202) (lf 130857723052202)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 1080963973643681803) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 9371783757939645825076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 9371972930014716657754) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 828752502127362080) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1116992771199696950) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 6051207670890045292552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 11140792358) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 9371720694350722990108) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 9372062984415078187066) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3473719) (lf 13959364688) (lf 3473719) (lf 3473719))) (node (node (lf 3422871587) (lf 7084369473998944649260) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 9150666034429723279432) (lf 13356277955) (lf 13356277955)) (node (lf 13503521126143398363182) (lf 6494019607249497178132) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3539321))) (node (node (node (lf 13490135177) (lf 622603) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 9371846808334429126708) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1103466580496564236) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007277) (lf 7453340377673756033056) (lf 2007277) (lf 2007277))) (node (node (lf 810733704834072708) (lf 102264782405656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 9150566945342316298294) (lf 103916265447589) (lf 103916265447589)) (node (lf 120410617757850) (lf 828750301493461000) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 855785096081817648) (lf 3227927) (lf 3227927))) (node (node (lf 2214830101) (lf 7084387479601361141788) (lf 2214830101) (lf 2214830101)) (node (lf 12685107373) (lf 117660629778496) (lf 12685107373) (lf 12685107373)) (node (lf 1099008066820260004) (lf 7231844329804901122060) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178821)) (node (node (lf 29140078338053) (lf 8043645201829859950636) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 1035951066443415628) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507191877809) (lf 87970996813846) (lf 132507191877809) (lf 132507191877809)) (lf 10200743947)))) (node (node (node (node (lf 286739) (lf 900814488306286599) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 126455380754476) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 136354475212896) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1080983764853276679) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 9371981916323250487348) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 16443113520) (lf 1761367) (lf 1761367)) (node (lf 1148553160883421374) (lf 7010555471708161441828) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143619768329) (lf 1143997876692156440) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 900822185156345914) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862871) (lf 855785093397463048) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 108863999901766) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 8486403079600620503068) (lf 1564823) (lf 1564823)) (node (lf 12953575611) (lf 9371981922920320254016) (lf 12953575611) (lf 12953575611)) (node (lf 1071983720075411622) (lf 104463000387596) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 12080021515) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 9372026947921477763116) (lf 12416589989) (lf 12416589989)) (node (lf 110514207752328) (lf 8412724221582542372950) (lf 110514207752328) (lf 110514207752328)) (node (lf 8523800631) (lf 6272631660065350516762) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 6862963498122637312024) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 135804116066455) (lf 16443621486) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 11006574628) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 8486511163792654336024) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622839) (lf 8412679170193105797178) (lf 16711622839) (lf 16711622839)) (node (lf 6510288929) (lf 114358336749576) (lf 6510288929) (lf 6510288929)) (node (lf 3211569) (lf 891820484265033796) (lf 3211569) (lf 3211569))) (node (node (lf 12953329817) (lf 8412679153700431380508) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 139651399532616) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941733) (lf 6125039689778361270292) (lf 1941733) (lf 1941733)) (lf 3539313))) (node (node (node (lf 188423) (lf 1008908577555300359) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 7896071253637961613364) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 9371981940512506298464) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 738678305724858400) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182836929063844724740) (lf 6863008534118911098904) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 7010438362724686807048) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 7674638261661448142890) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 7896017197248293535772) (lf 14698111123) (lf 14698111123)) (node (lf 1414162721943142426) (lf 8043681241621995257920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 6051207673089068548108) (lf 15369789603) (lf 15369789603)) (lf 3440955)) (node (node (lf 11476967587) (lf 8486322023603420708908) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 15033172044) (lf 13624729795) (lf 13624729795)) (node (lf 17114718439) (lf 12349243412) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 352267) (lf 139646433067019) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 1035926877187440692) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034097864) (lf 16442818572) (lf 15034097864) (lf 15034097864)) (node (lf 2089087) (lf 104464342564896) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 864774696439644184) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 9150593966940080570422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745501) (lf 87970057289736) (lf 745501) (lf 745501)) (node (lf 3408153) (lf 12349472816) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 8264979100320919928860) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559197) (lf 126456722931776) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 738667310608580620) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 10773348923200854310916) (lf 900814488574951468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 119861129461846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837104) (lf 7231862349700968775702) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080947480969019403)))) (node (node (node (node (lf 1597573) (lf 981879282806915083) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 8043744281021662281772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 136354743648356) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1117015860944044039) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 102266795671606) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 16443228222) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249067201) (lf 792723700276658212) (lf 17249067201) (lf 17249067201))) (node (node (lf 48930482233365) (lf 125354526933016) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925158) (lf 9371846811632964010042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070935) (lf 104462731952136) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 122058139484248) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 10469605404) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 981894675969966152) (lf 17114341567) (lf 17114341567)) (node (lf 16040960171) (lf 5903633724897170210836) (lf 16040960171) (lf 16040960171)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 837769590141796363) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 100067638165556) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14631395522) (lf 9372062999808240975958) (lf 14631395522) (lf 14631395522)) (node (lf 17114800375) (lf 765696604954247194) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 8412490000317058220056) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 8855301946572114755638) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 6272523563778688778248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 101166210547750) (lf 3318163) (lf 3318163))) (node (node (lf 828746454143238280) (lf 9371972893730832941080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184565) (lf 8412724206189379584058) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025113761) (lf 5534689831825006821388) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 13154058308) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938201) (lf 9371954881531346681884) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595545760) (lf 9371927884122838220872) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 7453205263087864905748) (lf 15906676909) (lf 15906676909)) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 105558217064459) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 8855301945472603127860) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 9372026979807314968678) (lf 1712209) (lf 1712209)) (node (lf 140754200477940) (lf 7453250305681208459296) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (node (lf 6863008549520194945170) (lf 136351656640566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087579) (lf 675614716802023432) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 101166478983210) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 8855337980866691924032) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 7010456379322219577356) (lf 1859779) (lf 1859779)) (lf 3309887)) (node (node (lf 12013854883) (lf 837764093791649836) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 16643981388) (lf 15235375299) (lf 15235375299)) (node (lf 202317723713616) (lf 999880487445659668) (lf 202317723713616) (lf 202317723713616)) (lf 3473791))) (node (node (node (lf 80999653353768227677749252) (lf 15033171979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 123157382692916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 16442884116) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 108862389141536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044238822162438) (lf 8486367048604578218008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 9372026953419035902006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 104465416306736) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 7379562406379015110684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084401006900703232156) (lf 8043744292016778559552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400242012121219142) (lf 765688908372852748) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277139)) (node (node (lf 15369281699) (lf 8412616112101741101100) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 131955757547606) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153054011597390000) (lf 90170020102166) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 864776894657298443)))) (node (node (node (node (lf 106663500726404) (lf 1026915279751708683) (lf 106663500726404) (lf 106663500726404)) (node (lf 15503646887) (lf 8412697176895033917484) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 139653412798566) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007221) (lf 6051252716781923729434) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 6641530511643681980440) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8412553067204515938358) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151174) (lf 16443277380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952545) (lf 7231979450987862016036) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573015638421454856) (lf 139648178307096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 882780299661443080) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 108864402407486) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 119857237147676) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325175) (lf 1144024264971223112) (lf 17114325175) (lf 17114325175)) (node (lf 16040681643) (lf 82473304375316) (lf 16040681643) (lf 16040681643)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 1008906378532012039) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 7084387492795500675124) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436448837) (lf 9150593986731289870426) (lf 5436448837) (lf 5436448837)) (node (lf 17114783975) (lf 107762474844186) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944596496403) (lf 6715425574329711493144) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691405347) (lf 9150485880549023481910) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 76974940848136) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 104464745218086) (lf 3514795) (lf 3514795))) (node (node (lf 10404224881745549475850) (lf 774704902915325980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16711688377) (lf 8855464078357723643962) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668512) (lf 6272559594774731063308) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522869) (lf 114362497499206) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 7379508371979579588652) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574799) (lf 6272631656766815633428) (lf 69826572574799) (lf 69826572574799)) (lf 3408249))) (node (node (node (lf 9740205143287027277830) (lf 1008916274136809479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351106279510458380) (lf 8043681235024925491252) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 1103496267042521096) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200461496) (lf 7453277327278972731424) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6641530511650192507012) (lf 8855256894083166552088) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856916) (lf 9371909859828724056118) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 6493947543058389352456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 855777393594843178) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 819740899189112860) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 963875879145537600) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 195719848542276) (lf 693631314334793740) (lf 195719848542276) (lf 195719848542276)) (lf 3440961)) (node (node (lf 8338730055520019054755) (lf 9371783753541599313964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 1026940568519524428) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507192107217) (lf 6493974572352735019030) (lf 132507192107217) (lf 132507192107217)) (lf 819738698689216523))) (node (node (node (lf 94568470126724) (lf 16107044875) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 16442933274) (lf 6107586627) (lf 6107586627)) (node (lf 141304358887647) (lf 91270471270436) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 105565599039546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 8191102041038283653128) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 11811881008) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413179532) (lf 8043645193033766928412) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356211759) (lf 8412697187890150195264) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526567) (lf 792710506137124876) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 15369347237) (lf 11543347244) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 125358956118106) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 7231889371298733047830) (lf 811059) (lf 811059)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 819749693805658119) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 119858310889516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129735) (lf 125359358771296) (lf 126458200129735) (lf 126458200129735)) (node (lf 2007251) (lf 7453277321781414592534) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105863934033926) (lf 1008926169741606919) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 4228243499) (lf 8486484157588052852788) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 16443031590) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118846) (lf 7674611236765148987428) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18143619768341) (lf 9371846792941266337816) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 8855301948771138011194) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 7453277314084833198088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 936856486981271620) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 109961632350236) (lf 1269911) (lf 1269911)) (node (lf 11732417495893935570990) (lf 9371954901322555981888) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 135805189808295) (lf 7231979437793722482700) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 900818886352863243) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 9371954890327439704108) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 8486484176279750525014) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147447) (lf 7305631313796454940698) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 9371648634557661675544) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 864791189114060854) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 16443375696) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 9150566928849641881624) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 131953878499386) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690018337) (lf 8191246156226359771144) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 999903577189843006) (lf 3440941) (lf 3440941))) (node (node (lf 10805813401) (lf 136349911810076) (lf 10805813401) (lf 10805813401)) (node (lf 175926223028256) (lf 126457259802696) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757540335786) (lf 693635712381304852) (lf 129757540335786) (lf 129757540335786)) (lf 3441009))) (node (node (node (lf 13221798021) (lf 1144014369366392843) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 7379562419573154644020) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 9372063002007264231514) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 7231862355198526914592) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 7896017195049270280216) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170915) (lf 1144014369366573110) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 6272568599774962565128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 122056931524646) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 6715425576528734748700) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 900825483691229248) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 666609716570521612) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 14898937944) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 7379517379178834346028) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 9372062992111659581512) (lf 13624713411) (lf 13624713411)) (node (lf 16175194343) (lf 765693306419363860) (lf 16175194343) (lf 16175194343)) (lf 3187075))) (node (node (node (lf 109961364447364) (lf 119852807847947) (lf 109961364447364) (lf 109961364447364)) (node (lf 103915460059301) (lf 12080218164) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901283135817486237712) (lf 1103469879031496716) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007229) (lf 7674701306558673305632) (lf 2007229) (lf 2007229))) (node (node (lf 810733705035423876) (lf 8264979098121896673304) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103916265447573) (lf 9371927874227233570870) (lf 103916265447573) (lf 103916265447573)) (node (lf 999919527894007962) (lf 7010483398720960593928) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 7379535384781250838556) (lf 1946329101) (lf 1946329101)) (node (lf 12685107357) (lf 119859653066816) (lf 12685107357) (lf 12685107357)) (node (lf 1099004218327990436) (lf 7305631306099873546252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227973)) (node (node (lf 55528894341157) (lf 8412580083304722071596) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357748953282) (lf 1117015860944044108) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507057660081) (lf 6272631657866327261206) (lf 132507057660081) (lf 132507057660081)) (lf 1008889885857349643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563100622859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 131952938975276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 139653010145376) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 101165136805910) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1026943867054456839) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 9372026952319524274228) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721043) (lf 134702926594110) (lf 52232775721043) (lf 52232775721043)) (node (lf 17249067257) (lf 7231916400593078714404) (lf 17249067257) (lf 17249067257))) (node (node (lf 48930482233367) (lf 117657945423896) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 109963645616186) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321431) (lf 101164197281800) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 111063023157322) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 8855337961075482624028) (lf 1826967) (lf 1826967)) (node (lf 140200686117051) (lf 9372026958916594040896) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108012517094375590) (lf 108861046964236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 6863008549512073887796) (lf 11879620745) (lf 11879620745)) (node (lf 114362699792520) (lf 9150593984532266614870) (lf 114362699792520) (lf 114362699792520)) (node (lf 7986798679) (lf 7231862351899992031258) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 131954281685164) (lf 8265006136212335362102) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108007568553951430) (lf 5682227753418909384712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3252619) (lf 122056797306916) (lf 3252619) (lf 3252619))) (node (node (lf 6789122479188201341064) (lf 9150593950447406153752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 9371909862027747311674) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510223393) (lf 9127526408) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 108864805060676) (lf 3244337) (lf 3244337))) (node (node (lf 15100813465) (lf 9371909845535072895004) (lf 15100813465) (lf 15100813465)) (node (lf 106115288670369) (lf 8265105225299742343240) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941677) (lf 7010483405318030360596) (lf 1941677) (lf 1941677)) (lf 3359091))) (node (node (node (lf 319495) (lf 1008908577555300363) (lf 319495) (lf 319495)) (node (lf 102266125508770) (lf 8043645206227906461748) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 91270202834976) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321931657363) (lf 7084369463003828371480) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438467608) (lf 7305586267904576503816) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195149) (lf 792726998811541546) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 8043591149838238384156) (lf 14698373275) (lf 14698373275)) (node (lf 11584834533905444192282) (lf 8265042170506912530496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892579) (lf 6493929530858903093260) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 15301640268) (lf 14161600707) (lf 14161600707)) (node (lf 139654084813030) (lf 855765298966937620) (lf 139654084813030) (lf 139654084813030)) (lf 3383707))) (node (node (node (lf 614411) (lf 14362001415) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1144013269854945332) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107839688) (lf 1103472078591655956) (lf 16107839688) (lf 16107839688)) (node (lf 69826438225983) (lf 7453367399271520305184) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632912558071889926) (lf 105563317338136) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 9371954895824997842998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794701) (lf 6272631650169745866760) (lf 794701) (lf 794701)) (node (lf 3424537) (lf 7231979457584931782704) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 8412553052910864777244) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 131954281152576) (lf 12685058221) (lf 12685058221)) (node (lf 61029808365607) (lf 90169349013516) (lf 61029808365607) (lf 61029808365607)) (lf 3178833)) (node (node (lf 88255274414894044026257412) (lf 109962706092076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357547602052) (lf 123159664394326) (lf 125357547602052) (lf 125357547602052)) (node (lf 1085498367919390896) (lf 7453223278585886048278) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1143997876691730443)))) (node (node (node (node (lf 1335443) (lf 1008900880973791239) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412679162496524402732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 139653278580836) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108019663920054450) (lf 891795195497594902) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 7896044233139708969014) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 1103490773510832196) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018097) (lf 96768029491236) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945329673) (lf 126454038577176) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 12482871354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587355) (lf 7305793433487435923464) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 1507416) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732825) (lf 1026906483658948636) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325111) (lf 1008916274136842312) (lf 12819325111) (lf 12819325111)) (node (lf 15906463915) (lf 6051207677487115059220) (lf 15906463915) (lf 15906463915)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 100060658843659) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 8043600170231632674868) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436448843) (lf 8412724223781565628506) (lf 5436448843) (lf 5436448843)) (node (lf 16712130791) (lf 7674638252865355120666) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 8855211858086892765208) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 9150449851752004452406) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553853078) (lf 6493884492663606050824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 999900283486847014) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278472) (lf 9371981900930087698456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 8486511182484352008250) (lf 12416622745) (lf 12416622745)) (node (lf 141302345375905) (lf 5903624713299868942348) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 122058944790596) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 8855464061865049227292) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 9150593976835685220424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 720657310145576980) (lf 1957999) (lf 1957999)) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 12885426183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 9371810779537410097204) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 9372063008604333998182) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153058410315284664) (lf 93469226123296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339658901) (lf 7896026202248525037592) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 82472499068936) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 12349423658) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 6863008536317934354460) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 9150485886046581620800) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859747) (lf 7231817308207136849932) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 17046683724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 202317723713584) (lf 9932832788) (lf 202317723713584) (lf 202317723713584)) (lf 3506559))) (node (node (node (lf 81000833945388945089052676) (lf 15301640199) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 125356405981236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 16442900502) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 909815091565248544) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615582834835) (lf 8855301930079440338968) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 7453223270889304653832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 7674728336952530599984) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413228692) (lf 864776895462899740) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 93467883945996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342675)) (node (node (lf 125906229436579) (lf 8486403088396713525292) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 136353804124246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 91269531746326) (lf 974947) (lf 974947)) (lf 900805692213133323)))) (node (node (node (node (lf 1089541) (lf 1080958476085460999) (lf 1089541) (lf 1089541)) (node (lf 126456052375714) (lf 8486484153190006341676) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852041) (lf 136355548954736) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023543) (lf 6272613645666841002010) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 6715317487938654404632) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446929) (lf 8486340043499488362550) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 134703462678598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952513) (lf 7453340379872779288612) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954929301) (lf 8043744270026546003992) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 119859250413626) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338137) (lf 107761266884616) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 909831584239665214) (lf 3260715) (lf 3260715))) (node (node (lf 35736342700049) (lf 123155772080156) (lf 35736342700049) (lf 35736342700049)) (node (lf 1144019871287689398) (lf 117661166649416) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15235375275) (lf 6125012668180596998164) (lf 15235375275) (lf 15235375275)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1026920777309929483) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 7379535397975390371892) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436448781) (lf 8486529214475047567450) (lf 5436448781) (lf 5436448781)) (node (lf 17114783959) (lf 10335485978) (lf 17114783959) (lf 17114783959))) (node (node (lf 29138736029715) (lf 7084360455804573614104) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840803) (lf 9371846809433940754486) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348761) (lf 828743704423596040) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 10404368996933625331722) (lf 94568469331996) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16711622809) (lf 9371972912422530613306) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564843680) (lf 6493920523659648335884) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 13288276038) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 9371972920119112007752) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574767) (lf 6493992585651732906004) (lf 69826572574767) (lf 69826572574767)) (lf 3424633))) (node (node (node (lf 10268778629) (lf 1080973869248479239) (lf 10268778629) (lf 10268778629)) (node (lf 1351104630041640972) (lf 8265042163909842763828) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843418129) (lf 134699301928968) (lf 62127843418129) (lf 62127843418129)) (node (lf 2105589) (lf 7674638256163890004000) (lf 2105589) (lf 2105589))) (node (node (lf 702645114753925252) (lf 9371765728147973521432) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 169328347742228) (lf 8412697182392592056374) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 7674539163777948139528) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 104465013653546) (lf 3195157) (lf 3195157))) (node (node (lf 1946378261) (lf 100066027552796) (lf 1946378261) (lf 1946378261)) (node (lf 855786745484361882) (lf 981890277923455040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195719848542244) (lf 84671790792716) (lf 195719848542244) (lf 195719848542244)) (lf 3473729)) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1035947767908483148) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192107185) (lf 828750302432985110) (lf 132507192107185) (lf 132507192107185)) (lf 837753097467133963))) (node (node (node (lf 10470137988) (lf 16643981323) (lf 10470137988) (lf 10470137988)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (node (lf 12470404365078690807826) (lf 1103472079396962336) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141304358887615) (lf 6494019616045590200356) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118209782145171) (lf 7896107267041817853976) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 8043645209526441345082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 91268592222216) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 882809992917844030) (lf 3211553) (lf 3211553))) (node (node (lf 1319067) (lf 8265006121918684200988) (lf 1319067) (lf 1319067)) (node (lf 69823350956087) (lf 9150566950839874437184) (lf 69823350956087) (lf 69823350956087)) (node (lf 127008828350631) (lf 96766418878476) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 12148056197) (lf 981879282807177260) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 126458467762266) (lf 127008023060679) (lf 127008023060679)) (node (lf 679987) (lf 7453250300183650320406) (lf 679987) (lf 679987)) (lf 1008892084880637963))))) (node (node (node (node (node (lf 286725) (lf 819749693805658123) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 126458870415456) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007219) (lf 792716003695263766) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1026940568519524359) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8855419039062914973748) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 16443064362) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708849987774) (lf 765702102512386084) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 13745439023113) (lf 10201169944) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 9150449853951027707962) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202833862875) (lf 792708307113869320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 107764488273988) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 8043681221830785957916) (lf 1564827) (lf 1564827)) (node (lf 11732696719070832541742) (lf 8855464081656258527296) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1108016365720846534) (lf 7305766414088694906892) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 98961147199499) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 9371972904725949218860) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792580) (lf 9150566962934502342742) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523800679) (lf 7453205266386399789082) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 6641602569237720039448) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 105565330604086) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 2007128) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 909817290588504100) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 9371927857734559154200) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 108860778528776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 12751405118) (lf 3457325) (lf 3457325))) (node (node (lf 12953329821) (lf 139648446742556) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 131954818023496) (lf 175926222913568) (lf 175926222913568)) (node (lf 130857051963562) (lf 8781343814799604269076) (lf 130857051963562) (lf 130857051963562)) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 102259682131979) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 864790089602433076) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 8855464099248444571744) (lf 7449747535) (lf 7449747535)) (node (lf 9372063017957162926262) (lf 7305649331493499338784) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29139004465157) (lf 8486313005409049673752) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 6493929528659879837704) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 7010555475006696325162) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 7379508363183486566428) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 109964048269376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876195) (lf 81373255860236) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 130856782774366) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 100067101294636) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 14362001484) (lf 14161584323) (lf 14161584323)) (node (lf 17114734831) (lf 792714904183635988) (lf 17114734831) (lf 17114734831)) (lf 3219847))) (node (node (node (lf 106507) (lf 123151745384459) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 981883680853688372) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 1103472078054785036) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941693) (lf 855771896036704288) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 9371783742546483036184) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8412724203990356328502) (lf 101716973625493) (lf 101716973625493)) (node (lf 794715) (lf 7453205256490795139080) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 101166881636400) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 837755297698627612) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 123158187999296) (lf 12953559221) (lf 12953559221)) (node (lf 9003074083391570215076) (lf 720652912099065868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 55528894275589) (lf 8855301941074556616748) (lf 55528894275589) (lf 55528894275589)) (node (lf 109964384813188) (lf 1144040757645852748) (lf 109964384813188) (lf 109964384813188)) (node (lf 141303419117745) (lf 6493992586751244533782) (lf 141303419117745) (lf 141303419117745)) (lf 1026904284635267079)))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 126459138850916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 1026943867054456843) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 7379535399074901999670) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 16443179096) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249067249) (lf 7453277329477995986980) (lf 17249067249) (lf 17249067249))) (node (node (lf 48929945346057) (lf 119856968712216) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 8265042167208377647162) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114603743) (lf 12349145096) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 114361558040656) (lf 3227943) (lf 3227943))) (node (node (lf 1827007) (lf 9150485866255372320796) (lf 1827007) (lf 1827007)) (node (lf 12953575607) (lf 9372062987713613070400) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365720617126) (lf 9395961868) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 1080962874132037643) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 7084369478396991160372) (lf 12416491657) (lf 12416491657)) (node (lf 114362699776136) (lf 8855464093750886432854) (lf 114362699776136) (lf 114362699776136)) (node (lf 7986798647) (lf 7453223280784909303834) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 8043555118842196099096) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 5903588682303826657288) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675))) (node (node (lf 720660063086346376) (lf 9371954879332323426328) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 8412697184591615311930) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 122054918258696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 936856480538820676) (lf 3309873) (lf 3309873))) (node (node (lf 15101075617) (lf 8412697168098940895260) (lf 15101075617) (lf 15101075617)) (node (lf 7121298999747529801888) (lf 9150548940839411433544) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175177957) (lf 7231844334202947633172) (lf 16175177957) (lf 16175177957)) (lf 3391859))) (node (node (node (lf 581639) (lf 1026922976333217803) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9372063005305799114848) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 828755800662294560) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516071190675) (lf 7379517368183718068248) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 7453160220494521352200) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 96768432144426) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 8412526031313100505116) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 8412616123096857378880) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007363) (lf 7305586270103599759372) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 15435874380) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 104463537258516) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 1155085) (lf 14630469643) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16107962577) (lf 1103478675661520916) (lf 16107962577) (lf 16107962577)) (node (lf 1720444884563640414) (lf 107762877497376) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777027746147745798) (lf 8265006119719660945432) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 9371972910223507357750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794653) (lf 6493992579054663139336) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 7674701315354766327856) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 8486340029205837201436) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 136352327729216) (lf 12685058205) (lf 12685058205)) (node (lf 56631493189671) (lf 6494019602851450667020) (lf 56631493189671) (lf 56631493189671)) (lf 3244369)) (node (node (lf 11611185315) (lf 8043681230626878980140) (lf 11611185315) (lf 11611185315)) (node (lf 125357748953220) (lf 125358687682646) (lf 125357748953220) (lf 125357748953220)) (node (lf 9445818464107209818288) (lf 7674584207470803320854) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819740897712504843)))) (node (node (node (node (lf 1597587) (lf 1008900880973791243) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 8855401020266358947884) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 131956831289446) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 108861718052886) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1080989262411497479) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 8043618185729653817398) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 1103496271069052996) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 855785095276511268) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233353) (lf 131951596797976) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 1008908577555447866) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587351) (lf 7453367386077380771848) (lf 17114587351) (lf 17114587351)) (node (lf 3162411) (lf 882809986475393086) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777241) (lf 1116978477548535836) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866551) (lf 1080973869248512072) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040878283) (lf 828744804740546580) (lf 16040878283) (lf 16040878283)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 8486322028001467220020) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130775) (lf 792718202718519322) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 9371810780636921724982) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 630578720528236552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 12349390886) (lf 3449251) (lf 3449251))) (node (node (lf 828750302635262088) (lf 9372062965723380514840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 9150593969139103825978) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668560) (lf 6051198665889813790732) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 130855037943876) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454617) (lf 9371972895929856196636) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 8486529204579442917448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 87970862596116) (lf 69826572574823) (lf 69826572574823)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 12885426187) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 900818886621462580) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 1103489669972656136) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284664) (lf 828759099197227040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190661) (lf 8264961083723387158552) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 8043744286519220420662) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909840411) (lf 5903651732698609958920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7231979454286396899370) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 7084369465202851627036) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 9371846814931498893376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 12013887651) (lf 8043618180232095678508) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 981902372551442508) (lf 1613893) (lf 1613893)) (node (lf 1657386792661942320) (lf 6051252714582900473878) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3539327))) (node (node (node (lf 81000834017446539126980612) (lf 15301640203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 1103469879971020826) (lf 5839151171) (lf 5839151171)) (node (lf 141304358953183) (lf 10738139168) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12282175639) (lf 9371810764144247308312) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 7379562422871689527354) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 7674584199774221926408) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 7674755358550294872112) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413228684) (lf 105563585773596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244535) (lf 9371909865326282195008) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400238163494748198) (lf 7010555458514021908492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359063)) (node (node (lf 12148121765) (lf 8855337969871575646252) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 139652339056726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 6494019608349008805910) (lf 974899) (lf 974899)) (lf 85767007469579)))) (node (node (node (node (lf 872488965) (lf 1144008871808172043) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 8855419034664868462636) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 139654083887216) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523817079) (lf 6493974574551758274586) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 6862891440528599253016) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 8855274924974350483510) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 16443293766) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 7674701308757696561188) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 8265105198911463276568) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 123157785346106) (lf 12416639157) (lf 12416639157)) (node (lf 6510338129) (lf 7453376393276635529224) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 936853182003937342) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293657) (lf 125354795368476) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 130857723248842) (lf 7010456383720266088468) (lf 130857723248842) (lf 130857723248842)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1035927976698888199) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 8855464095949909688410) (lf 5167947789) (lf 5167947789)) (node (lf 17114783927) (lf 6272631663363885400096) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465171) (lf 7379508360984463310872) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840787) (lf 12214435894) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882121) (lf 666607517547266056) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707))) (node (node (lf 12550643867) (lf 8043555121041219354652) (lf 12550643867) (lf 12550643867)) (node (lf 9150449853405433594008) (lf 9371981919621785370682) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140752589553824) (lf 7010429357724455305228) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408183) (lf 122059079008326) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 8043591158634331406380) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 9150620998433449492552) (lf 5570601027) (lf 5570601027)) (node (lf 69826438291535) (lf 738671708655091732) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 1080973869248479243) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390292645) (lf 8486403092794760036404) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 1103503963624030216) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105581) (lf 855785095008075808) (lf 2105581) (lf 2105581))) (node (node (lf 810733705035423890) (lf 7084387477402337886232) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740181) (lf 8486484158687564480566) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244826) (lf 693629115311538184) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 8191291210914331230250) (lf 3162391) (lf 3162391))) (node (node (lf 1946378253) (lf 7896026204447548293148) (lf 1946378253) (lf 1946378253)) (node (lf 12953559227) (lf 1008911876090331200) (lf 12953559227) (lf 12953559227)) (node (lf 195719848296484) (lf 6051252709085342334988) (lf 195719848296484) (lf 195719848296484)) (lf 3522881)) (node (node (lf 29140078338083) (lf 864785691555921964) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 1117012562409111628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141303419363537) (lf 7010483406417541988374) (lf 141303419363537) (lf 141303419363537)) (lf 864774695634010123))) (node (node (node (lf 11543879812) (lf 17046683659) (lf 11543879812) (lf 11543879812)) (node (lf 4228259887) (lf 8855401024664405458996) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1103503965234642976) (lf 14698602707) (lf 14698602707)) (node (lf 140204310257855) (lf 7010528450110397169700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14429905047) (lf 8043681219631762702360) (lf 14429905047) (lf 14429905047)) (node (lf 11437512780695877238806) (lf 8265006138411358617658) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451407) (lf 7453250292487068925960) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 104465953390654) (lf 3244321) (lf 3244321))) (node (node (lf 1319063) (lf 8486367050803601473564) (lf 1319063) (lf 1319063)) (node (lf 69823350956079) (lf 8412724209487914467392) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941383) (lf 855785093665898508) (lf 135805726941383) (lf 135805726941383)) (lf 3277145)) (node (node (lf 15369412773) (lf 1035922479140929580) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044291) (lf 131956025983066) (lf 127008023044291) (lf 127008023044291)) (node (lf 1666396739890462770) (lf 7674611229068567592982) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 286727) (lf 837764092583575563) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 125355869110316) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 96767089967126) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 8855473082258443518004) (lf 4228243495) (lf 4228243495)) (node (lf 981902380672499858) (lf 1103496269726875696) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153061708313116862) (lf 93469494558756) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 48929945346069) (lf 963853888912982040) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 9371810782835944980538) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 96766150443016) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 13154844740) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 8265042150715703230492) (lf 1826971) (lf 1826971)) (node (lf 106115691405495) (lf 9371972915721065496640) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108016365720846502) (lf 855760900920426508) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 9371981911925203976236) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 9371927891819419615318) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800663) (lf 720660608680460314) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 6715389545532692463640) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 7896071254737473241142) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 16443490398) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 936838888352776228) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 8412724187497681911832) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 139650460008506) (lf 12416639129) (lf 12416639129)) (node (lf 6510288977) (lf 936823495189987336) (lf 6510288977) (lf 6510288977)) (node (lf 3178801) (lf 7674737355146901635140) (lf 3178801) (lf 3178801))) (node (node (lf 15100813469) (lf 8043744272225569259548) (lf 15100813469) (lf 15100813469)) (node (lf 106115691323553) (lf 136352864600136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974509) (lf 6051252713483388846100) (lf 1974509) (lf 1974509)) (lf 3482023))) (node (node (node (lf 73735) (lf 12482723851) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 105565196386356) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 9371972933313251541088) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7453223284083444187168) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 9371756720948718764056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 828744803935240200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 7231916403891613597738) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 98966515908636) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814563866) (lf 7896107289032050409536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 11208532131) (lf 8043600165833586163756) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 14630469708) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735783) (lf 101165002588180) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))) (node (node (node (lf 221195) (lf 125351037075467) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 1026919677798481972) (lf 103915460059277) (lf 103915460059277)) (node (lf 131956429430984) (lf 1103503963892465676) (lf 131956429430984) (lf 131956429430984)) (node (lf 140753864851644) (lf 8191210140623480274976) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 30238247673875) (lf 7379562404179991855128) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 8486511180285328752694) (lf 103915996881045) (lf 103915996881045)) (node (lf 745549) (lf 720650713075810312) (lf 745549) (lf 745549)) (node (lf 3326231) (lf 999900284157935664) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559213) (lf 125357211287616) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820014244) (lf 7010501415318493364236) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293511)) (node (node (lf 10773132750418740527108) (lf 9371810775139363586092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 1117024657037197388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837136) (lf 7010501420816051503126) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026904284635267083)))) (node (node (node (node (lf 1335429) (lf 981879282806915079) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 139649520484396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 131956697071716) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859763) (lf 855766398478565398) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1080987063388209163) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 837769591349788726) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 2007224) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067233) (lf 7674638258362913259556) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 9150485882748046737466) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612375) (lf 855758701897170952) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 13960151120) (lf 3260711) (lf 3260711))) (node (node (lf 999903581619568790) (lf 9371846795140289593372) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 140200686117047) (lf 13422395464) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870067985174806694) (lf 5682272796012252938260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381))) (node (node (node (lf 4630814725) (lf 1144013269854748683) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 7379517383576880857140) (lf 12416589961) (lf 12416589961)) (node (lf 14698504387) (lf 9371981935014948159574) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 7674584209669826576410) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8486367065097252634678) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 6051162634893771505672) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 93469628776486) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635278484) (lf 8855464059666025971736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 9150566947541339553850) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490641) (lf 130851011411976) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375413) (lf 114362363281476) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893785) (lf 9150593952646429409308) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545776) (lf 8855419050058031251528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177901) (lf 7305631310497920057364) (lf 16175177901) (lf 16175177901)) (lf 3424627))) (node (node (node (lf 40133852274697) (lf 1080966172666970123) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 8486367063997741006900) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 9372026978707803340900) (lf 7449862223) (lf 7449862223)) (node (lf 25233924184) (lf 7231889376796291186720) (lf 25233924184) (lf 25233924184))) (node (node (lf 99516339626131) (lf 819738700165857304) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 6376087635) (lf 7674521149379438624776) (lf 6376087635) (lf 6376087635)) (node (lf 3293453) (lf 855785095679164458) (lf 3293453) (lf 3293453))) (node (node (lf 981886983818403986) (lf 8486313007608072929308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399648939) (lf 8486403099391829803072) (lf 103916399648939) (lf 103916399648939)) (node (lf 15504007331) (lf 8191029985643268849676) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 11476983971) (lf 7379535393577343860780) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 16107044940) (lf 14161633475) (lf 14161633475)) (node (lf 62129856716849) (lf 107762072190996) (lf 62129856716849) (lf 62129856716849)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 15033171975) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430984) (lf 134702523645972) (lf 131956429430984) (lf 131956429430984)) (node (lf 1720444884563640382) (lf 891800693055733792) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238889312262) (lf 8412580072309605793816) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857884217955877012) (lf 9371981917422762115126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 630813) (lf 7010501413119470108680) (lf 630813) (lf 630813)) (node (lf 3195163) (lf 855780692129726512) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 9371783744745506291740) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 139650862661696) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 7010528436916257636364) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 12148056227) (lf 8265042159511796252716) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (node (lf 1153054011731607728) (lf 738672808166719510) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 837755296490422283)))) (node (node (node (node (lf 1597603) (lf 1026915279751708679) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 9371909854331165917228) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 10067050518) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 8264979114614571089974) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 134703328460868) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 12349374500) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330573015638421454868) (lf 136349643374616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651826838) (lf 1144016568389828666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621479638) (lf 7674728314962298044424) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195179) (lf 107764890763326) (lf 3195179) (lf 3195179))) (node (node (lf 35736342732817) (lf 117658213859356) (lf 35736342732817) (lf 35736342732817)) (node (lf 17114325179) (lf 1117002666804346952) (lf 17114325179) (lf 17114325179)) (node (lf 16040878251) (lf 675621313871790100) (lf 16040878251) (lf 16040878251)) (lf 3424615))) (node (node (node (lf 13221568645) (lf 981884780365135883) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 9371765743541136310324) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 8855446081551400173658) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 101165405241370) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 9371720692151699734552) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 109963377180726) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 8190984947447971807240) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 7231979452087373643814) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 7379472334386467536924) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 9371954898024021098554) (lf 12953526425) (lf 12953526425)) (node (lf 123709957996704) (lf 6124985642184786214924) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506485) (lf 936857580050448454) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453062808) (lf 9371981903129110954012) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602263833815416992) (lf 8855464086054305038408) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897103) (lf 8781370836397368541204) (lf 62129856897103) (lf 62129856897103)) (lf 3375481))) (node (node (node (lf 9740205143286557491204) (lf 981894675969933323) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351106279510458404) (lf 109963242962996) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 1103490769484300296) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708437688) (lf 7231916398394055458848) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626117) (lf 8412535036313332006936) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856932) (lf 8486466144289054965814) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066955) (lf 6051225685288554807304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7674701312056231444522) (lf 3260687) (lf 3260687))) (node (node (lf 2214830107) (lf 7379517370382741323804) (lf 2214830107) (lf 2214830107)) (node (lf 855787295844155546) (lf 12885524544) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 55531981545509) (lf 7453178237092054122508) (lf 55531981545509) (lf 55531981545509)) (lf 3408193)) (node (node (lf 15235113123) (lf 8855274919476792344620) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 1144031961552699468) (lf 55530236715075) (lf 55530236715075)) (node (lf 202317723467824) (lf 6272613643467817746454) (lf 202317723467824) (lf 202317723467824)) (lf 774702701744422923))) (node (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 131953475846196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 1103503964831989786) (lf 5839151123) (lf 5839151123)) (node (lf 141304358953151) (lf 130852622024736) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14429659287) (lf 900803493458673688) (lf 14429659287) (lf 14429659287)) (node (lf 11437260579116744491030) (lf 864793388137316410) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701911) (lf 738665111585325064) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 8191291214212866113584) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 7896071240443822080028) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956091) (lf 8265123235300205346880) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526599) (lf 7674638245168773726220) (lf 131407143526599) (lf 131407143526599)) (lf 3408215)) (node (node (lf 11611185285) (lf 9371846803936382615596) (lf 11611185285) (lf 11611185285)) (node (lf 118210990497987) (lf 123159932829786) (lf 118210990497987) (lf 118210990497987)) (node (lf 811091) (lf 7010528442413815775254) (lf 811091) (lf 811091)) (lf 10469212167)))) (node (node (node (node (lf 1409359877) (lf 819754091852234763) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 9150566939844758159404) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 139654620758136) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 7379400274593406222360) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 9150422830154240180278) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038389123694614) (lf 16443326538) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9482770504547611443392) (lf 104464611000356) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 101715094462613) (lf 9150548914451132366872) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 125356808634426) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338081) (lf 7674737322161552801800) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 8191291221909447508030) (lf 3375405) (lf 3375405))) (node (node (lf 10625612834976674545680) (lf 126454307012636) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 35738356162593) (lf 123158724870216) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857723248810) (lf 7231817312605183361044) (lf 130857723248810) (lf 130857723248810)) (lf 3375473))) (node (node (node (lf 11074183301) (lf 1080963973643681799) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 8043618184630142189620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 9150612001129799385178) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 6493992592248802672672) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496389) (lf 810731500911099928) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282405043) (lf 963870381587398710) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 81372987424776) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 8486276978811053899804) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 13556711498) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 6863008545114027376684) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 9371981927318366765128) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291503) (lf 747678907909849108) (lf 69826438291503) (lf 69826438291503)) (lf 3473785))) (node (node (node (lf 13490004101) (lf 622599) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511147) (lf 8855337974269622157364) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843385361) (lf 16442785800) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105533) (lf 101165807894560) (lf 2105533) (lf 2105533))) (node (node (lf 810731505810817156) (lf 837753098675372056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 8855419040162426601526) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489179290) (lf 6051252706886319079432) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211543) (lf 11409227818) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 9371765730346996776988) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 1144019866924712000) (lf 12685107381) (lf 12685107381)) (node (lf 1099008066820260036) (lf 7010483400919983849484) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 55528894275619) (lf 105564659515436) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 1026943867054456908) (lf 125907571876035) (lf 125907571876035)) (node (lf 141303419363505) (lf 720658409657204758) (lf 141303419363505) (lf 141303419363505)) (lf 10200743943))) (node (node (node (lf 11544002701) (lf 1026938369496236043) (lf 11544002701) (lf 11544002701)) (node (lf 7449485359) (lf 9371909858729212428340) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 16442982432) (lf 14430134467) (lf 14430134467)) (node (lf 140203773386943) (lf 7231889378995314442276) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 963870386017198226) (lf 8265042148516679974936) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503480342) (lf 8412580091001303466042) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364418639) (lf 93467615510536) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 999903583229689918) (lf 3277089) (lf 3277089))) (node (node (lf 1564833) (lf 9371810766343270563868) (lf 1564833) (lf 1564833)) (node (lf 69823216705591) (lf 8486511185782886891584) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 101164465717260) (lf 135805726941351) (lf 135805726941351)) (lf 3211615)) (node (node (lf 15369281669) (lf 1144008871808434220) (lf 15369281669) (lf 15369281669)) (node (lf 117661167575234) (lf 136354072559706) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023669) (lf 93468555034646) (lf 2023669) (lf 2023669)) (lf 1144000075715018763))))))
set_option maxRecDepth 524288 in
private def p27831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dbe3a9876e8f071e0c3ce47078f061c1a359c79b0d651e063cd87808efb1e6c3be46ff8f361bfa352c7c50d491c0e3e287028bfb1ecc2fe47738f6217f23b8c7ab0bf911ee3b9847a8d671dc423d400b8d66002a356c6ad00151aa6354800a8d4b1a9400550458112011c8224fd780963f5a830c09d01d70124075505f807a01ea32cc6150cb13de630a8f789ef718547bd45618c2e1582176c61905d90bbe30c82ee8abf185c2af45678c2e159a2b1c6170ac5159630b856485d7186417542f18c320bc2174c61905d1195e30a86568cab185432a505d8c663ee20e6c6190399416e1e483fea0b31a3c33347158e2a08fa82ac115034141160cf8050a057154400c46db8d821f1436d80c68e4b096c39a871d8f4e1c92328c6350ca10a7613e808f073e0a7209cc0690682415409c46e5806201ea36ec08b008e0d0413e902b0dba1f0c35f804700d21b943c1871d208a090282bc16d206d41563788240a04717143a8c68d0d0d1bc681186f0876b1e0c3a843ad876a197c1d6471180ca021c12a802700e11abe00586af0e21414e07980b4a0a30fec2584f65801e018a36bc0371ec90836025820c81071b5c041496192a60dec4b0504f802a0faa826c4650be1412e3b286bea0931ea43af875d0749411e2b887ad0f29411600280509faf0a047eb472d81061cb4076500980ce40227f2c2f51fc9402604e82f52011410e00e8074a0831b0c38c503f887e011c1df841107e91b4604186d10f861afc02a4fd99fb208323d6c7c70f5a17f281ac047206940f6361872aa0770f041ff5039811201660238058a06f00e403d503580420142819c109011209ec7f24ff3873e0a827f2c0470dca1e0c388820b001200147f246e5808e1b1c3728ff28e9f1e6c3a746ab8016020c35586a4a0631e0c38e47638f6a1d8a3b4c7530ed11b4e3698082833f402c0cf502f808e02140388053205b1b0c366502b813a03aa814c17b02f1409e1bb83a0a04b1f343a3c7c70e8d408e3cd871a9f631e1c3ac47d38e3a002c357c7830d5d1eee30e864a8e8b3ec43a247878f7a1eea36cc6d901051dee3bd87870fa5408608182d89f0f0ac416c47158e2a3e1c14e4fb587423ed43a2501f9f820b5a80ec62709ee19c280dc2b105ad40662a08f5ea02f060c1895015856e0dfc1a247c98f961f247e2501385620d14808c7450f961edc325500f83120c52387c17f076d084e02586d70e1e020c2de82128e2f08fc04186ab0e2d40363e187148e1b1ed4386500b8dfa1b0e3da86c2a0130124041872d01e1401e3e58744a00b3f0432547298e2e1ca414f4125806604927e1cfc30c951b2e3e286ca9fa73f4c14f50038da2020a800cf550f113ffe01d80789feb01a402581bf1fea08fc3858ffd8f8a1c5a7fdc1b3076d3fe601880789fef00c401981768dab1b5404147678e221e0c3b34ff5837e08327f9c051000603aa7f8c071053a1b2c394c7c50e511b863da86e08e5b1b843da86d48d631ac43964fef807601f27f6c16d0f493fae3e186dc8d4701243514fd180920084044810900a2020c7e886be9fd31e6c3784fe1883a0f9a7c4cf8905391c267f087089fcf1f0c38446ef8f8a1bba3b2c7c30ec91be609d80830dde1aae3e286d28d4f1be40d046a3813a020c36886d30daa1a8c35386ab0df21bbc37081a1027613cc0764fe581d601447f1c6dd1fc31f0c35f46fb8df63f7e3e286da9fbb00c403e4fdb8d621c427ecc71101061ac436c4fd7837e082a7eac29d1fa7020c3938fd18f861b427e7c17502e600e403e47a5807201e235bc6b70f493f3630e86bd0cdd3d6630e8f588e871a342e386828d771aec3a14fab9f561d127e5c1d103a6184a7e4cfb30d7b1af43e44fc781f20c527e2c61d0ce13e967d287449f870b647e0c7b90e631f1c3984fbb8c323eea35ac7bb0d6a1d641d046bd8d7a1edc3264fbf851a0e827dec62b07e212627ddc2bf05d50c9631b86150d2e0c9432a46538c2a1a4c3294fb98c2a1a4c3284fb78c3a19327dac6bd0ea93ece31486709f631af43aa83a29f5f1d5439dc7cb0e751cce39983a30d6a1d627d6c7c91f571f2c3974fa9855e0b627d3c0e905f51ebe3d785fc8ddb18c434146b98d721bb27d2c7cb0f6d3e8e30a86509f4303a47094f9f8d6a1cfc17d47758f961dd27cec7bd0e653e6e074849a8ec30a6c0cd83a48d430f7400587610f861a827ccc66d0ba23e5e3e487cb0f3d3e56314837b05f13e4e006801507c93e460e4826304953e3e1c583549f1b0f242184f8b8c320cb41b282e88cb31a5432c4f898e123e1e3e187269f0b0d841ac4f838d223e061b386669eff103c6924125824a018a371c79b0dc507361af82c105d1072e0e581cd0c2512b631f84010959121e05584869efb181c30684ae9ef71a5c32c4f798c66195a08dc11b1eef029406d4f758c2a19627b9c6150c6219527b8c53108dd12ce2598609095914ce29986669edf14bc3334f6d895e12b431f8f689ed70f0c2184f69883a3d9e1e084009ecb108c0314f6388fe1204308860305d207ce10081f300313d861b48666839f073c1254f5f8c96156c7aec7b90f171f1c3c54f5b8c221824193821906293d66325866f1eaf1edc7aac7cb0f913d4e31084c10c993d46311864c9e9f0a5c2eb4f4d856e0dd41a14f4b839e086a7a4c29704ad3d1e22b845d17c5) (q (ReplayFast.packedGroup 6 0x42c663519b9d863d1679e856f1e8946661bd8fb3232f0e848cac75d0fa9464e1b1814502e546461af8666a31f0d741d9518d8a86162a8c5c27b0f794626306861103b1461e163836106a91db6144820c8d871184361876c806300c403151858c7a1a0a8c1c3630ccd460604e80f0a2ff012436c45ef87a2184a2f5c5eb0cba17ba8bed09b0c9d45de8bc91770c3611f428480e30a1245ee0c184aea2f32ff42738bcea2ef18845f85175826e0d12872c35d21c945ce539899d018224428b8c7b90f1615628b7c35d0ccd45b62e3916b8c721a028b4c6430c253e0634e8f80a2cf101421451658c6e0ca432a51638c8612ba8b0c31f21d542ce31e838f2165457e1ed85589f9f19947e7515d9f22419a8adc5430abd43362b0855f008643328acc6430955455e1ef83e10031413e006904ea2ab0dec1d15153851a174a865c78d0f451e468658790a2a307d4178514f9da636041288ee88e8718e43a1514d86e61a0a8a5c36505d1452622b85d0a28f06d41db514580c204ca8a1cf550cdd45062d68666a27f16cc337513d87f610a289dc5c30bd144e62ad91378f1e1cd289ac2af01820b62828c63f20a144ce1bf8f58a263094c1278d749b1f1ee4398901a9acf359c1288e889a63363c69881551b2144b63178fa6a1671a443424dab8d6e17426a8c2fb2166192a69ecd3d1aa1357e311912c9a7b34f46d581591abd3e7e1a287470e79387e7cf87ce9aa3354470f512fa1660bea896c2fb0c9a42ce35d87c0a05b186485947a7803a014c81687a6a25718d432a51298f321f3a893c5090a71449631a8d9d8d2e19526a8cd9d02be354269ec15302aa34f26b2c1591ac9448e7f180ea83ab07540eb8612a24301f41b7807aa23f01ac224875ea23b0a1c36a44a38376079a1e5c4a30796101288dc08b011a3a3a88cc0392229445e08680eea22b098403e51138c4a19ba12ec25d22230724125510f806a018a3e4c7c90f6d44362ae8f5d0c95442e3478534a2130fdc00c510788fa428a882c5d322071adc3df5101a1363d4217fc4310b490bde17b85f505fd43fe2c0821aa1fb1a2c7d150fba05a01c287cc08b00a11b6e20c86db00a51cb6024872ca1ef010c00c50f58d1e1a02879c63521e31a547d150ef8a9a190430950ed84f206f4127823ea1d70afc1b682eaa1d30dcc11e8352a1cf3e743ac50e5870e0b1c1a94fc986fe3f22871c5410ab543862b990df8ea61e223b9c7730ba5437619c8f7aa1b7034c17550d983ea0ba286bc6970ccd038e23e84dc81bb038c00680dca1ab169c33350d387921002868c539031a0ec2867c6930ccd0fb62d685f087c70f8c00883eca19b0f0c1f250cb8e720b5a864c1910a71431e1bb8346a18b05140bb50c38c860c4a860c69b055217a285fc1810a6942f634c8666a177018409a50b98d32119429e50b7855e0dec17d50b58c1a15842af8043078a0f92859c3650ccd42c615f82eca15f06c429b50ad848e3e12855c4f109b942a62a2859ca14f06cc1d850a58c8603e425750a3828a1372850c69b05520eda2a3c5490a8e006284fc3610ccd42760d3853aa1373ec41d15099832214ea12cc29704b1425e1b983a2a12b091c2cf50938a8a1582848c24706a50d261588348a11f0a8c1d7467d8cfa0d52846c7870c990d2e15b837f069535de0468085011635da845c54b0b3900a60438437005201d2844c47d09b5421e17a80eaa0cf16a48335085849e06f43945083807a01f2815c02100a915f62a9902a8aef15dc2be8612a1030f341e58612a0ff0db4174507d807a41ee7f983e4a0f3181c32a5077857e0ba283ac63b0d1e142434250739f5e0e82838c5450abd17962d385c50b41178e2f285e30ccd41be01d826b84d601f238cc1bd047e1c640f4506d81b6038c05482e8a0d7172c2a585a2a0d30ee41f947738d6e1dca822c01d02aa4112833c5450b4541962d385a2a017402c0d0506385620d0a821c2d70e621d5c1d0504181da1b8c35646a78ebe1a9a817c3c108091b0e3618054a027186430a833c8f871dc439742718b5609ba136c2710cca09b2394c2790e5208fa057c013015e0bac101471587820fa2002c25104f201a43e180050e2909ce2d58272a01301a412781bd0e29400e82080549feb1d741d14ff3878e0f143094ff180a23f8c8304f738d163dca7ecc68f0c7614243404f7f85f21f2e39d872e8e331c1438c413982b204e23e3c087004e09543e147c585ca0c5e01f80de8273026409c430f861e182c18b47678ece0fd238ac2790e291f0e0328ff08f7b012c7ec47b58c46404a109c28904251ece01980de895b12b42574139850604e23d8c27d1fe51ebe14390088f57019481747a780ca410a3cec2811fe91e6e20d8f7e80ab011c02a4051808e014202bc04700ad014e02380528417012c105407580ca01d211fc069047d04ee033813a87eb01341fa407180ca01c21f9c04d07e5083e025820e8423012c10840f1809203c2076c04901d903be02480ee80e70194039424180d20902328c6150ca11e663de87ae8f2f1ef43cb47798f7a1de239fc7bd0e7d1bae3de86ea8f1b1ef43c647218f8e1c8237ac7c70de91aa63da86a88e0b1ed4382475f8f86400a3aec75f0eb91d363af874c8e731d7c39c47938f4e1e623c7c7a70f1d1dc63e587708ea71f2c3c9447b8ea611ea3c2c7530f09) (ReplayFast.packedGroup 6 0x1c8a96fc2c7072a0d5296ec45108494b6e0f1861d25ad1dde3988776a5b30a5c0f19042a5af1eec66acf5f0f7217e466a51a983c644348d487918bea1e4296ac5af213d496e27a925a9b6f13ac2728bd897c703040c98db697bb2f7427384e517c52f7661c84eb17b94b4e27d84f518554b462758ac296ef4b445ae84e716ed4b4627284eb16b530a627d8c2887cf01041f349af8a9207c42b04995a5a2265427589aea5a313bc2768be2a59f023c8c5451b86f64b3c294851b074646547d952cf86f63d4492887b70a3e3d547d9497b94ce2d74277897a94cf13ac2768972929b299c277894ca59b16b41e852cb89ce2642964cabd09ce2b1a963d2c709ca13a44cd52c797ee13b44cc46b58d6a192a962cb632587139c5ab52c18b660a342f652bf97f6139c5e652bd98024aee2738bd2a5732fe42738bcaa56f0b1c1ad52b586f6410a959c4e717a14abe95784e709ca2f22958cbcd09d63012957cbc709d62fda956cbf909ca300a955ca6f09ce298a954c9cb142e03a445b52a78bfe18042c252a589de27e2951ca6309de251a94ec3f1097a4a72950c14b072e13743048684a53b4a74326529f8ea61eda94ec7bf0f2615c284bc191212d4a6e0f192998a82187c7af4fbf86e63efa94bc2a9075d4a563208314a52718d47dc5291812e477a947c1e3203f407c7a8527986c6051493c528d8d264592945c63f07f612aa89cd13924fd4a262778bcaa50f187c325528585524132941c1b50a714a060f1927f855e0b5a903c363240d17be1e785eea1af0d7486b527d88ca179a93dc191244149e626e86030ccd49de037825aa4eb0d74163838706a949ce939899109d6266a939c4ed09de2f22938c9a309de2f42937cb5709de25d2936c44f1fa548ce146826e9b6f0dec9194da58c422dd26a3cda51b6e05546a3526b826e038a934c485029a13727c7c60b1f1d499e31f85849feb3fd43ea52658c3a18a457452639f0a06141a9501f855e407a6adc06500ce356a930c4bd0c91497e31d8612a4bb05040bb525b89ee3082846c61d21194966190830ea4af0d9c86b525582f614e2929c375220149461bd9100a49f04dc1a4524d802a004406f524b8c2a1a5433352498d3214d2923c2a504ed4916314837b0cdd490e311864aa48308642c4523f827a05d291ec68f22d548ee22885d09f573eac831523986ee1eec7d290629f833e1c7e087ba87a30f441e1855ea46f48bc90ed21d0f9d1f0e3e18fa8a46b16d47e652338e663ea2918c7b90c9548561519214a45f18942da866ca45b18cc2c24ee79f3a0b6a771cee31caa1494773522b89ea13dc5f452298972130c5cd51dda3ba0e92913c019059e48962408612a4473ec432550cf8c2a433a910c6990a75389e1fd8e26a1af185486b521f86923eac80d47c98f9219328d9d1b31ea148763c387baa43716d488952198e8e3d3290bc1f90ac148560fc8276a427018409652118972242a8f3c37f202a474e812866e8d8702343614fc98c523f22057c0a5015d44c631291d29acf44c46b350a588fa429288ec04b223941560449054800b021c00251cd8b56479a03ac02700e9472e8e591cc8947008425151278d1e449a826c69920991ec604787b08f5700743d550db86da436a907c37b1f653e3e1ae8f8e9d7f1a4475f4ebd85823af2854c5a9215144ae34a912aa2c3034c8b0516d8d1a45b2376c68b0dd948363fd886589de2192905c03b040548260a284dea40f051426e861106b1481603380690691480e0f1825aa40316ac2d48818a3ff1e1c32551fd858e0c428fdc33b1ee947e6313866c9d7f0e3c8c24ebd86be0d4a75dc41b0832104c75f8ebb1ed23af28fbc60f0b1547d62a285a90ac147ce2eb91030c9d47c6160835f06a94716127829c9c4f18ec23e850f0955359628780e29ab31a3c3424c539ab23594713462b8c5618843138c528f37243427488a08387070c694879b1a55070e8e281c2a1f7007487d51ef83760a1c10551ed8066029408e80daa3d7153c00c46bd8c3a1af287dc08521f601428dfc36f0d3246fa87cc01f21f147a60e3821aa3cf091c13751e58b6a19bc3e7873f0f2e0be42fc8572a1c3150487185b521c1478e25d84c1181145c630f854122e2192a3b6c56f0ed94786366870503d11af635e866c869b0d347c851df811e1cb23c2c089003e1e126acc15f02a635628eecfb10c9d476e14b83a4a3b308a42b051d781121e12805c2f520651e16084900b00a101d612a80748dcf14043c286e6a3ab06ec105416982d201ea8e9c5b50ae147462da837b2225473e310864ca39b3cac20c8f3aa39710342098f30a39306fc3de51c783c60b6c89bd1370ab9471620984111e81470e3e487baa38334942058d1aa37f16bc33351bd8c4646ee8028fa8a373094412a8ceaa36f05141638354a36b402c81a51b38f721cc47d441c39e72106c79d41c1838607043b851b18a8615827f2c2871fc9388e2ee86669ac71a6c8b7458d8e620b6a2c4c58d0c0e16226aacd551c4605646b14d5582be054c6aa51af8212365a8d6c61d0cd9462e0dd918aa3570ddc7e24cd58e620b5a656c5410ab132ae6558cad02b23352655c15f02a632aa8d4c1e30ab9469e3998f86a34b16b42af51a38b623e0a821c2af208546863c890e2a07b40f414f50fd8c6243f28cfc6251f3316d47cc519d9a16))) (q (q (ReplayFast.packedGroup 6 0xddc4645421a05205da969d2af1873136c0c384e0971b185c2d6941d0a8a433485a9397255d0c5e0bc8175014e0c5a27bd2d309ee30e25a0cb4117194cb60bf8170985f00640a088fe8c57190c99642018c5630ba0f9c20103e543be15f90eea83f140c071541d86c642f2a0dc24f074150662e1859ea44b18fc9125417839e4ef2a0ac65f02f1504e2d68560a82303440225361a6c2302aa07c18d06a93b2e32f85e89d23503c7658d7904a63a42a07d40f049e09546b8540f9ad20944742540d86f60ddc4df540b86ee0d12a04c4eb16ad50061ba8a36a77b16249d1905a8287050c9de516988fa45a274ad401212535f67708d7d04aa3a52a03c0430abd50162d6913aa8070b0417554018b5a151486693f6a35f0f0c00c50938b5a424a668ccd11b6646bc65e53ff812e03b2673d2cd086133466738cd1021e377a673c103020a339a9fec3cf08611cce39982d6a7f71d1c3d684d3068907ce1b681f2a06739d46958ef91c2e40cc76050b78c5242da5a0cb4106ea2bca9fcc37707454fde2a285ad27eb168c0e493e6a7e70afc8b447cba4fe1f2c85b53f1827e1372897c61d225e3eda9e7d3cf1b9507ce0f993e327e14f2e3208c250c252ace9e58ab2a7e3033c17553ef86ee2a329f6c3c127c53b3e7678e95049e3b8247dc5ad27cd14b647d852ca7d70c540588612a7d3190c91253e78496168a9f2c0cf00314f8e16182c5003130961648c24a7a3062c0994c2585960062582c8f9098e2e7a559cb0506fe2aca27bc4f7184948ae91593d0a673245c99c8c08a01f403c18853e18a2e4f7e09f81a302e54eb69d68b6ca7bb190c24082cb0c254c0e9818c1e9f8f190c7e353db81a60bc29ecc37723a7474c1a34a9386ee0dec5494f1f9e3e2db29e7d3cf1c1d4f5e77e8ee5073e397a9eac37706854f4e1ba88e4a7a32fac27d8bf6a79f041468753cd95f20dfc55253cb86f60ddc54f502583160c3a339c3770686409433953c98e7e1f3a054c0a90156184a9e3c18102e54f1680d83771f554f0e2a292178b56485a6c7cd8f0f754f067d6866c9c673bb41a08e32a77f0ddc90d53bd890a137225ac50b01fa12d2617c61f185d48a632587bb24514eee1bb8f58a77328b41bf8a38a43b48748d653b7831a0d5a9dac5ab1f01309e53f8a61097e231a5d8cc27176212fc49253b397ea246425f8ba8a7632d845a284bf11d5451607c832722894ebe2608914a75b2d8426088ea97d324342608be8a7570dec7ac53a98992242a9d3ca01098222aa9d2cb45097a2d829d1c63f0b0d4e860c1812ca73f2fcc48b84bf174d44de89b82d6a73b12c40c584aa93db27a427389eca73729649ccc4e714a94b5e0f192d6a72f0514270539589ce29aa9c9c69522c94e461558230a71f06c429e538d8472443c1194f9b89f63e6a9c5c5650c914e2619690a0a70f280c9c2c4e713f14e0e9b382e8a7030dec1d04f9b88e63e6a9bfc1451f9d441e2819106a6fb0a5c8cb537ba32a19ba9bcc37b1fea49129bbc63321e14dd69598bfea4f713c493d537386c60e5c98d5371898e24429b7c4eb15791e463c8855aa3d718fc309854d23d54db61b1931b827a0d522a7c54f26354dae0a28354a6d31dec24d47c98c3a1f2294bc321211b1a6c94b501da03a42343e74725855e1c929b3c1ef03f600629b2c641043215349b1c3f90b154d862758bd2a6bf0cdc850535d87f610929adc7210ead45b60c6916ca6b3024c2e7935784fe3f4a9aac0e91c2d4d4e2758904a287450c3cf477785b21ddc24d535181061e04280534383c64d0a9a7c13702e54d3619a8656a6270a5c989534b833a24c29a4d20f1f5a49fa392c1e30e493b9e0f18ee704b50cae1958654a09341242eb5347852e3d3c3adc75b07411ba639886e8a68b0aac11a4bcb89d62f2a5d5c14517554d0e15791a0a6830cd47b9533f959624440748beca67b4204202533b82e605d401c80de88bb11748f95339898a2e9a3adc6b70eb54cde05880fea66b18e4341533388fe497a998c33321b54cbe19790daa65b11fc309532b807a05da994d1570abd4c9e1948656a64b0a5c2e947538ea61e7a991c295051e020a990c4eb14c54c7e604931d89d62f4298dc2170b154c662c582210851499e1fd9266a62f0abc17d5315866e04d2989c19d07494c4631d92f0a61f01f40bb43e5801e005c1f2530d971e13ac5cf530b83fe159a984c2970d691c9639282d6a60f188c30f8acca60b18a433753039816130c5d453019816131c48c51e58c52479297fc2af0c460be278fcf1f16c948a630f8a889e3f130c5a24e679e3e48a473352fda5f20d4a97dc1af1e4705cc0c1812e9e3f2fac60484bd173d399e5f984b7174d159630e86230c3e2bba2a4c54903e21592731c3b104520eca5d5c36306aa05fc0b948ffa5f20d5247dc4c70972130c47d452d8a5a13042648baa8a5b23fc25e891c8a43148478f852d1ccd148629185211cc514967328f1d0a4a3c8a97cc2cd059e0062553c64d0c4618845534f8f9f1e4bc297bc45d1e9d4bd614b83a08ac707fc2b152f38cba1a0a37dc0c70df60682978c69107161a12977c6110c120e5418952ed8c2e0b342a48612a5d7190410c85430b0d465e8cb866e9b571efc22b8daaa3f313ec8fc52e989f646b2973d1050f754b962da85d0a5c70ffc2c552e1a48a0dec8cb4ee79dce) (ReplayFast.packedGroup 6 0x4e8620e8c98a6bf018405b93a126bd4e9630b866307863dac1f584d926554d7e30a86170c322fcc5f68a6d0f2200ac03084070202317c647805702421afc6398feb27fd42fe331865b29ce4d7c85f93a4a6bf06d49af53a5a9ce5374a7a94e70c0a198c32d93a506aa06aca7c53a5a74a53aaa7cc1870a714e96a7a94e70bfe4e945fa94f78a1a35629d2d4f5274a0c9c64753a5a74a2a4c64854f5a9ce196c0d594f3831a14e2a78c61707c553ae30a8bf2a9cf53aca7354ef8c464d92a73c6151cce02dc33194e126be31fc78f85ff0c06539c07b8c8929db12bc1cf818d192153ae080840700c2317c00f80570d7e3faca75817d27fe31caa75c06118fe02dc09680f70316329c2918beaa9d31d1c80a54e781ee4e84a70822f025d537632d81ab29b9539629a81810a79537ea7094de8e2b00dc38a54e38c2e1c5262ac3e318a953862ff8603030205f425754df8cb653762858538a6e34dc460154db980a131c48954d98c2a1864a6bca79122e03044d154d58bfe180c1fd939ca62b06bc98a4bcb9796300aa69c0f702594e862ff860301ee12bc0c0812c9ac34e846b054d18cb642fe23290bf2171533e3208318a99b16aca65c54b0b3d3e3e0c0817b1f1d48ce1ba8f4d074208f491954c98d220d9c1c7908ea29b0e842d9914c9f0b078c3c8424384863e12a37c5c90b09503e2e48ebea7d34fa400c54038c7614543425369830e503a8f0c6390b92161a8cac47d27f9332e0238049009a332a72dc08d0112396a83bc36306b20b7416780de8f8f0e7c13e87c69f6b19940ba4e218c4e4da433846fb812e1bea6d7c37f056e0d0a6d4c54b2805368e05380ab09b9368618e90769b3f170c8454d9b82e244840b94d618cc605ca557cb8916020dfc5574d53810a01526a3cf4d06ea3ed263ac69107221a123bcc73f0ef20bec2fd849c98c746548aa4c6198c631d40af8c6098c705640a98c629a8335040ac81531ac135066a9815f1c411d9e3b38d409a6f366c69b444d9a8e113469fcd431b4605546d9444d9a7e366c0dd8767089a367c0aa8dac8ecf36bc0aa8da0889b11343b34d9b9b3605546d44d3f9a7e34dc6a0844d03761d9e1dc840b0ecd46762058982a207440c2eb47079cda39d42058e7080eb009c12a91e100e91b3e38386ce9c0b467408a81091c153416682811502123812682cd05198933de67b811528dd34160858d0499ef33dc0858cc0927b139c49e40ed813a03b2804c36902e937fe2098e1483ab07541254df19c0e37fc8768df087eb107481d43bf877e111c1fa4b9993ee01bc5cc4345856e0d1269acd3b1a6a402469c54c78dae14f2a62c5b10abd4c9e31b9326a9870dbc2d5924a8a4b1a5429e45218a421492a60c17d02e526c61e4840481cf039c3bf419583322e0c47a819512fd06660cc89b1032624b20ccc19d0332228aa5fc5ad218151d62d49474a97b012402582fca97719942f846a98dc21aa423a93fea973141426e54b7823e335605280fe8f2333542f9879099ab3354325503d811640f402a54b5835e0da49af54b38086080a83cc33503fa52cc17486650cbe41e42b054b38c16183c32a865d0ac1407625c901ca9634f8c00c80cd05d552be1e083eaa95b0d7c17754ab89e24662a54c2bf294f1904a52c219201d528e0fe854305d219942b054a18a9a0ff42c5549f88ca10b2894d1290ce15276308860b095d526e45584c7140952669d38a0ca1df1864877477f8a0204ec377877ea92f16d489950cb8ba2432c2ac54199eb24b9c1b99418a92b16d487190cb0ba5524e10c94918c82523e2a58586a91b0e341d6548b86e6081418854898f261f42a3ec36528f9521e21784daa90b0e04a3d5001a436400487154838b0210a2a40cf4b046551fe18d8fbaa8fb0c6c83b547b8126110c7ea5479808646ba844c50f211151de47f80ad0031336e045809319b51f2e31487ca9c3f18a470f8fb287770eec01786ac8da3011c36843f3888e0efc1f941d78496075c2ce50558a46415236dc01f0db551d62a2859ea8e717142f45461a8c21d5aa38c5c50b3d51be0848deea8db3ac417a8efca8d7022c02a54698a964252a33c61106a951967d68f868cfb182c304814521460d8c33e5175856e45d2a31c36306a951863a3945f85620d12a2ec3370265440e881864aa8b7040c1d14105820a040c674545985621dc2a2bc2b706ea0be2a2ac5c52151514e2d7869b054e17a2a28c3612121506614683aea12b16ac84a46af83761abc8f7521586ce4852870c62521c1500e2d39418a7b70db49ed538986ca4e228e6c361239901d60438074a36b0d7ca01432b8c6e1a5419546a380ce1a8a3b6c08923691d9e2b787670ed9513e15281f5047551360198062a1b30dac86c516d8d1e14e23a1d16d0e85512e2af89af22ad51262d985d0a88f0dac3335365a136192a2b1c2cb0592150c9b291570ac63092a22cdc71a160414705544389ea3ecaa20c377232d50fe8e58d2aa87b03ec20084b0a8770c4c10f8318a7d330949f44305860a184aa1cc0f3062950de2688fc4a0fb182430580b4971b16b430b8b8d06de07e415285670ac209dc307860720f950d62a1864104324b8aa19c377147550c6187821d0ac250be3078607062550b610a81d8971b2e3474a542b8afe184aa14c4f10a71509e1bd8377152150960c58538a847)) (q (ReplayFast.packedGroup 6 0x8a400b80150022092c06f8363086e314c69e93b327620dec46888c3118e113221bc49119a250fc44f42e18a4a1a4c23482670c6e18cc7a58507030e06340c58531211e18d42d385e90b3219b445f817105c2076c8fa84370f3612441f189831ba61c1c0818e16892322844cb84bf130510de1f18c530ece34f421b849f1a6234dc24882f511a5127e6a0840b11f110de1f184370222041c6f044379a6234dc085849105ea36c46998dad086e2afa170c52521fa11a434981870cda14c41338171117e169c2f485b3047a3dd4283818d031618cc84786350c6e186c2788615118a230c88782e11f22098c4528cd11ac6127c463c1131955230e8fa83e3118637bc6de81031c91230e461810b0222364a452d10f05c23e441318cd11ac64ecc9d8895b269225144528948918b149423481870cda14c413388bf0a0e05c43cd4267a242099c007824b06c601fa461c1711c863914657919c917f1a4c8fd48bd86f64fba45dcad3164e0dd45b748b996562b641ba8b748cdb1a4c7ba82e30cda0dbc19d80dc8cdb1a4c2d3852508d23dd42f486370c663d2c303861506760b8c2cc85a701ba50747c893e71eca08d224fc49f117219b445e8a61148622ec4a2466d85b61cd4397871d1eaa19b44c789f71732096a45ccabb145e4f0416d449f917e230c24f82db117228d45168943097e0fc40c98e6e893f1cd4397871d0eea4f04571849f15dd230e55f84ef12b922fe49288c7114a252452488c31177064c9bc48a5942e22fc45288bb118a22641bd83f100de361250bc0e9097e385a463c8c7184e29fc529895101d2064c6ef492585b61cd4397871d1eaa1dd43368a1717ca0fc424f892517623e825f2c9b7144e49dc5f2449f942e0fc424f4a1797ae26ac93b8a16893f11cc7de849f097e4aa448492771145415669e8b0b06fe2ada292c18120aa149498650bf816a006282ac6930b4e179c2e19055211f100c2528fa2a0ab169c34985f1038608bc7ba5005a19a0f8a7d2c4ef179934fe7a88fa51e99314e6298d3e9b7716c490a4c6398c6483a6d3c6332699357612982511b75355615285e89967182c3078584995f357470c81591b4d1d9e6aa8766990f321c657824f1965321e128825319d9318630591f698131a2c8b24c0586ce423a4cdc35d06ad25a631c854b28dd242e0fa93da90e316bc867486f86c209843f0c18506b11f7e58d84e912cd1ace00c814d11fd1abe27584ef12d11ab61b581f504dd132e1bb937b27f111ee1bb946127f1083e62f820f19450fa6281853487af196c33085f0841f104464e40c3811a022c64340bb8c46401493f40b98bf20b5a02dc14524e9002e02d86170c2a186400588c114da29e453984c7099229c452b820f29a2535453d8a77017229d2005c00b00b64d4c00584c70c2a4c74005c00b00b62fac30a8c09121e132458294d5180a030c05d92870f72185c6018bc90a821854604861f10de21c48b88f5f07b20b540ef86ad0f5a139c359400b80b60f5c00588f90c2e244448283e307b63262005c113020e002c02d80b707d200c462f43e98cc605e40be8c7287af016c30b861529a20f5c4858911122e2454a6a820f1226246405cc54101721eea1ebc107022231cc0be8c7e841f538489340c5836614e205fc5cb0b3d02e63db8f550f7e1e4c2ff8603226248bc1f784f10955002e02d86170bfe1864301917309963184005811129b2132426380b90182260c4cd94d5017a53444cf89a51342150494385b50f7e48743c984f122620fbc25540b9a9b20bcc30c861722e620a44a3882714ae29c405f80b929aa323c05e8a75064229ec914861f0a82291c3dc87bf0f821e2c3c9875d0746534453b85b521c644c48b8857307721aba005c05b0c32002c46040bd873241d2005c05b09962284630800b29aa23e410c87e10fbe536405e80c505e6186430b91730f22077c2b486170bfe5284641820f0e161a941eb8c9907d200f40b18c688017016c45087e10fbe536405e80c50c32185c8b989130c3e150432587b90f16438c8b882d503be1eb427483bd08f6002a630c05b09961864302866329b2415463088c11462041c263811114e231cc63f817f030641d41aa8c9114f60dfc51e5055a9b2228408384c70222266c4ad86050cc631cc63f818302fe41d41aa8c91134a0dfc4b34c6180b60304362477d87c63262362c4ef1209132e30c890b132e030453643f387860faa02dc05b066e323a02dc4cb07e6016c36294e30c2e0fa41e18c8f020208bc09482270246327464f8c8918fe320c639806b088e09ec94846c587e642fc3628c99082a11ac65146c589960fcc5cd8b45191e17fc301822f0252048c64494ed18fd132e1f9810118c2317ca789055192a015c362877d1946149c2654c958832106c64a505587e6317ca78905526bf106464c505587e6317c85f8c610202015c362877d099614642374d6188821182649c41307c6324a630c617003e00b462a43f3a6be0fcc63046c3887e1b0a1f9c061016e04b463f83f302a6060c63c44a7a0be10a21f9c101080e018462f801f00ae1b1437f86bf0eca02dc09690551ac2129c64e842907e6327c9d2905e9ac302dc6b0899698c3018462f935f080e040400f80570d8a1bfca6e8c6118f2007c20380570d823f7c04c80c6a9bb061c63f8c6902be4156653905518fd) (ReplayFast.packedGroup 6 0x4f4c47a4341832a3fe47c6851106824f5c1dd8d7d05c104e602f8138886f16044d8828300f701ec86143bb86ee0e7c77188e28683299c476407b80f65272141d1e90475099e21b88da81c3397c670810d1bb5015e2c080031362015c070800f04360c7407e82bf218503862c080030792434c4d8859500ae4f8c13390ff23d2004c070907f05da036c07b8061026606040bd81ab01c64b1a136cab3168106de7a88aec8333509c9e640e18b02000c4d8808d0b4e16541e490d300ae3af413391e927c63e2c87f80130c324a4c2d982270666088c82686ad1f1a465403e85110c264fc430d84a901b606dc0c7813701c206641708cd1114e22dc45a9133115106660db8e9104da066435793610506359c8e9428386fe10da136cc8719fd06660868113022a3642070c1b713f23a440708cff04da06649ec8b1283330664484810d1bad09b64748113050503860708c871ace043447488df06ee2422133c619232a4fca0acc561234a0f848f4821f02b103c645684e5115d03860708253049e352a070cd4904a2379202bc581000626c402b807b8a223e3202bc0030b0226c42d390d32526101c2e680f104ce41342f884211f1a46549f880ef21fe47a4007801301c201ec02b818309b9015e11d80ef27e2122402b812d02f6137202bc26d067a0e7402b828305c3526c506405784da074c02b8ecd05c246e465842e18226022c87c86bf0d8e3fac35893ff054209f46fb405784da074c643801f0226015c35f900d1fd64ffc6f842838506370469c82551b710a0e6ae8c871a76022c69a42678b02000c4d8822304ce03f4a4e90c284cf0894001858121a61784216821d21fe003c44f40f1800603c47c6415981fa04e661290c281e3000c2c089b108fa4fc407882a501de43fc8f4800f00f609b2078c581000626c423e93f10b4e434c2e6807f01e217c421080ef21fe47a4007801303723a4407082e1020203dc096817b050604e46b88cb51af2099c6b44139827238c40ac893a82730d0466e81391a1d0d0604290fb0e52056471a42e19d22074c141cdc3197a36f46e28d43010a42120e9c8ab127603044dd40f18b02000c4d890d30bc2087411280f121fe003c44f842c81e311f4077c0fd22c50236346940280071604001840500b30f3483240038b4e16042e680590cbe177c2ee85a30c1a183c30383cd03a6100410d82f301fa430ca1d822704de234c001808d118603bc7408deb1d363a342578ea5030e043436e8e2c81df101c244802100aa03bc35f900d1fd603c48768dfb0776445c8c0817b1c6103c672c81811ef9023667e8ccd050633ca001c407079a181c307860d0912000c04680f119fe0a0e24481bd05c223148c086df1ffa43b4680828306820902170c1871ef903c61708cc2811b01ac01080f1011a10fc02a86d10d921dbc23184350dc609e413e8d6f21063b52371c6e321063b1c1418eea8dc735b41418d7481e303c40458d771de6396c7f6803d02f642fa078c02100aa1b8c84280f105063bb2371c6c70d621afc7f588c71d923b5c6fe8181030e1ec48c08e1a81e3008402a86bf201a06f446590850482061c7194003880e122446e911b01e2000c6f68e831d3a3a3c2578ea7030e043436e8e2e800701ac21f800281e303c473d827d1cf903c613c82831d11000e02380830da21b8c00d8003003a01f40788d4891bb01ac6768ceb198233d46788279009210fc0498fd32106321a469c3d50859232e0238055210a1afc77b8eed0506447a463c06b1d923b7476b808b089209f436848c599b2336c84242e1998a0b8466748c38116023477a43bb9ca203bc67e42e18126421202cc4890b0217342d1860d0c1e181c1e681d30802086c20382f301fa430ca1d8223064e0c8411385f11ed212bc0c0818706b601641dd82e11c8e33cc01188c285c300bc1708cfd1a06229467242e181de39441708e731cc2389472c810d0db903be04480550d7e40347f580ef1c0643b46fd43bb9d4234544638e6a80b3231402c83bb118e393c1338e56918f008404480550d7e40347f580ef1c0243b46fc43bb9d16390c73f8e991bd238ac67b86dc80b3008c02c83bb118638fc70c82e11c92022c0868ff09187022402a86bf0d8e3fac35880ef1bca1ec46f343bb9cf63a1471e8de31c52023c08a8ff080b3008c02c8e530112015435f86c71fd61ac40778df50f6237da077c10901dd01660de805905c20eec1338e1c80b30224461908500b21afc7f58ef9222e381a462ccff118a341c4528ce8918b33b466f8cd719ee33bc1cf834111b90eee0358049013a460437183ba91873414452c08f2109227e00b81d328260faa3d3cca9193a15bc6414767810a1e9a383c03d07e7185c1f9466d80820382292c14b23e1127e2e1948e892306ac29b444d835614e221bd4231195097e30a86930b4e097c33343a983b6473212fc69304be3e8a170cdd91baa099e045908484bf149487e85a70d26182c30386330c6e18d4234908f0a623dd40c5818d030e141c12f85a306b63dac21880150022448413382e30676037a133c1710676018c21b82e10ece314c03193b3093e099a170cc530202018c9d988c704cf41548e58cbe84bf1a4c29290fd08d23dd43038507030e06340c585310c66423c31a86370b4e3d2c13382e10bc20ea412f859d1ed610c419d8335045e)))) (q (q (q (ReplayFast.packedGroup 6 0x35c638b83429adf185c8a04d6d86763de26b5c42d205e10aa438c36f10e135a634a86549abb0adc8964d4b831a2a6a6a4d1050c95350e05b934e9a8316d47ac4d3b8432496218bc31704ed17563378f970ba934e62da937899ef16d43128cf69a6f0cec32c4d35a8ae1e747a64d339f624fe2533ca671e6d34c623585349a4f0b9c06e4d2183c6468218fc31f296203547dd4c758a2631d268cc51127e134562e4908b0b4a16ac0e74d0586c605149874d0386ce42340bf90a09a0315049179489226133fe2e5859c99fb1a748164cf7a2861742471c5b511c533d667a84bd275133d647c84c117351c5e034871699e716d490d94890ae50bf607482fc99e309240ec4cef864a276a4f4c4eb13d133b6174860b0ca93336666868499d73ebc17c4ce58b6a4b9a670c38b199a4bc22b3c5a90acd337e15b87ac8be7143c85240b983c61e2c39880b90ab514fe29f85f3227e167a47ec4c71f6d23de25c91ce8bbf23f427388f68bb7177c2ed866699bb183c16582c922ae469266dc0c112e933663498d5499af0ac489b4ccfa2c6456407d9108999b1a440c083b0997b372c6e28d97197a36cc8058dbe998f003c00980da998b267c48980c114e9330e34e916e9983171475f4a9395262d825aac37506fe2d5265dc175007205ca65ac03f007605da658c361195f091c9314cab8b56495a374c0c1022e1ba47d44c878d32435261bc61927c6184a613c4f71899308e28393f09807018411d4bf786664f6a5f2c5ab048e0d8413a4bd58b5e07dc9234bb18b8a1a0a5ccc37516e3064ca774b41a89626bc2a3915726152cf693f8fad24892cee1b593e305dd2cce33282ee96570d94a3e803f28fd2c1615f831f01aa0bb257fc0bd255d1ea60c9917c817b1ea405e861b0d1e14343404ae786de05ca56ac2bf063e3f1a05ec0bd0f531874600475b8eb6174a2e3c36b03ea368205ec0bd0b8e2b9c3d492ae934f0e3c83a47a98c461ea44d38ac70a1242cc96249a78f5218843118ad516e20e3c57f8a9b134d2bfe310862306422b523d4c5b30c42188c30d8aff08a217443d4875d29ee2c1484b9126960b0e6456a4aff8a1a442a05ec61f186a187c3118add0c4202f24d3c9a709de2f5205ec0bd18452b9e8bb8c3695c726840608a76955f478c55784c717d522d645a8d7b1ad6093c6b94aafa3c62fca487c90f122d041ea2281071b2a044c6634107821a041c65d490fa422243a54dc69d06d2429a533c08d082e3482471c54121951046140841081c3381407048dd8c32511a469c5b328e9126e47188d30c16182424d8a67255e23746018b1d056e0dfc492890f15362abc7d987cd0e624cc453882d71567076c8fa4aaf86fe0adc30d860909e2123c26e82fb026e53a439e4a9b9f6e1ee43a385f691bb0d8c46e4a678c7e2faa524c5a90492455c8384a179d820bd470b449b8c36126c91849e7811e3f4a4e6c2fb091e3eca24dc8e311a618fc31c849b139927666d79015047e1bc409d49cd940a0dbc4e6922b13b22c741b7860b23860dcc84849d986fe470a4e6cbeb0e8e1cc4305860911ba2c741bf8925121e27345388f8728be02dc09b93e109b927363059330924b0dfc15b80e9098244ba2fbd01506fe04dc85587c889373e14538863f17d6234c3dd87b711c6186c3059331121e13044928f5f0bee17e43ba873b0c3618240748f9b05f6126c5fb837f09e2428c58e492586da18fc320860b03b60bbc17494b701a64d5448748e98b56533413785b322a5238e3208ac891bb4da485148d38c724d82465c5ab048e168a463c5b103f246c2462c4430ebd227e047889e8f8f057c3e348c386d20eca45ac8b51d9a094c74948b584aa094474348af830a4cb2456c5e1055522a61b2947e914f0b04a5640eb81d63f8c81a41c7838e12a244fc27f0da91ec619383ac8e1316ac13b45838af6160c30945798af250aa371c44505161b5236ec089022a014a364c54b0b32161a108c709042112a67f990f688c70024105441180d247221e5c24f0f390d061b18178811b023468c84111e590236204840d1a4d016699c8b050992130c48740038b02000c20289b100b1000e1a08003031a05fc04684650a6d0d062c090d300b21002180c2e91f76056601f80da81e313a45ec408d800606340c280e3255d01ee2d782a50d59015e03e81708007160400183c921a626c4949808d0b4e16540ac80570cb6197c34d86990bbe177403d80fd079612a47e590fe80f716042ca89b100f603c43218301232a184a09ccb6706ee2c7a078c58100f626c486983c90b6643fc007822725fa03c409c818f026e10b41ea834108c61484357917116811abe5578b3d06ea2bba290caed170e0dd459d446395660eec8b88437886e2ab41bf8afe886f0dec1bb8a9887772abc1bd837715350d0629083bb24ca0d021ddcc4d188e45c462443418cde1f343e787470f0e0d0480a8b35250e2cca1a0cae9250e2b9a0e8c1d1138227341bf89e683a350344e5837513b104e625084a51f9503c607889b080f716044d8807b01e306040bd80e31f1901ee2c090d3136203c403d858123d20a0c030826f1c9a390472f8e55049e0b82078c5811362434c1e48437027243fc8f4800f0026074403082e925fa1ecc07883411b8e040c70543418222042c6ca40f184de0d0499d813f01e23b3c133c2670332) (ReplayFast.packedGroup 6 0x38c26e8b9b0c22249499788f896ab2c2c81788bd174a2ea47db8fcd246a1ee43e085b30e8e1d7455b8b55174637e46d750efa196242c02c50cb9a960314197850319e9352e6a580c49e473afc8e14e658b66391a703c09d0efd344e0d88f229577192c3dd862315752d565d48ba5168a27ac57ac297270122f645e8aa1117a2d5457a48bd9c0e0dd445e8aba972b383c68781091cc91ba60c986e883af17142d381d69723061c1aa4a5b89da296a4c0c50d089917965c8898083af075c2f24b93972a262a4c2c68f1a2526064c284e71301261e4c384ef09da2e4a4c3c98709d62602584c96309de2c225cac4ef172943165cb84ef13192d0e4b884ef16851a2631c85c90d1142b60c294f69ae70da46b94e7389ce2d0a586ce7316191dde31787768c6318c472850ab968613ac5a549ef94b63e144f750a794b613ac52a50a5834604d2850c1832981427694c8a5ca137069446150998a1a0312848c363190d423e4c184ef171d421e2a89332a10b14147b2507185820ccc86c502fa05e41c47d646818b8a1a3481186810c12420e0c284dca0eb11f461150719dea4c32832c61906da435277ac5c50a0a3bd48118609030a52e282ac1930182469a81ac0b90f4135ce31e8d72a05f3eb498685050d1e34c2805c63d1e513fee22890989ff34a344e14ff5a51a2a327f8c60f05863fb61258d9e9fc71a347404fe1847a167a7e5c375208535ce1c78d729f8f08646a941d783ae4ff40ea4cd98b5e33622f2c5e5175a367a7d8c68f247a3ebe2d9923b213934564b48d531f1a34525c8c4ef09d22e427d6cb8f1f43139c5ce4e7786c239da7cdc33303993d961af81451eca428c06b8e7e9f271e8499246ed8dda16441ab4f8b9cb6521c00c4f65914e0b041af8145196a42b49874f57a41249e479bc593240d3cb61b190c49e5314147284f27819a4e0a77bc5c928d13bd628290f49de707bc9b385511cbd2eb62a88430897712ec5d648d3847a234a71ac5a71c693bb62e4916a9dd714148b64ee38b56199a76ec54b0b92167c32e916a81d7022c0754ed781ae4f92767c69924f936ae6d5864887bb0ee41ee4ecd865e0d94764c69d036a0ec2763c69d06d23fea75fc4f101893af60848e549d4f16ac2cf477781d20abc3bb4ea586c646da750c2af0c520dec92287cd0f9e4de4398873f20420bea74ec1fd23e93a6e1ba941b1e993a4e1b7826e8b630dbc2d8924a9d1f14249634e8d8d1e4cd2745c1db114d3a26a368e0a9d0f0b049b54e858d323a02741c6231a913a062d788dc9cff184472d8e7d84920d6273dc041265539de12393b699c30d746704ccd87223332739c4eb161139b630b92ed244d38e67368e3902a6373a6abc65b0a6910267988f3b08123d02035c06500d6355a738c4d727f92b663108ad89cdf16bc8264aaf8c564fa2487caaf121d39ae1fc8cb29cc311cc5b14e5f8c26396e242848300310f3e1e790ee9cb313bc5e74e57865e0eb272ace771ce215bc7254e539bea12ba728c68f1ab2393e0bf853887530a341d44e4d8a8a5312140c1bf050208fa724c5ab0aa609142cf427386c2091c139414d86d6454205ac14d090a02d2723cf7d27453916033875e9bb7123c076496192c2376c4b74c299852311a721cf511eae4912720c4ef17a538fe4688ac509822b4271ec48501b50c16612830480a3007c044810f00a112ee244852d176612ec4804e358d1a51ca719c24728e938c618e90ea9c5f3fd490d4bad8a5a247c5d684c5185538b6305860f0b0d38ae0ed901a9c5315048af4e25848a154ca164e1d8c7a14146ac4e1b848a076270cc2450aa60762675cceb07451d161ba87451bbd381e45e8b109c0b0ddc6fe4e038cbe1d5c3e683a31bda46aa077c50b01dd380632f94ba9bfb0e8c7d887ba980330044d24dfb923226940608a7a9bf308f4a664df792ea13a42778b5a9beb05f429c49619bb6258226ac06709aa11249a84df183da07dc00c4ddb9bb637c44bf466d9f2619b26f8c37f12a937be31d85090d0a05fc8934ded832250a2600c4e9180137ae2748bfe9bd3064c84d4de7a5962662515c37b06ee28aa520d4011481379623e84ae9bc73ae43ce8eda9bbf0dd41a24ddb86ee0dd44af4dd98c6a375e23e941f0a0645ea6eacf55222536d66da81051bc1374e30782cb2651148632f85209a6734cc7db4dcb8b66371614685e89b87089c18c44ad88fa038c0c184ac9b8351948d54d6582a64fe2290c50f1aca18ec0c28684886f10dc2904dbfa83e140c92a4dbd86ee517a3b3c4350ecd053e059814e893311cc27d84989b730dfc7d94ad98c46187456c4c4389ee310a68ac54b1a2935ee0ce8d7a9b671a7494140c58d3a031205ec51901792ec63468bb092170ccc4854db1864253226a9c54b23c1007600e8d529b5b18fca504d9f8b4e51c2100c6470401365e2d490709b2b169c6cf4c2f86c630ba6c9c2cb27d536462d393e69b0b11149ac4d1f8c424a72057c00d015d345e30c93f28403187410044b58c8612d267accf5273d344e28992a08dcf1b9c9ff4283850608e2533c4210dc3049ca2644638dc21c342319086811b299c0468413081e102c68b4a6794ce344c20c84151a3d344e793841b1a25299e5338f289afb0f047f04d7ba7f23ec447e4d798b664baa6bbc3751ab935d639f82f89ae70c84666c6911999)) (q (ReplayFast.packedGroup 6 0x429613d903c9853496c6144a99a03649fc54c4bd586de01dc5ea46af885610b41fc83ea89c7052c27143bb87761aba5bad36909652b5e30f8ad6816b0b3c05a4b1785520a0a538d32114e12ad6030833301a64292484c90917ae35dc58b48f5956a2dd45838d5d11e947de9b78ac8a3a747840fd81ef23a547c60d292aea3d70d8c97c936aa3c718449ce51e186da41fc17880d727c5474e1b68ed727c60baa846c3f91dad1c3e34d870f2119473e72089a4902720544098fd298070cdc60151c9957a13bc4ad4ad78c42188c56b4c3589ce13ac61a4d7b8e8e1d7474d47e18fc20d4a6acc505030a35625fbc1fd17ed2b0e56184ef12bd2b965568ae515da235c6bd8a98a37318743374e599cb226828dbc72f0e763e528d3cb8d211d467672d8c389c873d443e0875d1c86113c92889e72701462e7d490b7020649428c0c4c9122129368b1807d02f1291652684eb148945f62738a02a2f700548b351759fba05e2582c0f3160a0884098516d8862419a8b5c0a901b5458e01d803f02f10f062a1918d07824b8a8a9c23b060608d25f6c68f17d93d8634e8f60a2a3396c26d514785463b1a603cc07098e24528a1c1ff03e200628a0c36d217944de52a912789de251288fc17d2849446e30b854527b9445e20f82212319302e60584b917e9442e321943ca21305ec0974a69929e13bc5344bed8c7a0e64286868496872d0c5f65105a512267287dcbef0982244a87bc46521cf1a64a724fa59f4a267a838c2a523992d465a88ea489c7396c271501780820faa804c35d070e4a5a614cc29186506960d28369027e3f2665d807d2011346623e8d18863706941d84313857e0c6c1894fad807a05e2765c6651d953c8e0c191f09e3f43241d14ebf9f6e1f043ae83a31ce7147c3e44e6f81fa0c3a6f2c8c1098229b26e0c2a51cdd1b1636288a099fb2fd42608918976f05fc5dac18902652ebe2758b5e973f1cac14f4b93980e13ac5e74b51a12e464a5a7c2c7070e405c93a4993935a139c4c94b4d8a0e14e25a1c4c112212c16165943895eb406c87390269577069c347850d0a712606347898093eb0b1c4fa946294bf0e3454d49f583060c624f8c31d294927be15f900e93d303d4187485d83f62c1223fd24525824e02139c47f23d505a60b48ba11bf2217413989f525b6297a139c85d1bf205a45d0819704e627c427789eb25b62952139c9e925b609cc85349e984e627a44f749f1928a4b6c49b498b814e036a42ed30d02d22e740cb908f19fa06cc9bf8fac84e706cc34e861d1e4614f41b9845111860a34881416990ba2e4c42e902f1bf22aec5ce81970f7e1adc2d589870d3a3e044c5824706ba51a447485b30ba63d64146837304e6266c1d9803b02d1262e30085cb212921760cb8df9261a0a8c46183731e45216e19b8d4a90af0cdc5aa4197973a2adc42b8b431bf2188c3dd87b70f823d543ae89f115ea217442d8b5114be262c1bd9245241e4b5c8aa83a1089e065c9ab4af5968a1eec3e0875d0f6e1cec7aa87b90e620dec922920f23a237f41d085b3089e2bd405d8fa925fe05843f992ce93e32edc4f88b4c9687215c5a18b9d156e215c6fc8b930f761f043ae837b1eb216cc2da8dfd27020a5c4f58b4f032641c447c4b4fa8d226224f8c37b0f763d643e085b30b6a1d745da938128d20a5c4f84af59bca2bd44dc4857973e2e846fc8ab7173a215c0a283630f762ebc5a88a4325b6276c5a78373048e0d5a5a7c7bb0f6e3d547ac921b0b6651a45a74baf8f6e3d540a28363241e13c4851861126d605fc52cccbb1cfd215e0a88dc10f761edc39d8f550c460dec922920f089e39cc5d78a5910ae474405d86b525fe0a6c8c54e73974a4e643dd87b71eaa0deca21873b0f721cc431187910d6a3ea485b8dfd03ca0a6c37dc1030df53796a348a5c973f2e741b18b9f1f5937067398b489917076c59e4b9f9d0e06347b24b9d81c62e9a5a5c5c321812d1e2818de48f6b1d1c0ab83448d471a6429c40e3a11e4c3407187b5156e37e458594b50d4633d428580c48d473afc7e444f5885e1672071cab70c4640bc45e8df91616322c3518f1f16963f24326901d09e213d43dc8b4716921d1c8ba80e28d4705445cf8d7b203a1a8c5cd8b9d0a52318a699c0d31a652e76278852309ea1d149358b9c9a670ccc0974c8b96161ed4817839b117a2adc6fc8ba1168a43dc34c8519056e054452b8c8b020206c429c84f11c3e46646318dc12692023c0f286fa9917295c19e88f9191646fc4f581e3251e1f2c08587328d470adc7a88fc91c8634cc6af87b90f82113c3a3875d1b5e502c81382790d4543de34c9064a1df03a427d8e1e8d47023c35148c38d3a06cc46147b5974e1ed48474b558d3a451a3dacb0b16aa40bc0a88ba917422adc5d28a5706fe1eec3da879125b63f0489991c30f7213440ef80990b761d1c4ec50cb8f3a4bfa5aacba716aa423a6fcd02f175110461bf82b70c3a390c7a892530f721edc3e08fc90e8e1cec3ae844f1b5e0be4813808f08212d561b68fad16aa37e486590ef00b206bc069832f21eb05e47ee81349bf32d5458581511f5a133481788bd1752187455b8b45056e53bc89987bb238614a422787b90f6e1d1c7aa873b202a273470382fa96ab2c2c7d6902f16aa2ea47db87b90f6e1d1c7aa8ab706fe40547d9813709e2) (ReplayFast.packedGroup 6 0x38e468884191e49159e162832d01fe0aac7b182828a7b14f40fe92a50acd14f64c9927307ce196429e408d811a423a29ecb9d132614f40be818109660ffc6a644b38c3212ca29ecb9d132649cc29e9124896752747be84b327064894200453d8d32186429e8d4d080215ec1ff479b968e1e6a892c46b21a31c445ce4f77a4de22ec1bd91c899db1a546764f638c1649e2798c8bd1df93b36a268f049d1336a42a58d950b86505a5dac0150aa2036c17591b50c1636441e491e286cb060c0c48354865b0d941968e891d9a06bc03081b517693c8e1608355030605ec0994e89a5060d926dac24b017d36762178c38875f0ebc10e830e8a77441472c8fa52002473a1b2c53b06ca0cb40d68f22989f3a248fb4c4380fa5082613c57d155d14ee29d81f523e249ca5f3c5510b492ee61fc8ff326312e5e9b8929929b513de62890e3189d0bfe2a582fe89e713dc6138c4309e630c2387c8b5127914ee196914b0c163674960832d06ca06bc178914b24e6035c97641f388da10aa0f5c5650c9506be0d781f303d60d9419683fd16aa08ac6a582f1229647b4237c50b29390ff6887806300660bc20d7c32d24e607cc1b283fd035e034c485917487fb474c008806303e50e9e0b48bc1177a2f0c8008bb884d7138495741f383e60afc0f583a7065a18648e985510c5507ce1d3832d1a960e9c196826b03e60d940f58f63065a07ac1fe81fd1e610ff631f83fc84d70cb41b2826b0e1e0e9c19681eb08de06bc06980f7025511be19681eb224a0ede02c832e84d70aa413583a7065a4cbc0f5912505bf0164789426b88de0b7c160860b074e0cb40f5836503f636741db81af04d605e2237c2a908dd14b61ed89f888df0cb41d3907f0c160d940f593db039a36741dbc60b0c222e7402c939d08de36d45cb43a7a4e614b4939869d065a0d941d381ad076d0e9e0f5832d24e62f9c1d3869d0a752f9e34e836517cd14ee235850b0a752f9e0d683b08af7186411d803f05be07bc5f3857b04713cc68a582370586086a6dad27d27d914f629e85e308d536666da810f021236626a6c4c5287d34a62a58be6865f119c1f1832e9a37169c2f84be7a44a09cc00c4711972e1c4420c84151a511c4668d841b1e5d0cbe5cb8bb283d71c4419681eb065e0d94178822b17ce0edc1d69415031204bc0184be7835e443a388c1eb065e034c367c0d700c507ae7bb8be6804f009c12a87110d9e07aa5f3c32f24d62f9a5d9c169174d2e5e7988f41082e34aa22ccbc1172e11645d94105820a334a50bcf25142e40ca491d275070e060c187491f891e3532296c1ad271112ee48f892309f624d225bc4bb0a5a12da836c22518c13dee10d82369e471a74868490182d2240277fc1891e453ace2be859e9c1b39d469581091c2d30ae020916a86633bfc70682f51d650cbe1988647065e2f9e67a8f7a9327005400880da925741b4178432f86620cbc3238f132516399a262d1cb238112de49584c5096e247a495c92b097e30aa198c99317ce3dec67a83310cb13dee1968f129e0b4b5c7824f7786623dea5f3c32d1ef626524c9cbe7132649c26f5cdeb1345264e1b2832f16aa1a74676822b13252f9e7bb899488ab11545f34f77865e3dea786c4671e19120617482eb007e3dda0acc3fb0c7e478c25882e905d612040ac52d79a16103478452a5a5ae0bc294fc633066a195261ac64301f22d1a5f0d29f0c952f6e61a8bdb09ca2f825ddd2a5127524c65dd84c912614c860a28363272e396c0d38cba927b4c84277893ca64324e427489fa9c3b0e5470e4dbda05e29825b2c8eb098e2d926b2cdbd1aca3e1a98ec1db04b54c560ed8790a61b0dfc90d4f9b83fa3e6a58ccb0b097a2c6225ccbc909722f12985cb1d09d62c4a532c94709de299252dca5b1289246ea048b64920f0a5c91d45df8bbe12f448384e712354bee1338f0087fb0ff49ce4fb18a0a3ec28fdcb1308b22c7266dccdb11d525568fd8954832b065473a4ae395c62452978d021216d4bb630591e307ee4f8a5f5c4eb17d53a1e5918e8717f9015e0c18cd502fa015a8a0c619228147ee2778aa29e4f0b0479351e188ca47ea0b4c64702d1038e32380e28933189c24c4e8786c63a1a5ddd02f177501ae033806a939b189c4e646a9813e1aa2180c2bf06011de63178778a1f743ec60b46db82261b6a0f9c1f323c14b8e34c92d494cb13a453252d7808241b2260c8e109822c62965c3d30c12162a960c90f1e2535666ac94b8a553069c0b9467b87b6241233cc6790cf6063a950c2ab04754a7601e9420a52f33d478952918736473c93791c906f63c02947c3db16254a2e766818d1b654a262648918a5070d94199927301a64bea93ec1fb00820bc28a6c7c10eba1efc35b8297229a4c9293cc3fd23c527c632089f0a4ef14f4487526b81a64c52932c297204d498e3478dee9e43173c7904e619cc22d82928c33327c6494292dc46d08492cc60fc82a30475249e4938b7d1aee2cc285dc3332175495e29c81871f9d495648284c117894946a5880132705491e22793509e4f0ccc1af8f272369264e0da8ecd03125172078c99309de03c291ec47d0a064a2a91dd3af17e148ae31c8f28a4532b2426388d09bcf379c27784e9178d215e1b382a310ad485609a80a50265484649888d706f623ba684ce09021a34228fdc50d2491))) (q (q (ReplayFast.packedGroup 6 0x378a237c19908dd094e129879d1da911be48391050cf60f6c94784c908de2d5c5cc899088cf2584277846688df256456088cf0f522a8a233c26d1172099c7a987b70e761024561890916dd1026204837f06f62bda204ca8f06ee2a8a057c0591e49015e30c8057190e02ba1fbd029261d053e72d84dc815f10241608619029e474c02b8659015e0fdc32285ef039a069c0fd90d92636172c03e83c687ef10240a7846705820d948e983f716e9119e20482c1029e46d405790db289a4364196857a88130cb4198c39b03323c02129ced51d32094c6c141a3a5da068a057c0af039a07ec160814f21b2015c0d3807d247d02be0a791d3029e119c25290db00ae176432b854d029e119c25290d920fe528c86d80af065a0e6c02b85d9081208842c585890c1216cc0d38fdd02ea308c0c38f131c7e120429e83310ca612ea204c14f08ce41fca5190d900ae176419686190812073c2378b9d07c63532237c54d177210a42bf8654881311bc204842b07c519561e18be688cf015c0a784670ca9034e06981b121e919560a7865523a51e166888e691c221e146e64655894a015c2ec86550caf0fe494b4655996616cc0a782c5094a03fc196839b00ae17640d38f13090214f448b86539eb233f2240c48104d9176634a929e8ab7099c79244a5829e1864252907f03de07ec69444a5829e3d8c8e9446781a6344a02bc14f00ae0ff68e992af07a70514241842f09c10f1e2a8859d030a3ed2175c5a7219d015e0a7805723a50b7e1258eb284d715042b890df0ab507ce6068c130b6a303a0d1c3fd1ef5015e00b80570aa212942ce8be70b56092a02bc14f23a6053c02b81c3002e0f3487f81a31b2207d4152823283472a4c0a781f301a60044485930f0306068c69941f380ae0b7c1fc85ca83870f248e9405799da015c0e186530c124b4a0e1c05720f233b40a781c324fa0fac1e381f304d63dd432e8cfe84d707d494f86330b1619740e7906a83e7015c174860b0cad070e0f9907f05d607ec067857d0386182432a865d21b207f60fe858b19fd07f60e785a283e7184430781c280af33b40a7805721b62fdc308860f156a0f8c0e1c3d323a5015e02b81f503860a9403d85c32901070e0a7805721b218440a681f519da070c0f981fd0e1205ac13541fda0da172a02bc32d029e33b402b8bb7189e017c2ec846703de07f468783ea886b0e6c21a8eef1b0e094476c4467989e0cb40a7805719da2edc2ec84231fba18642ed84668bb30cb40a78057176e18642ec84249a1f15446c84d098a9a4b2a627c32d029e015c5db86190bb210aa5dbc059171a2edc1f183fd1a99015e1968ced038607cc02f8fdd24b60f5421182ab08ce076c0fe822107d60f1402b890f273a36b46874057865a0e6c02b8d091e49015e196814f073636b402b8c4e88cf0cb417486110c164e7448784350466073c74844358736074478d8f1d1b0e10d44fc41c3865a01642338bb707fa070a687c61b263e1e6e3cd94da9a1310dc136855d1eba4e2a549cf790b9522e654988b899db053c25291d2881310942048b9c8bb317647114bb787363cc2252c42f255d103e314866f1aea1f3a0a7c14f176a103c0308bb688df16244568238881f49cc0a78bb51e4e0b0430c840f0792420432c846f094a365432244a58d321294226446f829e2ed493982c108d611ba207c14f176a3e6c939840f0d32196467681cd03b644147d2929924e133b60e685c30b120874248c5a70bd111be9b48490881f053c5da8f9b07c649cc196840f0cb211ba207c46b081310246768f2f081e3caa676c41508163ce21d3c2f1074d310614b9494976f2edc79147679b0e3c7478d87671a1d241e4838c109853169c7448bd78b863b3a256c50309592ed619692908333066445d4b478c0e364255cc42f2339241e1ed8bd088b33d1c22c414f829e0b049b4890692574d1c91d4907839a07ec8da80db02b349a46f3414f829e49cc32c832d02b243640fa814d1b8224ac4c98039157249c42d5827504ee241c11e828d157e4eb471f8d4709812afe13388d11cb2473c93792350822238255cc14f24e619640ac81f5029a24ac02f899321b23704196839b0b56241c66a8f77168d241e307860b23c60fec67f8dd70861056693981590c32321a0acc32d07364bec55c832d073605647bb81fd015e0cb45a3822b24e23bf47709499120e4eb2057c0af01fd12069d68e3f06f633f20accab903fa07ec0ed832d029e12040ac8abf0a752d1e6848efc957f10dc136929907752ae6196814f1256017c950479ba0324dc22bdc2ab0505120624080af25da03fa2b3cedb1de209446c4453d9cba042c70444b3985231042728c46829f0ff40a743ff97ae2afc1bd8b58829f49cc0a782c1039a46d40fd83ff0d2a036c053835526d2393a1ffc14f058246d41b281cd03f607f4939861901b6264c1f380a706aa4da40bf84b301c20ffc6438cf51e0a2402237c19721890bc60cb8b5315720dec5e1414f865a0e6c939814f21b207d4a278ced05e23ddc77e846f19e90bc60be818b08d614da0a7d2730a7a0bac3058d690a7a0bc40fe83e3065a14f417882eb03f64f8c30581ef073649cc0a78567020e099c3cd857a8acf0bac1628bb501fd053e19681fd173a0e6c8688567020e099c450814f0af733d477e414f8c162d1ca4e814f1ee2) (ReplayFast.packedGroup 6 0xdb400d82ef004e015c01e805f044e4f8c1fc8c60807b009c016836d00360bbc01e80af27c60fe42ec8428815f0db417782c3065a02bc2ec8429085a43fc4568234815f004430586110a96161c0e782ff015e04fc73d40af885a308c236403d8036229c016836d05823fbc457931a805b00b40fa802700ae00f40578223044e16042538252815f015c199802d03ea006c1b582ef058a009c09a80ff007a16cc19a82c3065a19542a5861918c20fe400c805f046a05541cd85ab02b2166413a905f085a11b429980ae82b30e6c2d5824d080e168c1308045083a3ddc0a3d3cf0ecd04d630583fb23c500f602b8335005a07d400d836b05de0b14161860b055a184419686550b56152c01383330c32499c2c3908b1cd603fc1028223044e0064129803d085a10c42368f6f0a66137409b8135090238fc9388ad909823e7c17c4135873602be668855a805b02bc196802d0036152c013805706660cd40a385b3026a0556240865324e1051e02b863f07f6478c9ce854f0b164654125821f166641aa057c0270a9600b400d805700fe051c0578cb31cd638b49f18227039e49cc022859f083a1974a724147804e499c196839b00ae0cd419981fb045a3ddc357845102aa3c92057c0270a9600b400d832d05de199432f859f039e16240388421268901c6a729272805b0b041af87e105820d7c02b801b114e07ec0f78eff004e087c01693690b32138c6f3402d914e152c2c4858707f24d9c0a3907c8037009c00d802d00ae0b7417288b91dae0fe4199861901ae16ac6948cd5065a19541cd83350a9601c4117822704a607542c4858b02d605b411e85990c1213840c788dd0a2e14bc0ac84811c7e4eb4057937480e3009c00d802d00ae0b7417288b91dae0fe4199861901ae16ac6948cd50caa152c19683350d5e10a422883c51fe60f0c30d85a30b3a08f42d98579046a0a342368c2303b20e6c038826d1836383c2ea83b680e319343df86b70ba62dac5678d3f164500de01b8ed6805b006c02b82e305ba0b940138333066a0cb40cb802d045e089c0388a670846496c2a5858b0c7e18242c485b3184605640ecc4810ca64dd2038cfdd019e035c30c807107d6107c1e1801704e61624125906b0cba53944878199086901c6212935d07f2152c30c8ed703b201c42bb8591090e199c09f869f0377069c0ba40718a96161c3048159121e5394611865d00e100b606780d70c321abc0168217211a10a41f5857f1fe500b6196865707f200b476b41978036035c02b82e305ba0b940138619006e3b5c1fc83d3032e089c214807d1ed60f142bc931b02fe0f1a0cbc0270036015c17282dd006e3b5c1fc80d705c60cb41998589032e195c2118d09027a166483b419787a604f49b4835502fe14dc957415987360664792401b80ae006c113822f004e017c17182dd05ca152c2b48333066a0cb430c8cc722d6036c4c5863f0dca094c0cb8a670b1216cc0ac839b049606ec2409499275a359c3298ec5052e306a0ddc39b1d2207442524159a6d205620cbc6e5032e0e6c09a8481293238fc9d68d67015e49c20cbc35526d205fc29b9272815f130491d86531e42351a016c2172689006e0168619065a015c19a833305c6006c057903719aa114417281970b5609d4129823d051a11b429981bb1c7e4eb46a384c1164906ee9388e0d157d065e09a848102ab52649d6892b24e104d61cd84671e4902be02b854b004e0ccc30c863f185644f2016c0570666264c80b802c80e3121c7c68577211500de2a587a88037006c02080570666153200dc0270852009c939913d0a32015c171833305ba0d9432a82e5066a0cb430c83f9005a1144155807f046a160c2438e3d0a4a052c00d837302fe00dca4c93ad268e14f201bce3b1a56385c73a8d8d02aa475a016c42d004f00b40a88057066a02bc199832d05a61c44018822f045a089c12986cf05e2229c1cd8063006e066474f8f171de23ae46c48255037614b4013402d80ae0ccc19682d3026a065c018822f045a089c45383e307363ddc74f8dcd1b123bc475c8f17005a095404381bb03ce1c14366816300e10bc61d38e8b173904d602b8333289a04d20eac5ab0d5904d602b8335015e0ccc1968135120205a41788bc116a62f0c5de898d032638ba057c0af00ae0ccc388803103aa0db4a26846f834e05e20eac0570e2208b41968335066602bc117822700620754129c36b0e11075630c944d114e1284308860b18c2075438a80310ad22e741cd8f7708de094c75b44a1914e1864177865f09420e6c7bb8cf51e4912862a5863f0c26162c2508d308e230f8c38848b98a96085c70d471188d6015c19a871117651ea610b8cf08cab0b04658419780ae0cd493883e3065a015c19a8655032d195e32b82348aff152c10b81cf0afe46bc2d24657915a162209ac1350cab11ac38843b7986224d40748af2815f015c1998335065a0edc117822d0cae0db432a839b006201640578ea91df23634384825503a1195e1968057066a0ccc1db822d0caa0e6c02c8f771e491956a2688a6820b36640828cbe8bb30db494e8c42876f015c19a8333076d0f9e45683e7084d15ee8698401002e343a1f3c9b1080a005c1e68d90826b264c1f34131826204d22a6c99307d514f691d8c1a8977052426e405780ae0db41af8bb4826305f409844a58ace)) (q (ReplayFast.packedGroup 6 0x2bbc4af8de9250d05760ae819703b22e644a089b7250e4a643dc8d7b0f8107664da8193220243dc498419791460764499415d91ca2dc44b74159803601ec2d391412392015c19a8333003602bc03d80a10b4e4504614815d0aca146415b81e7032e24941a2815903e6098494385410f7244cc8e18cdf27f6113c051877e84c3104426490f7173907ce09b89a9283e03c20acc5a7032644040ac84ca83cf228448981d9a50e1ee43da94ee82bb05744648953032637f20aec5a70d3205740ec8dfd032625b494387b90f6e1f043c58f550eba11fc23289651c522e720ecc5a712d6064c880815926f1057644e84ef11bd02860ae832d0142015a0aec32d16de006c03d8e85003601ec19685a7228225541968057066a006c057807b0666169c8a08af911d6065c4928345026e05744bb941f12f213448e1415d865a015c199801b015e01ec2d38af9066a45044758197068a18640ad815d190e0b8c03f8d44832f18742d387490e9a1e1c3ea864d0cde056626485b31d9e2e7203dc32d015e066400d815900f608f41268057066a0cb405785cd03b2065c6268b3515d222445c088930c523d346a387490e9a1d1c39f87d50eae515c7d9924507460a2422789e6832f076400d815900f608f402b832d015e0ccc0cb81e7166e24b45758623058a34fa0f3c32d00ae0ccc057801b02b201ec11e81d9032e09342e6861d03ce07cc1309229058b3d3415b87490e8e1cfc3ab82fb04e7042c1d142618c3a23547a682b70e921d343c3873f0faa4a1ca2b82fb1f8a49144e68929040a039427885b31c8e24720f9c0af1639079e3e48fcd1f6e113c3dc87c10e8e1d741d183a1011e09fc14f872703ce34fc1a388391c89079e54b88491096390a0cbcb8315fa2aac476861d124a0adc6d78b730e921d343c3873f0faa4a1c17d82f91f8a19bc0cb80e5040a13c473241d980ae0cd498f8159003601ec122823d00ae0cb4057833303b2131c0f389190a3648a20f3c05706660cb45b241d983b23afc96891011a7e067447241d9975e1f24278897b16ee2f540b6c1431f15056619680af0332015c19a931f00ae0cd419680af00360ccc0ac8059121e0b849148b6503ce536c0b6928729de1ee43e0852903b1079e2e1854b24cd0566939815100ae0cb4057833303e6159432687b90f6e1f043a3873b0eba09840f38273058a312459b8a2302b22baa162c057066602bc19681510aca19343dc87b70e76079c13987c10eba0e8c1d0808f00361d1c2e687c91f9a113c13f881325622c7494c8e9b23ed09ce2b2864d0f821d741d187b90e8e067473988b711ca236c0ac893283cf1d1c0f38b5d17062bf44768aab09ce1f247e68925056e0d142278e07225d079e3a381e7175e2ddc275847d154617dc57b42618aca19343e0875d0f6e1cec5728b6707460e840478261124e2884445888d188e2f7c14787c91f9a139c92342618a364d2a0f9d27306da015c19680af00360ccc6d48d950b86152c74481cf0d92499c2c4861b093619343db87c10e761d740f383a30742064414685eb084208d41728a4c83cf23d480e84eb16b107663a3875d1d362c720cbcb7f11e223f45c441599d364a62057c61902b20d7c00d85a7217a02ba0b6c5650f3505661af801b02ab18646439272828f0cd493840af815e4aba09ac057066a307a050c33516d9006e74e801a807b3e5c992401b807a006c1968057066a04d40fa80a1182e307c13685ab06d6306c90d87cd0faa1d1c3ae8b6d164a48cc56840a1826a16ac1b581f5007a006c19685650142192c3dc87c10e8e1d745b78b2724662b4a050c01b0aca04d401e832d00ae051c05085b503323d62050c32d00ae006c01e813503ea0dac2d58565028e21dc1dd864b23863d643dc87c10b7216ec3a3875d16d237f41d0808f051a075411e8b212466431c9ea883d09a2055c05086f8828f0cb460a8b6b02aa192c3dc87c10e8e1d740a3415586ee0dec54e41478b560dac0fa824d06663d642de85bf164648cc81393f9107e210446c819b1fa504d602b8335007a006c1968135183e09b460b8c1b243616d43e886b70ba62db414b8a0c826b015c19a803d00360cb42b281350c961ee43e0878b0e8e1d740a38159117605520acc4f714522cfc5c58e9b15e105563a3815525322c9c5078ad31d362dba0aacb8725ea28920a3cb89144e31441dd92f4826b04d40aa81990aca192c3db8f55099a0e6c7ac8147243607cc94c87c10eba1ee43a38e8716d62b3c74d8a0a828f305432587c10eba2da40a383a082ab06642b2864b22f21f043ae87b71eaa486c5b4815507420a5c4e44155a702051e14b8a08826b49c48e78f771eb201167d285b51cb100f601e80af008a02bc07fc057066a4dd2057c2c106be4da47b240458036195419692bd0aca192c3e0875d0f6e3d548bc92c9258a4e048e8829722fa27f201ec01b00ae0cd419691cf24e200b62b2864b0f6e3d547d28e5924de47448e44027804e04540858cc8804f338c0868ddc803700f419686550332015c199802d06da006c01e81f505de0b14013813501fe0cb432a839b0c1605442a5804516760fe42c582270d5e11b428c81a70f0901161b681f505de16ac305824d080e0ccc19a807700be0114129827504461b2463083f5028e11bc487403d807a07ec016836d00363fbc1fb403d805a) (ReplayFast.packedGroup 6 0x7340ed815c814318f41ca92df23fa50ec05381c728ee4204170403d81ce01ec15f8037065a186405081d9007a0b940f781fb155e15448e9831101420b8c17243118c320cb403d80e70142076401e82bf05ca07bc0fd8aaf0aa218340ed8b970a06333c25642e5865a01ec07380a103b200f415f80372162368483f8cc70cca0b949638db50c1a03ba178c00d015603ec8858ccf031a430a172c07b1b42197c01b82bf20fe0cb407380a103b200f46df9272807b191c67e84c1275a526491d90fb277e16d401e42e3865a076c17241d985c6076c0ec807b22c2028419682e58fbe37dc60083770a750b8e03d885d014200dc19690b11b420334332857d1b6a0854155823283b301ec050803703b207bc17182e710ba2ae418f42e383de21747dd866505c607bc72d8d9d26cd0b8e58286071b69076603d832d22c2217415f80370c3242c46d080cd0cbe15f40cb8609187210bc00c821524e607642838d3083b301849c841979cbe085480740a180f60afc01b86190142065c171908723a6191c03d80e703de07ec0ec863d057e186455793670c1a03ec74784ae85c7191c07380a1032e076c5a1929921f5076631e8f29121e0164287847d199d065e05080e700f60afc01b86471b4241fc0cb8bed258d065e31e8f290a42243a050c0e700f60afc01b86470c32217405081d903de065c17380cd05c6421c9c142e3806e01ec073885d0c8e02840ec81ef032e03348b082bf0c3218f499e8019095215f42f782e10622092c2d2867f1ca24b1a170c221098a10a481741978c7a0afc30c8fbb0cca2c140cb41d990ba18f415f861921623684066866503b22b5410a819683b318f42be81970c26005c24341978afa00642f793e68143217431e82bf0c322fb40508e67032e07bc7798e5b019a03cc8849052832f018442e82bf065a186485880cd0afa397c10a939081ff0afc30c8ef281cf00dc78940d38b6a4c92050c85d057e1864290908724a101ee01b86470c32006c05082c1039a076c06991d32662421c07f81d900360cb430c80a1058200dc06991d3039a03fc99881ef00f607ec0cb80e7257107665a190fb15ae4062069c0a1003600dc0e681ef00f607ec0cb8de68143006c03d868f065a00dc0ec80d301410986282814323a6005c0088f8a81a70db406941d9865a006c03d81d904c2379c00d868f0a0a1132162c60902f652e20f9c6390b92152c162858683b30cb40ec407b806e02bc93981f300f6006c32392af17964ac494c91d303b610bc9ed9089121d07ce00d86390b92152c16291d30b1e005c1e4824b17cd01ee19680af006e49cc0a892af172647dc5e592b1099a193c94c87b90f6e1f0448d81db0e8e1cec3ae81f327b601ea162c54b0b9218e40e78edd0b3e063497941598496005c2184037863a006c01b81590d1a41949394159863a006c01b85a71dea45046f34037863a0cb401b801b0666056434780a181420b1458f9105257241d499f8acb16ce0adc1ba8d5e858b37bc5a140a18142098634786471bde4eb49d3853d1c7e13043118375261102860ec80a11522188c591864d0f7e1f0435b875d15f21a3c58989d309ce3d3c8ed8b1b0a0a3fea050c68f01424b14552850520ea3bb455387bf0f6e1adc39d8b6b16c22d5c4758b691aba45c41b9843928921a1a050c0a122ee45e432690750f6e1cec5678bf11aee2452050c1510c9e1ee43df87b70e8e1adc39d82612592271455e8fb11e9e028456642618c460dd40f99309270907ce31182b71a7e0dd46ef94571abe4c2404ec09d02761bc414041d9a4de39648e4864f0f721d1c0ec81e792ce13bc58941d98c46494c1ba8ddf2612055c49d4159865a0c7401b833302b22d9460392292936188c14b930922060dd48fd4159863a00dc5c98bcb063a47dc311864d0f821d743db873b065a0ccc48d815900f634fc1ba945726121e720acc6230c9a1f043ae87b70e761ee43a3854122e24a6401781591d3634fc6ef82b719be515c1408069037a028ca5e83bd0fa50566199807b80f613ac58e407b93a22c5498988de806f18641af80af190e0ccc00d80af02b2421401b926317d2139c92a4037815e056400d8333065a4ae401b88a700f6039a01bd2b902b2006c0578333065a00dc073d2c5259245e47a887bf0d6e039c7a887c10eba1edc3ba87bf0d6e188c95f9171253200bc0ec84e713f224145e2886110be4c249928f4f0ec203a423986e3093a1d8c1f883dc83b3280c5e384391e9d039e34785091f5e3f6201bc0d7019e15f417282c10c3218e42e480e7006d065e28292691f15057688292991f49056600d80af130a379a0a3c3e31d9904d61148e34815f49cc05783fc81ff154431c85c901cf42042c240af803602bc453807b03b60b049398bab255a4a645ed40afa4e6006c30c835f0582035c067857d255e19f40a28e7f0c25028621c917080f7087c6a9401b9d3a0cb405080af003601ec2d391411eed02860ac813500ae0564050833515a1028600d805700f6051c19a815902a205740508519032e0adc073819101fe1a8c27885031c3e03a45f940e7856e18a41d1874518c6132c3ac84d1089e1cfc6ae80e705f5065e02b80af066a0564592414780ae05640a3415d80ae0ccc19a891702b3006c03d86991d02006c03d85a7228202840578057066630a40ac815d11b6))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc0ac93751cb6308a0acc6371ad1035601b803d04c203520aad32700ad036e4838ba6806f00f406d8057264e00da098c2151b6903ee8b683c320cd036e01e8f73006d03567b980d4807b0cd4001931f007a055418e801b01b63bac282868f02ce04c407d415580060cd498f803d06da05540fa82ef063a006c19a800302b24dd20aac155066a0576001931e82b318443058d5882ab00f41b6815503f6310a0aac03d06da0c7400d868f05de182c8568173030203ea0a6c00f0435051e79482c51dd504c630494b881f705fc34240db866a035600193748157167c5d685a0807b0cd401bd2710007000c1b581f5006e0ba430885c7003600f477b80ab1a2903366a98d15019a088c12940cd8b9239242a586390c32033416e80391cbd03361b582ef0c2202ae28990830d1100f600185c706d607d401b82e90156053406b93db0586068c00185c7003618642d5836b0156416432381f5006e4f6c96040378006171c00d8fe30156000c2e3801b03ea186401b803d05ba035c06790870afa3b5c92f82452312088c0ea403d806e02ac00181f506d60bbc2e3801b0a2a184431d90a1095d00de00185c7003618642d5836b015641643238333006e07d412682d3121e033416e94b7007a08bc111832f080e34ac7608ea909461c04381900d0d820a0400e8edf2232363201ec0030b8e16ac06b80cf0afa006c1b581f50c3209dc0ea905702d6091446e8ed7007a17bc33c859c819b000c2e381f506d60bbc308801b0c3216ac0559059255e02be28993f0815749cc00185c70b56006c1b5861920b100f633a8677031d00de00181f523e9000e74e8037007a000c3a18057011b190410c849e800700dc057800301b603340468647252e00dc057800301b6033405591b5011a00f42d38647028e07bc2d3822b01aa405c82794790aa216742f08d6a81ab08ac2d3832d085210b48b389b1079a22b42ce40cd83f607bc15f86190c862abc18a855101f64d9a055c03d000607bc0fd80ab01b6023401b864702aa03549c681ef0b4e17348268131121e3f7488880cc81ab4a5c115842901aa459a0aac03d000607bc0fd80ab01b6023405780370c8e0cb48758fff02aa4e342d385cd209a243c12580cc82ab4a5c12e822b0b4e0f9c8bd8eb281b7000c10e80af011a07ec0f7803d0b4e0afc01b86470c32036c1af91b502aa2abc2be80a707260d520aad297028f413496040db8006087405781fb03de00f415f861901b62abc30681471c0205542bd84b508d1055601e8003043a051c1b685a7209a49ca0a3c619000607ec05782bf03de036c5578551011a00dc8e98fbb057e0bc418040db807a000c0f781fb0156088404680af006e191c0a390eb01b610a46a6908e828f4a5c098d1670852343c0e18992811b000c04682e7015e45840aa803c81b7101406ac9b11a1d02360578037011a03d4097817f061d03367608d8d1dbe3be404381bf04a21ca2055d04f07d651e4687408d806e000c110813080e309742f44003815e01c432180cd057e00dc83f81cd216200f46638993049627bc04680ab01aa1834663824b000603f48614003831a000c8ac40d58b4e10c42d040ab9a2e46546c8408d88fa051c8618183283e49ca038c0cd015e368415f803720fe0734858803d0b4e0cb466389930496405c0388033046e0234170859f0b4210c43068147285e060c0c584dc811b197c2028159011901c601b80af2162073415f907f019a331c12589930f4a368401e85a7065a02ac03884310b4222b445a93a71e2501c632f8070815702bc01b90b1057e41fc06680db014a02ac0e68cc704961e9406a803d0b4e0cb46d1815d032a167c0a3942e832b060427885b3115a22d49d385070d7a06520aec0af006e42c415f907f019a036c6d180a502ba0634187415d815e00dc85882bf20fe033406d80ab1b4207346d18993080a13c40529017198e092c06a865f007a169c3238147285e167c2d9815919ea05720acc427044a346a066c0370c320cb401e80af057e42c483f8da110ba03340ac865f0b4e065c00b82150aa6071c21882df0b39071e0e381d6832f00dc0e68619065a00f405782bf216241fc6d0885d019a197c0cb42e1915a08ea0cbc5a704963acc0ac819685bf22b411941d78a6a49ca0e3c18d13d1065e3d28071115a1c3a0aec6bd239d05662be81970c1230e42178019042a27a40a3c185031a1372073c57d09ea006206ac03d015e18f41cc8bb0815f00f401b8647003617142d380d501ce46d40578fd91d9e33d48178403028d039e01e815d01ce07bc00d861902b1039e073801a82bb035401e801b006e18640e68ff105da41fc66380e702b1035606a803d0b4e006c34685c50c32179c0ae835f015e3dbc1cb875082bb006c0f78619038e05660eb815d0c0e343c0ac8d9e838f07bc0e3842f1a1d071e77a85c50b4e1a342f39367019a1a040c090bb08d105760eb8431168d035601e801b0b4e171401b80d5002e154c2ce843101cf144c34040d5839a006c2d385c501ce0bb406a80cd05bd039e3078fec80f7179426485de807b01ec15f8037294e00f2050d0012916438201ec0e700f60afc01b832d0c3200f41af81cd236a076c0f781fb0142071c1708aaf0aa2474c0ae42e18c8e33f45a193ad293248ec62090fa83b30f4c8e941c780f645840aec03d006e) (q (ReplayFast.packedGroup 6 0x9ae0f1826a87fb0b1ca2843f794e2078c06643eb8cca167a1f4c459189611545e043e7858e0e54a2843e583da38921eec949129613ec24c92e9245e0fbc2d99241129d0f6610c9294879300fc10143c7871e1a44a0143c58c3a36921dbc24502d90e9e0d6948c87330dbc9ef40ef81f23d6c077439187b62d5a1afc7310e8e0b0a0d1c00303460e44171c31f21320b8c95742c39f0e350ca2f42a7817227e20d1c35f26c2068c1c882c3063d068e1cc8391054e0d7c3dd87b70e761ee43a3824d074e2e4c8fb84eb03462c4c1bf949721950e9e3dd87b70e761ee43a38ac917262c741bf9497219636ba1ccc35f14e10e461af839886d7051452c90a2866b0cd461742cf859e4cea1afc35f063e0a8c461818d018a0c7a1afc31f03e6061c06242a7854e0c7c1c8835e854f0c7c1b582a728a616cc1af83731eb24d82153c2a70d3606cca7988c2873329c47c280cd819a28121c9cf8513a50dae2d3831f218216cc1af83731eb209861308a7a86bf0aa434d909a86873c642b78eb885bb076c16e433584924bf218fc003063d0cbe8718dd50f110cb62d3928486474c54016431f805a0ba60ed879125450b963dc87c10e621d1c3ae8d64847f08f413c402d86be000c939823f005a0b94951926f1f0a2eec174831f239e2644274900b178d0ba616382e8863f1eec3e0875d0f721d1c39889911aca2c4a174cbe528a221bc8e642dda8a23efc8e6429386e60a3435a423f800608fc016829309de139c9398e1d13310a4e11f84ef2546473c7c28bbb0f761efc35b836120e2473472c82dd051a339211fc23f09ce13bc01692732016266211fd2a305261e440ef831f049a13bc11f42798b66533211fd1cf12ce1fdc3fc861d24720ddc70286b504f208fc8e18f59011e3ff422786d285270b949374281948e3e144ef407f847a4f52016d27300fe0b941498195005a15a472c91c924de188c32587b70f821cec3ae88610502015c8e74293805a000c17284ef09ce15a472c91c924de4a8c4cc87f90c46192c3db87c10e761d74140922b239d0a0605d82af27564e041bd8f950b724b3ca77402d85ca0a04001802d239249bc9518fa50c460abc8dd917101764a1c0ef81e50a821ee43d688611322217c3a383bd013613a40ad86a11bbe4a3c5e98985178d0a06001802d05ca13bc72c91cf2392251c9378fa50fee1fe49839263055e1e440ef81e522e24a1c2a0899707b210e43dc87bf22061eb435b8293053611dc2e885b70d5500b617286690059089604786fa80ff0d0c838807f044a000c17482811dea0c8a174ca6b1dea2992112c003065e4a8a03fd0710d32000c03f82e901fe152c6ca85c3277a0db43a18223044a3a5c0f1833485d301fc83885a700060ba476785c5044a3e1419a42e985d23bd453283239f0a24f2174c56505d248c203fd0710d3247d419180ff0a9636542e193bd06da01fc1118d81087a0f8c7834323800643dc3dd87b90f160c8c96d832d13d50c8e1918a6886870d0c1b5436d8b4e44ea1b5d1cf1dea379a1a1c2e50b4e1a641a184091eb216cc6aa87bb0f821d743dc87470e62000c95192db13ba24e46b289d086871eec3db8f550f721d1c3c5866905ca169c8fa84ef12c23d642d98ecf01c6457c2fc853f047a0d0c4b343658b4e2d2a172c2e524e50d7e8fa9104866b13bc4a043338b6a347a18fc31f25450cbe96d8bba865b1eec3dc878b25b613bc714893e864713bc7148944862b06d419b8314863f3e145dd431d87c63c1c20a846b1e1d0c5603093d11b650c469d38b431f0a3792172c2e51bcd0c065398fa915950b9634e82e485eb1a740d68538850f0bd4143421b8d32086a17fc3771c050bc602486a885df199437642ed8592374a143c28708c50ba63c582ed01720ba2176ca6b151238a46de42e9944e27dc71489fe85cf063472742e5835a2d32171c5ab1f0617fc63a42e18b923a32161c38905850b7e21888ca85bb26844cf824711d10b163118ad28587091c09e899a85033e144ff42619f0a283a129c5b5229109462278e06844b13bc4a8421b88ca0fa210ad1af22a107f603b941083f703447d641f5855203520f9c1b306d23f220f7c183299d07661918b5483af06d43d841d586ba0e1c87282490d6507361f083df185d071e1f28548838745f44fd41bf8a1e4c420d1cbd31b5e2c4a0cbc5c528e9065600192a2831f09241a890be82cf4a245d4415d8d3a199a0aacbd100de283207fc5a717ad035e2a38e5e81ab16b482640cf996a4c3a066c4eb13f100f631182b71aa100de4cb84731331006e1fc82fe800700dc01e82c113e2006c9a0803d00360b049b98003003603344ca922b006d033600180cd17b900f601b8da702ba00f401b94a9019b00dc00d80578d1e1434776403d80ae07d401e4057806e0c740f9801a807b00dc18e80cd003500de01e803702aa4d0401bc03700ae00f400181d926e9015e01b836d007a186406a80ff00ae0afc7188da101ae033c0f78c2681ff00f47b98003263e035401b836d007a000c895816700ae38c46d0864301ae033c07f937482cf00dc01e80d52256000c130937481ab00dc01e80030c3203540b380570b8e0afc71880d7019e15f48e9818f251a4c7a0c7d31f0c6e45942f7933d0cba07f20b3c0d500064d0498f40d5806e0db401e800301aa015c7188da101ae) (ReplayFast.packedGroup 6 0x18a43e141f7a4e60eb41d783b703db07dc0f6816c876f16ac1b7827704e201dc1db43af800649cc14693f108e22f2c5c991f714e24d849588629055e16d42a08772875b13c45e58b9323ee4d84958919f245e1f343ea878b0eba32b421c8bc916ae14ac8aa43a7819a21c4939438f852e4ad21c3c8f91306030452b42ed9cee481a0ebc0fb1b2d071e30b83ac833f12fc7de41318b5e3a4a07ec00314ad03ce044819f207100369e185a90a8a0c84001837101fa0f848fa8b41003a0bb400681f1059603cc1ec8db481fb04c407e85a9038d04c62d4832108b103f61908467087a16a42a283711b6903d61c6869d0642301407e83871d92075c33282a917da03d409843878006007207ec1ad06421a7460283a7134e0ec433280fd02630c841b89259285e34ec098437186ba0e1c001832106e23b2400e8643169d0dc693a813d24e503ae01a9412812f025c07543258b663d6218dcfab1f0d0c46074912d1c3e1cfc27887591e3d0c3e31482f927923eca134cab30175098e1bb8e0524723e147ac91c30d6a023c14285b524d908de19c8d02843b02e47c9418f8a96365482d922c8293123424b8e1681c31d7439c874d1ac901f632587bb0c3e2efa002c5ad07a210c40a485ad000a03842f585950ac2469402183d11c0208dc10e84dd030249cc0ba93c300f905c6a198a428293001407085eb0b5a0f442ca81490b5a450c2b040e1a3ea03842d683d1031d03862d685450ac216b41e881710cbe038413141718c2e176c2d683d102e1098e26e821d890a450a0b8c5451b2e167c02188ff04b9038600180050b5a179c2ca91a509b247d46b785990786060410e822b03164694021826304d241bc2d69143055208a4a1880e106e205c406592fa84c74be41ad4237800a072e2d686990bce16548d285611ed6010c0e584d902f648820e5c50709ba07c472d418f8292450a013c1f11cbd00166cb80051ed6063c2a291f50086185c0f88e5b004e13720c7cd9723ea00140f886091ed612eca3c40278c26072c0599478800b365c7b584d923ea010c1e185451ce213c410e86170302062c283851108d2101c211818f046e16cc2e185dd0b3235bc890800523d2098c7dc8f750c160d6c1878311004e34f419d8d26862343740cc430f82a20da40cc8027804e362468885670f55098e02181db078619140e58c3728f202a46cd812d020a243c65e8c5329ae226c80f8898800b35bc30b8cdd0c2618dc90b800d256e098c10f800302660dc448781511da23b946bf93d70009098e50b931f243a302a11bcd9723ea010c1e185450b5a167c76588ff0443485c888418f9b2e47d402185450b5a185c2f085e30b3e098c7c8803525f2063c8ec93d11a4d08768118d970a263daa100c27b23a907360bc8175014e1eca01fd11722b500ee27981a3096500d60e68201006a010c110949f039a080401f803b043a44420e6c2210392365c8ab8fef22220d8c0e68141046d08e6085810d19d108de0bf81748443088434c911106c635bc10081a722c508c67998f170cd63cd2110c1c904962e34100803b007e087679692ae84030724001820280ff17e403f853e83eb06449fc41d5a222419a0e9ce5f1ed5009e0138b94829f064c69c4079920623349bc88e6806f0f24118401d86420c4410e8923044200dc20384990d3a07d41f281d5029e007402f91f504563b1c06e8079093637ec571848103a6453c7c89418803b0c8475a82f3047208dc686825d1da63f5c7f386bf00390756190914708d9053e190849f03a9007600e906f1b0100de190821d04420c442048923064a053c18d838f087a080467a8d4b1d62192406e87b709363d543ba8cc51bf62b8c91a923706e613c4201830f1e12060c2b68e3709ba056c01b83dd28b21f7a1c7d0930552443c11c431b86420c9425b8f12829f0c841888325029e33d46a580dd29ae371a0a7c325064212dc18d8d03029d0c6e1928321063508861c7902521650876188821d044247d2006c3210019087610e8325064203746a592c086370fa4786421d86220c941908b311b924b0434e831b06420c94960869d03a647d410e83af22223ffc8a741d5864a0c8420883250642243c6e394d71ae6053c0ea449f9a960372188c4990d3a0c84188831b01b90c461c683108937371c2608cfd1f823792188c69d0642301424d83111e25126e1908a9b064a535c6e4449986420c9496044098c121022083ce0b1a160bcc0838dc721f2025c891448195c637ec2da8cc488ff1884930431786de0c5a237c62519e511b66dd905f1c99118e3bd922e875f49d41c3835d03060eba1d6c5a91ec1053e233800d8b5a2d0400689af297e0aa48048463071a0eb40c08d9701f605240a743e19b2e47d488d83df22850bb630b863d1b2e47d42a285a907c207c45a082ed1cbe03cc30980fb25de092a1f2c6410ac652920eac6171b2e47d42a285a907c20f7c0f88b4103aa36d432082191b250756487927503aa050428b83e488ab16b44d786170a8a11542d689af23ea446c9fb94791b2d119e8048e9487cb535c06e83e488c7165c2cc88fa88b342cc1c78181031650c4a46443d8c82086421e83c11b2d1156163855f0ac2010c557443d871a39ba21ac2c719610e9e15483a687cb42cc2798dd085930b241f244119a9649c218dc369071a0c6a204c611201d))) (q (q (ReplayFast.packedGroup 6 0x492c43084e710da3cdc90443f7a1ba21ea1f6d3b50c0a51421f4c4ed07c313ac3fa43dd8006291a196c00314c50b062d984f103220a34724816d86de0edc8b1816c84870b0465742339326121a083c0dd020d0536080801d01ea0cb41b282a9162e443c031814d046508e600c92f90485045670682390229041e0838c6f0ccd045666981151bc10f667c38fa9137d069646881a512b50f260018a76875f008c85243ad800629d21d3c2af1efe3ea21ccc36f1dc50cf6001833c871317d432543538c4647fa1a8c5190039099e4558237251a33642aa83e311f219ec30a92e30b8a099c1cd8f16869f1e44460434d86fe4c120cfc47309f6118c0cf43098c464c5a01fc03f2361016620c805881af185c06b42ed86f6470a16fc37700fd0a86311837b0d690a1e55b8ba1264e0a1c00e8ba723ea07e40ff81f123ea076c2a28617058e2abc0358ba5173618841b889eb03962d12143d32717522e9c8fa81db1b1e2c2a141cab3203508865598d8e84370a5c118407180e247d2101c62d0b6a07de1bd937c8397192c3dc87bf0e421adc0d6cf4911a64c920c7c617234504be656878b0f421e247aa85b52436238c91791d1290a174a08ed14323e9041ea6b831f22e503ee724816c81ef02ec46040d5a1e60072043c7530ba1021634a801c80f7170c0c7407980d60072037c371034501ae10180fb0d3201ac0d6822123ea185c34c90d503964572035c0fb0b5a1a6471a854523ea0354a0280f70806185c86a91210396168c8ae834d283a0d3c1a881f7216a184c083807b22ca3d2c34c916500d616b42f485b301aa173432c88bf1bea14e41168191025e01e42f2806f1d7637fc2098085021a3f9478c406f999604746838d1119a6021c13e86d500de12fc247828719f101be1ff827d010e45fc7e986b100de0a844ae93791355047608e844b1a59047669184491a3901e610d8b9b00f2047465b810d1a9d086e6c5841319710476246891e80f707dc71a84030d321464322853902fa06ac0318ccb00f604bc184811d1e223c2477e8ee51e1638dc705849704fa021c26a407b80f637aa097cf251c763be479f8d8d1d82385c79d8f43010e111c0a487ae820f185c2a2869921aa16b40e585a323ea45741a780fb01aa501471a90b50c2617c4176941d0abe03dc298825f03161914179866d020e0c9c10f822d19ea40ca083c12f19ea531c0838ee483ef141c26f41cb81f616b42a2855f01aa401207dc0fb03ee11940e541f781f615140fb42038a8a16b40a5d40723e903ee85485e121cd03de07b80fb21521784285924881f703ec673814b283d03de34c940501aa080c30b85ad01f6507400190f30a8a086c2af90b50cda03dc14182df035a06ac19e42df84420b7a07bc50b0dae03dc7b642df8506534c19e42218712463a10dc69907d9080e30b80fb0a8a0b1c315916905be115207dc545234a1514a09821b0a8a03ec281847d040503ee2a2822101f5086e2a291f501aa469410d825d01f501c62d3807128e90bbe333860506a50bb630c91908593152c7f042758b5a185c6b1420389b607de2d690cc834b0304518416ba33619ac1a140d98062073201cc039014e05ac06c4177a6ee007200bc61f17c215ca008c0170022080a08ec21f1afd037e04590ed0042400a066c18303164cdc26e40b3921e329202cc0230db900ce0528033023a0162057c2af236e3ea204ecc071835016600180de807b31c4333401d807a246c957801d24e6000c538805923ee02cc5c98297019a4c2c1b18145013a4c7c30a80af256a410c9b083730d160bbc33340af800602ba066c01d007a246c0598b93052e000c538805923ee02bc7e540b380b247dc0018a71007a246c2d3809d263e1a4c87e9361015e4ad46e58b3c815f007412681db07ee47d45e5409d800629c402c91f7003a3e1405d8ab31795016e316837b0b6a465a02cc01d007a246c0018a7100b24c7c9468b93052e0ca412682ab1dd1016601e891b255e007493986471f0a01645e587b90f8247d4398875d03b60b6c80d80b716a24c2a01ed2af24e6007412681a4803b00f40668cab00064c7c04e80590f721cc402d930b14e23e1c05b92af24e634641cc801c813b068c0fb405ba55e49cc02d81a323ee2f2c8fa800303b602ec538403da4e6033495782d1261602cc066803d00b202743dc4059a55e4c7c32587bb0c9e187c3109361256201645f584b880b317cc7138058813b16ac48d92af263e49cc1b787310e8e02740c88e0526c2000c538901b1f0e076c05b82c9015e09d40bb823d249d02be03b8e5b015d027639892af24e60dbc0018a711f0e02dc09f8172807b4abc266891b01664c7c066927302a247dc311864b0f721edc3a3873b05a24c2c1ba803d1e9a377c04e945685a3051412382ec848b000c5394231846214ac29391dc846347cc294904883ef4f0c5e540b3816603320f6c7cd03220d7a059d2af074e4c9c001927306de18542d593c31dc61a2c0fb86330a9607b411885a3031a061c73883570c2602cc00981811ada4cea118c00306de091c12280b30462397a059c2d1016602a49e3423186de01dc0c0818702e907b60fb85ab000649cc1b7814303da4fc42388611027e2f2c8fb8a7126c232bc26f839b11723e2c03b8e7b04ea05dc2cc80b7075a08c42ab8ead1d3e19ac75543ad855e) (ReplayFast.packedGroup 6 0x197c96f821b23ea2d04056943a84371a3c7c28b79043630ca0eecf8506ce2de456d809180ca188c14b8f85110a0cfc05d86b5237a192c6a4910303ba0a2c05b87b90f821114390875d23b6064404886d92062090412c806d02be0d044d64367a3ea076c1aec0bb15520d740e54231852e08c46a44365a1fa0bbc1b2834b143e30fc5978b7b03c60ac414b8fcb23422b847e38c1686cb0bbc1a581c31f0a4ae21aec0bd003908c61188afe80374af417790fd205e4af400d836507160d7434891f51f1e398a1b2c01b069747d42d485451b2e3dac9fa401ba57a2fe41a581a315c20abc50f81e32342305c31c86910b92354c4b4868300360e2c0e7434b864218f4670834b143e2cbc0f182b12342503c60b434b9f0a280a177c00314dd015e02b801c855330cc2758bd884eb0d8c92542679a6e00720f6c65b0cc60ecc80941eba67603720dfc5fb1c41057667d8d250ade34ba097c62923cd02ae032812e80f71714346807080d307b4265406580f601943dc80690c96187c43b8fc700f601943dc815c80d301a403287b900f6490c421801d028e4b22034c0650f721eec03d4065800601a4032807b07d202ac1f3815d8f7621f2055c06500f6192c03d8623106901a6390800300d2000c0ed880d1052078c8fa887480d30fdc032873100f62004033c38905ad019643080650e8e1cc4390887523ea076c1fb880d000620a493f9205106a10d442340658f6e3d543a3872102ba01ec032806900ce0c7c00e8835037e3d3492288470b6602ac406920304cd02ae2d5824705a202aa033c067037e0072033c7c10eba1d1c0ae806700ca01a48638847058e10f427787f905a20f4c1b1814516a220341ac80b71dce092476b8828837f21f40a3843c82df498c00e415d80f609d4325807b0c3e21dc30e862110aa05740b7940f110105be03d861d10aa0f1c43e415d80f6188c0ae883709ce20ca0aec07b04ea0aa403d816f10aa0f3c0d1827502ba06fc23e863f03d647d42a181ff1cda0bbc41984ef07a61fb2177d24300f507ae03d87bb112d057603d8855079e068c0f5827502ba21fc7a9847f11ee1f9c0b483151119057642a816f06ba185c00e85a902b905be03d8855079e068c0f5800302de20ac40f882105de0f8441742ef94ee0194034834b0e961d3438e87d5261a21dc46391f5263a20020b7c07b10aa0f3c0d18875079e01ec0b7862304ea0bba0b7c06700d205bc41842a9a50e21da0f5c07b04ea07ac3dd836710f907ae13a807b10aa0aa41b28e3503d50d9e660885485df192c03d427590aa1ee4177827500061d1c43a836700de01ea1f4c74706cf211c902882884eb000c1b387b90e62003413a882d081221021b3c36700f2213a1b3c0030f721d1c902807914ed0bbe3dc874710aa01ec1e781a307d20fb40c7869100060934900836710564814426838b048e0bba1f6c7b907d201ec0d187b71eaa1d1c1ff883b112e188c1a5884d048e10441b983ed111a13ac43344118cde486c208434b80ce01a41a544118b66533443b4409956649fa1ffd3c307d10fde032806904b50fa603d81a307d22064900880523ea1ee439881db07ee20441ff869d09ca20521ffd02d24fe20021fbc6170f721d1c034880b09d6205434e814722de20746d7880687d30fdc00183e887ef01ec0d187b90e420194034825b03b60fdc1ff872100d2019412d81db0e8e481403d81a30e6200b48fa8369107621344338fa9028a13ac05b8173036622321ffd1f5110d0fde27391f510cd0fa603d81a30f721c84032806910564c748fa43cf90aa0cae07a801c8153190430c80a9079e00620b7c45523e901ee1fb807b081205ba03dc07b06560fa4001880087d30cac03d816f07d213b440a43e9865605bc03d887b00ce01941f487d7032603040b286f71f3a44d49c9880487d334dc43d432b803a21ec1f48d3706564e4c3ec432b90f60194133806907d20cac12c8d3726ee21dc38f8f5523a243f43f5432b86560ffc69b841087ff0194034872486570cac42088bf0fb10cae946832b0fd10fa6133816f10f6019c0328069032603041ff8ee702ca1bdc7ce913507d24a34035883a87d34e4c420416f82de1fe203dc07b02de1fe427484ef10c501ee1f484ed00f6051c43283e880f701ec1f484ef10d10fa603d816f0ffe051c1f487fa87c3051c00e4267800620a203dc07b09da05bc1f0807b82de0fdc21185ab10f605bc03d83612496483203dc16f00f6118c3f7407b82de019c0348377218e01ec906806700d2431c3a687d5277e21dc9bb887a80f71d243c685ab10f611241338467003a1d243c6887b1bb23a1487b845900f6208c218882488cf2374416426790f221ec0b782670ff601ac6ec90f70ffa01ec3f984310fe9099e82a93c310ea21ec13388bf0fc5099e126887b21ee22fc133446389de211222cc82d00f220aa22ac1db243d11263498695111d108e3f8840989de21420b7c87b02de00721ffc06500d210221cbc247072e0d5a0b7d4c307ee000c224816f084620a40c885310c62199403383ff10aa21f423d884688471a5492b416f8d2a492c0d38539030e1a5429c83631ab605bc7ee818b025a041421188c088931a54a72443d89ce21b2218ce2910ed108e03280690fba1f5c3ed92050e961c74901825908231f9c03587e8881309649ad91da87ff)) (q (ReplayFast.packedGroup 6 0x2dbc09a8b69154a188c32587b71eaa291c7c289df011a050690e8fc50b6651a40cc408d96ce02d45b6807116d63e144ef85ab00ae2dbc09a8b69154a188c32587bf0d6e1ee43a3808d0ba216cc33594cb28d208f48318af8811b13c405a8b6d16ce01c45b58f85154a0abc02b8b6f026a2da42a586230c961edc39d8b57063e007442984510886116c85788eb011a3d6489685b324ce2d82046c3810cd60234741413580e22dac55286230c961edc7aa87bf0d6e214c972922f2436339422180930702000c046929b148d015e05a8b6d16ce2a94311864b0f6e0074001814724c6291c73082af0ee2150402b8b68816b02d40bb8b68816b02d4066d0fd16dd02d605a80d516c102d65528003148e0abc0388b6b0b6a2d9c2a0862d0912099c47580e9003a1a5405a8d01208e398424580cd1c2d02d6429807116d62a945b38003148e007415783ef1a42447c055814907aa4b748cf4071803a02d46e08b45026a2db40358b6700e22da41c89170826b185405a806b16ce000c6e091bf148e2d141f183911a6e037466d8dce816b01ac5b389df0006291c0f180b516da01c45b4928d154a4a0439a878f21c502d6001828116cd01c6001905d16da00740358b67148e01c44ef92db0e862dba038c01d0d320a941b640359d3649fa002c00328aa4b340cb807123ea00d48a180dd1c6a04d4052822b026605fc0024071a8aa4b342e294550a8a1a348fa814100e2450c05a8189000905067b591a4804f08640f7401f803e009c16386170c820864a1a9081231900fe5dd8b51270d009e00f802701621ee4398803f05062c6201fc03f004e02c43dc873123ea076c056d01b162500fe01380b10f721cc48fa81db2036007c00e82d700d62c2c59185f51af236aa00fc5430b52052c320803f01621ee439891f503b6009c16b82ad1b2e0b6c1f28617003a146405684e703e208641938e5f231a2fa400f40ad803a14642a185a90296190401f8d9701621ee439891f503b6009c16b82ad05b60f9430b81f104320c9c72f918d24aa007e056840707ea3cfc6958f41003e10cc36140f98c3a072a013c01d004e03e42a186170c8216a46cb814b07820c2c83d40f981f2009c00183730a8619041f283030b0e16cc7ac8a7a804f000c46391f50a86185c32092ab25463a942d481d5085e052c612802681f3000c0a392aa816302c47e380cf8f76033c325862117e9039e00a91f4819f05bc325861f0f76033c60c405d80ba00b40fd81fc819f1eec073864f0f76191c98180cf2601039e95e864f0f7630d491e816681af0ed415440cf81f23d6c82840b18162192c30f87bb183102c65f6801c80e701b458f4025804a273a036c393147900960018b0f205e2e8458892db147500560ed80670f461c8c12681ad004a074c0e4863d0a8a185c0ff801522863094309824b01620e54a1d4015801a18f400a806d01ae4b12036c2c7049500960ed80670e461e8c0d685450c2e09340f881ff001a009411e825704b601b42e7843b00e6450c16581d5058e2d7c315921d16b213c427d8f8b16b501ce00681db22360f1432587b90e620b6c05b816300e501b600681ff03e216a40ed80670f4617442d992eb00da039c962406d80da019c3d1911b078a192c3dc873120360b6c05b816302824b944bf80cf160d05064be8b01019f0d8c92e4073801a07c421d824b12e60d8c0a080ce804b076c03387230f4606b400682f328ea419c2d985d30ba20a4414c82cb2286446c1e2864b0f721cc416b82db0566090412d843b02c6009403986cd0e1a082c769821f1d5d09060ed80670e461e8c0d6800d20ce51d42d982cb0ba60a44126824124dd0b2e2d483d0848300340ff81db00ce1f3c179914322360f1432587b90e62406c16b82db056602dc120871b0e9e0b2c1c191b885972c1c68292bc83a7419c31e85450b52185c0f881ff0abe51e416581d280cf3e743c380668893130c22e443d803a051c9ba406580ca4102131c06504c510c603286a088470194721441180ca1a9a1ffc065259d0fde032889e87db019446243e980ca4d42178c06505e10f3e03286aa878f019436843af80ca51ea1c5c0651b090e260329322870f01948ef436780ca44721b2c0650e590d7603286a481070194041435b80ca1b4a1a0c0650ebd0bbe03286d48553019436c425980ca1ef2109c065042504c60328fd281fb01947e8408d80ca3f5203ec2a904b240bc046807d0f721cc43a380fd03c600b44f582a520e20dbc098823d16163e1c1a480b705c704dc95442a98006295c7c28df91b1e27ac21a8b0a84b302340ed81010aaa000c12c82a913d63e1484e42a9849a46fc15283e30b9a32646448c8f221e087c62f83af19050966046810100060e1c0ed902f000601f43dc858d226d086ea658c1683bb295c0e1c3db14c5063e0f19138818343f495e401ba57a006c8bc902f23c2007200dc01b27864af487e801b03860304177801d257a2fe4191898124c62fa45f6868f067a32341cc40c181824f0c17182a881830bbc0c78db110ae068c56d8921237a030484c89ac83874af487e8bfe80374af487e801b26e902b67b58d9680374af400d836505de070c7c2902f015a16cc0ee823116f107768fa81db06ba18f41638395287607740c1835a83bb185c2cb861301622922056c1dd0c7a0b1c1ca91850cba) (ReplayFast.packedGroup 6 0x64c1278747003a25146d7941d147500363128079174a16d40fb800500f22e94001807d001a1aec3ea930d02d2003439e87310811003603e8005135e05c400681d311f2047406a8b9a823b0abc1798669225a22f403c8ba500fa15146cb91f50296076c16b872f1eaa48bc27884fb023a2d220e9c267000905c6002800302db437452141699486435c51d407d80fa169c5d2407d800601f40b48159800a0ca40ac90a682d3003403e8a4302d2197451785ab137236f452a829723324e6c27784f11eae25120b4c5ab02d240bc03e8003147626e453085a7001a01f40018a4306ee00145d2829707421d547aa93bf26ee29720b4c003214e01f603e85a9174101f6817807d175103869df80e10fa901a61bb8069277d033e8b2800480fb16ac006800500fa2e9494688bf11f201fe00289eb003a033c55b81e321e61f2c0748b9a80fb01f432e800522ca01fa071c5b5043901fe2d589eb052e078c95a8ab680fb00345a2402586f60c42006d0dd000b00745d38005001a05a407a8ba7000a00340b480b10f821d748178ba5000601fc071802514c2290c0b88f5923864bd46fe83a10b6613c44dc8191051a39240b6939a804b40bc5d48ba7000a2e84006816901621ee47c280e300fe1d1c39881d3004a276c03e9239277607242a5823d0b660faa0e9c169002e0dbc05887b90e8e1cc458581c99c0a064407340e380fe2e9c002800d02d2000c8178ba51742038c0e4898f128a25c44b180b524724eec11f89888393000c2778a5506462e82071c07f174e0014006816901621f045d08003205e009407184ef039226e44fb80e113b507267c28a5481c724dc7c2894480ff00140068ba702d20b1c05887c10eba000c5d0801714ae3e143c882dd13d500360028ba1174e169c006801d063e038c3018b8f18463e82006c00d211d01f60018ba1205e2e9c40489b913ee27cc01289db0c3a098a006cba7000a007400680b10f6e3d543dc80030b4e2e84817807d11f206c44f5836f054a076421a8ba917422c2c3a387310f1601fc073801680ff0774521817100fe1562073c3770585003605887b900062e8405c8a56800b2e9c2aa800303920bcc0e9800d174a00145c68287001a2e940358a5a801b02c43df86b70f721c8407391f503b606b400641d383920bcc2aa81d300f60a1a0e9c003278626e2006c00d148507268d381c9174a074c5d38ab700f60a5c311864b0f821d749c08ba883af474403841d3974e000c55b91f503b607e405d89b88393000c55b81c90f721cc40e991f503b649fc85341d3956e47d40ed927f148629540e3912683932e9c9218ab681c72e84071801d283a0c7a0cfc1ff23e901ee03d801c832f0b3473e414786c604f41cb407b957601ea05ec0f1028e02f4325868f1f0a45345bc416fa5564ae405c938680f7051c6f340058b8a0014719807a829b076c1db40f1829a03c40b1c1c7003905361f08de681e305340d180f107c24ab2078d09901e105366b980f181e20f8407a92c681e30f840d180f082830cdc8a18061242903ae07581d6823b49a410a4071a48a483c227837b055e1d7439c86bb07420e8c93f83ff1f29015e19c814c802f49bc00e800300ae005c5f68b6e802f291c066836f00e22dac02b80cf16da02c43df86b70f721d1c398801716d24b0c5b182d115f2363c7c381db016e23a411e82e30691033602b9327019a2d9c4ef8b6d1f0a0f72066c01716d2015c30b8543019e2db400f80cd058e4f74315811c819b015c0678b6d01621ee43988af9000605048fa401780ae01c45b580cd0b6a2dbc00b8c0916d9005e0388b6b02c6277c0018a47002e2d9c073805682c7005c9e18b66819f4c9c02b40cd80ae03340b140938126110c15440cd819a2dbc02b82f300e22dac42980cf1eb21efc1b986b702de0cfc163819728a2277a0cbd23719ca4b9413e82990886035c1c1416f819a2be45b7801716ce000c1108a46819b01c45b58057032e2db40018a47002e2d9c9e180e713bd005e02b82f300e22dac2a08003148e03345b680b125323e143df86b702de005c2e985d10126080413d8f8882df05bc5b78003148e015c0668b6d1f0a277c05887b70c3e15042d983e715f2516400e81471fb23982066c16f0199065e604805682df015c0388b6b016a058e9938b6c829318942da85410f1e1e4c87182010ae502d62da86690a820bcc067801719ca4a647ac87bf04021e4c35b870d22624b94220809306cd015e00e8b57016a2da402b8b4500e22dac0a48b6f04a61e843988aa50c5a115c7cc84f119ee06640468b6d0d2a000c5238d3721e623ac5b09135033e25d47ab8b628293023487e8b6c828338ac523413586c60cd2046c057168a02d45b48aa50c5a192c3dc878b16ae38a40468b66816b015c5a2817716da04d45b38391016a277c8d483dc816b01c45b5813516ce015c5a2817716da2a943118b5708ae440c1468391221a076c18f80b516de192c3db8f55028213c41db92c4826b0f740bb8b6d04d22a9205ac17716da2a94311864b0f6e1cec0018a47016a0dcc97f82051aa502d6170801c80af02d45b680cd00e22dac0018669148e015c05a8b6d0c2e2a942d491f503b62d5c93f84ef0e5e25d400e8f550d2a4ddc8c18b690332486a05ac057154a02368fa81db000602ec523405780062d9c05a8b6d00ae)))) (q (q (q (ReplayFast.packedGroup 6 0x24e005803c80b30164008865b0bfe1a146538c9118be3204010803b191209f40458ca500fe32747b4935f0b96017203fc41308960f1a02ec03b18be32246408c91194e32a4045802104fa113c1e3405980fe00ec62f80111902017464c8c7f00b21b1c35880930469016602c8ca4812700ec6448c910c0a198c8e2829d190a09345c881ce810b0e7c00b407f8a62007202ecf69002232046488c9d030200a662f80210076322413e86170cc6196c3308c7f0052111c64f8707078631a480b87c7007900a662f803b1912022c1e38413194900466478011043e17fc3008043010e162c1f9807b0051014e20383e2805318043308cfe8047196c29c801c802302142038c8f03b600ec331865b0c2a198430c80932742317c6448ca50046004401e946b0d7e3fac01487c5014a029c6398c79021a418407b891680533fac01d8c89023e31cc10f8c83011604047f28c91005203b40c28c788053123c0c68ca6802302140498c5f0076322404593a1004632942038c8f03b6185c30a86190226002c02984890d7e1b047f38fdf0052004410f9167190615a413d807f041a06e4004920b0db6032463480bb02a900a604c8085080e024c62f93a1004600ec644808b194a044c02986c10d96002c2448c8f0c021984126805d1362327c0148c6904ca168a02ec03b194a002c9d080b718be322404583f9012a1b6c02e8c73025a123c051c181194d0176090818300ba31fa04ac0951be102666528c5f0226076c30b86150c3224441a78916812710a4042c005010a317a043c6171af901fe13d821128d500ee03f8c5f0c2e00ec1f18005010b4d7c652407f845e323a01dc03b0126323c117807f0cc6196c330861918fe317c04c808680ff08bc30c80850cc6196c330807f18fe317c051815101ba058401e40a3814214643b640938076028c04981a70039028e01d82230c2a0eac19e85ff0c0a05f40bf831881431854059405d82a631e201dc03b003a534415580a100f60074a6880610c0217fc30286630cb619840d5844d0316061c099812d044608a4016805d02ea032c70c911500324d8c05f40a1803a196c30a81ab169a4dd201dc061080e198c32d833703520ec41c68315066e0a8c1ce8101010a17fc331865b0c0633340d483b1031a06240c2812b09ba00ec63e8c5d18ee03cc82281510f4a319a01dc6170c2a00ea04cc109045e317a049c6170cc6196c30a86610c32041a043c10f18e600f4052818303d50216a6f801c80ff32041148c8e80fb328c62f8005041e3d9c20b8c98801b189c1bf8fa6800b00340bb8004801b00345d140579bda0e8a017c495070d00368178ba9001a015c001807e801b015c006807d000a18540178003137228ec042909e805f015c006807d005e01e45d285b5261a04bc3e687d500061d1c3ae89b902e24fe40fc923302ae0dbc4a2402f86fe0adc02b800d0c4a00145d0802f010e2e6c00188bf137223e466c80e90b660bec9e49112805f15041bf800d0c4a2e942da930d2002479467b812f0f9a012c1038cdf01560ef4051802f02d1021e06a800480af003400280570126021c03c8693174222fc47c80990ca22e6a04cc54106fe0abc3128d5d21de1cf435d87310e8e337c3ea927f226a418c23b911303be0a144ec408780ae024c1bf82af001a18945d285b5261a04bc3e687cf0e621d1c39f927f1f0e418c17c815b013206f4104801d010e13344ec40878bca021c4f64093801a27ac03e800501260d84925801c81272c245868087a986001202bc00500ae021c5d28ff5001a015c0438ba5012600143128669251a22fc11b8cd911f22a8445e85b30996444c82a81910f9a255c1b7835e81273fe40024087801a001404389c319de003402b8087139e19a41bb80a1050d021e02b80050c2a021c1cc807d000a18544c380cf151a255c0708f811541021e0028695130e015c00286970d2a197c58690ab00d316d4312806880af003403e80050c2a435c0438ba500ae276c84f86952155021e00286150d264b544f540578cd216d41438057009602841be80872342438c15987890f16082c7aa87a11fb648bc2e880930ba5021e043837d009615042da862503ca077c8f7870b0e261c343b482ef0536174c3d087a30f3e1e2c3cb8f55195a44c491783b920d20d7424982b50f31021e2a085b50c4a047468085710886021a08ec4410896467a050c5410b6a444c717875b19ee1f343e787d1011e0524295878b0f2e1c4c65691310ede10e46b040578a8216d4006862500fa001430a846f0ae60df43ca87930f2e1e2c3e887a3195a48bc2e885d308721474221829b08c21dac1f6885910121a5484f400d8cd2003402b8ba50b6a04740b5807d000a05b486b811d00ae2e940068aa1058e001431b8669050e0ca40f180a082db047402b8ba5001a19a400282871a42078c15682b1151a18dc19480a082d708741434159852e510208ec003001a01fe0ac8a2e80af0034002928d000622fc47c8057049a01e45d0807f145d003608e800d1742000c002934302d905a621c8430823b000c002800d1742080c5d2869306f60e742a082f3049a01f430a818f023a16cc2f490d504be05a41b1913682d316cc3348569073615ec780822302d504760068ba10a82063c001800504062e9445f88f906f6189403e8615248a4de48cb832f0f9a) (ReplayFast.packedGroup 6 0xf407a8ada807b00ec0d9805d00c2018c596800315024dd407892bd0c3a0da41bf835f0e7a1ee43e6949725fe0c243268db9069a30ec10280e5007a13c42d98e47184101f602e80631b6d01063dd87b90e8e44cc0208dae80c74dd401d81a30642297c00e406186e24dd40d192b900bb058c01d400d8c520dfc6dc800d202a19bc12882fa80b3151407540578b6616d410d405586f61cbc3988f550eae015c90740538f821d743dc874727f2409c45293d48087006c05887c10eba1efc35b82f31e9e4c9497a92f7088a117c14583851106035a020c5b3059100f6313848f0ce100ee5e384ef133100e6005837111522caca3e82bf0a96190469480a90626184c72f85a3023608cc12e8e5680671a6400e403180060c7c01681db01762532014c5a72099008e123836106ae04f401640218c3a3d647e08d8f0d6a16ec015824f0e31004604781308017180c330865b0cc617fc0088ca5004600c4210800b00460044018802108424a9c03080288063008c0088061194a0084300865b0c2a186401c80dd0062499c02092768063008465480230022008401d865b0cc217b40308ca50c2a00c401e809c806317fc0118011007200cc3018043095e00c421280210cc218042818f8d0b39010e0188023002200e421280610c32493420240398022008c03086150cb6329401c848929ca243a01ecc890b9e328a01ccca50cc6196c330809280630044011841f194a17fc331865b0cc2180c018800b891212c400580528063004401180610042107c9538029994a185487d87a7044e323a011c61707c6323c00886e1000a329401086010bfe198c32d8661193200f4205800b193a122420182270b0d00860148ca50016122401186150c32008448b94d7121e04440d38c7e8053329400886630c2a18640108029006203740e680390083069c48740398022198c30c80dd29c20732014c6150046008448b80110cc6196c330803d20ae00cc63f810b18e500860108c8f0022198c32d86610082049c01e8041191e0154330803b0cc600e419b832704de08f402180230b66181432d86150c3229e45688017055e3294014853909e226049b48c1f0ce62c9202ac22d002100e60088fdd0022323c02081270086008c331861502f2015402c803918f631940af89a28073008c01c80550c2a18640f18a7880b300ec6358c6d04aa351202ac615141901060218023191e004433186150c320364a6b80410061010e0118c8f0022198c30a861902520494031803129ae05ec7fb40318cc2198c32d803c8047323c008803b0cc6198403d8023025208b402a8043006209dc6348c891902095450740438022323c011812900aa010c02c8ca500f6196c29a930080b301ec00885ff0c06108465284ab19f901566528043191e004401181290b66198c32d86610f761efc35b801d00aa1b8400280590079015600885ff0c2a180c6ab845108ca108425585d10a79010e0c0802380f616cc3318619004613c402a80b7243a01746fd81730306010a02ec02100aa00146528059897a002a02acc8f0022198c32d866100aa0164093803c80b300443318619045a03640164055991e004402a8123024e484a02ac0230022198c32d86610086014e019803c8087323c008803b0bfe18140c68dc303d901060088619024e0372010c06100230044020802100a501060428ca518be0044020804280a70044021c03b07ad00a630a8e670912002a010c4650039004601d8021046a004401480050c2e10b42158043295d00a630b840700523154008802918b2105462d40298022014c0148c951941014e20d8417080e53c464b40398c2e185460840298c2e014a010c011194600ec62f80290c0a198c32d86610c32021c02a8021049a01647a581cf05e6454c193830706aa32246408c7304aa31a401c817b007a041404b405980763224640824f19090086043803b18be00a402c8f4b22a600ec00880c3008e32246408c91004209f41c58ca90b3201f464f8407087e0f1a02cc01100520164203807c80b300ec0438c5f19020044061902b0d7e403401d8c89190243b46424055810e00ec11d402998be00ec008805d005215a43318661194601fc6548581193a083c02c8c8f043e015202ec0290022317c02e8581194632a403fc07f1902021e10f8c8e80ff185c03f8407082e1df203fc0210c32173c53b827f0c2e40f40f18c0e80bb004462f8217005215a430b8619193a4a9c107805929663204010946b0d7e1d941df8c9f0b32037c6424059841e109c002405584ee3204383802128d6327c825903e805300ec6444011994a317c02c80290022101c01d8c891902022c01080550d7e3fac0c6818902fe06146538c73022a376c63c405998be3294020805c805300446408c5f00b232740108ca50076021c6448c91011609f4014807f0145021e02c842900b2021630b8005010a316c64d840d07c6325a042c0050c2e017462b840b18a9017600286170832324a02cc059002200ec62f8c89192232940208407083a0fec04380a1180608d4042948318fe060402e4087810e0254298817d194e123c63940958076322464886630cb60252043c03b19123244331865b0cc2002c01e808720ae02561d9808518fd021e640803b1912198c330827718d2095450040418cc6196c330800526be40ec04384890082)) (q (ReplayFast.packedGroup 6 0x1d1c7aa873b010e3ea492281c30b6645c469a90951479021e5188abd05b217e48af408580f62b4c03ec07b0c46192c3dc87311f5229ea00fc00b003a0c7c0d8807d07322b9ca0a813700ee0214311864b0f721d1c6ef800b0c460c7c00e91bf00f6021c53d8b27003e1e42043c6230c961edc7aa87c105da491404384f10b6603ea043d2ab03ae45e2042c31f06de01ec5188ad30f761ee409e87310e8e039c548407d80fa01fe03d8a3115a64b6c4e2407d803a0c7c0d8807b0c46192c3dc87b70f821e2c3a3873b0eba01f41ed917122be15742fc84e70012464c0cc807307420be41e58f4c80fb188c32587b9054e298a038c01b002d018e157837b0f721edc3e087311eaa1cec3ae8071248a0c249c083a30b7a16fc8108061852a104202cc0bb07521ad201ec01b007a000c02c8031159501665b38a7300b201841b1800b00f600745658c13140e321c311837b2612303a030c00b00b201ec21b801d1596304c5038b1f036201843ab82ff25ea321c60740618e621d1c1af8a991e9a197c12794ab0a71016602c800b00f600746098b1f237e008460740599596188c00f80ba807b006c0029181048a01ec01e87b70e761ee4398802700b209340308acb2316005a030c03d0f821d743db873b1eaa235c3f2921111de483c0eb92ff270209ec2114059804e244403d803d0f821d743db873b0f721cc40668acb216e45540818fa8804f01ec609401b800a06bc00d8027034603c460981a31222068c8c0805903464ae202cc1a301e200f43dc873100b205443db873b1eaa1d1c266801d0a3206cc56582af2366003405b9193163d01668b98300807b3edc0db4027804e216c00e40278036068c01681db01762b2a00dc1a3035e29ca004c00921ba4b1400192ab0036099c004401b804e006c03c8bf88037006c03e801c803700f400d805917fa2fec1018ac6804f006c02c8009003a1a54031807d004e4c9c030407da6ee0022031c0590036002434a8027251a4b22030c01b00b22b7c0718adc80770abc1bd87328037007402c803b0036271c1bd82af00121a5448686510622284201dc00b00121a541cc803a80b303040044055811e0fa201ed3270011006e9c9800980fa006c9ba803b00aa018412680590012018c3dd4029851a00a2004c00b0076006c030824d00b201542d3941d186600ec00d9375007a0024030824d00b201545bc851b15b5018602a8bf92786015400d803b00b2286202ac00b00364dd401e85a70c3a00ec00e91bf283a450402a89e1101e27544de82631852286a02ac00b00aa00ec00d9375007a00242d3801d2282018451982b7149646fca0e85cd18522a0c9438053253101867c2937480ab002c01e8009003600ec00e85a72282507434c8a9515f628fc013c055250100269ba80b10f821d743db8f550f7e1e4c3dc874705e6187400d85cd007a00ec0a8806100fe02144f0880f13aa381481393bb235609fc047844f004e0d6c38b86ef0012071409d940a810b4dd4058806100fe00ec00d805900c6169c00e92db22824aaa03fc00b0076006c2d3941d0039018e3dc87310036173401e8b7900062cb4540901b0562014a030c00b0076006c8df801c80bb0dcc192402786ee4f541a385f9057a0aec09d86f31fd21e0c10980830b8201342ba401f83b6008a00dd179007a4b149ba801b003e3e1403e87bb0f6e3d543e0803b00fe077c0eb805d138e203c05a8a1b00c2275416380431eb20dcc013946280c31eec3e0875d0f6e3d5491c8e052356409c9dd8285011e113c38b405da6ea01f400f87bb0f721d1c398803b06de072402e8435163501769ba807d0f761ee43a38731003e00ec1b781c900c61f043db8f5503ae187454a8023a39a0a4c011401fa6ea01f43dd87c10eba1edc7aa87b90e8e018c001803d0076292c00f836f0b56017451993ab246647442d98061147d017600d807d003e000c01e8a4b26ea10d405a8a3f15064eec021c2190b66524200fc03d0006292c9ba87bb0f821d743df86b70c3a00ec4de829701a64c249c0902715060dcc5198a3f043219044fa401b80164dd400f8003007a00ec5bc8a8100ba4af400d8043165a02141b785ab20b24ab2042ca19052e021456d862306ea1ad2042c63d089202f46194043a57a000c540803d16f24dd401d833f028e28640488adb0c7a02f4021405d803e000c540803d16f24dd43dd87b70f823d540428021165a10d402e402186ee008491c4085a6ea1eec3e0875d0f7e1adc01e8b7914320a5c11880d3270216cc61d949315b501fe9ba801f007602ec3c88adb0162019c3dc87230eb21cc480d82d7165a0ab41b1843514323d2487492f480c7076c00f800326ea29bc3c892b8803f00f49628bfd00f647d40f881db26ea018c03f92bd0c3a072c00593750a8a067c01d93c3138e02c43dc8d8f0e62275416b82c70bf22abc00f8a11143635041998373000a04d41ef8d9680ff4f0c0018a33137a02c43dc87bf0e421adc55981ac80c7018c03ec07b2579018e9ba803b2786000c0a8837b00c622245428a1d06a60a843ac87cf052a0e8c922920f089e0e2437f8ab30f96407c08585230341018e9ba82a126ea4f0c001829704d226f2030d4691505017601d836f15b600f45bc8147257a090c8e88071150100f602e806300fa30cc005803b00c601741b48c87187a) (ReplayFast.packedGroup 6 0x49fc80d8a908083006c609801714e626741728b1e807306d40a0402d811e01c200dc039005a0c7c00d801d012a068c03d824d011a2af45e78bd30c461eec9d585b50f721edc2d98bcd0e8e1ceca348d35162500e618f801b00720b440504039807200b40d1807b033200b40d1808d063e006c00e809500f6008c3dc87b70f821d1c7aa875d09ce0e84004828d00822b4c0518c1c80830c7c00d85ab0c3a0b7c8d58f5f09e2053201cc02d063e00740a88519034601ec0468a91164e188c32587b90f6e1cc439d807d018100b601685b3012500b6021806f179e01ec5e980b5179a006c02e8b1301621ee43a38e49299a08f40169063065900b600d85ab008601bc5e7805d162601ec5e980b5179a02c43dc873106e60ddc00b80b3005a00e40ed80408127006c021806f179e0174589807b17a6217c05887b71eaa1efc35b824d27763d648d685d125ce09f41d7405d80f62f4c05a8bcd00360ff402e94688087024c00d831f00de02c43db8f550f721d1c3988003015a139c004801d0152005c05c879103b6027405580b10f7e1adc14680430ba502e600d831f016201ec00e80a9002e139c00480030f821d743db8f5514f628f481393bb23560b049fc40ad863e006c05680b381520072056c07b00360c7c1b780b10f721d1c3988017015a2c8460c81c9075902b618f8003003602c43dc806f003a139c00487b71eaa1efc35b87470e621e2c8b890e30872076c04e85d7051a02ae28383b6813b01ec53b8b2300da3072037c0030036007434c800b05d201ba049c435003501be00d802d00a70dbc2d7809d00390106531806f015900de26d80088037006c19581a2803700dc7c2801b003a01ec020403793be006c00e807b008200dc00180c8806f00dc00e831f00a602c43dc87310e8e1edc7aa89d300db38140e491ab0322197ca14405380f6014c00e801b008200dc0e8879103be192c9b286b50f721edc3e0808f0e621d1c7aa83d905aa01b48e18f59089e09fc04989bf100635c2049c1d7017e275a036c07b141d014e30e86231395006e049803713a60074055801b016201ec0498003002e014c036409380f602ac00e80b90125014e39885cd0562406c0298a0e80371554061801a815700dc2aa87b90f9a02c400d801d08ca03fc34c807b0aca14d494384f118320eec3384093800601b65318a7b002e00dc03687590f0e02c451e80bf146101b601b809300da26ea049c555003628f4014902680db173401b80b10f721edc3c58f5500da209c1bb91ab204e4eec062844f052a0a3c23282a9000a1e0c71485c080830c7c01b804101621f043ae800314ee29ec00b806d24ca26ea020c64700820cf401b83308083000c2aa803714ee02ac01189bb15b21efc3db87c101961adc7aa875d01261974059819925ea350451c8a2d008229d2059ca53014628da049c1b1271e14e422884f11e9e28e45168db914a501c613f8130806f007418f8037220e01c49648623019500de18f80bd0aaa00dc038c00301621ee42aa816e806f0b1c1b181451d4a02cc1e9819706b2069c9549321197605d476b84d70b3644647ee807101260c3401b40bd863e01ec56c80bd0197192c3dc8555000605ba064c07b04c103166fe927b2385030e87b801c817f0dec05f800906a61d243e79437068902fe31191ff06f61d243ac87cf068a36bc1d18fc5237204dc11e819109e216cc26e94750c1a00c47538fcf0b3d028e051837b1a82030c05f813701923f1427884dd0c1a03142d980cf06f635040648fc509e20adc00e86232612032a067c62320223d32065c23d0f3a167c675865d2191032631187cd0f9e1f543a3873f0eba4bd469a40c5856e0dec6a086230cde056420787cd0f3a4862061c01d014602f4311864b0f6e1f047aa81d70183000c51e40bf8c46404480a40bd8a0e02ce1b181a706d5028e03d862301660b441e98a0f2446028a059c07b0c4602cc1ba80032612192c9b28a0f0f7206441b7835f14f502ce03d8b2680b30abc3dd87b71eaa1f0430e837b0176075c02c8053167102ae03d8003015602cc3dc864b0f76188c5768a371f0a272a059c0031a3205ba055c0ab064e4514789831d000902ae0d5801c81530a8c461818d0189029e839912c814b464c00440a3852e05141b191db074206441b98cbb23d5028627380088017002c1cc409d801642f204cc00b25c5025e0059090812b002c8df409380160c12048c00b1985022e0058c86810f002c9e540858016489a03fc00b25a901c6005861280c318bc17e402380f61eec162864a803f2f3c0e589f88037000c002803d00c21eec3db8f550f721d1c3c5861d00e2006c03f8a31157a16ac8af879105be076c0118a908037002c3238005007a007c03087bb0f6e1cec3dc873107c6006c19e807b00e2007428c831f02a20dec03e81c314c63bec1cd909114ee11ac22b8f0280fb0dec30e927f1f52079485b86b5044a4d92030c03d003e01ec038831f02ce193c3dc87c10e8e1d745698a7b17a63e143c884e7141e076c00485ab06de0b449198b26803f01c4002803d0036040400f80b7010a018403e807e80c3007428c831f02a21eec3db87c11eaa1d7403f9381237a0bb41bd924504fe26ec41383a3089e0182042c01b007a0c7c0028071003e0344065857d049a02dc042861d0f761ee43db878b0e62))) (q (q (ReplayFast.packedGroup 6 0x2b400e4013805a2904033400f8026003c2be82490b3d027604e80ab019702a400e404f81520b9a00ac015009d003613a800c8193417400640c5802a2912061c5b10019030666c800c817f097c00640bd802a066205dd4c3001902e6878800c816b4ddc00640b3a5260032058cfb9001902b632c800c81573e8c00640a98d2a0032051c6370019028631a800c813b18cc006408b802a2a8a043c01516c1005e00a801680fb00541cd4077802a2e12038c01516f901be00a88ee80db0054479406b802a293a034c01514a1019e00a8a5280c700544e0405d802a28b202cc0151559015e00a8ab0808b00544f14043802a2792020c015155500fe00a8b02807b00540068695002e2b3c01e89c5206a3d3a01ec00b239100e6006832921e62b1201bc33b001900c61b1807506ad00b600a8a2b277100ae879800c8047005400b837b14610086175800c800b001400690fd1c8100160068d37002a00340018029002e00149bb90f7004200ac51888c1029e29d2002c02900460014015c6c5002a00a400b8be32391001600a80030c4e005c51888c106f603a40c980910132455427f87590eaa1bac39f87791eaa046417d82f7011a491400282b905120962010c015002e008453b4029a64e0032011c4ef003a13a45e2800d0c6a1a54038807d1ca5008648a8be3159d007e0ee8a72803301d4a31400d801a0056037801c801b0114033802d00060034018800d002a0084014806700161a7c01e836f007e010400f801906ee139c0348063006e00ac3e680ef004500ae1bb803d006e1d5c3e6802a806f0dbc0d3835e8057152c1bb85ab204e4fe4146819100460c5c03e807100ee00dc045808680470164a498627227d0036020801f052e0274006802115ea076c0f191f500d9007e014801e8033003404e81510052008c01080670086007c01680170072007428c801906de0174035828d053600ac11e805680574f549e287490e8e00ac39f8757216e1bec9fc40578b5609c402b8c8a80d7351c02d92e1047a09e4031401980620e3c14b92d900310176314824d1f0e1cbc7aa873b200e4efc69a401980da076c02d85a9003100a600e80290062014c0224029800600f4035806d0052078c022800d19ae0082014c04100060114006803d00a600c40148b8d00b900a603d802d004201e403681e315ea00a400e409d800600f203fc075003501ce157862919d500668d88062802b01fc018400d801a01d40398363032e027465d8c2f0032063400a409d86c606040bf9467003501ce039808b001101fe03f800d00e901fe006801d06c606ec00e807700fe005400d8073047101be86e82f5030e01bc0224099837e387a049c7790f9d013e0018a4e800b013c0024091897e0012046c3f1000900262708008811710bc004407f8a0e002203ec503001101d60a2800880e7120c004407188fa0022037c0a903e50196024806480470ac41578022801b0034959406d801a304202bc00d00ad019e006843c80c7003460b405d801a036a02cc00d17e501160069270808700341364041801a2db201fc00d17a100f60068a78807300345684031801a2832016c00d183d008e0068a9e80430034592401f801a306a00dc4dd001100560a18008801b00549e1800c802b005400d891100f6006c609861d003a007c006805d0036005c016836f00422c7c09c80230f721f041af875d03e9008600680990042008e05880228043017400d8c0f003e005c3db87c11eaa075c565802106e63a9495c402d803e006c0018017002a003402e807b22e600c44ce8acb032602c49b28fc30f721f04020837305661bd4398875d230e0b6c1d2813709de01d40b2401f803a003400d80a92209005600693c3005a003403d801b182621cc01e803916ce007c2e6801d0d32005403f8138802b1874006824d1eb2470c9b280150d6900e601c800c805b0034016803990ae0072016c07b003600349e18c1300ba2d9c00e8dc1003e0164565401f8036303c5b3807b1826008409c82c7003d008603d801b1826003402e8f591a8200842d98c0d28d22c7a00fc07b0036304c006837328a204e2006c00d00390056227802c801b017403d800d141e018c0358c1d23ea005403191f503b601ec006805d01762b4a006c063003e005c2d4809100c6007c00b80f523ea076c0e3806b00ba010c3978f5503ce0034022834d2391003603191f503aa15142d490cd00ba018c00f8017038e03d48fa81db0086191c39c87c103ce0ac40ea85a907a23edc39790070e763d5428c80390696133491e92551c7e1b14277800c803f018c30e806b00da47d40ed801f159e072c4e2401f80c647d40ed805d0c3a02c4033801f1b1e1ee43ac84ef09ce1cc400482db016e00fc0e589a116a22c8a01fc03f13a501b6134805c80c7017403d801b140e304c439861d00de2d9c0368acb0062054400e851900c6192a036c01d0036441405887c10eba1edc7aa87b90e8e1cc400d806f16ce0174503807b1826000c036807306c601c497a808b181d01c602e801b01621ee4398800300de2d9c03d8c130e8e1edc7aa806d00e60dcc752816e80df01bc00e801b03e604fc95c406f8036441202ec195000601ec53d801d0006017453b806f278626ec2d481c7019a0a5c67283ad2362076c07c406f8006006c539405d8036007403582448087) (ReplayFast.packedGroup 6 0x2f4548831b1f0e08f439787311eaa1d5c337921b24ca16cc56694cd1389004603d800500522b4a002c01700363ea439887570e5e1cec157807b00420074054802b000a02ac008860b1aee44b4593837326d9008685b837b04e5006e7d487370d721cbc39d82af05a6040403d801d005600440748d77225a42dc3748117164e0dcc4d2819106c6006c2398075059e006200dcfa90e6e1ae4074811703360abc397873b225a0de4030862f0eea1ce40e085fd0eee1274225856d04b1004600e85191f521cc43ab872f1eaa2fd45f8886b015e18a4907924506f61d8490d801109fa133c14481c104b100467d487310eae1cbc7aa80af241e49141bd844f05120e8402a83a2800316cc00d8011005200042da8ace8037000401485b5159e000c0148037003600042b486690b6600cc01a88c10b4e02fc2f4803b011e466c335834300fa05fc72a802103260d8c4a14035800216cc019801b0b7a16fc2b485a7017e17a401d828d019e023c0ae919b0cd60d0c1d0818902fe1d5c39880471caa022415483411fb61afc02882db01fa47546f9401b800216d42d9801b0052000c02e80570b4e00cc03c80c10bd201640318083011e078c73c856f1d45006e00d80010b6a16cc01480570b4e3b3c04584eb0081006e00085b50ad216cc01480570b4e00ea000c003003600042da85b300d2169c01a8ecf018900d600d80010b6a01a42d380330ad216cc01b80bf118217a401d80cf011e466c335834302fe062408a401b805e000400180371182006c1bd85b5006a29f400e80e90122023404c877909e21d641d1819100cd00d600d837b0b6600cc2d385e7009e11a200dc001000616d42d98a770023169c767801c801f01f47074001802e006c025800f0002150415785bd0b6a16fc312837b01a242dc00880b10eae1eb424a802f01a5006e00082af0b7e005c1bd8f95015e01cc39e873f0e621d6493f83a102c20132007d343000316d42b485b30002003c03b80330b4e17a401b80cf011e01bc01a856f003602fc01d815d1e7a19ac1a1818902fe3af470a403ba1a610041e6859c806b003c00085b30b6a01dc01b806f0066169c2f4808f019e020c2de85bf0c4a39e467d80350cd63b0c0c0818b1c9603f46f94035874e3ae405b818902fe0412017c02b0039006e03b85a71d9e0d44038400f800216d403c85b30b5251d411e84090e5e401c6d7803f001e1cec2a290a9055e0f440a5803700da006c04380a10109006e2b485b3091244b40748061136219ac2b78e1503163d12000c00108120abc3978f9d0e76010c7ca400180020abc2de85b50b7e18942d9801b006a012c2b58207007642dc0218f9d0f3249fc7d481e1005e46640228495013e4ffc03286df08f23f7c06384ed0dcd01168cc84f108e22f8c4ce84cf00fd00be00085b30c4a16fc2da85bd003600d40218f9d24fe0784025856b040e00ec85b82af0f32027c2388fa9051a0a540228c6309e21254267836500fe2f8c01789b2808b408417883f6808718942df85bd0002012c2b58207007642dc1bd87590f9e0e8c1d0920f052a0abc28f80431f521cbc3b88495099e0fa2021c10302c2104201dc37b055e1cf435d873f0e621eb43ea875924fe3ea404d920f07460e840f0829507120f3c3c0847508f2147c280403586f60abc7ca8073061e1cfc0c884f10eb20e84146851f005e019c622402f8066124200dc37b00020abc2da85b300363e5439f80070eb22ce41d080330b4e371200dc37b055e16f42df86250ad6006c3a487471f3a1cfc3ab90b707464084017401b8c4a16fc2de8001009615ac01a8037007623846d7801b049e466201dc6250b7e16f4000804b0ad600d41bd82af0b6a16cc01c920f00362ce401d80330b4e3714053401b89e20dec15790151d3604dc3ab87ad27f611c400d403b967202cc5944035855e0b5c01d87cb26924ad43978295200e1dc404f849506ca06741f484d3202a2c7a017c37b055e1d243a687471f3a1e643ea87571f52026c90783a3005e0e82003c73d0e7e1cc43a38759006900062da85b30002001c03b80c10089001e03c93c30085000615785b50b7e18941bd80d5009200040038081297a1f2c39f81e90eb21c145cf83a081ab16cc2da80d701aa02841bd82af0b7a16fc31280d11f2a42dc2b580e5002213c405887570f5a11c425740d7855e16f42da85bf0b66035c06c401198c600448cc40d780f20dec01b80c11162205c06b40d986f600dc06c93c31166206c06b40d9806e0dec44a892f01af034489640d581aa28549e18c2c81ab01e40608a1281a74d0c2da85b317e2030450040d18e7e1d64058c3a300220e82027c56908ca100c01480b10c0e16cc2d3859f1e96013c1a14039855e1f343e787d50e621cfc3ae82d928b642da016c0390059033e117802c811f088c0164083845200b201bc037005901362a080cf03be079404780d103c60abc314808300960134a5e87410f2615d2041c08f019e0abc098808323a21bfc28f87cd0f9e0684398873f25e103461578629089e13e492287cd0f9e1cc43d6873f1f5242dc08182f10dfa0682067c54106f60abc3149349241e0c3c70f912918c6077c0f181e50f9a012c104808f0e623ea481082f10dfa1cac17781a1053e114c8cf4005800a2692066cdfb034a0dec00b40ad89e2019e0548538805b)) (q (ReplayFast.packedGroup 5 0x244a002c07b000a000460c8c0d002e00240148acd1d4216cc00580c11412078c3e5801d01d200ac5f7400b802e000460c8acd06f630340048c1525b22824065800a800b001400080c91f490006004800f00221504002807b006e00040c791cf00a6283a000c0170002003459e86c503c6014c4554011801e001c01b80091222005c0068026801f00a40038acb000a01ec014800915a647243128001001e007404a802d138a0234135400f8052472403d8ad3002e007485c80970322132c548400d80023a82004c01d2546001404b800500f2002400f83e3006e2304015801b005201ec009807d1e29002600e90f70009001e03c8005806e001403d89190012005c002800311820034014800703b623441c788aa800f47d4003400d800e007400280c30d89001e004800700f6001400188c10052005c00e8919122223441bd92d9017622aa004c0051229001e3628005800600a4007800500f604040088dfb005e005400e800500f62b4c5fa80e9016e1cfc3ac8ad3002e002405e807d164e0e8c70880070322060c5738a0e80131d6400b800d2576029484b8008802b0014007807b00222b4c0178bf5055e04046fd80171aee44b45938373003a003495d8009803200c403a86110b260022008c011002a2b3c007801700724914000809d1829005600e8011001e001400b80a9005602d400a82af007247440128bee802b02a400b8acd1c5e447c0c881030222019c0c68e0e8023001400b807b016e04041b980cd017a0dec567801d157a139c00881910149004600b802b004202d405c8ac5138a2b3430591db000200643aa8f5523f1003e01d807b001e0bcc011400f801e00740d392a2801f007400280b701524a8c007911f0209003e007805f0152001405b8539030e366a007c033003a00ac00d8015007601ec0028035272a00440808dfb01d2006c17980b7014a003a01ac03b006603a400e802b003600540568098806700740158a6c803702445364015803a00ac01d817d013a01ec00a8a8914fe03a400d401580f600ec00e802b013a00f40808005006612040008015017600d2019c09d032200cc9bc8014806705f40c880331c5e021a019c0e9006500f65458a8714fa000404680e90126444a01dc0291461008e0118a7a800b00740018005007602ec951403b800a0f24001800500f6007453d89bb002e02e401d80a3040628c201dc0b9016a028c544806b146a00d601a8297137500d602d8a74806715a400dc08d0806384a002c005002d0046054911e800b00bc0088005003a00a403d8acf158a4724313801b001a00844e285a915962af401e8439238d008605d91c88037) (ReplayFast.packedGroup 0 0x3000e02740008005006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27831 : (runProg 6 (evenMask 217) (s27831,get4 s27831 0) p27831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4191,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R (R Z5268 u42 42) u106 106),Z910,Z910⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5767 u42 42) u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2951 121),Z7240,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4619,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z5391,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3258 u125 125),Z7506,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z546,Z4847,Z546,Z546⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R Z2423 u15 15),Z6830,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3488,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4991 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1571,Z5636,Z1571,Z1571⟩,⟨Z2658,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2658,Z2658⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4259,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),Z5292,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1851,Z5790,Z1851,Z1851⟩,⟨(R u57 Z3021 57),Z7299,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4741 u42 42) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1207 u20 20),Z5431,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2226,(R Z6674 u108 108),Z2226,Z2226⟩,⟨Z3317,Z7540,Z3317,Z3317⟩⟩,⟨⟨Z578,Z4877,Z578,Z578⟩,⟨(R u84 Z1425 84),(R (R Z5546 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2459,(R Z6865 u108 108),Z2459,Z2459⟩,⟨Z3528,(R (R Z7789 u52 52) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z5018 u42 42) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5666 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7061,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),Z5339,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z5827,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7401 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R (R Z4789 u42 42) u106 106),Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5462 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z6750,Z2252,Z2252⟩,⟨Z3352,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z631,Z4936,Z631,Z631⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3577,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z825 1),Z5209,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z5705,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2848 u53 53),Z7107,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4515 u42 42) u102 102) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,Z5362,Z1105,Z1105⟩,⟨Z2052,Z6038,Z2052,Z2052⟩,⟨(R u126 Z3204 126),Z7455,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4816 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1325,Z5486,Z1325,Z1325⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6783 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,(R Z7688 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z665 46),Z4966,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1535 126),(R (R Z5608 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2608 u116 116),Z6938,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3632⟩,⟨⟨Z881,Z5239,Z881,Z881⟩,⟨Z1754,(R Z5733 u102 102),Z1754,Z1754⟩,⟨Z2914,(R (R Z7200 u52 52) u116 116),Z2914,Z2914⟩,(R (R Z4011 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4205,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5272 u42 42) u106 106),Z935,Z935⟩,⟨Z1819,(R (R Z5772 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4637,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5411,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R (R Z6526 u52 52) u116 116),Z2189,Z2189⟩,⟨(R Z3263 u125 125),Z7513,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z551,(R Z4858 u102 102),Z551,Z551⟩,⟨Z1376,(R Z5521 u102 102),Z1376,Z1376⟩,⟨Z2433,(R Z6839 u28 28),Z2433,Z2433⟩,⟨Z3498,(R (R Z7750 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4997,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1582 79),Z5646,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R Z2662 u116 116),(R (R Z7007 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4275 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),Z5311,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5796,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z3031 57),Z7308,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4770,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2235,(R (R Z6710 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3321,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z589,Z4884,Z589,Z589⟩,⟨(R u84 Z1429 84),Z5553,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2467 46),(R (R Z6876 u52 52) u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3546,(R Z7799 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z790 79),Z5023,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1643,(R (R Z5671 u42 42) u106 106),Z1643,Z1643⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7069,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4393,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1067 117),Z5343,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),Z5846,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7407 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4799,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z6755,Z2262,Z2262⟩,⟨Z3359,Z7638,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z638 79),Z4943,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5590,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6903,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩,⟨⟨(R u65 Z843 65),Z5217,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2862 117),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4551 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R Z5368 u102 102),Z1113,Z1113⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z6094 u52 52) u116 116),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3211,(R (R Z7459 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z503,(R Z4827 u102 102),Z503,Z503⟩,⟨Z1336,Z5492,Z1336,Z1336⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6791 u52 52) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3433,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z680,Z4972,Z680,Z680⟩,⟨(R u126 Z1542 126),(R (R Z5612 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,(R Z6955 u108 108),Z2613,Z2613⟩,Z3651⟩,⟨⟨(R Z887 u20 20),(R Z5247 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1762 u106 106),(R (R Z5753 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2926 u116 116),Z7207,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4223,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5277,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R (R Z5777 u42 42) u106 106),Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R (R Z7263 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4665,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,(R (R Z5421 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2198,(R (R Z6594 u52 52) u116 116),Z2198,Z2198⟩,⟨(R u126 Z3294 126),(R Z7518 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z559,(R (R Z4862 u42 42) u106 106),Z559,Z559⟩,⟨Z1389,Z5531,Z1389,Z1389⟩,⟨(R u79 Z2440 79),(R (R Z6854 u52 52) u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3505,(R (R Z7763 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R (R Z5002 u42 42) u102 102) u106 106),Z758,Z758⟩,⟨(R u79 Z1589 79),(R Z5655 u102 102),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u117 Z2749 117),Z7038,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4315,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R (R Z5317 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5816,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z3045 121),(R Z7339 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4778,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5440,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u108 108),Z6719,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3326,(R (R Z7593 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z596 u108 108),Z4893,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1433,Z5566,Z1433,Z1433⟩,⟨Z2489,Z6884,Z2489,Z2489⟩,⟨Z3564,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z797,Z5041,Z797,Z797⟩,⟨Z1655,Z5686,Z1655,Z1655⟩,⟨(R u126 Z2816 126),Z7076,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3839⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4427 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z5349,Z1079,Z1079⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨(R (R Z3118 u108 108) u116 116),Z7428,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z477,(R (R Z4803 u42 42) u106 106),Z477,Z477⟩,⟨Z1282,(R (R Z5471 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u46 Z2299 46),(R Z6760 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,(R (R Z7648 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z652,Z4951,Z652,Z652⟩,⟨Z1481,Z5595,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3611⟩,⟨⟨(R u65 Z851 65),(R Z5224 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5715 u42 42) u102 102) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7167 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨Z268,(R (R Z4563 u42 42) u106 106),Z268,Z268⟩,⟨Z1125,(R (R Z5375 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2083,(R (R Z6162 u52 52) u116 116),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7472 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4833,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1340,Z5507,Z1340,Z1340⟩,⟨Z2401,Z6798,Z2401,Z2401⟩,⟨Z3446,(R (R Z7703 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z700 u110 110),Z4979,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1547,Z5617,Z1547,Z1547⟩,⟨(R Z2634 u52 52),(R Z6978 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3703⟩,⟨⟨(R u84 Z894 84),Z5252,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,(R (R Z5758 u42 42) u106 106),Z1773,Z1773⟩,⟨(R Z2930 u116 116),(R (R Z7213 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4231,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z952 84),Z5286,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1833,(R (R Z5782 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7293,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z5425,Z1198,Z1198⟩,⟨Z2210,(R (R Z6622 u52 52) u116 116),Z2210,Z2210⟩,⟨(R u126 Z3304 126),Z7531,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4867 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1393,(R (R Z5542 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2454,(R Z6859 u108 108),Z2454,Z2454⟩,⟨Z3521,(R (R Z7780 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z774,(R (R Z5013 u42 42) u106 106),Z774,Z774⟩,⟨(R u79 Z1598 79),(R Z5662 u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u117 Z2761 117),(R (R Z7051 u52 52) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5327,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1935 46),Z5821,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3055 121),(R (R Z7375 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z441,Z4784,Z441,Z441⟩,⟨(R u57 Z1250 57),Z5452,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,(R (R Z6729 u52 52) u116 116),Z2248,Z2248⟩,⟨Z3337,(R (R Z7603 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z620 u15 15),(R Z4926 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u84 Z1438 84),Z5574,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6889,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3570,(R (R Z7825 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z811,Z5196,Z811,Z811⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2833,Z7083,Z2833,Z2833⟩,Z3859⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4485,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5355,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨(R (R Z3123 u108 108) u116 116),Z7438,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z487,Z4810,Z487,Z487⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5480,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6768,Z2336,Z2336⟩,⟨Z3388,(R Z7656 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4955 u102 102),Z657,Z657⟩,⟨(R Z1498 u125 125),(R Z5599 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6928 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3616⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨Z1718,(R Z5726 u102 102),Z1718,Z1718⟩,⟨Z2907,Z7191,Z2907,Z2907⟩,Z3991⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4579 u42 42) u106 106),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),(R (R Z5380 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R (R Z6286 u52 52) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3245,(R (R Z7499 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨Z529,(R (R Z4839 u42 42) u106 106),Z529,Z529⟩,⟨(R Z1363 u28 28),(R (R Z5511 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6815,Z2409,Z2409⟩,⟨Z3469,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z704 u110 110),Z4983,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1558,Z5626,Z1558,Z1558⟩,⟨Z2652,(R Z6988 u108 108),Z2652,Z2652⟩,Z3719⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5258 u42 42) u102 102) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1794,(R (R Z5762 u42 42) u106 106),Z1794,Z1794⟩,⟨(R u57 Z2946 57),Z7230,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4083 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4193,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z5269 u42 42) u106 106),Z915,Z915⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5768 u42 42) u106 106),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2952 121),Z7242,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4621,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1143 7),Z5392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u125 125),Z7507,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z547,Z4848,Z547,Z547⟩,⟨Z1372,Z5518,Z1372,Z1372⟩,⟨Z2428,Z6833,Z2428,Z2428⟩,⟨Z3489,(R Z7743 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4992 u42 42) u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1574 u15 15),Z5637,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2659,Z7001,Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4267,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5297,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1857,Z5791,Z1857,Z1857⟩,⟨(R u57 Z3022 57),Z7300,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4750,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),(R Z5432 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2230,(R (R Z6682 u52 52) u116 116),Z2230,Z2230⟩,⟨Z3318,(R (R Z7550 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z580,Z4881,Z580,Z580⟩,⟨Z1426,(R (R Z5548 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2461,Z6866,Z2461,Z2461⟩,⟨Z3530,(R Z7791 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5019 u42 42) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5667 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7064 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4367,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5340,Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5837,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7403,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z454,Z4790,Z454,Z454⟩,⟨(R u121 Z1270 121),(R Z5463 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6752,Z2259,Z2259⟩,⟨Z3353,(R (R Z7630 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z632,Z4937,Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5587 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6897 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),Z5210,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),Z5707,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2852 117),(R Z7114 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4523 u102 102),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1107,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1107,Z1107⟩,⟨Z2053,Z6042,Z2053,Z2053⟩,⟨(R u126 Z3206 126),Z7456,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z492 u106 106),Z4819,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1326,Z5487,Z1326,Z1326⟩,⟨(R Z2347 u125 125),Z6784,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z670 46),Z4967,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1536 126),(R (R Z5609 u42 42) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2610 u116 116),Z6939,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3635⟩,⟨⟨Z882,Z5241,Z882,Z882⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5736 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2920,Z7203,Z2920,Z2920⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4211 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5274 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1820,(R (R Z5773 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4649,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5416,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2190,(R Z6534 u28 28),Z2190,Z2190⟩,⟨(R u126 Z3291 126),Z7514,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z553,(R (R Z4859 u42 42) u106 106),Z553,Z553⟩,⟨Z1378,(R (R Z5522 u42 42) u106 106),Z1378,Z1378⟩,⟨(R u79 Z2434 79),(R (R Z6844 u28 28) u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3500,(R (R Z7755 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4999,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1583,Z5651,Z1583,Z1583⟩,⟨(R Z2663 u116 116),(R (R Z7020 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z5313,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5800,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z3032 57),Z7312,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4774 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5436,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2236 u108 108),Z6715,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3322,(R (R Z7564 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z593,Z4887,Z593,Z593⟩,⟨Z1430,Z5558,Z1430,Z1430⟩,⟨(R u46 Z2469 46),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3547,(R (R Z7801 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z791 79),Z5028,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1649,Z5673,Z1649,Z1649⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7073,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4395,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5344,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z5850,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7421 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z467,Z4800,Z467,Z467⟩,⟨(R u121 Z1277 121),(R (R Z5467 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u42 42),Z6757,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3373,(R Z7639 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z641 79),Z4944,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1473 u61 61),Z5591,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6906,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R u65 Z845 65),Z5221,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5711 u42 42) u102 102) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7141 u108 108),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4553 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5372 u102 102),Z1114,Z1114⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6114,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3231,Z7462,Z3231,Z3231⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4828 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1337,Z5493,Z1337,Z1337⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6794,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3434,Z7697,Z3434,Z3434⟩⟩,⟨⟨Z683,Z4973,Z683,Z683⟩,⟨(R u126 Z1544 126),(R (R Z5614 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2626,(R (R Z6957 u52 52) u116 116),Z2626,Z2626⟩,Z3689⟩,⟨⟨Z889,(R (R Z5248 u42 42) u106 106),Z889,Z889⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5754 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2927 u116 116),Z7209,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4225,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5279,Z943,Z943⟩,⟨Z1827,(R (R Z5778 u42 42) u106 106),Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7274 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,Z5422,Z1191,Z1191⟩,⟨Z2200,Z6602,Z2200,Z2200⟩,⟨(R u126 Z3301 126),(R (R Z7520 u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z561,(R (R Z4863 u42 42) u106 106),Z561,Z561⟩,⟨Z1390,(R (R (R Z5532 u42 42) u102 102) u106 106),Z1390,Z1390⟩,⟨(R u79 Z2443 79),Z6856,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3506,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z770,(R Z5006 u102 102),Z770,Z770⟩,⟨(R u79 Z1591 79),(R Z5656 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u117 Z2755 117),Z7039,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4327 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5319,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u46 Z1926 46),Z5817,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3046 121),Z7348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4781,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5441,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u108 108),Z6720,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,(R Z7594 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z597 u108 108),Z4897,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1434 84),Z5567,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2500,Z6886,Z2500,Z2500⟩,⟨Z3566,(R (R Z7815 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z800,Z5044,Z800,Z800⟩,⟨Z1656,Z5691,Z1656,Z1656⟩,⟨Z2825,(R Z7078 u108 108),Z2825,Z2825⟩,Z3841⟩⟩,⟨⟨⟨Z163,(R (R Z4429 u42 42) u106 106),Z163,Z163⟩,⟨Z1082,Z5351,Z1082,Z1082⟩,⟨Z2038,Z5868,Z2038,Z2038⟩,⟨(R Z3119 u116 116),(R (R Z7432 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z478,Z4804,Z478,Z478⟩,⟨Z1288,(R (R Z5472 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2308,(R (R Z6762 u52 52) u116 116),Z2308,Z2308⟩,⟨Z3384,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨(R Z1495 u125 125),Z5596,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6924,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R (R Z5225 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R (R (R Z5716 u42 42) u102 102) u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7168 u52 52) u108 108) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨Z269,(R (R Z4565 u42 42) u106 106),Z269,Z269⟩,⟨Z1126,(R (R Z5376 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R (R Z6226 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7475 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4835,Z522,Z522⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨Z2402,Z6800,Z2402,Z2402⟩,⟨Z3447,Z7707,Z3447,Z3447⟩⟩,⟨⟨(R Z701 u110 110),(R Z4980 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1553,Z5618,Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R (R Z6980 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3706⟩,⟨⟨Z899,Z5253,Z899,Z899⟩,⟨Z1787,(R (R Z5759 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u57 Z2939 57),(R (R Z7225 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4241,Z35,Z35⟩,⟨(R (R Z969 u67 67) u87 87),Z5287,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1836,(R (R Z5786 u42 42) u106 106),Z1836,Z1836⟩,⟨Z3018,Z7295,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),Z4736,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1202,Z5426,Z1202,Z1202⟩,⟨Z2212,(R Z6638 u108 108),Z2212,Z2212⟩,⟨(R u126 Z3305 126),Z7533,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z573,Z4868,Z573,Z573⟩,⟨Z1421,(R (R Z5543 u42 42) u106 106),Z1421,Z1421⟩,⟨(R u46 Z2455 46),(R (R Z6861 u52 52) u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3522,(R Z7783 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z775,(R (R Z5014 u42 42) u106 106),Z775,Z775⟩,⟨(R Z1601 u87 87),(R (R Z5663 u42 42) u106 106),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u117 Z2764 117),Z7055,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5328,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z1939 46),Z5823,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3056 121),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z443,Z4786,Z443,Z443⟩,⟨(R u57 Z1253 57),Z5453,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2249,(R Z6738 u28 28),Z2249,Z2249⟩,⟨Z3339,(R (R Z7610 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4927 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u84 Z1440 84),Z5576,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2504 u110 110),Z6890,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3572,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5198 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5697,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2834,Z7084,Z2834,Z2834⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4501,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5356,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2046,(R Z6014 u108 108),Z2046,Z2046⟩,⟨(R u126 Z3200 126),Z7439,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4812,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6774,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,(R (R Z7658 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4956 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1499 u125 125),(R Z5600 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6930 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3617⟩,⟨⟨Z864,Z5235,Z864,Z864⟩,⟨Z1724,(R Z5727 u102 102),Z1724,Z1724⟩,⟨Z2908,(R Z7192 u28 28),Z2908,Z2908⟩,Z3995⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4583 u42 42) u106 106),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5381 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2105 u42 42),Z6294,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3246,Z7501,Z3246,Z3246⟩⟩,⟨⟨Z535,Z4840,Z535,Z535⟩,⟨(R Z1364 u28 28),Z5513,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,(R (R Z6816 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3470,(R Z7733 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4984,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1560,Z5630,Z1560,Z1560⟩,⟨Z2655,(R (R Z6990 u52 52) u116 116),Z2655,Z2655⟩,Z3722⟩,⟨⟨(R u84 Z904 84),(R Z5260 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1799,(R (R Z5763 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4195,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5270 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5769 u42 42) u106 106),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2953 121),(R Z7244 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4625,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5394,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z6486 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3260 u125 125),(R Z7508 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z548,(R (R (R Z4849 u42 42) u102 102) u106 106),Z548,Z548⟩,⟨Z1374,Z5519,Z1374,Z1374⟩,⟨Z2430,(R Z6835 u108 108),Z2430,Z2430⟩,⟨Z3491,(R (R Z7744 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4994,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1579 u15 15),Z5640,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2660 u116 116),Z7002,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z5302,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5794,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z3029 57),Z7301,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4768,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R (R Z5433 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2232,(R (R (R Z6694 u52 52) u108 108) u116 116),Z2232,Z2232⟩,⟨Z3319,(R Z7553 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z583,Z4882,Z583,Z583⟩,⟨Z1427,(R (R Z5549 u42 42) u106 106),Z1427,Z1427⟩,⟨Z2463,(R (R Z6867 u52 52) u116 116),Z2463,Z2463⟩,⟨Z3531,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5020 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5669 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7067,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨Z87,(R Z4379 u102 102),Z87,Z87⟩,⟨(R u117 Z1056 117),(R Z5341 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),Z5840,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3069,Z7404,Z3069,Z3069⟩⟩,⟨⟨Z457,Z4794,Z457,Z457⟩,⟨(R u121 Z1271 121),(R (R Z5464 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2260,Z6753,Z2260,Z2260⟩,⟨Z3355,Z7634,Z3355,Z3355⟩⟩,⟨⟨Z635,Z4940,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5588 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6899 u52 52) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,(R (R Z7852 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5212 u42 42) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2853 117),(R Z7124 u108 108),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4527 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5365 u102 102),Z1108,Z1108⟩,⟨Z2073,Z6046,Z2073,Z2073⟩,⟨(R u126 Z3208 126),(R Z7457 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,Z4825,Z493,Z493⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6787,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,(R (R Z7693 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),(R Z4968 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1539 126),(R (R Z5610 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2611,(R Z6942 u108 108),Z2611,Z2611⟩,Z3642⟩,⟨⟨Z884,Z5244,Z884,Z884⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5746 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2924,Z7204,Z2924,Z2924⟩,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4215 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5275 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R (R Z5774 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4651,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5419,Z1182,Z1182⟩,⟨Z2194,(R (R Z6554 u28 28) u108 108),Z2194,Z2194⟩,⟨(R u126 Z3292 126),Z7516,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z555,(R (R Z4860 u42 42) u106 106),Z555,Z555⟩,⟨Z1385,Z5525,Z1385,Z1385⟩,⟨(R u79 Z2437 79),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3501,(R (R Z7759 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5000,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1585 79),Z5652,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2664 u116 116),(R (R (R Z7032 u52 52) u108 108) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4303,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5314,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5804,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3033 57),Z7314,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6716,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3323,(R (R Z7566 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z594 u108 108),Z4888,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),Z5560,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,(R (R Z6881 u52 52) u116 116),Z2472,Z2472⟩,⟨Z3550,(R Z7808 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z794 79),Z5030,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1653,Z5678,Z1653,Z1653⟩,⟨(R u126 Z2809 126),Z7074,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4399,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5345,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5852,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7424 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z469,Z4801,Z469,Z469⟩,⟨(R u121 Z1279 121),(R (R Z5468 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨Z3375,(R (R Z7641 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z644,Z4946,Z644,Z644⟩,⟨Z1475,Z5592,Z1475,Z1475⟩,⟨(R u121 Z2547 121),Z6910,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,(R (R Z7143 u52 52) u116 116),Z2878,Z2878⟩,Z3882⟩⟩,⟨⟨⟨Z247,(R (R Z4559 u42 42) u106 106),Z247,Z247⟩,⟨Z1123,(R (R Z5373 u42 42) u106 106),Z1123,Z1123⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6126,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7466 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4831,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1338,Z5498,Z1338,Z1338⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6795,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z7700,Z3437,Z3437⟩⟩,⟨⟨Z689,Z4974,Z689,Z689⟩,⟨(R u126 Z1545 126),(R (R Z5615 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2629,Z6971,Z2629,Z2629⟩,Z3691⟩,⟨⟨(R u84 Z891 84),Z5250,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5755 u42 42) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2928,Z7210,Z2928,Z2928⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5282,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R (R Z5780 u42 42) u106 106),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7276 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4681,Z387,Z387⟩,⟨Z1196,Z5423,Z1196,Z1196⟩,⟨Z2202,Z6610,Z2202,Z2202⟩,⟨(R u126 Z3302 126),(R Z7522 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z564,(R (R Z4865 u42 42) u106 106),Z564,Z564⟩,⟨Z1391,(R Z5535 u102 102),Z1391,Z1391⟩,⟨(R u79 Z2446 79),Z6857,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3517,(R Z7772 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z771,(R Z5010 u102 102),Z771,Z771⟩,⟨Z1592,(R Z5660 u102 102),Z1592,Z1592⟩,⟨(R u117 Z2757 117),(R Z7043 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4331 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5322,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨(R u121 Z3047 121),(R Z7349 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨(R u57 Z1245 57),Z5442,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2241,(R Z6727 u108 108),Z2241,Z2241⟩,⟨Z3333,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z598 u108 108),Z4903,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1435 84),Z5570,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6887,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3568,(R (R Z7817 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z803,Z5046,Z803,Z803⟩,⟨Z1657,Z5693,Z1657,Z1657⟩,⟨Z2830,(R (R Z7080 u52 52) u116 116),Z2830,Z2830⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4431 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5352 u102 102),Z1088,Z1088⟩,⟨Z2041,Z5998,Z2041,Z2041⟩,⟨(R Z3120 u108 108),(R Z7434 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z480,Z4806,Z480,Z480⟩,⟨Z1296,Z5473,Z1296,Z1296⟩,⟨Z2310,Z6764,Z2310,Z2310⟩,⟨Z3385,Z7652,Z3385,Z3385⟩⟩,⟨⟨Z654,Z4953,Z654,Z654⟩,⟨(R Z1496 u125 125),Z5597,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,Z6925,Z2560,Z2560⟩,Z3614⟩,⟨⟨(R u65 Z854 65),Z5227,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5717 u102 102),Z1712,Z1712⟩,⟨(R (R Z2902 u54 54) u64 64),Z7188,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨Z270,(R (R Z4567 u42 42) u106 106),Z270,Z270⟩,⟨Z1127,(R (R Z5377 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z6234,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3243,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3243,Z3243⟩⟩,⟨⟨(R u79 Z525 79),Z4837,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1358,Z5509,Z1358,Z1358⟩,⟨Z2404,Z6801,Z2404,Z2404⟩,⟨Z3452,Z7718,Z3452,Z3452⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4981 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1554,Z5624,Z1554,Z1554⟩,⟨(R Z2637 u52 52),Z6983,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3716⟩,⟨⟨(R u84 Z901 84),Z5255,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,(R (R Z5760 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u57 Z2941 57),Z7227,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4251,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5289,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1845,(R (R Z5787 u42 42) u106 106),Z1845,Z1845⟩,⟨(R u57 Z3019 57),Z7296,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4737,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z5428,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2213,(R (R Z6646 u52 52) u116 116),Z2213,Z2213⟩,⟨(R u126 Z3306 126),Z7534,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,Z4869,Z574,Z574⟩,⟨(R u84 Z1422 84),(R (R Z5544 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2456 46),Z6863,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3524,(R Z7787 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z777,(R (R Z5015 u42 42) u106 106),Z777,Z777⟩,⟨Z1606,(R (R Z5664 u42 42) u106 106),Z1606,Z1606⟩,⟨(R (R u117 Z2766 117) u125 125),Z7059,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4349,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5330 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u46 Z1942 46),Z5825,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3057 121),Z7399,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z446,Z4787,Z446,Z446⟩,⟨(R u57 Z1254 57),(R (R (R Z5454 u42 42) u102 102) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2250,(R Z6744 u108 108),Z2250,Z2250⟩,⟨Z3341,(R (R Z7616 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z628 79),Z4929,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1443,Z5580,Z1443,Z1443⟩,⟨(R (R Z2506 u108 108) u110 110),Z6892,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3574,(R (R Z7830 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),Z5200,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),Z5700,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2842,(R Z7091 u108 108),Z2842,Z2842⟩,Z3861⟩⟩,⟨⟨⟨Z182,Z4503,Z182,Z182⟩,⟨Z1103,Z5358,Z1103,Z1103⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨(R u126 Z3201 126),(R Z7444 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4813,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1317,Z5483,Z1317,Z1317⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6775 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,Z7679,Z3422,Z3422⟩⟩,⟨⟨(R u46 Z661 46),Z4957,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1530 126),(R Z5601 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6932,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3619⟩,⟨⟨Z869,(R Z5236 u102 102),Z869,Z869⟩,⟨(R Z1734 u42 42),(R Z5730 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2912,Z7193,Z2912,Z2912⟩,Z3999⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4587 u42 42) u106 106),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1137 7),Z5387,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3256,Z7503,Z3256,Z3256⟩⟩,⟨⟨(R u79 Z538 79),Z4841,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1365 u28 28),Z5514,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2415,Z6823,Z2415,Z2415⟩,⟨Z3471,(R (R Z7737 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4986,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1562,Z5632,Z1562,Z1562⟩,⟨Z2656,(R Z6992 u28 28),Z2656,Z2656⟩,Z3729⟩,⟨⟨(R u84 Z905 84),(R Z5263 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1805,(R (R Z5765 u42 42) u106 106),Z1805,Z1805⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7233,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4199,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,(R (R Z5271 u42 42) u106 106),Z932,Z932⟩,⟨Z1818,(R (R Z5771 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R (R Z7246 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5409,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u106 106),Z6514,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3261 u125 125),(R (R Z7510 u52 52) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z550,(R Z4850 u102 102),Z550,Z550⟩,⟨Z1375,Z5520,Z1375,Z1375⟩,⟨(R u79 Z2431 79),(R (R Z6837 u52 52) u116 116),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3495,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4995,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1580,Z5642,Z1580,Z1580⟩,⟨(R Z2661 u116 116),(R Z7005 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4273 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),Z5306,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1867 u116 116),Z5795,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3030 57),(R Z7303 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4769,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5434,Z1223,Z1223⟩,⟨Z2233,(R (R Z6702 u52 52) u116 116),Z2233,Z2233⟩,⟨Z3320,(R Z7557 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z586,Z4883,Z586,Z586⟩,⟨(R u84 Z1428 84),(R (R Z5550 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2465 46),(R Z6874 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3545,Z7798,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z788 79),Z5021,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1640,(R (R Z5670 u42 42) u106 106),Z1640,Z1640⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7068,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4383 u42 42) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5342 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),Z5842,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7405,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u42 42),Z4798,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1274 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z6754 u28 28),Z2261,Z2261⟩,⟨Z3357,Z7635,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4942 u42 42) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5589,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2856,(R (R Z7133 u28 28) u108 108),Z2856,Z2856⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R Z5367 u102 102),Z1110,Z1110⟩,⟨(R (R Z2077 u102 102) u103 103),Z6090,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7458,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z496,Z4826,Z496,Z496⟩,⟨Z1331,Z5489,Z1331,Z1331⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6789 u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3430,(R Z7694 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z679,(R (R Z4969 u42 42) u106 106),Z679,Z679⟩,⟨(R u126 Z1541 126),(R (R Z5611 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u116 116),Z6950,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3649⟩,⟨⟨(R Z885 u20 20),Z5246,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1761 u102 102),(R Z5750 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2925 u116 116),Z7206,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4221,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R (R Z5276 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1823,(R (R Z5776 u42 42) u106 106),Z1823,Z1823⟩,⟨(R u121 Z2962 121),(R Z7261 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4663,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,(R Z5420 u102 102),Z1184,Z1184⟩,⟨Z2196,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2196,Z2196⟩,⟨(R u126 Z3293 126),Z7517,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z557,(R (R Z4861 u42 42) u106 106),Z557,Z557⟩,⟨Z1388,Z5530,Z1388,Z1388⟩,⟨Z2439,(R Z6852 u108 108),Z2439,Z2439⟩,⟨Z3503,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z754 79),Z5001,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1586,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1586,Z1586⟩,⟨Z2665,Z7037,Z2665,Z2665⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4311,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5315,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1914 117),Z5810,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),Z7315,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4777,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z6717,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3325,(R (R Z7576 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z595 u108 108),Z4891,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1432,Z5564,Z1432,Z1432⟩,⟨Z2488,(R (R Z6883 u52 52) u116 116),Z2488,Z2488⟩,⟨Z3563,(R (R Z7810 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z796,Z5040,Z796,Z796⟩,⟨Z1654,Z5684,Z1654,Z1654⟩,⟨(R u126 Z2813 126),Z7075,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3837⟩⟩,⟨⟨⟨Z159,Z4411,Z159,Z159⟩,⟨Z1077,Z5347,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5861,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7426,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z472,(R Z4802 u102 102),Z472,Z472⟩,⟨(R u121 Z1280 121),(R (R Z5470 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2296 46),Z6759,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3378,(R Z7643 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z650 u69 69),Z4947,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1478,Z5593,Z1478,Z1478⟩,⟨(R u121 Z2548 121),Z6914,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u65 Z849 65),Z5223,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2888,(R (R Z7150 u52 52) u116 116),Z2888,Z2888⟩,Z3883⟩⟩,⟨⟨⟨Z267,(R (R Z4561 u42 42) u106 106),Z267,Z267⟩,⟨Z1124,(R (R Z5374 u42 42) u106 106),Z1124,Z1124⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6130 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7470 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4832,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1339,Z5502,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6797,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3443,(R Z7701 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z695,Z4978,Z695,Z695⟩,⟨(R u126 Z1546 126),(R (R Z5616 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z6973,Z2632,Z2632⟩,Z3696⟩,⟨⟨(R u84 Z892 84),Z5251,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,(R (R Z5756 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2929 u116 116),(R Z7211 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4229,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5284,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R (R Z5781 u42 42) u106 106),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7288 u52 52) u108 108) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5424,Z1197,Z1197⟩,⟨Z2207,(R Z6614 u108 108),Z2207,Z2207⟩,⟨(R u126 Z3303 126),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4866 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1392,(R Z5541 u102 102),Z1392,Z1392⟩,⟨(R Z2448 u103 103),Z6858,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3519,(R (R Z7774 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z772,(R (R Z5012 u42 42) u106 106),Z772,Z772⟩,⟨(R u79 Z1595 79),(R Z5661 u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2758 117),(R Z7049 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5326,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,Z5820,Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R (R Z7358 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4783,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z6728,Z2247,Z2247⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R u84 Z1437 84),Z5571,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6888,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3569,(R Z7823 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z810 u72 72),Z5050,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1658,Z5695,Z1658,Z1658⟩,⟨Z2831,Z7081,Z2831,Z2831⟩,Z3858⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4483,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5353 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,Z6002,Z2042,Z2042⟩,⟨(R (R Z3121 u108 108) u116 116),Z7436,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z483,Z4807,Z483,Z483⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5476,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6765,Z2332,Z2332⟩,⟨Z3386,Z7655,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z656 46),Z4954,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1497 u125 125),(R (R (R Z5598 u42 42) u102 102) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2570,Z6926,Z2570,Z2570⟩,Z3615⟩,⟨⟨(R u65 Z856 65),Z5232,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,(R Z5724 u102 102),Z1715,Z1715⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7190,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3983⟩⟩,⟨⟨⟨Z290,(R (R Z4571 u42 42) u106 106),Z290,Z290⟩,⟨Z1128,(R (R Z5379 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z6282,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3244,(R (R Z7488 u52 52) u116 116),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z526 79),(R Z4838 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1362 u28 28),(R Z5510 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2407,(R Z6802 u108 108),Z2407,Z2407⟩,⟨Z3454,Z7724,Z3454,Z3454⟩⟩,⟨⟨(R Z703 u110 110),Z4982,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1557,Z5625,Z1557,Z1557⟩,⟨Z2651,Z6987,Z2651,Z2651⟩,Z3718⟩,⟨⟨(R u84 Z902 84),Z5257,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1793,(R (R Z5761 u42 42) u106 106),Z1793,Z1793⟩,⟨(R u57 Z2945 57),Z7229,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4081 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4255,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),Z5290,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1848,(R (R Z5788 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4739,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5429,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2215,(R (R Z6666 u52 52) u116 116),Z2215,Z2215⟩,⟨Z3315,(R (R Z7537 u52 52) u116 116),Z3315,Z3315⟩⟩,⟨⟨Z575,Z4874,Z575,Z575⟩,⟨Z1423,(R (R Z5545 u42 42) u106 106),Z1423,Z1423⟩,⟨(R u46 Z2458 46),Z6864,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3527,Z7788,Z3527,Z3527⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z5016 u42 42) u106 106),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1614,(R (R Z5665 u42 42) u106 106),Z1614,Z1614⟩,⟨(R (R u117 Z2767 117) u125 125),Z7060,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4357,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z5332,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),Z5826,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z7400,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z451,(R Z4788 u102 102),Z451,Z451⟩,⟨(R u121 Z1265 121),(R Z5455 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2251,(R (R Z6746 u52 52) u116 116),Z2251,Z2251⟩,⟨Z3351,(R (R Z7625 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z629 79),Z4932,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1447,Z5585,Z1447,Z1447⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,⟨Z3575,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),Z5208,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2843,(R Z7103 u108 108),Z2843,Z2843⟩,Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4513 u42 42) u102 102) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1104,Z5360,Z1104,Z1104⟩,⟨Z2049,(R (R Z6022 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u126 Z3203 126),(R (R Z7449 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4815 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,Z5485,Z1322,Z1322⟩,⟨(R (R Z2345 u110 110) u125 125),Z6779,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3424,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z663,Z4965,Z663,Z663⟩,⟨(R u126 Z1533 126),(R Z5607 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2607 u116 116),Z6937,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩,⟨⟨Z873,(R (R Z5237 u42 42) u106 106),Z873,Z873⟩,⟨Z1741,(R Z5732 u102 102),Z1741,Z1741⟩,⟨Z2913,(R Z7198 u108 108),Z2913,Z2913⟩,(R (R Z4009 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4599,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1139 7),Z5389,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R (R Z6342 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3257,Z7504,Z3257,Z3257⟩⟩,⟨⟨(R Z543 u67 67),Z4842,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1366 u28 28),Z5515,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2418,(R (R Z6827 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3472,(R Z7738 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4990,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1566,Z5633,Z1566,Z1566⟩,⟨Z2657,(R (R Z6997 u28 28) u108 108),Z2657,Z2657⟩,Z3752⟩,⟨⟨(R u84 Z906 84),(R Z5267 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5766 u42 42) u106 106),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2949 121),(R (R Z7236 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27831 ok27831)
